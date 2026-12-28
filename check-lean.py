#!/usr/bin/env python3
"""Compile one archived proposition and check the axioms of its declarations."""

import argparse
import json
import os
import re
import subprocess
import tempfile
from pathlib import Path


ARCHIVE = Path(__file__).resolve().parent
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:(?:public|meta) )*import[ \t]+([\w.]+)", re.MULTILINE)


def command(*arguments, cwd):
    return subprocess.check_output(arguments, cwd=cwd, text=True).strip()


def module_path(module):
    return Path(module.replace(".", "/") + ".lean")


def mathlib_environment(upstream_lean):
    manifest = json.loads((ARCHIVE / "lake-manifest.json").read_text())
    for package in manifest["packages"]:
        package_dir = upstream_lean / manifest["packagesDir"] / package["name"]
        if not package_dir.is_dir():
            raise SystemExit(f"Missing {package_dir}. Run lake exe cache get in {upstream_lean}.")
        revision = command("git", "rev-parse", "HEAD", cwd=package_dir)
        if revision != package["rev"]:
            raise SystemExit(f"{package['name']}: expected {package['rev']}, found {revision}")

    prefix = command("lake", "env", "lean", "--print-prefix", cwd=upstream_lean)
    lean = Path(prefix) / "bin/lean"
    if LEAN_COMMIT not in command(lean, "--version", cwd=upstream_lean):
        raise SystemExit(f"Expected Lean 4.36.0 (commit {LEAN_COMMIT}).")
    search_path = command("lake", "env", "printenv", "LEAN_PATH", cwd=upstream_lean)
    project_cache = (upstream_lean / ".lake/build/lib/lean").resolve()
    package_paths = [(upstream_lean / item).resolve()
                     for item in search_path.split(os.pathsep) if item]
    return lean, [path for path in package_paths if path != project_cache]


def replay(entry, upstream, upstream_revision):
    available = set(command(
        "git", "ls-tree", "-r", "--name-only", upstream_revision, "--", "lean", cwd=upstream
    ).splitlines())
    local_root = ARCHIVE / entry["name"] / "lean"
    lean, package_paths = mathlib_environment(upstream / "lean")

    with tempfile.TemporaryDirectory(prefix="goldbach-lean-") as directory:
        scratch = Path(directory)
        sources = scratch / "src"
        artifacts = scratch / "lib"
        sources.mkdir()
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [artifacts, *package_paths]))
        env.pop("LEAN_SRC_PATH", None)
        env.pop("LEAN_SYSROOT", None)
        flags = [lean, "--threads=1", "--tstack=131072", "-DautoImplicit=false",
                 "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3",
                 "-DmaxHeartbeats=4000000", f"--root={sources}"]
        compiled = set()

        def build(module):
            if module in compiled:
                return
            rel = module_path(module)
            local = local_root / rel
            upstream_path = f"lean/{rel.as_posix()}"
            if local.is_file():
                data = local.read_bytes()
            elif upstream_path in available:
                data = subprocess.check_output(
                    ["git", "show", f"{upstream_revision}:{upstream_path}"], cwd=upstream
                )
            else:
                return
            for dependency in IMPORT.findall(data.decode()):
                build(dependency)
            source = sources / rel
            artifact = (artifacts / rel).with_suffix(".olean")
            source.parent.mkdir(parents=True, exist_ok=True)
            artifact.parent.mkdir(parents=True, exist_ok=True)
            source.write_bytes(data)
            print(f"Compiling {module}", flush=True)
            subprocess.run([*flags, "-o", artifact, source], cwd=sources, env=env, check=True)
            compiled.add(module)

        build(entry["module"])
        for module in entry["sources"]:
            build(module)
        check = sources / "ArchiveCheck.lean"
        queries = "\n".join(f"#print axioms {name}" for name in entry["declarations"])
        check.write_text(f"import {entry['module']}\n\n{queries}\n")
        output = subprocess.check_output([*flags, check], cwd=sources, env=env, text=True)
        print(output.strip())
        for name in entry["declarations"]:
            result = re.search(
                re.escape(f"'{name}'") +
                r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output
            )
            if result is None:
                raise SystemExit(f"Missing axiom report for {name}")
            axioms = {part.strip() for part in (result[1] or "").split(",") if part.strip()}
            if unexpected := axioms - ALLOWED_AXIOMS:
                raise SystemExit(f"{name}: unexpected axioms {sorted(unexpected)}")


def main():
    catalogue = json.loads((ARCHIVE / "proofs.json").read_text())
    entries = {item["name"]: item for item in catalogue["proofs"]}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proposition", help="a proposition directory listed in README.md")
    parser.add_argument("--upstream", type=Path, required=True, help="Goldbach upstream Git checkout")
    args = parser.parse_args()
    if args.proposition not in entries:
        parser.error(f"unknown proposition {args.proposition!r}. See README.md for names.")
    entry = entries[args.proposition]
    if not entry.get("archive_replay", True):
        parser.error(
            f"{args.proposition} has a separate verification environment. "
            "See its proof note and provenance in proofs.json."
        )
    revision = entry.get("upstream_revision", catalogue["upstream_revision"])
    replay(entry, args.upstream.expanduser().resolve(), revision)


if __name__ == "__main__":
    main()
