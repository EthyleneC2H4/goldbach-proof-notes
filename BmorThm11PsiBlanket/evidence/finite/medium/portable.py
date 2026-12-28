"""Generate C++ sources for CPUs without arm_neon.h, retaining the checks."""
from pathlib import Path
import sys
def emit(src,dest):
 s=Path(src).read_text()
 for a,b in [('#include <arm_neon.h>',''),('using V=uint8x16_t;',''),('fastfold.inc','portable.inc')]:
  assert s.count(a)==1
  s=s.replace(a,b)
 Path(dest).write_text('// Portable reference implementation. Compile for your local CPU.\n'+s)
if __name__=='__main__':emit(sys.argv[1],sys.argv[2])
