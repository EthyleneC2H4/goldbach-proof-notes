import TraceLaw

/- Generated proof terms for the deterministic prefix obstruction.
OpenAI GPT-6 and Codex. -/
namespace TraceProof.Law
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem noTrace13b0 (m : Law 64 13 false) : False := by
  have d := nil m
  have d := d.add (base m 15)
  have d := d.add (join (m.bad 16 15 rfl) (base m 16))
  have d := d.add (join (m.bad 4 16 rfl) (join (m.bad 4 15 rfl) (base m 4)))
  have d := d.add (join (m.bad 45 4 rfl) (join (m.bad 45 16 rfl) (join (m.bad 45 15 rfl) (base m 45))))
  have d := d.add (join (m.bad 8 45 rfl) (join (m.bad 8 4 rfl) (join (m.bad 8 16 rfl) (join (m.bad 8 15 rfl) (base m 8)))))
  have d := d.add (join (m.bad 19 8 rfl) (join (m.bad 19 45 rfl) (join (m.bad 19 4 rfl) (join (m.bad 19 16 rfl) (join (m.bad 19 15 rfl) (base m 19))))))
  have d := d.add (join (m.bad 56 19 rfl) (join (m.bad 56 8 rfl) (join (m.bad 56 45 rfl) (join (m.bad 56 4 rfl) (join (m.bad 56 16 rfl) (join (m.bad 56 15 rfl) (base m 56)))))))
  have d := d.add (join (m.bad 34 56 rfl) (join (m.bad 34 19 rfl) (join (m.bad 34 8 rfl) (join (m.bad 34 45 rfl) (join (m.bad 34 4 rfl) (join (m.bad 34 16 rfl) (join (m.bad 34 15 rfl) (base m 34))))))))
  have d := d.add (join (m.bad 6 34 rfl) (join (m.bad 6 56 rfl) (join (m.bad 6 19 rfl) (join (m.bad 6 8 rfl) (join (m.bad 6 45 rfl) (join (m.bad 6 4 rfl) (join (m.bad 6 16 rfl) (join (m.bad 6 15 rfl) (base m 6)))))))))
  have d := d.add (join (m.bad 11 6 rfl) (join (m.bad 11 34 rfl) (join (m.bad 11 56 rfl) (join (m.bad 11 19 rfl) (join (m.bad 11 8 rfl) (join (m.bad 11 45 rfl) (join (m.bad 11 4 rfl) (join (m.bad 11 16 rfl) (join (m.bad 11 15 rfl) (base m 11))))))))))
  have d := d.add (join (m.bad 5 11 rfl) (join (m.bad 5 6 rfl) (join (m.bad 5 34 rfl) (join (m.bad 5 56 rfl) (join (m.bad 5 19 rfl) (join (m.bad 5 8 rfl) (join (m.bad 5 45 rfl) (join (m.bad 5 4 rfl) (join (m.bad 5 16 rfl) (join (m.bad 5 15 rfl) (base m 5)))))))))))
  have d := d.add (join (m.bad 0 5 rfl) (join (m.bad 0 11 rfl) (join (m.bad 0 6 rfl) (join (m.bad 0 34 rfl) (join (m.bad 0 56 rfl) (join (m.bad 0 19 rfl) (join (m.bad 0 8 rfl) (join (m.bad 0 45 rfl) (join (m.bad 0 4 rfl) (join (m.bad 0 16 rfl) (join (m.bad 0 15 rfl) (base m 0))))))))))))
  have d := d.add (join (m.bad 1 0 rfl) (join (m.bad 1 5 rfl) (join (m.bad 1 11 rfl) (join (m.bad 1 6 rfl) (join (m.bad 1 34 rfl) (join (m.bad 1 56 rfl) (join (m.bad 1 19 rfl) (join (m.bad 1 8 rfl) (join (m.bad 1 45 rfl) (join (m.bad 1 4 rfl) (join (m.bad 1 16 rfl) (join (m.bad 1 15 rfl) (base m 1)))))))))))))
  have d := d.add (join (m.bad 65 1 rfl) (join (m.bad 65 0 rfl) (join (m.bad 65 5 rfl) (join (m.bad 65 11 rfl) (join (m.bad 65 6 rfl) (join (m.bad 65 34 rfl) (join (m.bad 65 56 rfl) (join (m.bad 65 19 rfl) (join (m.bad 65 8 rfl) (join (m.bad 65 45 rfl) (join (m.bad 65 4 rfl) (join (m.bad 65 16 rfl) (join (m.bad 65 15 rfl) (base m 65))))))))))))))
  exact d.large rfl

end TraceProof.Law
