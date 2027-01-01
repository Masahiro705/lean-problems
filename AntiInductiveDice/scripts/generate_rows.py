#!/usr/bin/env python3
"""Exact integer coefficient rows, checked by Lean's convolve on each row."""
weights=[1,2,4,3,2,2,5,5,6,0,0,6]
row=[1]
print('import AntiInductiveDice.Fast\nnamespace AntiInductiveDice\n\ndef row : ℕ → List ℕ')
for n in range(32):
 print('  | '+str(n)+' => ['+', '.join(map(str,row))+']')
 r=[0]*(len(row)+11)
 for i,a in enumerate(row):
  for j,b in enumerate(weights):r[i+j]+=a*b
 row=r
print('  | _ => []')
print('''
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row_succ (n : ℕ) (h : n < 31) : convolve (row n) = row (n+1) := by
  interval_cases n <;> rfl

theorem fastTable_eq_row (n : ℕ) (h : n < 32) : fastTable n = row n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fastTable, ih (by omega), row_succ n (by omega)]

end AntiInductiveDice
''')
