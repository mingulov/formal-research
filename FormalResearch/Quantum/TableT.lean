import FormalResearch.Quantum.Packed

/-! Signed table T and a trial factor, each row a natural numeral with
least-significant digit first. The proof checks *both* symmetry and every
cell of the scaled Gram remainder. Factors are data, not trusted evidence. -/

namespace FormalResearch.Quantum.Data23

open FormalResearch.Quantum.Packed

def aC (i : ℕ) : ℕ :=
  (if i < 3 then (if i < 1 then 0x7ffd57ff9d7ffc67ffd17ffee80059 else
 (if i < 2 then 0x7ffa28000c8002d8001d801197ffee else
 0x8002e7fff880028800508001d7ffd1)) else
 (if i < 4 then 0x8002f80012800d3800288002d7ffc6 else
 (if i < 5 then 0x7ffe380013800127fff88000c7ff9d else
 0x800dc7ffe38002f8002e7ffa27ffd5)))

def aT (i : ℕ) : ℕ :=
  (if i < 3 then (if i < 1 then 0x800087ffff7fff27ffe97fffc80029 else
 (if i < 2 then 0x7fff67fff87ffa1800118008e7fffc else
 0x800187fff67ffe880039800117ffe9)) else
 (if i < 4 then 0x8001380008800707ffe87ffa17fff2 else
 (if i < 5 then 0x7ffee8000a800087fff67fff87ffff else
 0x8006f7ffee80013800187fff680008)))

def zT (i : ℕ) : ℕ :=
  (if i < 3 then (if i < 1 then 0x7ffdbe3edc8003623900805ce090c17fdeec30a78014ad844a800367c855 else
 (if i < 2 then 0x7f4d3c05b47ff31531cd8004edefa3803d9c724c80093ff07880017f3432 else
 0x7fdccdb1417fbd35f1d87faf5074e87fd6447027801122df64800530ec57)) else
 (if i < 4 then 0x809c4d27017fff943bdc7fee0a3b7c8039a00f4d8010afae457fffcbfb1d else
 (if i < 5 then 0x800b3cf5f68020182b927ffe4717ce80061643f07ffbcad0d5802007b7b2 else
 0x801ee00d197f5fc4fc948022e60956800ccc488c7ff7a9510380043421af)))

set_option maxHeartbeats 30000000 in
theorem checkedT : check 6 1 aT zT = true := by decide +kernel

end FormalResearch.Quantum.Data23
