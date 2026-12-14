import FormalResearch.Quantum.Packed

/-! Signed table D and a trial factor, each row a natural numeral with
least-significant digit first. The proof checks *both* symmetry and every
cell of the scaled Gram remainder. Factors are data, not trusted evidence. -/

namespace FormalResearch.Quantum.Data23

open FormalResearch.Quantum.Packed

def aD (i : ℕ) : ℕ :=
  (if i < 3 then (if i < 1 then 0x7ffed7fffc7ffd47ffe87fff280030 else
 (if i < 2 then 0x7ffac800148002e8000c8008b7fff2 else
 0x800168000280020800178000c7ffe8)) else
 (if i < 4 then 0x8001c8000a80063800208002e7ffd4 else
 (if i < 5 then 0x7fff5800098000a80002800147fffc else
 0x8006d7fff58001c800167ffac7ffed)))

def zD (i : ℕ) : ℕ :=
  (if i < 3 then (if i < 1 then 0x7fefe5b8b880556269e57fbe7df5e27ff5d9dbd67fffda2f0d8004e32ba9 else
 (if i < 2 then 0x80b8e3fbda7fee74361c7ff5adb4517fe749db857ffef758287ff8b206c6 else
 0x80079942e47fc06329f5800f0bd9db7fdf80f8fc7ffed956ae800d6a5826)) else
 (if i < 4 then 0x803420b46d7f70bd3f1f7fe06a7d10801b8382247ffbffb8a3800388b965 else
 (if i < 5 then 0x801bb5545c7ff87973eb7ffe685ebf80043884f08021b5f2ab8001b03d4c else
 0x7f7dd6f8147f9dd2a4737fed55492e7fe82c735880040e74707ff793c97a)))

set_option maxHeartbeats 30000000 in
theorem checkedD : check 6 1 aD zD = true := by decide +kernel

end FormalResearch.Quantum.Data23
