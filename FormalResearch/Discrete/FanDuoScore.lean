import FormalResearch.Discrete.FanDuoBound

/-!
# A polynomial characterizing the optimal low ratio

The score changes sign between zero and one. A contact identity
will turn any internal root into a strict global maximizer.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}

def duoScore (d k : ℕ) (q : ℝ) :=
  (d:ℝ)-(d-1:ℝ)*q - k*q^(k-d) + (k-1:ℝ)*q^(k-d+1) - (k-d:ℝ)*q^k

structure DuoRoot (d k : ℕ) (q : ℝ) : Prop where
  pos : 0 < q
  small : q < 1
  root : duoScore d k q = 0

theorem duo_root (hd : 2 ≤ d) (hk : d < k) : ∃ q, DuoRoot d k q := by
  have g : 0 < duoScore d k 0 := by
    simp [duoScore,zero_pow (by omega : k-d ≠ 0),zero_pow (by omega : k ≠ 0)]
    omega
  have f : duoScore d k 1 < 0 := by
    have e : (d:ℝ) < k := by exact_mod_cast hk
    simp only [duoScore,one_pow,mul_one]
    linarith
  have c : Continuous (duoScore d k) := by unfold duoScore; fun_prop
  obtain ⟨x,⟨a,b⟩,e⟩ := intermediate_value_Icc' zero_le_one c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (duoScore d k 1) (duoScore d k 0) from ⟨f.le,g.le⟩)
  exact ⟨x,a.lt_of_ne (by rintro rfl; linarith),b.lt_of_ne (by rintro rfl; linarith),e⟩

theorem duo_contact (hd : 2 ≤ d) (hk : d < k) (s : DuoRoot d k q) :
    let A := duoCurve d q
    let B := duoCurve k q
    let T := k*A*q^(k-d) - d*B
    0 < T ∧ T*q^(d-1) = A-B := by
  intro A B T
  have z : q^k = q^d*q^(k-d) := by rw [← pow_add,Nat.add_sub_cancel' hk.le]
  have w : T*q^(d-1) = A-B := by
    apply mul_right_cancel₀ s.pos.ne'
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
    have r := congrArg (fun t : ℝ => q^d*t) s.root
    dsimp only [duoScore] at r
    rw [pow_succ,z] at r
    unfold T A B duoCurve
    rw [z]
    linarith only [r]
  have j : 0 < A-B := sub_pos.mpr (add_lt_add_right (duo_powers hk s.pos s.small) _)
  exact ⟨pos_of_mul_pos_left (w.trans_gt j) (pow_nonneg s.pos.le _),w⟩

end FormalResearch.Discrete.Paths.Fan
