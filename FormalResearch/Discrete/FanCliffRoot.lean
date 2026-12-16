import FormalResearch.Discrete.FanCliffBase

/-!
# The second threshold is the unique root in (1,2)
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t τ σ ρ ε s x y z c : ℝ} {o : Bool}
variable {bs ds : ℕ → ℕ} {X Y : ℕ → ℝ}

theorem cliff_growth (v : 2 ≤ a) (p : 1 ≤ x) (q : x < y) :
    x^a-cliffBase a x < y^a-cliffBase a y := by
  have n : 0 < x := zero_lt_one.trans_le p
  have t := pow_le_pow_left₀ n.le q.le (a-1)
  have j := one_le_pow₀ (n := a-1) p
  have f := mul_le_mul_of_nonneg_right t (n.trans q).le
  have g := mul_le_mul_of_nonneg_left j (sub_nonneg.mpr q.le)
  have b : x^a=x^(a-1)*x := by
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ a by omega)]
  have h : y^a=y^(a-1)*y := by
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ a by omega)]
  rw [b,h]
  unfold cliffBase
  linarith only [f,g,mul_pos (by positivity : (0:ℝ)<(1/2)^a) (sub_pos.mpr q)]

theorem cliff_root (v : 2 ≤ a) :
    ∃! y : ℝ, 1 < y ∧ y < 2 ∧ y^a=cliffBase a y := by
  let f : ℝ → ℝ := fun t => t^a-cliffBase a t
  have j : f 1 < 0 := by simp [f,cliffBase]
  have k : 0 < f 2 := by
    have z : (4:ℝ) ≤ 2^a :=
      (show (4:ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) v)
    unfold f cliffBase
    linarith only [z]
  have s : Continuous f := by unfold f cliffBase;fun_prop
  obtain ⟨y,⟨l,r⟩,h⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)≤2)
    s.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 2) from ⟨j.le,k.le⟩)
  have p : 1 < y := lt_of_le_of_ne l (by intro g;rw [g,h] at j;exact lt_irrefl _ j)
  have q : y < 2 := lt_of_le_of_ne r (by intro g;rw [← g,h] at k;exact lt_irrefl _ k)
  change y^a-cliffBase a y=0 at h
  refine ⟨y,⟨p,q,sub_eq_zero.mp h⟩,?_⟩
  rintro x ⟨n,_,e⟩
  rcases lt_trichotomy x y with u|u|u
  · linarith only [h,e,cliff_growth v n.le u]
  · exact u
  linarith only [h,e,cliff_growth v p.le u]

end FormalResearch.Discrete.Paths.Fan
