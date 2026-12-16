import FormalResearch.Discrete.FanCliffRange

/-!
# Strict movement inside the transition and an exact example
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

theorem cliff_tilt (a : ℕ) (p : 1 < x) (q : x < y) (r : y < 2) :
    log (cliffBase a y)/log y < log (cliffBase a x)/log x := by
  have n := zero_lt_one.trans p
  have k := n.trans q
  have h : 0 < (1/2:ℝ)^a := by positivity
  have z : y < cliffBase a y := lt_add_of_pos_right _ (mul_pos h (sub_pos.mpr r))
  have w : cliffBase a y/y < cliffBase a x/x := by
    rw [div_lt_div_iff₀ k n]
    unfold cliffBase
    linarith only [mul_pos h (sub_pos.mpr q)]
  have t : 0 < log (cliffBase a y/y) := log_pos ((one_lt_div k).mpr z)
  have g := log_lt_log (div_pos (k.trans z) k) w
  have l := log_pos p
  have m := log_lt_log n q
  have u := (div_lt_div_of_pos_left t l m).trans (div_lt_div_of_pos_right g l)
  rw [log_div (k.trans z).ne' k.ne',log_div (cliff_base a n).1.ne' n.ne',
    sub_div,sub_div,div_self (l.trans m).ne',div_self l.ne'] at u
  exact (sub_lt_sub_iff_right 1).mp u

theorem cliff_example (l : Tendsto bs atTop atTop)
    (o : Bool) (v : Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop (𝓝 (1/log (3/2)))) :
    Tendsto (fun i => log (cliffValue 2 (bs i) (ds i) o)/log (bs i))
      atTop (𝓝 (log (13/8)/log (3/2))) ∧
      1 < log (13/8)/log (3/2) ∧ log (13/8)/log (3/2) < 2 := by
  obtain ⟨y,⟨p,_,e⟩,_⟩ := cliff_root (show 2 ≤ (2:ℕ) from le_rfl)
  have h : y < 3/2 := by
    by_contra! q
    have j := (cliff_saturation (a:=2) le_rfl (by norm_num : (1:ℝ)<3/2) p e).mpr q
    have t := (cliff_full_iff (a:=2) le_rfl (by norm_num : (1:ℝ)<3/2)).mp j
    norm_num [cliffBase] at t
  obtain ⟨r,s,z⟩ := cliff_strict (a:=2) le_rfl (by norm_num) p e h (by norm_num)
  have u := cliff_exponent (a:=2) (c:=1/log (3/2)) l le_rfl o (one_div_pos.mpr (log_pos (by norm_num))) v
  rw [z] at u
  norm_num [cliffBase] at u r s ⊢
  exact ⟨u,r,s⟩

end FormalResearch.Discrete.Paths.Fan
