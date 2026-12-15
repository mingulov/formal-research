import FormalResearch.Discrete.FanPriceThreshold

/-!
# When the premium shortfall cannot matter

If the shared budget is smaller than the total low-row mass,
the premium guarantee already pays for a full probability law.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


variable {v y₀ τ : ℝ}


theorem full_payment (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (f : FullMixed d P)
    (ap : a < P) (zn : 0 ≤ z) (za : z ≤ a) (bl : P-a+z ≤ 1-a)
    (qn : 0 ≤ Q) (ql : Q ≤ 1) (e : Q = 1-x/(1-a))
    (v : z = d*x ∨ x = (1-P)/P*z) :
    P ≤ a + (P-a+z)*Q^d := by
  let L := 1-a
  let B := P-a+z
  have lp : 0 < L := sub_pos.mpr (ap.trans pl)
  have bn : 0 ≤ B := add_nonneg (sub_nonneg.mpr ap.le) zn
  have tn := div_nonneg zn lp.le
  have c := sub_nonneg.mpr (pow_le_one₀ qn ql (n:=d))
  suffices B*(1-Q^d) ≤ z by
    unfold B at this
    linarith
  rcases v with v|v
  · have j := mul_le_mul_of_nonneg_left (at_least_one_trial d qn ql).2 lp.le
    have t : L*(1-Q) = x := by rw [e,sub_sub_cancel]; exact mul_div_cancel₀ _ lp.ne'
    refine (mul_le_mul_of_nonneg_right bl c).trans ?_
    change L*(1-Q^d) ≤ z
    linarith only [v,j,congrArg (fun y : ℝ => d*y) t]
  have vp := div_pos (sub_pos.mpr pl) hp
  have g : Q = 1-(1-P)/P*(z/L) := by rw [e,v,mul_div_assoc]
  rcases le_total (z/L) ((1-P)/P) with k|k
  · have j := threshold_left vp f.1 f.2 tn k
    rw [← g] at j
    have h := mul_le_mul_of_nonneg_right j (mul_nonneg (mul_pos hp lp).le qn)
    have m : B ≤ P*L*(1+z/L) := by
      rw [mul_add,mul_one,mul_assoc,mul_div_cancel₀ _ lp.ne']
      unfold B L
      linarith only [mul_nonneg (sub_nonneg.mpr pl.le) (sub_nonneg.mpr za)]
    have t : P*L*Q = P*L*(1+z/L)-z := by
      rw [g]
      field_simp
      ring
    have r : Q^(d-1)*Q = Q^d := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
    refine (mul_le_mul_of_nonneg_right m c).trans ?_
    linarith only [t,h,congrArg (fun y : ℝ => P*L*(1+z/L)*y) r]
  · have j := threshold_right hd vp f.1 f.2 k (g ▸ qn)
    rw [← g] at j
    refine (mul_le_mul_of_nonneg_right bl c).trans ?_
    change L*(1-Q^d) ≤ z
    rw [mul_comm,← le_div_iff₀ lp]
    linarith

theorem full_payout (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (f : FullMixed d P)
    (ap : a < P) (zn : 0 ≤ z) (za : z ≤ a) (qn : 0 ≤ Q) (ql : Q ≤ 1)
    (e : Q = 1-x/(1-a)) (v : z = d*x ∨ x = (1-P)/P*z)
    (ym : (1-a)*Q^d ≤ M) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r*(1-a) ≤ P-a+z ∧ a+r*M ≤ P ∧ min P (a+M) ≤ a+r*M := by
  have n := sub_pos.mpr (ap.trans pl)
  rcases le_total (P-a+z) (1-a) with b|b
  · exact payout_select n (add_nonneg (sub_nonneg.mpr ap.le) zn) b ap ym (min_le_left _ _)
      ((min_le_left _ _).trans (full_payment hd hp pl f ap zn za b qn ql e v))
  have m := mul_div_cancel₀ M n.ne'
  obtain ⟨r,rn,rl,rj,rp,rs⟩ := payout_select n n.le le_rfl ap m.le
    (min_le_left P (a+M)) ((min_le_right _ _).trans_eq (congrArg (a+·) m.symm))
  exact ⟨r,rn,rl,rj.trans b,rp,rs⟩
end FormalResearch.Discrete.Paths.Fan
