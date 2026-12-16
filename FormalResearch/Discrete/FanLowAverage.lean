import FormalResearch.Discrete.FanPremiumRates

/-!
# Moments and the maximal common low-row rate

Use the unnormalized low-row measure. There is no inverse of a
possibly zero individual acceptance probability in the estimates.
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


theorem low_moments (hd : 2 ≤ d) (hp : 0 < P) (lp : 0 < L)
    (bl : ∀ i, 0 ≤ b₀ i) (g : ∀ i, l i = 0 ∨ (0 < l i ∧ b₀ i < P))
    (e : ∑ i, l i = L) (f : ∑ i, l i * (b₀ i/P) = L*Q) :
    0 ≤ Q ∧ Q ≤ 1 ∧ L * Q^d ≤ lowMoment l b₀ d P ∧ lowMoment l b₀ d P < L := by
  have n (i) := div_nonneg (bl i) hp.le
  have v (i) : 0 ≤ l i := by
    rcases g i with z|⟨u,_⟩
    · exact z.ge
    · exact u.le
  have p : 0 ≤ Q := by
    apply (mul_nonneg_iff_of_pos_left lp).mp
    rw [← f]
    exact sum_nonneg fun i _ => mul_nonneg (v i) (n i)
  have t : Q ≤ 1 := by
    apply le_of_mul_le_mul_left _ lp
    rw [← f,mul_one,← e]
    apply sum_le_sum
    intro i _
    rcases g i with z|⟨u,w⟩
    · simp [z]
    · exact mul_le_of_le_one_right u.le ((div_le_one hp).mpr w.le)
  refine ⟨p,t,?_,?_⟩
  · have j := sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (tangent p (n i) d) (v i))
    have z (i) : l i * (d*Q^(d-1)*(b₀ i/P-Q)) =
        d*Q^(d-1)*(l i*(b₀ i/P)-l i*Q) := by ring
    simp only [z,← mul_sum,sum_sub_distrib,f,← sum_mul,e] at j
    simp only [mul_sub,sum_sub_distrib,← sum_mul,e] at j
    unfold lowMoment
    linarith only [j]
  rw [← e]
  unfold lowMoment
  refine sum_lt_sum ?_ ?_
  · intro i _
    rcases g i with z|⟨u,w⟩
    · simp [z]
    · exact mul_le_of_le_one_right u.le (pow_le_one₀ (n i) ((div_le_one hp).mpr w.le))
  · obtain ⟨i,hi,z⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, l i ≠ 0 by rw [e]; exact lp.ne')
    obtain ⟨u,w⟩ := (g i).resolve_left z
    exact ⟨i,hi,mul_lt_of_lt_one_right u (pow_lt_one₀ (n i) ((div_lt_one hp).mpr w) (by omega))⟩

theorem payout_select (lp : 0 < L) (bn : 0 ≤ B) (bl : B ≤ L) (ap : a < P)
    (yt : L*Y ≤ M) (wp : W ≤ P) (t : W ≤ a + B*Y) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ r*L ≤ B ∧ a+r*M ≤ P ∧ W ≤ a+r*M := by
  have f := (div_mul_cancel₀ B lp.ne')
  have n := div_nonneg bn lp.le
  have z := (div_le_one lp).mpr bl
  rcases le_or_gt (a+B/L*M) P with k|k
  · refine ⟨B/L,n,z,f.le,k,t.trans (add_le_add_right ?_ _)⟩
    exact (le_of_eq (by rw [← mul_assoc,f])).trans (mul_le_mul_of_nonneg_left yt n)
  have mp : 0 < M := by
    by_contra! h
    linarith only [ap,k,mul_nonpos_of_nonneg_of_nonpos n h]
  have u : (P-a)/M ≤ B/L := (div_le_iff₀ mp).mpr (by linarith)
  refine ⟨_,div_nonneg (sub_nonneg.mpr ap.le) mp.le,u.trans z,
    (mul_le_mul_of_nonneg_right u lp.le).trans f.le,?_,?_⟩ <;>
      rw [div_mul_cancel₀ _ mp.ne'] <;> linarith
end FormalResearch.Discrete.Paths.Fan
