import FormalResearch.Discrete.FanStepFloor

/-!
# Pass from each row to the optimal price ratio

A uniform strict bound on scalar tests remains strict after mixing:
unless the price is already one, the low rows have positive mass.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable {L q : ℝ}

theorem scalar_discount (n : 0 ≤ q) (u : q ≤ 1) (w : 0 ≤ L)
    (s : b ≤ a) (d : ℕ)
    (g : (1-b) * (q^d - q^(d+1)) < L * (b+(P-b)*q^(d+1))) :
    (1-a) * (q^d - q^(d+1)) < L * (a+(P-a)*q^(d+1)) := by
  have t := sub_nonneg.mpr (pow_le_pow_of_le_one n u (Nat.le_succ d))
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_left s _) t) ?_
  refine g.trans_le (mul_le_mul_of_nonneg_left ?_ w)
  linarith only [mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr (show q^(d+1) ≤ 1 from pow_le_one₀ n u))]

def rowStep (P b L : ℝ) (d : ℕ) (q : ℝ) :=
  (1-b) * (q^d - q^(d+1)) < L * (b+(P-b)*q^(d+1))

theorem average_discount (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (w : 0 < L) (ha : surviving p R P = a) (s : b ≤ a) (t : a < P)
    (g : ∀ i, rowMass p R i < P → rowStep P b L d (rowMass p R i/P)) :
    lowSum p R P d - lowSum p R P (d+1) <
      L * (a + ((P-a)/(1-a))*lowSum p R P (d+1)) := by
  let l := lowWeight (p 1) (rowMass p R) P
  let q (i) := rowMass p R i / P
  have n := sub_pos.mpr (t.trans pl)
  have f : ∑ i, l i = 1-a := by
    rw [← ha]
    exact (weight_means (b₀:=rowMass p R) hp ((row_mean p R).trans e)).1
  let x (i : V) := l i * ((1-a)*(q i^d-q i^(d+1)))
  let y (i : V) := l i * (L*(a+(P-a)*q i^(d+1)))
  have v (i : V) (z : 0 < l i) : x i < y i := by
    have r := ((weight_split (p 1) (rowMass p R) P i).2.1.resolve_left z.ne').2
    exact mul_lt_mul_of_pos_left (scalar_discount (div_nonneg (Law.mass_nonneg _ _) hp.le)
      ((div_le_one hp).mpr r.le) w.le s d (g i r)) z
  have j : ∑ i, x i < ∑ i, y i := by
    obtain ⟨i,hi,hu⟩ := exists_ne_zero_of_sum_ne_zero (f.trans_ne n.ne')
    refine sum_lt_sum (fun i _ => ?_) ⟨i,hi,v i ?_⟩
    · rcases (weight_split (p 1) (rowMass p R) P i).2.1 with h|h
      · change l i = 0 at h
        simp [x,y,h]
      exact (v i h.1).le
    exact ((weight_split (p 1) (rowMass p R) P i).2.1.resolve_left hu).1
  have u : ∑ i, x i = (1-a) * (lowSum p R P d - lowSum p R P (d+1)) := by
    simp only [x,lowSum,lowMoment,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by unfold l q; ring
  have k : ∑ i, y i = (1-a) * (L * (a + ((P-a)/(1-a))*lowSum p R P (d+1))) := by
    rw [show (1-a) * (L * (a + ((P-a)/(1-a))*lowSum p R P (d+1))) =
      L * (a*(∑ i, l i) + (P-a)*lowSum p R P (d+1)) by rw [f]; field_simp]
    simp only [y,lowSum,lowMoment,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold l q; ring
  rwa [u,k,mul_lt_mul_iff_right₀ n] at j

theorem contrast_from_rows (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (w : 0 < L) (s : b ≤ surviving p R P)
    (g : ∀ i, rowMass p R i < P → rowStep P b L d (rowMass p R i/P)) :
    starContrast p R d (d+1) < 1+L := by
  have u : 2 ≤ d+1 := by omega
  rw [contrast_retained hd u hp pl e,div_lt_iff₀ (single_price u hp pl e).1]
  apply lt_of_mul_lt_mul_left _ hp.le
  rcases le_or_gt P (surviving p R P) with t|t
  · have j := tail_lower u hp pl e
    rw [min_eq_left t] at j
    have f := mul_le_of_le_one_right hp.le (star_copy_value hd hp pl e).2.1
    linarith only [j,f,mul_pos w (hp.trans_le j)]
  have a := average_discount hp pl e w rfl s t g
  have m := moment_floor u hp pl e rfl t
  have v := star_step hd hp pl e
  linarith only [a,mul_le_mul_of_nonneg_left m w.le,v]

end FormalResearch.Discrete.Paths.Fan
