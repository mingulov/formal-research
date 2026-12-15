import FormalResearch.Discrete.FanMoving

/-!
# A normalized sandwich on the moving scale

The only dimension error in the normalizer comes from keeping
log X rather than log(η X), with η a fixed small tolerance.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


def normCost (s d : ℕ) (P : ℝ) :=
  priceAt s d P * log (scaleLoss d P) / scaleLoss d P

theorem norm_low (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (g : 1 < scaleLoss d P) :
    1/(1+(1-log (P^s))/log (scaleLoss d P)) ≤ normCost s d P := by
  have x := zero_lt_one.trans g
  have l := log_pos g
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (scale_lower hs hd hp pl g) l.le) x.le)
  rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ x.ne']
  have e : 1+(1-log (P^s))/log (scaleLoss d P) =
      (log (scaleLoss d P) - log (P^s) + 1) / log (scaleLoss d P) := by
    field_simp
    ring
  rw [e,div_div_eq_mul_div,one_mul]

theorem norm_high (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (hη : 0 < η) (h : η ≤ 1) (g : 1 < η * scaleLoss d P)
    (thin : 4*log (scaleLoss d P) ≤ scaleLoss d P * (edgeTol s η ^ 2)^s) :
    normCost s d P ≤ ((1+3*η)*(1+log (scaleLoss d P)/scaleLoss d P)) /
      (P^s * (1+log η/log (scaleLoss d P))) := by
  let X := scaleLoss d P
  let L := log (η*X)
  have dp : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have v := sub_pos.mpr pl
  have x : 0 < X := mul_pos (by positivity) v
  have b : η*X ≤ X := mul_le_of_le_one_left x.le h
  have u := log_pos (g.trans_le b)
  have l : 0 < L := log_pos g
  have f : (1+log η/log X) = L/log X := by
    unfold L
    rw [log_mul hη.ne' x.ne']
    field_simp
    ring
  have c := spike_price hs hd hp pl hη h g (portion_small hd hp pl h g thin)
  change priceAt s d P * (L/((d:ℝ)-1+L)) ≤ (1+3*η)*((1-P)/P^s) at c
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by linarith) (by positivity)] at c
  change priceAt s d P * log X/X ≤ ((1+3*η)*(1+log X/X)) / (P^s * (1+log η/log X))
  rw [f,le_div_iff₀ (by positivity),show priceAt s d P * log X/X * (P^s*(L/log X)) =
    priceAt s d P * L * P^s / X by field_simp]
  rw [div_le_iff₀ x,mul_assoc (1+3*η),add_mul 1 (log X/X),one_mul,div_mul_cancel₀ _ x.ne']
  refine c.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have z : L ≤ log X := Real.log_le_log (zero_lt_one.trans g) b
  have q : X = d*(1-P) := rfl
  linarith only [q,v,z,mul_nonneg hp.le l.le]

end FormalResearch.Discrete.Paths.Fan
