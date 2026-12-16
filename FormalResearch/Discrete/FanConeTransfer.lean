import FormalResearch.Discrete.FanConeBill

/-!
# A uniform scalar certificate for a multiplicative degree budget

No bound on the number of leaf letters or on the density is needed.
The only parameter m upper bounds the ratio of prior mass below the
mean to prior mass at or above the mean.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}

theorem cone_absorb (h : x ≤ 1) (b : 0 ≤ B) (t : 0 ≤ W) (l : A ≤ 1)
    (v : x ≤ A+(A*B+B*W)) (u : A+(1-A)*W ≤ y) : x ≤ (1+B)*y := by
  rcases le_total 1 ((1+B)*A) with a|a
  · have g := mul_nonneg (sub_nonneg.mpr l) t
    exact h.trans (a.trans (mul_le_mul_of_nonneg_left (by linarith only [u,g])
      (by positivity)))
  have g : B ≤ (1+B)*(1-A) := by linarith only [a]
  linarith only [v,mul_le_mul_of_nonneg_right g t,
    mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 1+B)]

theorem cone_transfer (hd : 2 ≤ d) (hk : d ≤ k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : 0 < m) (b : 0 ≤ B)
    (w : 1 ≤ (1+m)*surviving p R P)
    (f : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → m*q^d ≤ B*(1+m*q^k)) :
    starContrast p R d k ≤ 1+B := by
  have g := hd.trans hk
  rw [contrast_retained hd g hp pl e,div_le_iff₀ (single_price g hp pl e).1]
  have z := (star_copy_value hd hp pl e).2.1
  rcases le_or_gt P (surviving p R P) with a|a
  · have h := base_retained g hp pl e
    rw [baseShare,min_eq_left ((one_le_div hp).mpr a)] at h
    exact z.trans (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right b) h)
  let A := baseShare p R P
  have j : A = surviving p R P/P := min_eq_right ((div_le_one hp).mpr a.le)
  let J := children (starCopies 1 k) (.inl 0)
  have r := Fan.one_copy (show 0 < k by omega)
  have c : J.card = d+(k-d) := by rw [copies_active]; omega
  obtain ⟨x,W,ν,s,u⟩ := flow_many r c hd hp pl e
  let L := wideLow p R P
  let T (v : V) := x v * tagRatio p R P v ^ (k-d)
  have i : 0 ≤ ∑ v ∈ L, T v := sum_nonneg (fun v _ =>
    mul_nonneg (s.nn _) (pow_nonneg (wide_nonneg p R hp _) _))
  refine cone_absorb z b i (base_bounds hp e).2 ?_ (flow_refill r hp pl e u a)
  have hv (v : V) (_ : v ∈ L) :
      x v ≤ (p 1).p v / P * (B/m) + B*T v :=
    cone_charge hk t b (div_nonneg ((p 1).nn _) hp.le) (s.nn _)
      (cone_row r c hd hp e s u v) (f _ (wide_nonneg p R hp _) (min_le_left _ _))
  have h := sum_le_sum hv
  rw [sum_add_distrib,← sum_mul,← sum_div,← mul_sum,show L = wideLow p R P from rfl,
    cone_low_total] at h
  have l : (1-surviving p R P)/P * (B/m) ≤ surviving p R P/P * B := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left w b]
  rw [show baseShare p R P = surviving p R P/P from j]
  exact (wide_low_bill s).trans (add_le_add_right
    (h.trans (add_le_add_left l _)) _)

end FormalResearch.Discrete.Paths.Fan
