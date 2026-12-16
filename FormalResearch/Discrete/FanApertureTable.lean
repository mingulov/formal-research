import FormalResearch.Discrete.FanPermitContrast

/-!
# Dense finite incidence tables with no large all-ones rectangle
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m r : ℕ}

def apertureBad (r : ℕ) (S : Finset (Fin m) × Finset (Fin m)) (f : FiniteTable m) :=
  r*m ≤ S.1.card*S.2.card ∧ ∀ z ∈ S.1 ×ˢ S.2, f z = true

def apertureThin (r : ℕ) (f : FiniteTable m) :=
  ∀ T Y : Finset (Fin m), (∀ x ∈ T, ∀ y ∈ Y, f (x,y) = true) → T.card*Y.card < r*m

theorem aperture_union (r m : ℕ) (q : Law Bool) :
    (iid (Fin m × Fin m) q).mass (fun f => ∃ S, apertureBad r S f) ≤
      (4*q.p true^r)^m := by
  let w := iid (Fin m × Fin m) q
  have h (S : Finset (Fin m) × Finset (Fin m)) :
      w.mass (apertureBad r S) ≤ q.p true^(r*m) := by
    by_cases b : r*m ≤ S.1.card*S.2.card
    · refine (w.mass_le (B:=fun f => ∀ z ∈ S.1 ×ˢ S.2, f z = true) (fun _ g => g.2)).trans ?_
      rw [show w = iid _ q from rfl,finite_many _ _ (fun b => b = true),
        Law.mass_single,card_product]
      exact pow_le_pow_of_le_one (q.nn _) (by rw [← Law.mass_single]; exact q.mass_one _) b
    rw [w.mass_empty (fun _ g => b g.1)]
    exact pow_nonneg (q.nn _) _
  refine (w.mass_any (apertureBad r)).trans ((sum_le_sum (fun i _ => h i)).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul,← mul_pow,← mul_pow]
  norm_num

theorem aperture_select [NeZero m] (r : ℕ) (q : Law Bool)
    (n : 0 ≤ θ) (b : 4*q.p true^r < q.p true-θ) :
    ∃ f : FiniteTable m, θ ≤ finiteMean m f ∧ apertureThin r f := by
  let w := iid (Fin m × Fin m) q
  let B := fun f : FiniteTable m => ∃ S, apertureBad r S f
  have u : q.p true ≤ 1 := by rw [← Law.mass_single]; exact q.mass_one _
  have g : w.mass B < q.p true-θ := by
    have j : 0 ≤ 4*q.p true^r := mul_nonneg (by norm_num) (pow_nonneg (q.nn _) r)
    refine (aperture_union r m q).trans_lt (lt_of_le_of_lt ?_ b)
    simpa using pow_le_pow_of_le_one j (by linarith) (show 1 ≤ m from Nat.pos_of_ne_zero (NeZero.ne _))
  by_contra! e
  have t : w.av (finiteMean m) ≤ θ+w.mass B := by
    conv_rhs => lhs; rw [← w.av_const θ]
    rw [Law.mass,← Law.av_add]
    apply Law.av_le
    intro f
    by_cases v : B f
    · simp only [v,↓reduceIte]
      linarith only [n,(finite_mean_range f).2]
    have p : apertureThin r f := by
      intro T Y h
      refine lt_of_not_ge fun l => v ⟨(T,Y),l,?_⟩
      rintro ⟨x,y⟩ z
      exact h x (mem_product.mp z).1 y (mem_product.mp z).2
    have a := lt_of_not_ge fun d => e f d p
    simpa only [v,↓reduceIte,add_zero] using a.le
  rw [show w = iid _ q from rfl,finite_mean_average] at t
  linarith only [g,t]

end FormalResearch.Discrete.Paths.Fan
