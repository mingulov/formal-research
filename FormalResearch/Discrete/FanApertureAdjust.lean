import FormalResearch.Discrete.FanApertureTest

/-!
# How much mass must the high columns carry?
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m r : ℕ} [NeZero m] {f : FiniteTable m} {ε : ℝ}

theorem aperture_parameters (hp : 0 < P) (l : P < 1) (c : 1 ≤ C) :
    ∃ (h ε : ℝ) (r : ℕ), 0 < h ∧ h ≤ 1 ∧ 0 < ε ∧ 0 < P+h-1 ∧
      (P ≤ 1/2 → C*(P+h-1) < P) ∧
      ∀ (m : ℕ) [NeZero m], ∃ f : FiniteTable m, P*(1+ε) ≤ h*finiteMean m f ∧
        apertureThin r f := by
  have nc := zero_lt_one.trans_le c
  let t := min ((1-P)/2) (P/(2*C))
  have u : 0 < t := lt_min (by linarith) (by positivity)
  have w : t ≤ (1-P)/2 := min_le_left _ _
  have g : t ≤ P/(2*C) := min_le_right _ _
  have a : t ≤ P := g.trans (div_le_self hp.le (by linarith))
  let h := max P (1-P)+t
  have n : P < h := (le_max_left P (1-P)).trans_lt (lt_add_of_pos_right _ u)
  have v : h ≤ 1 := by
    unfold h
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith)
  have z : 0 < P+h-1 := by
    unfold h
    linarith only [le_max_right P (1-P),u]
  obtain ⟨ε,r,e,f⟩ := aperture_rich hp n
  refine ⟨h,ε,r,hp.trans n,v,e,z,?_,f⟩
  intro low
  rw [le_div_iff₀ (by positivity)] at g
  unfold h
  rw [max_eq_right (by linarith only [low] : P ≤ 1-P)]
  linarith only [hp,g]

theorem aperture_adjust (s : ClusterRows A U W J i j) (hp : 0 < P)
    (pl : P < 1) (c : 1 ≤ C) (hh : h ≤ 1)
    (e : 0 < ε) (z : 0 < P+h-1) (o : P ≤ Q → C*(P+h-1) < P)
    (u : SpreadAt A (3*m) P C) (thin : apertureThin r f) (d : P*(1+ε) ≤ h*finiteMean m f)
    (w : a = apertureWidth P Q U.card W.card) :
    (a:ℝ)*((m:ℝ)*P^U.card) ≤ (8*C/((P+h-1)*ε))*(C^2*r/P) := by
  have cp := zero_lt_one.trans_le c
  obtain ⟨j,k⟩ := finite_mean_range f
  have l : P ≤ finiteMean m f :=
    (le_trans (le_mul_of_one_le_right hp.le (by linarith : 1 ≤ 1+ε)) d).trans
      (mul_le_of_le_one_left j hh)
  rcases le_or_gt (a:ℝ) (8*C/((P+h-1)*ε)) with t|t
  · exact mul_le_mul t (aperture_plain s hp c u thin l) (by positivity) (by positivity)
  have ap : 0 < (a:ℝ) := (by positivity : 0 < 8*C/((P+h-1)*ε)).trans t
  let β := 4*C/((a:ℝ)*ε)
  have n : 0 ≤ β := by unfold β; positivity
  have g : 2*β ≤ P+h-1 := by
    rw [div_lt_iff₀ (by positivity)] at t
    unfold β
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [t]
  have b : β ≤ 1/2 := by linarith only [g,pl,hh]
  have x : P+h-1 = ((P+h-1)/P)*P := (div_mul_cancel₀ _ hp.ne').symm
  obtain ⟨L,ll,lv,lo,lm,_,lp⟩ := finite_adjust hp pl.le hh x e d
    (mul_le_one₀ hh j k) n b (g.trans_eq x)
  have f₁ : (a:ℝ)*(β*ε) = 4*C := by unfold β; field_simp
  have f₂ := finite_low_price hp ll lp n e f₁.ge
  have f₃ : L ≤ P := by
    have h' := lp.trans (sub_le_self _ (by positivity))
    exact (div_le_one hp).mp h'
  have g' := aperture_test (Q:=Q) s hp c u thin lv hh lo n (by linarith) lm
    (Or.inr ⟨w ▸ f₂,fun l => lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (by linarith only [f₃] : L+h-1 ≤ P+h-1) cp.le) (o l)⟩)
  refine (mul_le_mul_of_nonneg_left g' ap.le).trans ?_
  have u₁ : (a:ℝ)*β ≤ 8*C/((P+h-1)*ε) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [congrArg (fun q : ℝ => q*(P+h-1)) f₁,
      mul_le_mul_of_nonneg_left (show P+h-1 ≤ 1 by linarith) cp.le,cp]
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_right u₁ (by positivity))

end FormalResearch.Discrete.Paths.Fan
