import FormalResearch.Discrete.FanSaddleCertificate

/-!
# The true mixed test or the saturated test pays at the new prices
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x g : ℝ}

theorem saddle_payment (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (f : saddleFit m U.card W.card J.card C)
    (h : SaddleWall R (p 1) (p 0) (m+2) ((1/2)^U.card) P Q τ α ε)
    (n : L=gaugeIndex W.card) (l : 1 ≤ L) (s : 1/2 ≤ 32/α*L*(α*τ))
    (j : K=saddleK (m+2) ε) (kp : 0 < K) (t' : 1 ≤ t)
    (a : (1/2)^W.card ≤ t*(α*τ)) (d : C < ((1/2)^U.card/P)^J.card) :
    Spread A p R (saddleBill U.card K t*C) := by
  let _ : Nonempty V := ⟨(p 0).exists_pos.choose⟩
  obtain ⟨y,z⟩ := game_max (p 0) h.col
  obtain ⟨w,g,b,u,k,o,x,v,c,i,r',l',k'⟩ := saddle_certificate h z l s j
  have pp := h.pos.trans_le h.lo
  have qp := pp.trans b
  have tp := zero_lt_one.trans_le t'
  have lp := zero_lt_one.trans_le l
  have j' : (1/2)^W.card ≤ t*(p 0).p y :=
    a.trans (mul_le_mul_of_nonneg_left (saddle_high h z).1.1 tp.le)
  have k'' : g=2*P+m*(p 0).p w-1 := by
    rw [k];push_cast;ring
  have i' := f.2.2 P ((p 0).p w) pp b u (by linarith only [k'',o])
  unfold saddleMix ridgeFloor at i'
  rw [← n,← k''] at i'
  rcases min_le_iff.mp i' with y'|y'
  · have q := cusp_charge r e r' l' x (le_refl 1) t' k' (by rwa [one_mul]) j'
    rw [one_pow,mul_one,mul_pow] at q
    refine spread_enlarge q (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans f.1)))
    linarith only [mul_le_mul_of_nonneg_left y' (by positivity : 0 ≤ K^U.card*t)]
  have y'' := (min_le_iff.mp y').resolve_left d.not_ge
  let X := fun a => R (sides a w)
  have a' : 1/2 ≤ t*(K*(g*L))*(p 1).mass (fun x => X x ∧ R (sides x y)) :=
    c.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans x) t') ((p 1).mass_nonneg _))
  have q := ridge_pair_pay r e (Y:=fun z => z=w) (X:=X) (Law.mass_single _ _).ge v
    (by rintro i m z rfl;exact m) z a' qp u x t' j'
  refine spread_enlarge q (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans f.1)))
  linarith only [mul_le_mul_of_nonneg_left y''
    (by positivity : 0 ≤ 2^U.card*t*t*K)]

end FormalResearch.Discrete.Paths.Fan
