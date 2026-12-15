import FormalResearch.Quantum.LowerSixHGT
import FormalResearch.Quantum.LowerSixTight

/-!
# Exact equality in the direct sixth-order bound

Away from input endpoints both pairs must have the symmetric
commuting shape, even though only one was assumed to commute.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def ClassicalShape (P Q : Sq ι) := Balanced (P+Q) (P-Q) (pick (price P Q))

theorem tight_of_shapes (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (s : ClassicalShape P Q) (t : ClassicalShape R S) :
    price (xorZero P Q R S) (xorOne P Q R S) = h (pick (price P Q)*pick (price R S)) := by
  obtain ⟨a,b,_⟩ := coordinate_psd 6 hp hq
  have u := (original_balanced hp hq).mpr s
  have v := (original_balanced hr hs).mpr t
  obtain ⟨i,j,k⟩ := moments_of_balanced (total_norm 6 (by decide) hp hq tp) u
  obtain ⟨l,m,n⟩ := moments_of_balanced (total_norm 6 (by decide) hr hs tr) v
  rw [price_tensor hp hq tp hr hs tr,projected_tensor a.isHermitian b u.1,i,j,k,l,m,n,h]
  ring

theorem shapes_of_tight (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : Commute P Q ∨ Commute R S)
    (x0 : 0 < pick (price P Q)) (x1 : pick (price P Q) < 1)
    (y0 : 0 < pick (price R S)) (y1 : pick (price R S) < 1)
    (eq : price (xorZero P Q R S) (xorOne P Q R S) = h (pick (price P Q)*pick (price R S))) :
    ClassicalShape P Q ∧ ClassicalShape R S := by
  obtain ⟨i,j⟩ := price_range hp hq tp
  obtain ⟨l,m⟩ := price_range hr hs tr
  have an := total_norm 6 (by decide) hp hq tp
  have nn := total_norm 6 (by decide) hr hs tr
  obtain ⟨a,b,pa,ma⟩ := coordinate_psd 6 hp hq
  obtain ⟨n,e,pn,mn⟩ := coordinate_psd 6 hr hs
  rw [price_tensor hp hq tp hr hs tr] at eq
  have f := (pick_spec i j).2.2.trans (price_eq hp hq tp)
  have g := (pick_spec l m).2.2.trans (price_eq hr hs tr)
  rw [ClassicalShape,ClassicalShape,← original_balanced hp hq,← original_balanced hr hs]
  rcases comm with c|c
  · exact matrix_tight a.isHermitian b n.isHermitian e pa ma pn mn an nn (cone_six hp hq)
      (normalized_commute c) x0 x1 y0 y1 f g eq
  · rw [six_swap a.isHermitian b n.isHermitian e,mul_comm] at eq
    exact (matrix_tight n.isHermitian e a.isHermitian b pn mn pa ma nn an (cone_six hr hs)
      (normalized_commute c) y0 y1 x0 x1 g f eq).symm

theorem endpoint_bound (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1) :
    (price P Q-1)*(price R S-1) ≤ 31*(price (xorZero P Q R S) (xorOne P Q R S)-1) := by
  have e := (cone_six hp hq).sixGap_nonneg (cone_six hr hs)
  have t := sixth_gap hp hq tp hr hs tr
  norm_num [becSix] at t
  unfold price
  linarith

theorem price_rigidity (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : Commute P Q ∨ Commute R S) :
    price (xorZero P Q R S) (xorOne P Q R S) = h (pick (price P Q)*pick (price R S)) ↔
      (price P Q = 1 ∨ price P Q = 32) ∨ (price R S = 1 ∨ price R S = 32) ∨
      ClassicalShape P Q ∧ ClassicalShape R S := by
  obtain ⟨i,j⟩ := price_range hp hq tp
  obtain ⟨l,m⟩ := price_range hr hs tr
  obtain ⟨x₀,x₁,hx⟩ := pick_spec i j
  obtain ⟨y₀,y₁,hy⟩ := pick_spec l m
  constructor
  · intro eq
    rcases x₀.eq_or_lt with q|q
    · rw [← q] at hx
      exact Or.inl (Or.inl (by norm_num [h] at hx; exact hx.symm))
    rcases x₁.eq_or_lt with r|r
    · rw [r] at hx
      exact Or.inl (Or.inr (by norm_num [h] at hx; exact hx.symm))
    rcases y₀.eq_or_lt with s|s
    · rw [← s] at hy
      exact Or.inr (Or.inl (Or.inl (by norm_num [h] at hy; exact hy.symm)))
    rcases y₁.eq_or_lt with t|t
    · rw [t] at hy
      exact Or.inr (Or.inl (Or.inr (by norm_num [h] at hy; exact hy.symm)))
    exact Or.inr (Or.inr (shapes_of_tight hp hq tp hr hs tr comm q r s t eq))
  · intro cases
    have e := endpoint_bound hp hq tp hr hs tr
    have p : pick 1 = 0 := by simpa [h] using pick_h (le_refl 0) (by norm_num)
    have q : pick 32 = 1 := by
      have u := pick_h (by norm_num : (0:ℝ) ≤ 1) le_rfl
      norm_num [h] at u
      exact u
    apply le_antisymm (direct_price hp hq tp hr hs tr comm)
    rcases cases with (a|a)|(a|a)|⟨a,b⟩
    · rw [a] at e ⊢
      rw [p,zero_mul,show h 0 = 1 by norm_num [h]]
      linarith
    · rw [a] at e ⊢
      rw [q,one_mul,hy]
      linarith
    · rw [a] at e ⊢
      rw [p,mul_zero,show h 0 = 1 by norm_num [h]]
      linarith
    · rw [a] at e ⊢
      rw [q,mul_one,hx]
      linarith
    · exact (tight_of_shapes hp hq tp hr hs tr a b).ge


theorem eval_eq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    evalH p = evalH q ↔ p = q := by
  constructor
  · intro l
    exact le_antisymm ((eval_order hq hp).mp l.ge) ((eval_order hp hq).mp l.le)
  · exact congrArg evalH

theorem matrix_rigidity (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : Commute P Q ∨ Commute R S) :
    let H := entropy 6 (cq P Q)
    let G := entropy 6 (cq R S)
    let Z := entropy 6 (cq (xorZero P Q R S) (xorOne P Q R S))
    Z = bin (conv (inv H) (inv G)) ↔
      (H = log 2 ∨ H = 0) ∨ (G = log 2 ∨ G = 0) ∨
      ClassicalShape P Q ∧ ClassicalShape R S := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,_⟩ := mixed_bounds hp hq tp hr hs tr comm
  have i : 0 < price P Q := by linarith
  have j : 0 < price R S := by linarith
  dsimp only
  simp only [price_entropy]
  rw [conv_inv a b c d,eval_eq (by linarith) (h_pos
    (mul_nonneg (pick_spec a b).1 (pick_spec c d).1)),
    ← eval_one,← eval_thirtytwo,eval_eq i (by norm_num),eval_eq i (by norm_num),
    eval_eq j (by norm_num),eval_eq j (by norm_num)]
  exact price_rigidity hp hq tp hr hs tr comm


end FormalResearch.Quantum.Renyi.Lower.Six
