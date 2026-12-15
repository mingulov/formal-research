import FormalResearch.Quantum.LowerSixPureShape

/-!
# Rigidity in the dual bound

Keep all three transformed prices in the CNOT identity.
The erasure comparison supplies the converse at either endpoint.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p q r x y : ℝ}

theorem dual_endpoint (a : 0 < p) (b : 0 < q)
    (e : (p-1)*(q-1) ≤ 31*(r-1)) :
    (32/p-1)*(32/q-1) ≤ 31*(32*r/(p*q)-1) := by
  field_simp
  linarith

theorem dual_price_rigidity (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : Reflects P Q ∨ Reflects R S) :
    32*price (xorZero P Q R S) (xorOne P Q R S)/(price P Q*price R S) =
      h (pick (32/price P Q)*pick (32/price R S)) ↔
      (32/price P Q = 1 ∨ 32/price P Q = 32) ∨ (32/price R S = 1 ∨ 32/price R S = 32) ∨
      DualShape P Q ∧ DualShape R S := by
  have s := side hp hq tp
  have t := side hr hs tr
  have d := (joint hp hq tp hr hs tr).dual s t
  obtain ⟨i,j⟩ := price_range hp hq tp
  obtain ⟨l,m⟩ := price_range hr hs tr
  obtain ⟨x₀,x₁,hx⟩ := dual_parameters_spec i j
  obtain ⟨y₀,y₁,hy⟩ := dual_parameters_spec l m
  have co : Commute (dualA (total 6 P Q) (bias 6 P Q) (price P Q))
      (dualB (total 6 P Q) (bias 6 P Q) (price P Q)) ∨
      Commute (dualA (total 6 R S) (bias 6 R S) (price R S))
        (dualB (total 6 R S) (bias 6 R S) (price R S)) := by
    unfold Reflects at comm
    exact comm.imp (fun g => (g.smul_left _).smul_right _) (fun g => (g.smul_left _).smul_right _)
  constructor
  · intro eq
    rcases x₀.eq_or_lt with q|q
    · rw [← q] at hx
      exact Or.inl (Or.inl (by norm_num [h] at hx; exact hx.symm))
    rcases x₁.eq_or_lt with r|r
    · rw [r] at hx
      exact Or.inl (Or.inr (by norm_num [h] at hx; exact hx.symm))
    rcases y₀.eq_or_lt with a|a
    · rw [← a] at hy
      exact Or.inr (Or.inl (Or.inl (by norm_num [h] at hy; exact hy.symm)))
    rcases y₁.eq_or_lt with b|b
    · rw [b] at hy
      exact Or.inr (Or.inl (Or.inr (by norm_num [h] at hy; exact hy.symm)))
    exact Or.inr (Or.inr (d.tight s.dual t.dual co q r a b hx hy eq))
  · intro cases
    have e := dual_endpoint s.pos t.pos (endpoint_bound hp hq tp hr hs tr)
    have p : pick 1 = 0 := by simpa [h] using pick_h (le_refl 0) (by norm_num)
    have q : pick 32 = 1 := by
      have u := pick_h (by norm_num : (0:ℝ) ≤ 1) le_rfl
      norm_num [h] at u
      exact u
    apply le_antisymm (d.bound s.dual t.dual co x₀ x₁ y₀ y₁ hx hy)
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
    · exact (d.of_shapes s.dual t.dual a b).ge

def pscBound (H G : ℝ) :=
  H+G-log 2+bin (conv (inv (log 2-H)) (inv (log 2-G)))

theorem psc_bound_eval (a : 1 ≤ p) (b : p ≤ 32) (c : 1 ≤ q) (d : q ≤ 32) :
    pscBound (evalH p) (evalH q) =
      evalH (p*q*h (pick (32/p)*pick (32/q))/32) := by
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have ap : 1 ≤ 32/p := (le_div_iff₀ hp).mpr (by linarith)
  have bp : 32/p ≤ 32 := (div_le_iff₀ hp).mpr (by linarith)
  have aq : 1 ≤ 32/q := (le_div_iff₀ hq).mpr (by linarith)
  have bq : 32/q ≤ 32 := (div_le_iff₀ hq).mpr (by linarith)
  have hn := h_pos (mul_nonneg (pick_spec ap bp).1 (pick_spec aq bq).1)
  rw [pscBound,← eval_dual hp,← eval_dual hq,conv_inv ap bp aq bq,
    ← eval_product hp hq,← eval_mul (mul_pos hp hq) hn]

theorem psc_bound_pos (a : 1 ≤ p) (b : p ≤ 32) (c : 1 ≤ q) (d : q ≤ 32) :
    0 < p*q*h (pick (32/p)*pick (32/q))/32 := by
  have hp : 0 < p := by linarith
  have hq : 0 < q := by linarith
  have hn := h_pos (mul_nonneg (dual_parameters_spec a b).1 (dual_parameters_spec c d).1)
  positivity

theorem reflected_entropy (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : Reflects P Q ∨ Reflects R S) :
    pscBound (entropy 6 (cq P Q)) (entropy 6 (cq R S)) ≤
      entropy 6 (cq (xorZero P Q R S) (xorOne P Q R S)) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,_⟩ := reflected_bounds hp hq tp hr hs tr comm
  simp only [price_entropy]
  rw [psc_bound_eval a b c d,eval_order (psc_bound_pos a b c d) (by linarith)]
  exact reflected_price hp hq tp hr hs tr comm

theorem psc_edge (hp : 0 < p) :
    (32/p = 1 ∨ 32/p = 32) ↔ (evalH p = 0 ∨ evalH p = log 2) := by
  rw [← eval_one,← eval_thirtytwo,eval_eq hp (by norm_num),eval_eq hp (by norm_num),
    div_eq_iff hp.ne',div_eq_iff hp.ne']
  constructor <;> rintro (a|a)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

theorem dual_matrix_rigidity (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : Reflects P Q ∨ Reflects R S) :
    let H := entropy 6 (cq P Q)
    let G := entropy 6 (cq R S)
    let Z := entropy 6 (cq (xorZero P Q R S) (xorOne P Q R S))
    Z = pscBound H G ↔
      (H = 0 ∨ H = log 2) ∨ (G = 0 ∨ G = log 2) ∨ DualShape P Q ∧ DualShape R S := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,_⟩ := reflected_bounds hp hq tp hr hs tr comm
  have i : 0 < price P Q := by linarith
  have j : 0 < price R S := by linarith
  dsimp only
  simp only [price_entropy]
  rw [psc_bound_eval a b c d,eval_eq (by linarith) (psc_bound_pos a b c d),
    ← psc_edge i,← psc_edge j,← dual_price_rigidity hp hq tp hr hs tr comm,
    div_eq_iff (mul_pos i j).ne',eq_div_iff (by norm_num : (32:ℝ) ≠ 0)]
  constructor <;> intro t <;> linarith


end FormalResearch.Quantum.Renyi.Lower.Six
