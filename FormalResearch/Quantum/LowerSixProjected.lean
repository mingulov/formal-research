import FormalResearch.Quantum.LowerSixEnvelope

/-!
# One commuting input suffices at order six

When one pair of branches commutes, its aggregated moments are
ordered and the exact six-word tensor formula factors through
the two moment triples. This gives the BSC price on the *whole*
entropy square, not just its lower triangle.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m n q a b c x y : ℝ}

theorem projected_bound (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (h₁ : h x = 1+15*m+15*n+q) (h₂ : h y = 1+15*a+15*b+c)
    (u : m ≤ x) (v : x^3 ≤ q) (l : a ≤ y) (r : y^3 ≤ c)
    (ab : n ≤ m) (bc : q ≤ n) :
    1+15*m*a+15*n*b+q*c ≤ h (x*y) := by
  calc
    _ ≤ 1+15*m*y+15*n*y^2+q*y^3 := by
      unfold h at h₂
      linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr ab),
        mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr bc),congrArg (fun w => n*w) h₂]
    _ ≤ _ := attenuation y0 y1 h₁ u v

omit [DecidableEq ι] in
theorem commute_words (e : Commute A B) :
    sixV A B = sixU A B ∧ sixW A B = sixU A B ∧
    sixY A B = sixX A B ∧ sixZ A B = sixX A B := by
  have v : sixV A B = sixU A B := by
    unfold sixV sixU
    rw [Matrix.mul_assoc (A*A*A) B A,e.symm.eq,← Matrix.mul_assoc]
  have w : sixW A B = sixV A B := by
    unfold sixW sixV
    rw [Matrix.mul_assoc (A*A) B A,e.symm.eq,← Matrix.mul_assoc]
  have y : sixY A B = sixX A B := by
    unfold sixY sixX
    rw [Matrix.mul_assoc A B A,e.symm.eq,← Matrix.mul_assoc]
  have z : sixZ A B = sixY A B := by
    unfold sixZ sixY
    rw [Matrix.mul_assoc (A*B) B A,e.symm.eq,← Matrix.mul_assoc]
  exact ⟨v,w.trans v,y,z.trans y⟩

omit [DecidableEq ι] in
theorem ordered (e : Commute A B) (s : Cone A B) :
    fourth A B ≤ second A B ∧ sixQ A B ≤ fourth A B := by
  obtain ⟨v,w,y,z⟩ := commute_words e
  have i := s.a
  have j := s.e
  unfold g₁ at i
  unfold g₅ at j
  unfold fourth second
  exact ⟨by linarith, by linarith⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem projected_tensor (ha : A.IsHermitian) (hb : B.IsHermitian)
    (e : Commute A B) (N E : Sq κ) :
    six (A ⊗ₖ N) (B ⊗ₖ E) =
      15*second A B*second N E + 15*fourth A B*fourth N E + sixQ A B*sixQ N E := by
  obtain ⟨v,w,y,z⟩ := commute_words e
  rw [six_tensor ha hb]
  unfold second fourth
  rw [v,w,y,z]
  ring

theorem normalized_commute (e : Commute P Q) :
    Commute (total 6 P Q) (bias 6 P Q) := by
  let U := value (exponent 6) (P+Q)
  have f : Commute (P+Q) (P-Q) :=
    ((Commute.refl P).add_left e.symm).sub_right (e.add_left (Commute.refl Q))
  have a : Commute U (P+Q) := value_self _ _
  have b : Commute U (P-Q) := f.cfc_real _
  change Commute (U*(P+Q)*U) (U*(P-Q)*U)
  have c := (Commute.refl U).mul_left a.symm |>.mul_left (Commute.refl U)
  have d := b.mul_left f |>.mul_left b
  exact (c.mul_right d).mul_right c

theorem matrix_bound (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hn : N.IsHermitian) (he : E.IsHermitian)
    (an : (A^6).trace.re = 1) (nn : (N^6).trace.re = 1)
    (c : Cone A B) (e : Commute A B) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (hx : h x = 1+six A B) (hy : h y = 1+six N E) :
    1+six (A ⊗ₖ N) (B ⊗ₖ E) ≤ h (x*y) := by
  obtain ⟨u,v⟩ := envelope ha hb an x0 hx
  obtain ⟨l,r⟩ := envelope hn he nn y0 hy
  obtain ⟨i,j⟩ := ordered e c
  rw [projected_tensor ha hb e,← add_assoc,← add_assoc]
  rw [aggregate] at hx hy
  exact projected_bound y0 y1 (by linarith : h x = 1+15*second A B+15*fourth A B+sixQ A B)
    (by linarith : h y = 1+15*second N E+15*fourth N E+sixQ N E) u v l r i j


omit [DecidableEq ι] [DecidableEq κ] in
theorem six_swap (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hn : N.IsHermitian) (he : E.IsHermitian) :
    six (A ⊗ₖ N) (B ⊗ₖ E) = six (N ⊗ₖ A) (E ⊗ₖ B) := by
  rw [six_tensor ha hb,six_tensor hn he]
  ring


end FormalResearch.Quantum.Renyi.Lower.Six
