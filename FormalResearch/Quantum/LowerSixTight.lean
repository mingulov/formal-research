import FormalResearch.Quantum.LowerSixBalanced

/-!
# Interior equality in the mixed-input bound

First recover the commuting triple by saturation of the attenuation
estimate. Its two consecutive differences are then strictly positive,
forcing the other input to saturate as well.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m n q a b c x y : ℝ}

theorem projected_tight (x0 : 0 < x) (x1 : x < 1) (y0 : 0 < y) (y1 : y < 1)
    (h₁ : h x = 1+15*m+15*n+q) (h₂ : h y = 1+15*a+15*b+c)
    (u : m ≤ x) (v : x^3 ≤ q) (l : a ≤ y) (r : y^3 ≤ c)
    (ab : n ≤ m) (bc : q ≤ n)
    (eq : 1+15*m*a+15*n*b+q*c = h (x*y)) :
    m = x ∧ q = x^3 ∧ a = y ∧ c = y^3 := by
  have i : 0 ≤ 15*(m-n)*(y-a) := mul_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr ab)) (sub_nonneg.mpr l)
  have j := mul_nonneg (sub_nonneg.mpr bc) (sub_nonneg.mpr r)
  have k := sub_pos.mpr y1
  have p : 0 < 15*y*(1-y) := by positivity
  have w : 0 < y^2*(1-y) := by positivity
  have s := mul_nonneg p.le (sub_nonneg.mpr u)
  have t := mul_nonneg w.le (sub_nonneg.mpr v)
  have zero : 15*(m-n)*(y-a)+(n-q)*(c-y^3) +
      15*y*(1-y)*(x-m)+y^2*(1-y)*(q-x^3) = 0 := by
    unfold h at *
    linarith only [eq,congrArg (fun z => n*z) h₂,congrArg (fun z => z*y^2) h₁]
  have e : m = x := le_antisymm u (le_of_mul_le_mul_left (by linarith) p)
  have f : q = x^3 := le_antisymm (le_of_mul_le_mul_left (by linarith) w) v
  have g : n = x^2 := by rw [h,e,f] at h₁; linarith
  have d := sub_pos.mpr x1
  have h₃ : 0 < 15*(m-n) := by rw [e,g]; nlinarith
  have h₄ : 0 < n-q := by rw [g,f]; linarith [mul_pos (sq_pos_of_pos x0) d]
  exact ⟨e,f,le_antisymm l (le_of_mul_le_mul_left (by linarith) h₃),
    le_antisymm (le_of_mul_le_mul_left (by linarith) h₄) r⟩

theorem matrix_tight (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hn : N.IsHermitian) (he : E.IsHermitian) (pa : (A+B).PosSemidef)
    (ma : (A-B).PosSemidef) (pn : (N+E).PosSemidef) (mn : (N-E).PosSemidef)
    (an : (A^6).trace.re = 1) (nn : (N^6).trace.re = 1)
    (c : Cone A B) (e : Commute A B) (x0 : 0 < x) (x1 : x < 1)
    (y0 : 0 < y) (y1 : y < 1) (hx : h x = 1+six A B) (hy : h y = 1+six N E)
    (eq : 1+six (A ⊗ₖ N) (B ⊗ₖ E) = h (x*y)) : Balanced A B x ∧ Balanced N E y := by
  obtain ⟨u,v⟩ := envelope ha hb an x0.le hx
  obtain ⟨l,r⟩ := envelope hn he nn y0.le hy
  obtain ⟨i,j⟩ := ordered e c
  rw [projected_tensor ha hb e,← add_assoc,← add_assoc] at eq
  have g := hx
  have f := hy
  rw [aggregate,← add_assoc,← add_assoc] at g f
  obtain ⟨d,k,s,t⟩ := projected_tight x0 x1 y0 y1 g f u v l r i j eq
  exact ⟨balanced_of_tight ha hb pa ma an x0 hx d k,
    balanced_of_tight hn he pn mn nn y0 hy s t⟩


end FormalResearch.Quantum.Renyi.Lower.Six
