import FormalResearch.Discrete.PackedStripPairs

/-!
# A uniform bound for each scalar target
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

theorem strip_balance_real {r N a b c : ℝ} (v : a+b+c=N) (hr : 0≤N)
    (h : 3*r^2*(a^2+b^2+c^2)≤N^2*(r^2+2)) :
    r*N ≤ 3*r*a+2*N := by
  have d : (r*(N-3*a))^2 + 3*(r*(b-c))^2 + 2*r^2*N^2 =
      2*(3*r^2*(a^2+b^2+c^2)) := by rw [← v];ring
  have t : (r*(N-3*a))^2 ≤ (2*N)^2 := by nlinarith only [d,h,sq_nonneg (r*(b-c))]
  have e : r*(N-3*a) ≤ 2*N := by
    by_contra! p
    exact t.not_gt (pow_lt_pow_left₀ p (by positivity) (by decide : (2:ℕ)≠0))
  linarith

variable {V : Type} [AddCommGroup V] [Fintype V] (f : V → Trice) {r : ℕ}

theorem strip_balance (p : Grade 2 f) (h : f 0=0)
    (m : r^2*(stripRadical f).card ≤ Fintype.card V) :
    ∀ a, r*Fintype.card V ≤ 3*r*stripMass f a + 2*Fintype.card V := by
  intro a
  let g x := f x - a
  have e : stripPairs g=stripPairs f := by
    simp only [stripPairs,stripWeight,g,sub_left_inj]
  let N := Fintype.card V
  have d : 3*r^2*(stripMass g 0^2+stripMass g 1^2+stripMass g (-1)^2)
      ≤ N^2*(r^2+2) := by
    rw [← strip_collision,e]
    calc
      _ = r^2 * (3*stripPairs f) := by ring
      _ ≤ r^2 * (N^2 + 2*N*(stripRadical f).card) :=
        Nat.mul_le_mul_left _ (strip_pair_bound f p h)
      _ = N^2*r^2 + 2*N*(r^2*(stripRadical f).card) := by ring
      _ ≤ N^2*r^2 + 2*N*N := Nat.add_le_add_left (Nat.mul_le_mul_left _ m) _
      _ = _ := by ring
  have v := strip_balance_real (r:=(r:ℝ)) (N:=(N:ℝ)) (a:=(stripMass g 0:ℝ))
    (b:=(stripMass g 1:ℝ)) (c:=(stripMass g (-1):ℝ))
    (by exact_mod_cast strip_total g) (by positivity) (by exact_mod_cast d)
  have w : stripMass g 0=stripMass f a := by simp only [stripMass,stripWeight,g,sub_eq_zero]
  rw [w] at v
  exact_mod_cast v

end FormalResearch.Discrete.Tight.Packed
