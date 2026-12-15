import FormalResearch.Discrete.FanForest

/-!
# A two-letter obstruction

In a valid binary star either the center is true, or every leaf
is true. The cover must use both sorts of cylinders. Its t-fold
product is valid against arbitrary correlations between stars.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

def relation (x y : Bool) := x = true ∨ y = true

def marks (d : ℕ) : Cell d Bool Bool := (true,fun _ => true)

def witness (d : ℕ) (b : Bool) : Query d :=
  if b then (true,∅) else (false,univ)

def screen (d : ℕ) (f : Fin t → Bool) := fun j => witness d (f j)

def hits (d : ℕ) (f : Fin t → Bool) := covers (screen d f) (fun _ => marks d)

theorem covered (z : Cell d Bool Bool) (v : valid relation z) :
    cylinder (witness d z.1) (marks d) z := by
  by_cases g : z.1 = true
  · simp [cylinder,witness,g,center,marks,leaves]
  · simp only [cylinder,witness,if_neg g,center,marks,leaves]
    exact ⟨by simp,fun i _ => (v i).resolve_left g⟩

theorem cover_all (ν : Law (Forest t d Bool Bool))
    (ok : ∀ z, 0 < ν.p z → ∀ j, valid relation (z j)) :
    1 ≤ ∑ f : Fin t → Bool, ν.mass (hits d f) := by
  refine le_trans ?_ (ν.mass_any (hits d))
  apply le_of_eq
  conv_lhs => rw [← ν.av_const 1]
  apply ν.av_congr
  intro z hz
  have v : ∃ f : Fin t → Bool, hits d f z :=
    ⟨fun j => (z j).1,fun j => covered _ (ok z hz j)⟩
  simp [v]

theorem prior_true (p q : Law Bool) :
    (prior d p q).mass (cylinder (witness d true) (marks d)) = p.p true := by
  rw [prior_cylinder]
  simp only [witness,marks,center,leaf_mass,true_implies,prod_empty,↓reduceIte]
  simp [Law.av]

theorem prior_false (p q : Law Bool) :
    (prior d p q).mass (cylinder (witness d false) (marks d)) = (q.p true)^d := by
  rw [prior_cylinder]
  simp [witness,marks,center,leaf_mass,p.av_const]

def fee (d : ℕ) (p q : Law Bool) (b : Bool) :=
  (prior d p q).mass (cylinder (witness d b) (marks d)) / density p q relation ^ price (witness d b)

theorem fees (d : ℕ) (p q : Law Bool) :
    (∑ b, fee d p q b) = p.p true/density p q relation + (q.p true/density p q relation)^d := by
  rw [Fintype.sum_bool,fee,fee,prior_true,prior_false]
  simp [price,witness,div_pow,add_comm]

theorem pay_cover {p q : Law Bool} {C : ℝ} (hp : 0 < density p q relation)
    (h : Feasible t d p q relation C) :
    1 ≤ C * (p.p true/density p q relation + (q.p true/density p q relation)^d)^t := by
  obtain ⟨ν,a,b⟩ := h
  have e : (∑ f : Fin t → Bool, ∏ j, fee d p q (f j)) = (∑ i, fee d p q i)^t := by
    simpa using (Fintype.prod_sum (fun (_ : Fin t) (i : Bool) => fee d p q i)).symm
  rw [← fees,← e,mul_sum]
  refine (cover_all ν a).trans (sum_le_sum ?_)
  intro f _
  have g := b (screen d f) (fun _ => marks d)
  rw [base,cover_mass] at g
  simp only [hits,fee,prod_div_distrib,prod_pow_eq_pow_sum,← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hp _)).mpr
  rw [mul_comm]
  exact g

end FormalResearch.Discrete.Paths.Fan
