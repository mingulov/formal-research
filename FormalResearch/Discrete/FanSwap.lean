import FormalResearch.Discrete.FanCycle

/-!
# Independence of events on disjoint scopes

Swap a chosen scope between two independent copies. The reference
weight is unchanged even on zero-mass atoms.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {r : ℕ}

def cut (T : Scope r I) (x y : Assignment r I V) : Assignment r I V :=
  fun j i => if i ∈ T j then y j i else x j i

def exchange (T : Scope r I) :
    (Assignment r I V × Assignment r I V) ≃ (Assignment r I V × Assignment r I V) where
  toFun z := (cut T z.1 z.2,cut T z.2 z.1)
  invFun z := (cut T z.1 z.2,cut T z.2 z.1)
  left_inv z := by ext j i <;> by_cases h : i ∈ T j <;> simp [cut,h]
  right_inv z := by ext j i <;> by_cases h : i ∈ T j <;> simp [cut,h]

theorem exchange_weight (p : Fin r → Law V) (T : Scope r I)
    (x y : Assignment r I V) :
    (Paths.prior p).p (cut T x y) * (Paths.prior p).p (cut T y x) =
    (Paths.prior p).p x * (Paths.prior p).p y := by
  simp only [Paths.prior,block,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ T j <;> simp [cut,h,mul_comm]

theorem independent_pin (p : Fin r → Law V) (T : Scope r I)
    (a : Assignment r I V) (B : Assignment r I V → Prop)
    (free : ∀ x y, B (cut T x y) ↔ B x) :
    (Paths.prior p).mass (fun z => B z ∧ pin T a z) =
    (Paths.prior p).mass B * (Paths.prior p).mass (pin T a) := by
  let q : Law (Assignment r I V) := Paths.prior p
  let h (z : Assignment r I V × Assignment r I V) := B z.1 ∧ pin T a z.2
  have E : (q.independent q).mass h = q.mass B * q.mass (pin T a) := by
    rw [Law.independent_mass]
    conv_rhs => lhs; rw [Law.mass,Law.av]
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases b : B x <;> simp [h,b,Law.mass,Law.av]
  rw [← E]
  have g : (q.independent q).mass h =
      (q.independent q).mass (fun z => B z.1 ∧ pin T a z.1) := by
    unfold Law.mass Law.av
    rw [← Equiv.sum_comp (exchange T)]
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    have w : pin T a (cut T y x) ↔ pin T a x := by simp +contextual [pin,cut]
    simp only [Law.independent,exchange,Equiv.coe_fn_mk,h,q,exchange_weight,w,free]
    split <;> simp_all only
  rw [g,Law.independent_mass]
  apply q.av_congr
  intro x _
  by_cases b : B x ∧ pin T a x <;> simp [Law.mass,b,Law.av_const]

end FormalResearch.Discrete.Paths.Fan
