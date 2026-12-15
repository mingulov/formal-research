import FormalResearch.Discrete.FanBridgeShape

/-!
# Pinning a product law before applying a tilt
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}

def brushFixed (x : V) : Law V where
  p y := if y = x then 1 else 0
  nn _ := by split <;> norm_num
  total := by simp

def brushPinned (p : Fin 2 → Law V) (T : Scope 2 I) (z : Assignment 2 I V)
    (j : Fin 2) (i : I) := if i ∈ T j then brushFixed (z j i) else p j

def brushPrior (q : Fin 2 → I → Law V) : Law (Assignment 2 I V) := block fun j => block (q j)

theorem brush_unpinned (p : Fin 2 → Law V) (z : Assignment 2 I V) :
    brushPrior (brushPinned p (fun _ => ∅) z) = Paths.prior p := by
  unfold brushPrior brushPinned Paths.prior
  simp

theorem brush_factor (p : Fin 2 → Law V) (T : Scope 2 I) (z x : Assignment 2 I V) :
    (Paths.prior p).mass (pin T z) * (brushPrior (brushPinned p T z)).p x =
      (Paths.prior p).p x * (if pin T z x then 1 else 0) := by
  rw [pin_mass]
  change (∏ j, ∏ i ∈ T j, (p j).p (z j i)) *
    (∏ j, ∏ i, (brushPinned p T z j i).p (x j i)) =
    (∏ j, ∏ i, (p j).p (x j i)) * _
  rw [← prod_mul_distrib]
  by_cases h : pin T z x
  · rw [if_pos h,mul_one]
    apply prod_congr rfl
    intro j _
    have t : T j = univ.filter (fun i => i ∈ T j) := by ext; simp
    conv_lhs => lhs; rw [t,prod_filter]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases v : i ∈ T j
    · simp [brushPinned,v,brushFixed,h j i v]
    simp [brushPinned,v]
  rw [if_neg h,mul_zero]
  unfold pin at h
  push Not at h
  obtain ⟨j,i,m,n⟩ := h
  apply prod_eq_zero (mem_univ j)
  rw [show (∏ k, (brushPinned p T z j k).p (x j k)) = 0 by
    apply prod_eq_zero (mem_univ i)
    simp [brushPinned,m,brushFixed,n]]
  exact mul_zero _

theorem brush_tilt {F : Assignment 2 I V → ℝ} (n : ∀ z, 0 ≤ F z)
    (u : ∀ z, 0 < F z → fits A R z) (w : 0 < (Paths.prior p).av F)
    (b : ∀ T z, Paths.density p R ^ Paths.price (paths A) T *
      (brushPrior (brushPinned p T z)).av F ≤ C * (Paths.prior p).av F) :
    Atomic A p R C := by
  let μ := Paths.prior p (I:=I)
  refine ⟨tilt μ F n,fun z hz => u z ((tilt_pos w z).mp hz).2,?_⟩
  intro T z
  have e : (tilt μ F n).mass (pin T z) =
      μ.mass (pin T z) * (brushPrior (brushPinned p T z)).av F / μ.av F := by
    rw [tilt,dif_pos w]
    conv_lhs => rw [Law.mass,Law.av]
    conv_rhs => lhs; rhs; rw [Law.av]
    conv_rhs => rw [mul_sum,sum_div]
    apply sum_congr rfl
    intro x _
    dsimp only
    rw [← mul_assoc,brush_factor]
    ring
  rw [e,← mul_div_assoc,div_le_iff₀ w]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left (b T z)
    (μ.mass_nonneg (pin T z))).trans_eq (by ring))

end FormalResearch.Discrete.Paths.Fan
