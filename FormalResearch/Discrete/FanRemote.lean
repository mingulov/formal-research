import FormalResearch.Discrete.FanLocal

/-!
# Independent avoidance on disjoint rows

The local lemma can be applied to arbitrary predicates of subsets
of a product sample. No independence of adjacent events is assumed.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def splice (s : Finset I) (x y : I → V) (i : I) := if i ∈ s then y i else x i

def swap (s : Finset I) : ((I → V) × (I → V)) ≃ ((I → V) × (I → V)) where
  toFun z := (splice s z.1 z.2,splice s z.2 z.1)
  invFun z := (splice s z.1 z.2,splice s z.2 z.1)
  left_inv z := by ext i <;> by_cases h : i ∈ s <;> simp [splice,h]
  right_inv z := by ext i <;> by_cases h : i ∈ s <;> simp [splice,h]

theorem swap_weight (p : I → Law V) (s : Finset I) (x y : I → V) :
    (block p).p (splice s x y) * (block p).p (splice s y x) =
    (block p).p x * (block p).p y := by
  simp only [block,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [splice,h,mul_comm]

theorem independent_events (p : I → Law V) (s : Finset I) (B C : (I → V) → Prop)
    (out : ∀ x y, B (splice s x y) ↔ B x)
    (inside : ∀ x y, C (splice s y x) ↔ C x) :
    (block p).mass (fun z => B z ∧ C z) = (block p).mass B * (block p).mass C := by
  let q := block p
  let h (z : (I → V) × (I → V)) := B z.1 ∧ C z.2
  have E : (q.independent q).mass h = q.mass B * q.mass C := by
    rw [Law.independent_mass]
    conv_rhs => lhs; rw [Law.mass,Law.av]
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    by_cases b : B x <;> simp [h,b,Law.mass,Law.av]
  rw [← E]
  have g : (q.independent q).mass h =
      (q.independent q).mass (fun z => B z.1 ∧ C z.1) := by
    unfold Law.mass Law.av
    rw [← Equiv.sum_comp (swap s)]
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    simp only [Law.independent,swap,Equiv.coe_fn_mk,h,q,swap_weight,inside,out]
    split <;> simp_all only
  rw [g,Law.independent_mass]
  apply q.av_congr
  intro x _
  by_cases b : B x ∧ C x <;> simp [Law.mass,b,Law.av_const]

def touches (U : I → Finset I) (i : I) :=
  univ.filter (fun j => ¬ Disjoint (U i) (U j))

theorem iid_local {p : I → Law V} {U : I → Finset I} {J : Finset I}
    {B : I → (I → V) → Prop}
    (loc : ∀ i, ∀ x y, (∀ u ∈ U i, x u = y u) → (B i x ↔ B i y))
    (sz : ∀ i ∈ J, (touches U i).card ≤ d)
    (small : ∀ i ∈ J, (block p).mass (B i) ≤ threshold d) :
    (1/2:ℝ)^J.card ≤ (block p).mass (avoid B J) := by
  refine finite_local sz ?_ small
  intro i _ t _ g _
  apply independent_events p (U i)
  · intro x y
    have e (j : I) (hj : j ∈ t) : B j (splice (U i) x y) ↔ B j x := by
      have z : Disjoint (U i) (U j) := by
        by_contra v
        exact disjoint_left.mp g hj (mem_filter.mpr ⟨mem_univ _,v⟩)
      exact loc _ _ _ (by intro u hu; simp [splice,disjoint_right.mp z hu])
    exact ⟨fun h j hj b => h j hj ((e j hj).mpr b),fun h j hj b => h j hj ((e j hj).mp b)⟩
  · intro x y
    exact loc _ _ _ (by intro u hu; simp [splice,hu])

end FormalResearch.Discrete.Paths.Fan
