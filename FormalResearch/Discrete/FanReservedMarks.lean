import FormalResearch.Discrete.FanSeparatePin

/-!
# Three extensions of the current cylinder

Pin the center true, the leaves true, or the center false with
all leaves true. Each query is disjoint from the current pins.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


def markVector (I : Type) (v : Bool) : Assignment 2 I Bool :=
  sides (fun _ => v) (fun _ => true)

theorem mark_vector_mass (α₀ β₀ : Law Bool) (U J : Finset I) (v : Bool) :
    (Paths.prior (sides α₀ β₀)).mass (pin (sides U J) (markVector I v)) =
      (β₀.p true)^J.card * (α₀.p v)^U.card := by
  rw [pin_mass,Fin.prod_univ_two]
  change (∏ _i ∈ J, β₀.p true) * (∏ _i ∈ U, α₀.p v) = _
  rw [prod_const,prod_const]

theorem mark_vector_price (g : DisjointStars D) (h : (children D i).Nonempty)
    (u : U ⊆ {i}) (v : J ⊆ children D i) :
    Paths.price (paths D) (sides U J) = J.card + U.card := by
  obtain ⟨j,hj⟩ := h
  have a (k : I) (hk : k ∈ U) : paths D 1 k = 1 := by
    rw [mem_singleton.mp (u hk)]
    exact active_price ((child_iff _ _ _).mp hj)
  have b (k : I) (hk : k ∈ J) : paths D 0 k = 1 := by
    rw [later_price,one_parent g (v hk),card_singleton]
  rw [Paths.price,Fin.sum_univ_two]
  change (∑ k ∈ J, paths D 0 k) + (∑ k ∈ U, paths D 1 k) = _
  rw [sum_congr rfl a,sum_congr rfl b]
  simp

def taggedMass (μ : Law (Assignment 2 I Bool)) (T : Scope 2 I) (a : Assignment 2 I Bool)
    (U J : Finset I) (v : Bool) :=
  μ.mass (fun y => pin T a y ∧ pin (sides U J) (markVector I v) y)

theorem reserved_mark (g : DisjointStars D) (h : (children D i).Nonempty)
    (n : i ∉ S) (r : reserve D (insert i S) T)
    (b : ReservedBound D S (sides α₀ β₀) P C μ)
    (u : U ⊆ {i}) (v : J ⊆ children D i) (a : Assignment 2 I Bool) (c : Bool) :
    P^(J.card + U.card) * (P^Paths.price (paths D) T * taggedMass μ T a U J c) ≤
      C * (Paths.prior (sides α₀ β₀)).mass (pin T a) * (β₀.p true^J.card * α₀.p c^U.card) := by
  have m (j) : sides U J j ⊆ branchSet D i j := by
    fin_cases j
    · exact v
    · exact u
  obtain ⟨z,k⟩ := reserve_next g n r m
  have j := extend_reserved b (T:=T) (fun t ht => r t (mem_insert_of_mem ht))
    z k a (markVector I c)
  rw [mark_vector_mass,mark_vector_price g h u v] at j
  exact j

theorem marked_split (g : DisjointStars D) (i : I)
    (ok : ∀ z, 0 < μ.p z → fits D binary z) (T : Scope 2 I) (a : Assignment 2 I Bool) :
    μ.mass (pin T a) ≤ taggedMass μ T a {i} ∅ true +
      taggedMass μ T a {i} (children D i) false ∧
    taggedMass μ T a {i} (children D i) false ≤ taggedMass μ T a ∅ (children D i) true := by
  have eq (z : Assignment 2 I Bool) (U J : Finset I) (v : Bool) :
      pin (sides U J) (markVector I v) z ↔
        (∀ k ∈ U, z 1 k = v) ∧ (∀ k ∈ J, z 0 k = true) := by
    constructor
    · exact fun h => ⟨h 1,h 0⟩
    rintro ⟨l,r⟩ j
    fin_cases j
    · exact r
    · exact l
  constructor
  · apply le_of_eq
    rw [taggedMass,taggedMass,Law.mass,Law.mass,Law.mass,← Law.av_add]
    apply Law.av_congr
    intro z hz
    by_cases v : z 1 i = true
    · simp [eq,v]
    have w : ∀ j ∈ children D i, z 0 j = true := by
      intro j hj
      have u : i ∈ parents D j := by rw [one_parent g hj]; simp
      obtain ⟨e,he,hf⟩ := mem_row.mp u
      have t : z 1 (D 1 e) = true ∨ z 0 (D 0 e) = true := ok z hz e
      rw [he,hf] at t
      exact t.resolve_left v
    have vn := Bool.eq_false_iff.mpr v
    simp [eq,vn]
    simp only [and_iff_left w]
  exact μ.mass_le fun z h => ⟨h.1,(eq _ _ _ _).mpr ⟨by simp,((eq _ _ _ _).mp h.2).2⟩⟩
end FormalResearch.Discrete.Paths.Fan
