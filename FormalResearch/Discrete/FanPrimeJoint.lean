import FormalResearch.Discrete.FanPrimeHeight

/-!
# Comparisons with equal numbers of centers and leaves

Build a family with any list of degrees. Summands keep
the two sides separate in the common ambient index type.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}



abbrev ProfileIndex (v : X → ℕ) := X ⊕ Σ i, Fin (v i)

def profileStars (v : X → ℕ) : Pattern 2 (ProfileIndex v) (Σ i, Fin (v i)) :=
  sides (fun x => Sum.inl x.1) Sum.inr

theorem profile_forest (v : X → ℕ) : DisjointStars (profileStars v) := by
  intro j
  apply card_le_one_iff.mpr
  intro i k hi hk
  obtain ⟨e,a,b⟩ := mem_row.mp hi
  obtain ⟨f,c,g⟩ := mem_row.mp hk
  have t : e = f := Sum.inr_injective (a.trans c.symm)
  rw [← b,← g,t]

variable [DecidableEq X]

theorem profile_active (v : X → ℕ) (i : X) :
    (children (profileStars v) (.inl i)).card = v i := by
  let f (k : Fin (v i)) : ProfileIndex v := .inr ⟨i,k⟩
  have e : children (profileStars v) (.inl i) = univ.image f := by
    ext j
    rw [child_iff,mem_row,mem_image]
    constructor
    · rintro ⟨⟨a,b⟩,rfl,h⟩
      have l : a = i := Sum.inl_injective h
      subst a
      exact ⟨b,mem_univ _,rfl⟩
    rintro ⟨k,_,rfl⟩
    exact ⟨⟨i,k⟩,rfl,rfl⟩
  have g : Function.Injective f := by intro x y h; simpa [f] using h
  rw [e,card_image_of_injective _ g,card_univ,Fintype.card_fin]

theorem profile_dummy (v : X → ℕ) (j : Σ i, Fin (v i)) : children (profileStars v) (.inr j) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨u,_,h⟩ := mem_row.mp ((child_iff _ _ _).mp hi)
  change Sum.inl u.1 = Sum.inr j at h
  contradiction

def profilePair (d k : ℕ) := profileStars (fun i : Bool => if i then d else k)

theorem pair_size (h : 2 ≤ d) (t : 2 ≤ k) : activeSize (profilePair d k) = d+1+(k+1) := by
  simp [profilePair,activeSize,Fintype.sum_sum_type,profile_active,profile_dummy,h,t]

theorem pair_product (h : 2 ≤ d) (t : 2 ≤ k) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    pointPrice (profilePair d k) p R =
      pointPrice (starCopies 1 d) p R * pointPrice (starCopies 1 k) p R := by
  rw [profilePair,forest_price (profile_forest _) le_rfl hp pl e,← degree_histogram _ le_rfl,
    star_point_price h hp pl e,star_point_price t hp pl e]
  simp [Fintype.sum_sum_type,profile_active,profile_dummy,degreeTax,h,t,Real.exp_add]
end FormalResearch.Discrete.Paths.Fan
