import FormalResearch.Discrete.FanStarEmbedding

/-!
# Monotonicity in the number of leaves on each relation

Isolates and parallel edges do not change the feasible caps.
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

variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}
variable {J' U' : Finset I'} {i' : I'} {B' T' : Scope 2 I'} {f : Fin 2 → I' → I}


theorem active_price_sum (r : Rectangle D {i} J) (a : T 1 ⊆ {i}) (b : T 0 ⊆ J) :
    Paths.price (paths D) T = (T 0).card + (T 1).card := by
  rw [Paths.price,Fin.sum_univ_two,rect_left r,rect_right r,card_singleton,
    one_mul,inter_eq_left.mpr a,inter_eq_left.mpr b]

theorem star_mono (r : Rectangle D {i} J) (r' : Rectangle D' {i'} J')
    (h : J'.card ≤ J.card) (hp : 0 < Paths.density p R)
    (u : Atomic D p R C) : Atomic D' p R C := by
  have : Nonempty I' := ⟨i'⟩
  obtain ⟨l,m,t⟩ := part_embed i h
  let f : Fin 2 → I' → I := sides (fun _ => i) l
  let B : Scope 2 I' := sides {i'} J'
  have inj (j : Fin 2) : Set.InjOn (f j) (↑(B j) : Set I') := by
    fin_cases j
    · exact m
    intro x hx y hy _
    exact (mem_singleton.mp (show x ∈ ({i'} : Finset I') from hx)).trans
      (mem_singleton.mp (show y ∈ ({i'} : Finset I') from hy)).symm
  obtain ⟨ν,w,v⟩ := u
  let μ : Law (Assignment 2 I' V) := Paths.prior p
  let σ := ν.map (subLetters f)
  refine ⟨glue B μ σ,?_,?_⟩
  · intro z hz
    obtain ⟨⟨x,y⟩,q,rfl⟩ := (μ.independent σ).preimage_pos (fun z => cut B z.1 z.2) z hz
    obtain ⟨a,g,rfl⟩ := ν.preimage_pos (subLetters f) y ((strict_mul (μ.nn x) (σ.nn y)).mp q).2
    have e := w a g
    rw [← scan_parents] at e ⊢
    intro k j hj
    rw [r'.2.2] at hj
    split at hj
    · rename_i u
      have n : i ∈ parents D (l j) := by rw [r.2.2,if_pos (t j u)]; simp
      have k' : k ∈ B 1 := hj
      have j' : j ∈ B 0 := u
      rw [cut,cut,if_pos k',if_pos j']
      exact e _ _ n
    simp at hj
  intro T x
  apply glue_cap p T B x (w:=paths D') (v:=paths D') (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) hp (Law.mass_one _ _)
  · rw [one_mul]
    exact mul_le_of_le_one_left (Law.mass_nonneg _ _) (pow_le_one₀ hp.le (Law.mass_one _ _))
  let K := innerPart T B
  have a : K 1 ⊆ {i'} := inter_subset_right
  have b : K 0 ⊆ J' := inter_subset_right
  have g (j) : Set.InjOn (f j) (↑(K j) : Set I') :=
    (inj j).mono (coe_subset.mpr inter_subset_right)
  obtain ⟨z,o,n⟩ := sub_pins g x ν p
  let L : Scope 2 I := fun j => (K j).image (f j)
  have c : L 1 ⊆ {i} := image_subset_iff.mpr (fun _ _ => mem_singleton_self _)
  have d : L 0 ⊆ J := image_subset_iff.mpr (fun j hj => t j (b hj))
  have e : Paths.price (paths D') K = Paths.price (paths D) L := by
    rw [active_price_sum r' a b,active_price_sum r c d]
    unfold L
    rw [card_image_of_injOn (g 0),card_image_of_injOn (g 1)]
  change Paths.density p R ^ Paths.price (paths D') K *
    (ν.map (subLetters f)).mass (pin K x) ≤ C * (Paths.prior p).mass (pin K x)
  rw [e,o,n]
  exact v L z
end FormalResearch.Discrete.Paths.Fan
