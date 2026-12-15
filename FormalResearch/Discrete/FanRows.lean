import FormalResearch.Discrete.FanAnchor

/-!
# From exchangeable tuple risks to a simultaneous first layer

Inactive coordinates keep their exact prior laws. The local lemma
cost depends on active rows, not on the padded slot type.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def sources (U : I → Finset I) := univ.biUnion U
def targets (U : I → Finset I) := univ.filter fun j => (U j).Nonempty

def common (R : (Fin 2 → V) → Prop) (s : Finset I) (x : I → V) (y : V) :=
  ∀ i ∈ s, hit R y (x i)

def fails (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (ε : ℝ)
    (U : I → Finset I) (j : I) (x : I → V) :=
  (p 0).mass (common R (U j) x) < ε * Paths.density p R ^ (U j).card

omit [Fintype I] [DecidableEq I] in
theorem fails_loc (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (ε : ℝ)
    (U : I → Finset I) (j : I) (x w : I → V) (h : ∀ i ∈ U j, x i = w i) :
    fails p R ε U j x ↔ fails p R ε U j w := by
  have g : common R (U j) x = common R (U j) w := by
    funext y
    exact propext ⟨fun f i hi => (h i hi) ▸ f i hi,fun f i hi => (h i hi).symm ▸ f i hi⟩
  rw [fails,fails,g]

def initial (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U : I → Finset I)
    (y : V) (i : I) := if i ∈ sources U then selected p R y else p 1

theorem row_risk (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (ε : ℝ) (U : I → Finset I) (j : I) (y : V) :
    (block (initial p R U y)).mass (fails p R ε U j) = risk p R ε (U j).card y := by
  let e (i : Fin (U j).card) := ((U j).equivFin.symm i).val
  have inj : Function.Injective e := Subtype.val_injective.comp (U j).equivFin.symm.injective
  let f (z : I → V) := weak p R ε (U j).card (fun i => z (e i))
  have g : fails p R ε U j = f := by
    funext z
    have eq : common R (U j) z = (fun v => ∀ i, hit R v (z (e i))) := by
      funext v
      refine propext ⟨fun h i => h _ ((U j).equivFin.symm i).property,?_⟩
      intro h i hi
      simpa [e] using h ((U j).equivFin ⟨i,hi⟩)
    rw [fails,eq]
    rfl
  have h : (block (initial p R U y)).mass (fails p R ε U j) =
      (block (fun _ : I => selected p R y)).mass (fails p R ε U j) := by
    apply block_marginal (T:=U j)
    · intro x w hx
      simp only [fails_loc p R ε U j x w hx]
    · intro i hi
      exact if_pos (show i ∈ sources U from mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)
  rw [h,g,risk,← block_restrict (selected p R y) e inj,Law.mass_map]

theorem many_good {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
    (hp : 0 < Paths.density p R) (U : I → Finset I)
    (adj : ∀ i ∈ targets U, (touches U i).card ≤ d)
    (sz : ∀ i, (U i).card ≤ k) :
    ∃ y, height k * Paths.density p R ≤ column p R y ∧
      (1/2:ℝ)^(targets U).card ≤
        (block (initial p R U y)).mass (avoid (fails p R (cutoff d k) U) (targets U)) := by
  obtain ⟨y,h,g⟩ := good_anchor p hp d k
  refine ⟨y,h,iid_local (fails_loc _ _ _ _) adj ?_⟩
  intro i hi
  rw [row_risk]
  exact g _ (card_pos.mpr (mem_filter.mp hi).2) (sz _)

end FormalResearch.Discrete.Paths.Fan
