import FormalResearch.Discrete.FanBandSheet

/-!
# Combining the rectangle laws without paying for isolated rows
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U J : Finset I} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {s d D B : ℕ} {P C : ℝ}

theorem sheet_paste (g : parallelRows A) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) {cost : Finset I → ℝ}
    (l : ∀ U ∈ sheetAll A, Atomic (crop A (rowGroup A U)) p R (cost U))
    (S : Finset (Finset I)) (hs : S ⊆ sheetAll A) :
    ∃ μ : Law (Assignment 2 I V),
      (∀ z, 0 < μ.p z → ∀ u, parents A (A 0 u) ∈ S → R (fun j => z j (A j u))) ∧
      ∀ T a, P^Paths.price (paths A) T * μ.mass (pin T a) ≤
        (∏ U ∈ S, cost U) * (Paths.prior p).mass (pin T a) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Paths.prior p,by simp,?_⟩
    intro T a
    rw [prod_empty,one_mul]
    exact mul_le_of_le_one_left (Law.mass_nonneg _ _) (pow_le_one₀ hp.le pl.le)
  | @insert U S hi ih =>
    have h := hs (mem_insert_self U S)
    obtain ⟨μ,a,b⟩ := ih (fun _ hj => hs (mem_insert_of_mem hj))
    obtain ⟨ν,c,d⟩ := l U h
    let F := sheetScope A U
    refine ⟨glue F μ ν,?_,?_⟩
    · intro z hz
      obtain ⟨⟨x,y⟩,w,rfl⟩ := (μ.independent ν).preimage_pos (fun z => cut F z.1 z.2) z hz
      obtain ⟨hx,hy⟩ := (strict_mul (μ.nn x) (ν.nn y)).mp w
      intro u hu
      rcases mem_insert.mp hu with v|v
      · have f : (fun j => cut F x y j (A j u)) = (fun j => y j (A j u)) :=
          funext fun j => if_pos ((sheet_inside g h u j).mpr v)
        rw [f]
        exact c y hy ⟨u,(rowGroup_eq _ _ _).mpr v⟩
      have ne : parents A (A 0 u) ≠ U := fun z => hi (z ▸ v)
      have f : (fun j => cut F x y j (A j u)) = (fun j => x j (A j u)) :=
        funext fun j => if_neg (mt (sheet_inside g h u j).mp ne)
      rw [f]
      exact a x hx u v
    intro T z
    rw [prod_insert hi,mul_comm (cost U)]
    have q := d (innerPart T F) z
    rw [e] at q
    exact glue_cost p T F z (w:=paths A) (u:=paths A)
      (fun _ _ => le_rfl) (prices_crop _ _) hp pl.le (b _ _) q

theorem sheet_product (g : parallelRows A) (b : ∀ i, (children A i).card ≤ D)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) :
    Atomic A p R (∏ U ∈ sheetSets A, bandCost D (sheetSize U*(1-P))) := by
  let c := fun U => if 2 ≤ (rowGroup A U).card then bandCost D (sheetSize U*(1-P)) else 1
  have l (U) (h : U ∈ sheetAll A) : Atomic (crop A (rowGroup A U)) p R (c U) := by
    unfold c
    split
    · exact band_rectangle (sheet_rect h) (by assumption) (sheet_bound b h) hp pl e
    apply unit_law _ p R (by rwa [e])
    intro a f _
    exact card_le_one_iff.mp (by omega : (rowGroup A U).card ≤ 1) a.property f.property
  obtain ⟨μ,a,u⟩ := sheet_paste g hp pl e l _ (Subset.refl _)
  refine ⟨μ,fun z hz v => a z hz v (sheet_active A v),?_⟩
  intro T x
  rw [e,sheetSets,prod_filter]
  exact u T x

theorem band_upper (g : parallelRows A) (b : ∀ i, (children A i).card ≤ D)
    (z : bandLimit (sheetSets A) sheetSize B) : Universal A (exp (8*D*B)) := by
  intro V _ p R hp
  let P := Paths.density p R
  rcases (Law.mass_one (block p) R).eq_or_lt with h|pl
  · exact enlarge (full_atomic A h) (one_le_exp_iff.mpr (by positivity))
  have f : 0 < 1-P := sub_pos.mpr pl
  let x := fun U : Finset I => sheetSize U*(1-P)
  have l : bandLimit (sheetSets A) x B := by
    intro S m a
    refine z S m fun i hi j hj => ?_
    have u := a i hi j hj
    unfold x at u
    rw [← mul_assoc] at u
    exact lt_of_mul_lt_mul_right u f.le
  have v : ∀ U ∈ sheetSets A, 0 < x U := by
    intro U h
    have a := card_pos.mpr (mem_filter.mp (mem_filter.mp h).1).2.1
    exact mul_pos (by exact_mod_cast a : 0 < (U.card:ℝ)) f
  refine enlarge (sheet_product g b hp pl rfl) ?_
  simp only [bandCost,← Real.exp_sum,← Finset.mul_sum,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (band_weight l v) (Nat.cast_nonneg D)]

end FormalResearch.Discrete.Paths.Fan
