import FormalResearch.Discrete.FanTwinMatrix

/-!
# The aligned instance has strictly higher price

Every competitor projects to binary OR. The later-only cover
bounds its mass strictly below the enhanced crossing offer.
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


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


variable {v y₀ τ : ℝ}


variable {η₄ τ₄ : Law (Fin 4)} {A₄ B₄ : Fin 4 → Prop}


theorem enhanced_gt (hp : 0 < P) (g : Room d P q a) (n : 0 < η₄.p 1) :
    0 < a/P+q^d ∧ a/P+q^d < enhanced d P q a η₄ := by
  refine ⟨add_pos (div_pos g.2.2.1 hp) (pow_pos g.1 d),?_⟩
  rw [enhanced,lt_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',mul_comm _ P]
  exact lt_add_of_pos_right _ (mul_pos (spare_pos hp g) (pow_pos n _))

theorem aligned_forest (v : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (g : Room d P q (universalShare P q)) (s : η₄.mass sideA = P*q) :
    let p := sides (earlyFour hp g) η₄
    Paths.density p (predicateFour aligned) = P ∧
    ∀ C : ℝ, Atomic D p (predicateFour aligned) C → (forestValue D P q)⁻¹ ≤ C := by
  intro p
  let l (x : Fin 4) := decide (x=0)
  let m (x : Fin 4) := decide (sideA x)
  let f := sides l m
  let α := (earlyFour hp g).map l
  let β := η₄.map m
  have a : α.p true = universalShare P q := by
    unfold α
    rw [← Law.mass_single,Law.mass_map]
    simp only [l,decide_eq_true_eq,Law.mass_single]
    rfl
  have b : β.p true = P*q := by
    unfold β
    rw [← Law.mass_single,Law.mass_map]
    simpa [m] using s
  have t : predicateFour aligned = (fun z => binary (act f z)) := by
    funext z; simp [predicateFour,aligned,binary,relation,f,act,sides,l,m]
  have z : (fun j => (p j).map (f j)) = sides α β := by funext j; fin_cases j <;> rfl
  have e := bool_density a b g.2.2.2.2.1
  refine ⟨?_,?_⟩
  · rw [t,coarse_density,z]
    exact e
  intro C h
  rw [t] at h
  have c := coarse_atomic p f binary h
  rw [z] at c
  exact (forest_binary_iff v hp pl
    (show q ∈ Set.Icc (0:ℝ) 1 from ⟨g.1.le,g.2.1.le⟩) a b e).mp c

theorem or_bound (hd : 2 ≤ d) (P q : ℝ) : orValue d P q ≤ universalShare P q/P+q^d := by
  rw [orValue,if_pos hd,orCost,← min_add_add_left]
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem aligned_bound (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (g : Room J.card P q (universalShare P q)) (s : η₄.mass sideA = P*q) :
    let p := sides (earlyFour hp g) η₄
    Paths.density p (predicateFour aligned) = P ∧
    ∀ C : ℝ, Atomic D p (predicateFour aligned) C → (universalShare P q/P+q^J.card)⁻¹ ≤ C := by
  intro p
  obtain ⟨v,j⟩ := single_star_forest r
  obtain ⟨e,z⟩ := aligned_forest v hp pl g s
  refine ⟨e,fun C h => ?_⟩
  have y := z C h
  rw [j] at y
  have k := orValue_pos J.card hp pl g.1.le g.2.1.le
  have w := or_bound hd P q
  exact ((inv_le_inv₀ (k.trans_le w) k).mpr w).trans y
end FormalResearch.Discrete.Paths.Fan
