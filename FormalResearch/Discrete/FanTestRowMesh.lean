import FormalResearch.Discrete.FanTestHalfMesh

/-!
# Both row statistics on the polynomial mesh

The accepted and common accepted portions use the same
mesh. Thus the exit fraction only squares the linear mesh,
not the number of signs.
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


variable {a₁ a₂ i₁ i₂ : I} {ξ : ZMod 2}


variable {α₆ β₆ : Law (TestLetter I)}


theorem row_mesh (a b : I) (x : TestLetter I) (u : Bool) :
    TestGrid (rowMesh I) ((tagLater a b).mass
      (fun y => twoTable a b 0 x y ∧ (u → inCommon a b y))) := by
  apply mesh_test
  intro j
  rcases x with k|⟨k,y⟩
  · exact Or.inl ⟨_,fun x => show
      (twoTable a b 0 (.inl k) (.inr (j,x)) ∧ _) ↔
      (twoTable a b 0 (.inl k) (.inr (j,zeroTag I)) ∧ (u → inTrade a b j)) from by
          fin_cases k <;> simp [twoTable,plainRow,inCommon,cluster]⟩
  by_cases t : inTrade a b j
  · right
    refine ⟨k,-y.val j,fun v => ?_⟩
    have f : y.val j + v.val k = 0 ↔ v.val k = -y.val j := by
      rw [add_comm,eq_neg_iff_add_eq_zero]
    simpa [twoTable,tagRow,t,inCommon] using f
  left
  exact ⟨y.val j = 1 ∧ u ≠ true,fun v => by simp [twoTable,tagRow,t,inCommon]⟩

theorem degree_mesh (a b : I) (x : TestLetter I) :
    TestGrid (rowMesh I) (tagDegree a b 0 x) := by
  simpa [tagDegree] using row_mesh a b x false

theorem cost_mesh (a b : I) (x : TestLetter I) :
    TestGrid (rowMesh I*rowMesh I) (tagCost a b 0 x) := by
  unfold tagCost
  split
  · exact tg_one _
  have g : TestGrid (rowMesh I) ((tagLater a b).mass (twoTable a b 0 x)) := degree_mesh _ _ _
  have l : TestGrid (rowMesh I) ((tagLater a b).mass
      (fun y => twoTable a b 0 x y ∧ inCommon a b y)) := by
    simpa using row_mesh a b x true
  have t := tg_scale (tg_sub (tg_mul g g) (tg_mul l l)) 9
  unfold exitFraction
  convert t using 1
  push_cast
  ring

theorem mesh_tally {g : TestLetter I → ℝ} (t : ∀ i, TestGrid n (g i)) :
    TestGrid n (testTally g) :=
  tg_add (tg_add (t _) (t _)) (tg_sum fun _ => t _)
end FormalResearch.Discrete.Paths.Fan
