import FormalResearch.Discrete.FanTestRowMesh

/-!
# Bound the denominator of the earlier law

The original row mesh clears the acceptance fractions,
its square clears the bills, and one additional integer
clears the filler interpolation.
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


theorem mesh_lift (I : Type) [Fintype I] [DecidableEq I] {x : ℝ} (t : TestGrid (rowMesh I) x) :
    TestGrid (accountMesh I) x :=
  tg_extend t (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

theorem mesh_small (I : Type) [Fintype I] [DecidableEq I] {x : ℝ} (t : TestGrid 48 x) :
    TestGrid (accountMesh I) x := mesh_lift I (mesh_base I t)

theorem mesh_left (I : Type) [Fintype I] [DecidableEq I] :
    TestGrid (accountMesh I) (tokenSize I) := tg_extend (token_mesh I) (dvd_mul_right _ _)

theorem mesh_high (a b : I) : TestGrid (accountMesh I) (tagHigh a b) :=
  tg_sub (mesh_small I (x:=1/4) ⟨12,by norm_num⟩) (tg_mul (token_mesh I) (mesh_tally (cost_mesh a b)))

theorem mesh_core (I : Type) [Fintype I] [DecidableEq I] (d : TestGrid (rowMesh I) x) :
    TestGrid (accountMesh I) (tagCore I*x) := by
  have t : TestGrid (tagTokens I*rowMesh I) (tagCore I) :=
    tg_sub (tg_extend (mesh_base I (x:=1/3) ⟨16,by norm_num⟩) (dvd_mul_left _ _))
      (tg_extend (token_mesh I) (dvd_mul_right _ _))
  simpa only [accountMesh,mul_assoc] using tg_mul t d

theorem mesh_reserve (a b : I) : TestGrid (accountMesh I) (tagReserve a b) := by
  have u : TestGrid (accountMesh I) (tagCore I) := by simpa using mesh_core I (tg_one _)
  have f : TestGrid 1 (testCount I) := mesh_tally fun _ => tg_one _
  exact tg_sub (tg_sub (tg_sub (tg_one _) (mesh_high _ _) ) u)
    (by simpa using tg_mul (mesh_left I) f)

theorem mesh_spare (a b : I) : TestGrid (accountMesh I) (tagSpare a b) := by
  apply tg_sub
  · exact tg_sub (tg_sub (mesh_small I (x:=1/3) ⟨16,by norm_num⟩) (mesh_high a b))
      (mesh_core I (mesh_base I (x:=1/6) ⟨8,by norm_num⟩))
  exact tg_mul (token_mesh I) (tg_extend (mesh_tally (degree_mesh a b)) (dvd_mul_right _ _))

theorem mesh_wide (a b : I) : TestGrid (cloneWidth I) (tagWide a b) := by
  have z : ((rowMesh I:ℕ):ℝ)*(1/48) ∈ Set.range (Nat.cast : ℕ → ℝ) :=
    ⟨2*(Fintype.card I+1),by unfold rowMesh; push_cast; ring⟩
  obtain ⟨j,e⟩ := z
  have f := tg_sub (tg_scale (mesh_spare a b) (rowMesh I)) (tg_scale (mesh_reserve a b) j)
  obtain ⟨v,u⟩ := f
  refine ⟨v,?_⟩
  have w : 1/6-markerSize I-1/48 ≠ 0 := by linarith [(marker_bounds I).2.1]
  rw [u,e,cloneWidth,Nat.cast_mul,← mesh_filler,tagWide]
  rw [← mul_assoc (accountMesh I:ℝ),mul_assoc _ (1/6-markerSize I-1/48),mul_div_cancel₀ _ w]
  ring
end FormalResearch.Discrete.Paths.Fan
