import FormalResearch.Discrete.FanTestMesh

/-!
# Later atoms on one common mesh

The fixed atoms lie on the row mesh. Each tagged
atom needs only one additional factor, the block size.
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


theorem mesh_six (a b : I) (i : Fin 6) : TestGrid (rowMesh I) ((tagLater a b).p (.inl i)) := by
  have t := mesh_marker I
  fin_cases i
  · exact mesh_base I (x:=1/48) ⟨1,by norm_num⟩
  · exact tg_sub (mesh_base I ⟨7,by norm_num⟩) t
  · exact tg_sub (mesh_base I ⟨16,by norm_num⟩) t
  · have u : TestGrid (rowMesh I) (2*markerSize I) := by simpa using tg_scale t 2
    exact tg_sub (tg_add (mesh_base I ⟨24,by norm_num⟩) u) (tg_sum (mesh_slot a b))
  · exact tg_zero _
  exact tg_zero _

theorem atom_mesh (a b : I) (i : TestLetter I) :
    TestGrid (rowMesh I*Fintype.card (EvenTag I)) ((tagLater a b).p i) := by
  rcases i with i|⟨j,y⟩
  · exact tg_extend (mesh_six a b i) (dvd_mul_right _ _)
  have t : 0 < Fintype.card (EvenTag I) := Fintype.card_pos_iff.mpr ⟨zeroTag I⟩
  change TestGrid _ (tagSlots a b j / (Fintype.card (EvenTag I):ℝ))
  simpa only [← mul_div_assoc,mul_one] using tg_mul (mesh_slot a b j) (tg_inv t)

theorem later_mesh (a b : I) (i : TestLetter I) :
    TestGrid (cloneWidth I) ((tagLater a b).p i) := by
  apply tg_extend (atom_mesh a b i)
  unfold cloneWidth accountMesh tagTokens
  exact dvd_mul_of_dvd_left (by
    rw [mul_comm (rowMesh I)]
    exact mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_right _ _)) _

theorem slab_const (a b j : I) {g : TestLetter I → Prop}
    {H : Prop} (d : ∀ x, g (.inr (j,x)) ↔ H) :
    TestGrid (rowMesh I) (∑ x : EvenTag I,
      (tagLater a b).p (.inr (j,x)) * (if g (.inr (j,x)) then 1 else 0)) := by
  have t : (0:ℝ) < Fintype.card (EvenTag I) := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨zeroTag I⟩)
  by_cases z : H
  · simpa [tagLater,flatLaw,flatWeights,d,z,mul_div_cancel₀ _ t.ne'] using mesh_slot a b j
  simp [d,z,tg_zero]
end FormalResearch.Discrete.Paths.Fan
