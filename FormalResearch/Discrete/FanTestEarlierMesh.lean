import FormalResearch.Discrete.FanTestAccounts

/-!
# Earlier atoms with explicit denominator

All coordinates in both alphabets have a common
denominator that contains the number of signs only once.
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


theorem earlier_mesh (h : a₁ ≠ a₂) (i : TestLetter I) :
    TestGrid (cloneWidth I) ((tagEarlier h).p i) := by
  have t : accountMesh I ∣ cloneWidth I := dvd_mul_right _ _
  have g := tg_extend (mesh_left I) t
  rcases i with i|⟨j,y⟩
  · fin_cases i
    · exact tg_extend (mesh_high a₁ a₂) t
    · exact tg_extend (show TestGrid (accountMesh I) (tagCore I) by
        simpa using mesh_core I (tg_one _)) t
    · exact tg_sub (tg_extend (mesh_reserve a₁ a₂) t) (mesh_wide _ _)
    · exact mesh_wide _ _
    · exact g
    exact g
  exact g

theorem finite_grid_prior (z : 0 < n) (t : ∀ i, TestGrid n (β.p i)) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (f : X → V),
      Fintype.card X = n ∧ (uniform X).map f = β := by
  choose v u using t
  let m := fun i => (v i).natAbs
  have a (i) : (m i:ℝ) = n*β.p i := by
    have g : 0 ≤ (v i:ℝ) := by rw [u]; exact mul_nonneg (Nat.cast_nonneg _) (β.nn i)
    have h : 0 ≤ v i := by exact_mod_cast g
    unfold m
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg h,u]
  have b : ∑ i, m i = n := by
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_sum,sum_congr rfl (fun i _ => a i),← mul_sum,β.total,mul_one]
  let X := Σ i : V, Fin (m i)
  have e : Fintype.card X = n := by simp [X,Fintype.card_sigma,b]
  have : Nonempty X := Fintype.card_pos_iff.mp (by rwa [e])
  refine ⟨X,inferInstance,inferInstance,Sigma.fst,e,same_law ?_⟩
  intro i
  rw [← Law.mass_single,Law.mass_map,Law.mass,Law.av,Fintype.sum_sigma]
  simp only [uniform,e,mul_ite,mul_one,mul_zero]
  simp [sum_ite_eq',a]
  field_simp
end FormalResearch.Discrete.Paths.Fan
