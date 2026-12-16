import FormalResearch.Discrete.FanOverlapHinge

/-!
# The exact family criterion for one incidence between two stars
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

theorem hinge_bound {m n : ℕ} (h : m ≤ n)
    (w : 0 < δ) (l : δ < 1) (c : 1 ≤ K)
    (b : (n:ℝ)+1 ≤ K*(2-δ)^m) : Universal (hinge m n) (overlapPrice δ K) := by
  obtain ⟨u,v,z⟩ := hinge_size m n
  have r : OverlapRows (hinge m n) (.inl false) (.inl true) (hingeLeft m n) (hingeRight m n) :=
    ⟨by simp,by omega,by simp [z],hinge_rows m n⟩
  intro V _ p R hp
  refine overlap_upper r w l c ?_ p R hp
  rw [z,card_singleton,overlap_one w l,u,v]
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] using b

theorem hinge_force {m n : ℕ} (h : Universal (hinge m n) C) :
    (n:ℝ)+1 ≤ overlapScale C * (2-overlapMargin C)^m := by
  obtain ⟨u,v,z⟩ := hinge_size m n
  obtain ⟨a,b,_,_⟩ := overlap_margin C
  have w : parents (hinge m n) (.inl false) = hingeLeft m n := by rw [hinge_rows]; rfl
  have y : parents (hinge m n) (.inl true) = hingeRight m n := by rw [hinge_rows]; rfl
  have g := overlap_necessary (i:=.inl false) (j:=.inl true) h (by simp [w,y,z])
  rw [w,y,z,card_singleton,overlap_one a (by linarith),u,v] at g
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] using g

theorem hinge_iff (f : ℕ → ℕ) (h : ∀ m, m ≤ f m) :
    (∃ C : ℝ, ∀ m, Universal (hinge m (f m)) C) ↔
      ∃ r K : ℝ, 1 < r ∧ r < 2 ∧ 1 ≤ K ∧ ∀ m, (f m : ℝ)+1 ≤ K * r^m := by
  constructor
  · rintro ⟨C,g⟩
    obtain ⟨a,b,_,v⟩ := overlap_margin C
    exact ⟨_,_,show 1 < 2-overlapMargin C by linarith,by linarith,v,
      fun m => hinge_force (g m)⟩
  rintro ⟨r,K,u,v,w,g⟩
  exact ⟨overlapPrice (2-r) K,fun m => hinge_bound (h m) (by linarith)
    (by linarith) w (by rw [sub_sub_cancel]; exact g m)⟩

end FormalResearch.Discrete.Paths.Fan
