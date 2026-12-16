import FormalResearch.Discrete.FanCuspBarrier

/-!
# An absent cheap edge forces quantitative inequalities
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}
variable {v q : Law V} {B : Finset V} {w : V}

theorem cusp_setup (size : Fintype.card V ≤ M) (m : (0:ℝ) < M)
    (d : q.av (brushCol R v) = 1/2) (e : v.av (brushRow R q) = 1/2)
    (p : 0 < u) (l : u ≤ 1/4) (t : 0 < τ) (g : τ ≤ 1/4)
    (n : 0 < η) (j : 100*(M*η)=u^2*τ)
    (z : ¬ cuspEdge R v q M u τ η (η*τ)) :
    ∃ w T, CuspBarrier R v q (tollSet R q u) w u τ (M*η) T := by
  obtain ⟨w,b,r⟩ := cusp_macro size m e p l
  let T := fun y => q.p y < η*τ
  refine ⟨w,T,p,l,t,g,j,?_,d,e,?_,b,fun _ h => (mem_filter.mp h).2,?_,?_⟩
  · rw [mul_assoc]
    exact cusp_rare size q (by positivity)
  · exact fun h => b.not_gt (mem_filter.mp h).2
  · intro y h a
    exact le_of_not_gt (fun f => z ⟨w,y,a,b,le_of_not_gt h,Or.inl ⟨r,f.le⟩⟩)
  intro y h a
  rw [game_slice_split R (fun x => x ∈ tollSet R q u)]
  apply add_le_add le_rfl
  refine le_trans (v.mass_le ?_) (cusp_rare size v n.le)
  intro x f
  have o : u ≤ brushRow R q x := le_of_not_gt fun e => f.1 (mem_filter.mpr ⟨mem_univ _,e⟩)
  exact lt_of_not_ge fun i => z ⟨x,y,f.2,o,le_of_not_gt h,Or.inr ⟨i,a⟩⟩

end FormalResearch.Discrete.Paths.Fan
