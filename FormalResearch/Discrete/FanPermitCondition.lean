import FormalResearch.Discrete.FanPermitAlphabet

/-!
# A unit sampler from large common neighborhoods
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem permit_extend (hp : 0 < P) (e : Paths.density p R = P) (q : Law (I → V))
    (first : ∀ s a, P^(∑ i ∈ s, paths A 1 i) * q.mass (onSet s a) ≤
      C * ∏ i ∈ s, (p 1).p (a i))
    (ok : ∀ x, 0 < q.p x → ∀ j, P^(parents A j).card ≤ volume p R (parents A j) x) :
    Atomic A p R C := by
  let ν x := block (redrawAt p R (parents A) x)
  have pos (x) (u : 0 < q.p x) (j) : 0 < (p 0).mass (common R (parents A j) x) :=
    (pow_pos hp _).trans_le (ok x u j)
  refine ⟨joint q ν,?_,?_⟩
  · intro z hz
    obtain ⟨⟨x,y⟩,f,rfl⟩ := (draw q ν).preimage_pos (fun z => sides z.1 z.2) z hz
    obtain ⟨a,b⟩ := draw_pos.mp f
    rw [← scan_parents]
    intro i j h
    exact ((restrict_pos (pos x a j) (y j)).mp (block_support b j)).2 i h
  intro T z
  rw [e]
  have h (x) (u : 0 < q.p x) (j) (y) :
      P^(paths A 0 j) * (redrawAt p R (parents A) x j).p y ≤
        (if j ∈ (∅ : Finset I) then (1 : ℝ) else 1) * (p 0).p y := by
    rw [later_price,if_neg (notMem_empty _),one_mul,redrawAt]
    refine (mul_le_mul_of_nonneg_right (ok x u j) (Law.nn _ _)).trans ?_
    rw [mul_comm]
    exact restrict_bound (pos x u j) y
  have last (x) (u : 0 < q.p x) := onSet_cap (p 0) _ _ ∅ hp le_rfl (h x u)
  simpa using joint_cap q ν p _ hp (by simp : 0 ≤ (1:ℝ)^(∅ : Finset I).card)
    first last T z

theorem permit_unit (hp : 0 < P) (e : Paths.density p R = P)
    (ok : ∀ j x, P^(parents A j).card ≤ volume p R (parents A j) x) :
    Atomic A p R 1 := by
  refine permit_extend hp e (iid I (p 1)) ?_ (fun x _ j => ok j x)
  intro s a
  rw [iid,onSet_prob]
  exact mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le
    (e ▸ (show Paths.density p R ≤ 1 from Law.mass_one _ _))) (prod_nonneg fun _ _ => Law.nn _ _)

end FormalResearch.Discrete.Paths.Fan
