import FormalResearch.Discrete.FanFiniteGrid

/-!
# Averaging a genuinely finite permission matrix over the earlier indices
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m]

theorem finite_mean_average (m : ℕ) [NeZero m] (w : Law Bool) :
    (iid (Fin m × Fin m) w).av (finiteMean m) = w.p true := by
  unfold finiteMean
  rw [Law.av_comm]
  conv_rhs => rw [← (uniform (Fin m)).av_const (w.p true)]
  apply Law.av_congr
  intro y _
  rw [mass_flip (iid (Fin m × Fin m) w) (uniform (Fin m)) (fun f x => f (x,y) = true)]
  conv_rhs => rw [← (uniform (Fin m)).av_const (w.p true)]
  apply Law.av_congr
  intro x _
  rw [iid_slot _ (x,y) (fun v => v = true),Law.mass_single]

theorem finite_mean_range (f : FiniteTable m) :
    0 ≤ finiteMean m f ∧ finiteMean m f ≤ 1 :=
  ⟨av_nn _ (fun _ => Law.mass_nonneg ..),Law.av_bound _ (fun _ => Law.mass_one ..)⟩

omit [Fintype I] [DecidableEq I] [NeZero m] in
theorem finite_matrix_draw (w : Law Bool) (U J : Finset I) (x : I → Fin m)
    (y : I → FiniteLetter m) :
    (iid (Fin m × Fin m) w).mass (fun f => ∀ i ∈ U, finiteAccept f J y (x i)) =
      (w.p true ^ (J.image (fun k => (y k).2)).card)^(U.image x).card := by
  let S := (U.image x) ×ˢ (J.image (fun k => (y k).2))
  have e : (fun f => ∀ i ∈ U, finiteAccept f J y (x i)) =
      fun f => ∀ k ∈ S, f k = true := by
    funext f
    apply propext
    constructor
    · rintro h ⟨k,l⟩ hk
      obtain ⟨a,b⟩ := mem_product.mp hk
      obtain ⟨i,hi,v⟩ := mem_image.mp a
      obtain ⟨j,hj,u⟩ := mem_image.mp b
      change x i = k at v
      change (y j).2 = l at u
      rw [← v,← u]
      exact h i hi j hj
    intro h i hi j hj
    exact h _ (mem_product.mpr ⟨mem_image_of_mem x hi,mem_image_of_mem _ hj⟩)
  rw [e,finite_many _ S (fun b => b = true),Law.mass_single]
  rw [show S.card = _ from card_product _ _,Nat.mul_comm,pow_mul]

theorem finite_matrix_average (w : Law Bool) (U J : Finset I)
    (y : I → FiniteLetter m) :
    (iid (Fin m × Fin m) w).av
      (fun f => (iid I (uniform (Fin m))).mass
        (fun x => ∀ i ∈ U, finiteAccept f J y (x i))) ≤
    (w.p true ^ (J.image (fun k => (y k).2)).card + (U.card:ℝ)/m)^U.card := by
  rw [mass_flip (iid (Fin m × Fin m) w) (iid I (uniform (Fin m))) (fun f x => ∀ i ∈ U, finiteAccept f J y (x i))]
  simp_rw [finite_matrix_draw]
  have t := finite_occupancy (uniform (Fin m)) (fun _ => True) id
    (pow_nonneg (w.nn true) (J.image (fun k => (y k).2)).card)
    (by
      intro B
      have l : (uniform (Fin m)).mass (fun _ => True) = 1 := by simp [Law.mass,Law.av_const]
      simp only [l,true_and,id_eq,one_mul,finite_uniform,le_refl]) U le_rfl
  unfold finiteRead at t
  simpa [Law.mass,Law.av_const] using t

end FormalResearch.Discrete.Paths.Fan
