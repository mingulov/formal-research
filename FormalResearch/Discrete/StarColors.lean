import FormalResearch.Discrete.StarLee

/-!
# Many almost complete static color systems

Require distinct colors with sum zero. A missing color is then
uniquely determined by the others. Conditional on the sum, any
pair collides with probability exactly the reciprocal alphabet size.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}

variable (C : Type) [Fintype C] [AddCommGroup C]

theorem total_zero (hr : 0 < r) :
    (uniform (Fin r → C)).mass (fun x => ∑ i, x i = 0) = (Fintype.card C:ℝ)⁻¹ := by
  let f : (Fin r → C) → C := fun x => ∑ i, x i
  have add : ∀ x y, f (x+y) = f x + f y := by simp [f,sum_add_distrib]
  have onto : Function.Surjective f := fun y => ⟨fun i => if i = ⟨0,hr⟩ then y else 0,
    by simp [f]⟩
  have m := (uniform (Fin r → C)).mass_map f (fun y => y = 0)
  rw [uniform_add f add onto,Law.mass_single] at m
  exact m.symm

theorem total_collision (hr : 3 ≤ r) (a b : Fin r) :
    (uniform (Fin r → C)).mass (fun x => a ≠ b ∧ ∑ i, x i = 0 ∧ x a = x b) ≤
      ((Fintype.card C:ℝ)*(Fintype.card C:ℝ))⁻¹ := by
  by_cases h : a = b
  · rw [Law.mass_empty _ (fun x v => v.1 h)]
    positivity
  have card : 0 < ((univ.erase a).erase b).card := by
    rw [card_erase_of_mem (by simp [Ne.symm h]),card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]; omega
  obtain ⟨c,hc⟩ := card_pos.mp card
  obtain ⟨ca,cb⟩ := show c ≠ a ∧ c ≠ b from
    ⟨(mem_erase.mp (mem_erase.mp hc).2).1,(mem_erase.mp hc).1⟩
  let f : (Fin r → C) → C × C := fun x => (∑ i, x i, x a - x b)
  have add : ∀ x y, f (x+y) = f x + f y := by
    intro x y
    apply Prod.ext <;> simp only [f,Pi.add_apply,Prod.fst_add,Prod.snd_add,sum_add_distrib]
    abel
  have onto : Function.Surjective f := by
    rintro ⟨v,u⟩
    refine ⟨fun i => (if i = c then v-u else 0) + (if i = a then u else 0),?_⟩
    simp [f,sum_add_distrib,Ne.symm ca,Ne.symm cb,Ne.symm h]
  have m := (uniform (Fin r → C)).mass_map f (fun y => y = (0,0))
  rw [uniform_add f add onto,Law.mass_single] at m
  apply le_trans (Law.mass_le _ (B:=fun x => f x = (0,0)) (fun x v =>
    Prod.ext v.2.1 (sub_eq_zero.mpr v.2.2)))
  rw [← m]
  simp [uniform]

variable {C : Type} [Fintype C] [AddCommGroup C]

def Balanced (x : Fin r → C) := Function.Injective x ∧ ∑ i, x i = 0

theorem color_rate (hr : 3 ≤ r) (C : Type) [Fintype C] [AddCommGroup C] :
    (1-(r:ℝ)*r/Fintype.card C)/Fintype.card C ≤
      (Fintype.card {x : Fin r → C // Balanced x}:ℝ) / (Fintype.card C:ℝ)^r := by
  let u := uniform (Fin r → C)
  let A (t : Fin r × Fin r) (x : Fin r → C) :=
    t.1 ≠ t.2 ∧ ∑ i, x i = 0 ∧ x t.1 = x t.2
  have v : u.mass (fun x => ∑ i, x i = 0) ≤
      u.mass Balanced + u.mass (fun x => ∃ j, A j x) := by
    unfold Law.mass
    rw [← Law.av_add]
    apply u.av_le
    intro x
    by_cases h : ∑ i, x i = 0
    · by_cases inj : Function.Injective x
      · have : Balanced x := ⟨inj,h⟩
        rw [if_pos h,if_pos this]
        split <;> norm_num
      have ex : ∃ j, A j x := by
        by_contra! no
        exact inj fun i j he => by_contra fun neq => no (i,j) ⟨neq,h,he⟩
      rw [if_pos h,if_pos ex]
      split <;> norm_num
    rw [if_neg h]
    split <;> split <;> norm_num
  have a : u.mass (fun x => ∃ j, A j x) ≤
      (r:ℝ)*r*((Fintype.card C:ℝ)*Fintype.card C)⁻¹ := by
    refine (u.mass_any A).trans ((sum_le_sum
      (fun t _ => total_collision C hr t.1 t.2)).trans_eq ?_)
    simp [Fintype.card_prod]
  unfold u at v a
  rw [total_zero C (by omega),mass_uniform Balanced,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at v
  have s : (1-(r:ℝ)*r/Fintype.card C)/Fintype.card C =
      (Fintype.card C:ℝ)⁻¹ - (r:ℝ)*r*((Fintype.card C:ℝ)*Fintype.card C)⁻¹ := by
    field_simp
  rw [s]
  linarith

end FormalResearch.Discrete.Tight.Star
