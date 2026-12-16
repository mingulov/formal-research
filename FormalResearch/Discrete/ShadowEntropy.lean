import FormalResearch.Discrete.StarLee

/-!
# Quantitative shadow losses

A shadow missing a set of uniform mass a has entropy deficit at least a.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {r m : ℕ} {V E : Type} [Fintype V] [Fintype E]

variable {I : Type} [Fintype I] [Nonempty V]

theorem shadow_coincide [DecidableEq I] (a b : I) (h : a ≠ b) :
    (uniform (I → V)).mass (fun x => x a = x b) = (Fintype.card V:ℝ)⁻¹ := by
  let J := ZMod (Fintype.card V)
  let : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
  let e : V ≃ J := Fintype.equivOfCardEq (ZMod.card _).symm
  let u := Equiv.arrowCongr (Equiv.refl I) e
  let f : (I → J) → J := fun x => x a - x b
  have add : ∀ x y, f (x+y) = f x + f y := by
    intro x y
    simp only [f,Pi.add_apply]
    abel
  have onto : Function.Surjective f := fun y => ⟨fun i => if i = a then y else 0,
    by simp [f,Ne.symm h]⟩
  have m := (uniform (I → J)).mass_map f (fun y => y = 0)
  rw [uniform_add f add onto,Law.mass_single,← uniform_equiv u,Law.mass_map] at m
  simpa [f,u,sub_eq_zero,uniform,J] using m.symm

omit [Fintype I] in
theorem entropy_miss (p : Law V) (A : V → Prop) (h : ∀ x, 0 < p.p x → ¬ A x) :
    p.H ≤ log (Fintype.card V) - (uniform V).mass A := by
  let u := uniform V
  let f (x : V) := u.p x - u.p x * if A x then 1 else 0
  have hf (x : V) (hx : 0 < p.p x) : f x = (Fintype.card V:ℝ)⁻¹ := by
    simp [f,h x hx,u,uniform]
  have low : p.Supports f := by
    refine ⟨fun x => ?_,fun x hx => by rw [hf x hx]; positivity⟩
    by_cases v : A x <;> simp [f,v,u.nn]
  have w := p.linear_log f low
  have eq := p.av_congr (f:=fun x => log (f x))
    (g:=fun _ => log (Fintype.card V:ℝ)⁻¹) (fun x hx => by rw [hf x hx])
  have g : (∑ x, f x) = 1 - u.mass A := by
    simp only [f,sum_sub_distrib,u.total,Law.mass,Law.av]
  rw [eq,p.av_const,Real.log_inv,g] at w
  unfold u at w
  linarith

variable [Nonempty E] {w : E → Fin r → V}

def shadowLoss (w : E → Fin r → V) (i : Fin r) : ℝ :=
  ((r:ℝ)-1)*log (Fintype.card V) - ((uniform E).map (apart w i)).H

theorem shadow_loss (hr : 3 ≤ r) (hw : ∀ x, Function.Injective (w x)) (i : Fin r) :
    (Fintype.card V:ℝ)⁻¹ ≤ shadowLoss w i := by
  have v : 1 < Fintype.card (Outside i) := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega
  obtain ⟨a,b,h⟩ := Fintype.one_lt_card_iff.mp v
  have e := entropy_miss ((uniform E).map (apart w i)) (fun x => x a = x b)
    (fun x hx eq => by
      obtain ⟨y,_,rfl⟩ := (uniform E).preimage_pos _ x hx
      exact h (Subtype.ext (hw y eq)))
  have q : (uniform (Outside i → V)).mass (fun x => x a = x b) = (Fintype.card V:ℝ)⁻¹ :=
    shadow_coincide (V:=V) a b h
  rw [q,log_key_card (V:=V) i] at e
  unfold shadowLoss
  linarith

omit [Nonempty V] in
theorem shadow_stable {z : ℝ} (hz : ∀ i, z ≤ shadowLoss w i) :
    Stable (key w) UniformCurrent
      (log (Fintype.card E) - ((r:ℝ)-1) * log (Fintype.card V) + z)
      (2*log (Fintype.card E)) := by
  refine ⟨(stable_relation w).update,(stable_relation w).bound,?_⟩
  intro p hp i
  have v := (uniform E).mean_H (apart w i)
  rw [mean_uniform,Law.H_uniform] at v
  simp only [key,tied_degree]
  rw [hp (fun x => log (degree (apart w i) x))]
  have e := hz i
  unfold shadowLoss at e
  linarith

end FormalResearch.Discrete.Tight
