import FormalResearch.Discrete.PackedOrbitAlmost

/-!
# Exact obstruction when the power orbit contains the subfield
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Fintype K] [Fintype F]
  {k s t b l : ℕ}

theorem orbit_logarithm {x : K} (z : x ≠ 0) {g : Kˣ}
    (e : orderOf g = Fintype.card K - 1) :
    ∃ j : ℕ, (g:K)^j = x := by
  let S := (range (orderOf g)).image (fun i : ℕ => (g:K)^i)
  have h : S ⊆ (univ.erase (0:K)) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_erase.mpr ⟨pow_ne_zero _ g.ne_zero,mem_univ _⟩
  have n : S.card = (univ.erase (0:K)).card := by
    unfold S
    rw [card_image_of_injOn (orbit_power_inj g),card_range,e,
      card_erase_of_mem (mem_univ _),card_univ]
  obtain ⟨j,_,w⟩ := mem_image.mp ((eq_of_subset_of_card_le h n.ge).symm ▸
    (mem_erase.mpr ⟨z,mem_univ _⟩) : x ∈ S)
  exact ⟨j,w⟩

theorem orbit_lift {d : ℕ} (e : Fintype.card K-1=b*d)
    {x : K} (z : x ≠ 0) (p : x^d=1) : ∃ y : K, y ≠ 0 ∧ y^b=x := by
  obtain ⟨g,h⟩ := orbit_generator K
  obtain ⟨j,rfl⟩ := orbit_logarithm z h
  have m : 0 < d := by
    have := Fintype.one_lt_card (α:=K)
    by_contra! v
    rw [show d=0 by omega,mul_zero] at e
    omega
  have a : b*d ∣ j*d := by
    rw [← e,← h,orderOf_dvd_iff_pow_eq_one]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one,pow_mul,p]
  obtain ⟨i,rfl⟩ := Nat.dvd_of_mul_dvd_mul_right m a
  exact ⟨(g:K)^i,pow_ne_zero _ g.ne_zero,by rw [← pow_mul,mul_comm]⟩

variable [CharP K 3] [Algebra Trice K] [Algebra Trice F]

theorem orbit_subfield (β : K ≃ₗ[Trice] Signal k) (σ : K →ₗ[Trice] Signal t)
    (f : F →ₐ[Trice] K) (e : 3*l=b+1) (c : Fintype.card K = Fintype.card F ^ 2)
    (p : b ∣ Fintype.card F + 1) (h : OrbitSafe β σ l) :
    Fintype.card F ≤ 3^t := by
  have a : Fintype.card K-1 = (Fintype.card F+1)*(Fintype.card F-1) := by
    rw [c,Nat.add_mul,Nat.mul_sub,Nat.mul_one,one_mul,← sq]
    have d := Nat.le_self_pow (show 2 ≠ 0 by decide) (Fintype.card F)
    have := Fintype.one_lt_card (α:=F)
    omega
  have v : b ∣ Fintype.card K-1 := by rw [a]; exact dvd_mul_of_dvd_left p _
  obtain ⟨d,r⟩ := p
  have inj : Function.Injective (fun x => σ (f x)) := by
    intro x y j
    by_contra t
    have z := sub_ne_zero.mpr t
    have w : (f (x-y))^(d*(Fintype.card F-1)) = 1 := by
      rw [mul_comm,pow_mul,← map_pow,FiniteField.pow_card_sub_one_eq_one _ z,map_one,one_pow]
    rw [r,mul_assoc] at a
    obtain ⟨u,n,e'⟩ := orbit_lift a ((map_ne_zero_iff f f.injective).mpr z) w
    apply orbit_exclude β σ e v h _ n
    rw [e',map_sub,map_sub,sub_eq_zero]
    exact j
  have u := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card Trice=3 from ZMod.card _] at u
  exact u

end FormalResearch.Discrete.Tight.Packed
