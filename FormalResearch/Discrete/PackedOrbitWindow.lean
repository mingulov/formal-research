import FormalResearch.Discrete.PackedOrbitLift

/-!
# A single half-field check and the regimes of sharpness
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {s l t b : ℕ}

theorem orbit_common (hs : 1 ≤ s) (β : K ≃ₗ[Trice] Signal (2*s)) :
    (∃ σ : K →ₗ[Trice] Signal s, ∀ l, Odd l → OrbitSafe β σ l) ∧
    ∀ l, 3*l-1 ∣ 3^s+1 → ∀ t, ∀ σ : K →ₗ[Trice] Signal t,
      OrbitSafe β σ l → s ≤ t := by
  let F := GaloisField 3 s
  let : Fintype F := Fintype.ofFinite _
  have m : Module.finrank Trice F = s := GaloisField.finrank 3 (by omega)
  have c := orbit_field_size β
  have d : Module.finrank Trice K = 2*s := by
    have p := FiniteField.pow_finrank_eq_card 3 K
    rw [c] at p
    exact Nat.pow_right_injective (by decide : 2 ≤ 3) p
  have y : Fintype.card F = 3^s := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 _ (by omega)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F:=Trice) (K:=F) (L:=K)
    (by rw [m,d]; exact dvd_mul_left _ _)
  have z : Fintype.card K = Fintype.card F ^ 2 := by rw [y,c,mul_comm 2 s,pow_mul]
  obtain ⟨u,σ,v⟩ := odd_projection f (by rw [y]; exact (show Odd 3 by decide).pow) z m d
  refine ⟨⟨σ,?_⟩,?_⟩
  · intro l hl x w i
    have a := odd_return β σ (Fintype.card_fin (3*l)) hl u v x w
    rw [card_image_of_injective _ i,card_univ,Fintype.card_fin] at a
    obtain ⟨r,e⟩ := hl
    omega
  intro l p t τ h
  have j : 0 < l := by
    by_contra! a
    rw [show l=0 by omega,mul_zero,Nat.zero_sub,zero_dvd_iff] at p
    omega
  have b := orbit_subfield β τ f (b:=3*l-1) (by omega) z (by rw [y]; exact p) h
  rw [y,Nat.pow_le_pow_iff_right (by decide : 1 < 3)] at b
  exact b

theorem orbit_exact (hs : 1 ≤ s) (hl : Odd l) (p : 3*l-1 ∣ 3^s+1)
    (β : K ≃ₗ[Trice] Signal (2*s)) :
    (∃ σ : K →ₗ[Trice] Signal s, OrbitSafe β σ l) ∧
    ∀ t, ∀ σ : K →ₗ[Trice] Signal t, OrbitSafe β σ l → s ≤ t := by
  obtain ⟨⟨σ,h⟩,r⟩ := orbit_common hs β
  exact ⟨⟨σ,h l hl⟩,r l p⟩

theorem orbit_window (p : 3*l-1 ∣ 3^(2*s)-1)
    (β : K ≃ₗ[Trice] Signal (2*s)) (σ : K →ₗ[Trice] Signal t)
    (h : OrbitSafe β σ l) :
    s ≤ t + Nat.log 3 (3*l-2) := by
  have j : 0 < l := by
    by_contra! a
    rw [show l=0 by omega,mul_zero,Nat.zero_sub,zero_dvd_iff] at p
    have c := orbit_field_size β
    have w := Fintype.one_lt_card (α:=K)
    omega
  have v := orbit_almost β σ (b:=3*l-1) (by omega) p h
  rw [mul_comm 2 s,pow_mul] at v
  have z : 3^s < (3*l-1)*3^t := by
    by_contra! e
    exact v.not_ge (Nat.pow_le_pow_left e 2)
  by_cases a : s ≤ t
  · omega
  rw [show s=s-t+t by omega,pow_add] at z
  have r : 3^(s-t) < 3*l-1 := Nat.lt_of_mul_lt_mul_right z
  have w := Nat.le_log_of_pow_le (by decide : 1 < 3) (by omega : 3^(s-t) ≤ 3*l-2)
  omega

theorem orbit_progression {l : ℕ} (a : 1 ≤ l) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ i, 3*l-1 ∣ 3^(2*(d*i))-1 := by
  let b := 3*l-1
  have p : Nat.Coprime 3 b := by
    rw [Nat.prime_three.coprime_iff_not_dvd]
    unfold b
    omega
  refine ⟨Nat.totient b,Nat.totient_pos.mpr (by unfold b; omega),?_⟩
  intro i
  have r := ((Nat.ModEq.pow_totient p).pow (2*i)).symm.dvd'
  rw [one_pow,← pow_mul,show Nat.totient b * (2*i) = 2*(Nat.totient b*i) by ring] at r
  exact r

theorem orbit_family {a j : ℕ} (hl : l = (9^a+1)/2) (hs : s = (2*a+1)*(2*j+1))
    (β : K ≃ₗ[Trice] Signal (2*s)) :
    (∃ σ : K →ₗ[Trice] Signal s, OrbitSafe β σ l) ∧
    ∀ t, ∀ σ : K →ₗ[Trice] Signal t, OrbitSafe β σ l → s ≤ t := by
  have m : 9^a % 4 = 1 := by
    have p := (show Nat.ModEq 4 9 1 by decide).pow a
    rw [one_pow] at p
    exact p
  have r : Odd l := Nat.odd_iff.mpr (by omega)
  have n : 3^(2*a+1)+1 = (3*l-1)*2 := by
    rw [pow_succ,pow_mul,show (3:ℕ)^2=9 by decide]
    omega
  have b := Odd.nat_add_dvd_pow_add_pow (3^(2*a+1)) 1 (show Odd (2*j+1) from ⟨j,rfl⟩)
  rw [n,one_pow,← pow_mul,← hs] at b
  exact orbit_exact (show 0 < s by rw [hs]; positivity) r ((dvd_mul_right _ _).trans b) β

theorem orbit_cofinal (a : 1 ≤ l) (r : Odd l) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ i : ℕ, 1 ≤ i →
      ∃ β : GaloisField 3 (2*(d*i)) ≃ₗ[Trice] Signal (2*(d*i)),
      (∃ σ : GaloisField 3 (2*(d*i)) →ₗ[Trice] Signal (d*i), OrbitSafe β σ l) ∧
      ∀ t, ∀ σ : GaloisField 3 (2*(d*i)) →ₗ[Trice] Signal t, OrbitSafe β σ l →
        d*i ≤ t + Nat.log 3 (3*l-2) := by
  obtain ⟨d,p,h⟩ := orbit_progression a
  refine ⟨d,p,?_⟩
  intro i j
  let L := GaloisField 3 (2*(d*i))
  let : Fintype L := Fintype.ofFinite _
  have c : 0 < d*i := Nat.mul_pos p j
  have n : Module.finrank Trice L = 2*(d*i) := GaloisField.finrank 3 (by omega)
  let β := (Module.finBasisOfFinrankEq Trice L n).equivFun
  obtain ⟨σ,k⟩ := (orbit_common c β).1
  exact ⟨β,⟨σ,k l r⟩,fun _ τ => orbit_window (h i) β τ⟩

end FormalResearch.Discrete.Tight.Packed
