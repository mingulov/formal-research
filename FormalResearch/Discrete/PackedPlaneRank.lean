import FormalResearch.Discrete.PackedPlaneSafe

/-!
# A sharp lower bound on the final projection

If all nonzero kernel elements are nonsquares, two readings,
at x and at a nonsquare multiple of x, recover x injectively.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K]
  {s k : ℕ}

theorem plane_character (o : Odd (Fintype.card K)) {x : K}
    (p : x ≠ 0) (g : ¬IsSquare x) :
    x^(Fintype.card K/2) = -1 := by
  have n : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
  have f : (x^(Fintype.card K/2))^2 = 1 := by
    rw [← pow_mul,show Fintype.card K/2 * 2 = Fintype.card K - 1 by
      have h := Nat.odd_iff.mp o; omega]
    exact FiniteField.pow_card_sub_one_eq_one x p
  exact (sq_eq_one_iff.mp f).resolve_left (mt (FiniteField.isSquare_iff n p).mpr g)

variable [Algebra Trice K]

theorem plane_two_readings (σ : K →ₗ[Trice] Signal s)
    (h : ∀ z, σ z = 0 → IsSquare z → z = 0) :
    Fintype.card K ≤ 3^(2*s) := by
  have n : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
  obtain ⟨v,hv⟩ := FiniteField.exists_nonsquare (F:=K) n
  have p : v ≠ 0 := by intro z; exact hv ⟨0,by simp [z]⟩
  have o : Odd (Fintype.card K) := by
    rw [← FiniteField.pow_finrank_eq_card 3 K]
    exact (show Odd 3 by decide).pow
  let T (x : K) := (σ x, σ (v*x))
  have inj : Function.Injective T := by
    intro x y e
    by_contra b
    have a : σ (x-y) = 0 := by rw [map_sub,sub_eq_zero]; exact congrArg Prod.fst e
    have c : σ (v*(x-y)) = 0 := by rw [mul_sub,map_sub,sub_eq_zero]; exact congrArg Prod.snd e
    have u := sub_ne_zero.mpr b
    have f := plane_character o u (mt (h _ a) u)
    have g := plane_character o p hv
    have r := mul_ne_zero p u
    apply r
    apply h _ c
    rw [FiniteField.isSquare_iff n r,mul_pow,f,g,neg_mul_neg,one_mul]
  have f := Fintype.card_le_of_injective T inj
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    show Fintype.card Trice=3 from ZMod.card _,← pow_add,← two_mul] at f
  exact f

theorem plane_minimal (a : 2 ≤ s) (β : K ≃ₗ[Trice] Signal (2*s)) :
    (∃ σ : K →ₗ[Trice] Signal s, PlaneSafe β σ) ∧
    ∀ t, ∀ σ : K →ₗ[Trice] Signal t, PlaneSafe β σ → s ≤ t := by
  let F := GaloisField 3 s
  let : Fintype F := Fintype.ofFinite _
  have m : Module.finrank Trice F = s := GaloisField.finrank 3 (by omega)
  have c : Fintype.card K = 3^(2*s) := by
    rw [Fintype.card_congr β.toEquiv,Fintype.card_fun,Fintype.card_fin,
      show Fintype.card Trice=3 from ZMod.card _]
  have b : 9 < Fintype.card K := by
    rw [c]
    exact lt_of_lt_of_le (by decide : 9 < 3^4) (Nat.pow_le_pow_right (by decide) (by omega))
  have d : Module.finrank Trice K = 2*s := by
    have f := FiniteField.pow_finrank_eq_card 3 K
    rw [c] at f
    exact Nat.pow_right_injective (by decide : 2 ≤ 3) f
  have y : Fintype.card F = 3^s := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 _ (by omega)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F:=Trice) (K:=F) (L:=K)
    (by rw [m,d]; exact dvd_mul_left _ _)
  obtain ⟨u,σ,v⟩ := odd_projection f (by rw [y]; exact (show Odd 3 by decide).pow)
    (by rw [y,c,mul_comm 2 s,pow_mul]) m d
  refine ⟨⟨σ,(plane_safe_iff β σ b u).mpr v⟩,?_⟩
  intro t τ h
  have p := plane_two_readings τ ((plane_safe_iff β τ b u).mp h)
  rw [c,Nat.pow_le_pow_iff_right (by decide : 1 < 3)] at p
  omega

end FormalResearch.Discrete.Tight.Packed
