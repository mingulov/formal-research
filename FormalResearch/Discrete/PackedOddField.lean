import FormalResearch.Discrete.PackedOddCount

/-!
# An odd-length vector law with half a field of savings

Use a field of size 3^(2s). The final quotient costs s symbols,
and the normalized return probability saves a factor of 3^s.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Module Trice K]
  {s k l : ℕ} (β : K ≃ₗ[Trice] Signal k) (σ : K →ₗ[Trice] Signal s)

theorem odd_volume (hl : Odd l) (u : IsSquare (-1:K))
    (v : ∀ z : K, σ z = 0 → IsSquare z → z = 0) :
    volume l ((uniform K).map (oddCurve β σ l)) ≤
      (3:ℝ)^(k*(2*l-1)+s) * ((Fintype.card K ^ l * (l:ℝ)^(3*l)) /
        (Fintype.card K : ℝ)^(3*l)) := by
  let I := Fin 3 × Fin l
  have ci : Fintype.card I = 3*l := by simp [I]
  have z := odd_count (ι:=I) β σ ci hl u v
  unfold volume
  rw [block_map (fun _ : I => uniform K) (fun _ => oddCurve β σ l),
    block_uniform,Law.mass_map,chance,Fintype.card_fun,ci,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (by exact_mod_cast z) (by positivity)) (by positivity)

theorem odd_curve_bound (hl : Odd l) (hs : 0 < s) :
    ∃ p : Law (Signal (s*(4*l-1))), volume l p ≤ (l:ℝ)^(3*l) / 3^s := by
  let F := GaloisField 3 s
  let K := GaloisField 3 (2*s)
  let : Fintype F := Fintype.ofFinite _
  let : Fintype K := Fintype.ofFinite _
  have hn : 2*s ≠ 0 := by omega
  have m : Module.finrank Trice F = s := GaloisField.finrank 3 hs.ne'
  have n : Module.finrank Trice K = 2*s := GaloisField.finrank 3 hn
  have a : Fintype.card F = 3^s := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 _ hs.ne'
  have b : Fintype.card K = 3^(2*s) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 _ hn
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F:=Trice) (K:=F) (L:=K)
    (by rw [m,n]; exact dvd_mul_left _ _)
  obtain ⟨u,σ,v⟩ := odd_projection f (by rw [a]; exact (show Odd 3 by decide).pow)
    (by rw [a,b,mul_comm 2 s,pow_mul]) m n
  let β := (Module.finBasisOfFinrankEq Trice K n).equivFun
  have t : 0 < l := by obtain ⟨i,j⟩ := hl; omega
  have r : 2*s*(2*l-1)+s = s*(4*l-1) := by
    rw [show 4*l-1 = 2*(2*l-1)+1 by omega]
    ring
  rw [← r]
  refine ⟨(uniform K).map (oddCurve β σ l),(odd_volume β σ hl u v).trans_eq ?_⟩
  rw [b,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_mul,← mul_div_assoc,
    div_eq_div_iff (by positivity) (by positivity)]
  have d : 2*s*(3*l) = 2*s*(2*l-1)+s + 2*s*l + s := by
    rw [r,show 3*l = 2*l+l by omega]
    have e := congrArg (s * ·) (show 4*l-1+1 = 4*l by omega)
    linarith
  conv_rhs => rhs; rw [d,pow_add,pow_add]
  ring

end FormalResearch.Discrete.Tight.Packed
