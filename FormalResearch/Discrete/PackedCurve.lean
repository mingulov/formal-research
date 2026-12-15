import FormalResearch.Discrete.PackedDictionary

/-!
# The compressed ternary moment curve

Keep powers 1,2,4,5,…,3ℓ−2. Dropped positive multiples of three
are recovered by Frobenius, and degree zero uses |ι| = 3ℓ.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


abbrev Signal (q : ℕ) := Fin q → Trice

def powerIndex (i : ℕ) := i + i/2 + 1

variable {K ι : Type} [Field K] [CharP K 3] [Module Trice K] [Fintype ι]
  (β : K ≃ₗ[Trice] Signal k)

def curve (l : ℕ) (u : K) : Signal (k*(2*l-1)) := fun i =>
  let z := grid k (2*l-1) i
  β (u ^ powerIndex z.1.val) z.2

theorem curve_moments (hi : Fintype.card ι = 3*l) (x : ι → K)
    (hx : ∑ i, curve β l (x i) = 0) : Moments x := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro bound
    by_cases hj : j = 0
    · simp [hj,hi,show (3:K) = 0 by simpa using CharP.cast_eq_zero K 3]
    by_cases e : j % 3 = 0
    · have a := ih (j/3) (by omega) (by omega)
      have b := sum_pow_char 3 univ (fun i => x i^(j/3))
      rw [a,zero_pow (by decide : 3 ≠ 0)] at b
      simp only [← pow_mul,show j/3*3 = j by omega] at b
      exact b.symm
    let a : Fin (2*l-1) := ⟨j-j/3-1,by omega⟩
    have e : powerIndex a.val = j := by unfold a powerIndex; simp only; omega
    apply β.injective
    rw [map_sum,map_zero]
    funext b
    have z := congrFun hx ((grid k (2*l-1)).symm (a,b))
    simp only [Finset.sum_apply,curve,Equiv.apply_symm_apply,e,Pi.zero_apply] at z ⊢
    exact z

def volume (l : ℕ) {q : ℕ} (p : Law (Signal q)) :=
  (3:ℝ)^q * (block (fun _ : Fin 3 × Fin l => p)).mass (fun x => ∑ i, x i = 0)

theorem chance {A : Type} [Fintype A] [Nonempty A] (T : A → Prop) :
    (uniform A).mass T = (#{x | T x} : ℝ) / Fintype.card A := by
  simp only [Law.mass,Law.av,uniform,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [div_eq_mul_inv,mul_comm]

theorem volume_bound [Fintype K] (hl : l % 4 = 2) (hk : Fintype.card K % 4 = 3) :
    volume l ((uniform K).map (curve β l)) ≤
      (3:ℝ)^(k*(2*l-1)) * ((Fintype.card K ^ l * (l:ℝ)^(3*l)) /
        (Fintype.card K : ℝ)^(3*l)) := by
  let I := Fin 3 × Fin l
  have ci : Fintype.card I = 3*l := by simp [I]
  have z := moment_count (ι:=I) ci hl hk
  unfold volume
  rw [block_map (fun _ : I => uniform K) (fun _ => curve β l),block_uniform,Law.mass_map]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a : (uniform (I → K)).mass (fun x => ∑ i, curve β l (x i) = 0) ≤
      (uniform (I → K)).mass Moments := Law.mass_le _ (curve_moments β ci)
  refine a.trans ?_
  rw [chance,Fintype.card_fun,ci,Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast z) (by positivity)

end FormalResearch.Discrete.Tight.Packed
