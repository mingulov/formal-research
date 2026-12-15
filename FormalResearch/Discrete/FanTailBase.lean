import FormalResearch.Discrete.FanPrimeNoise

/-!
# The surviving mass at infinite degree

Only rows of conditional degree at least the global
density can contribute at leading order. Include all ties:
they support the conditional product at full mixed cost.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}



def surviving (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) :=
  highMass (p 1) (rowMass p R) P

theorem surviving_event (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) :
    surviving p R P = (p 1).mass (fun i => P ≤ rowMass p R i) := by
  simp only [surviving,highMass,highWeight,Law.mass,Law.av,mul_ite,mul_one,mul_zero]

theorem surviving_one (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) :
    surviving p R P ≤ 1 := by rw [surviving_event]; exact Law.mass_one _ _

theorem surviving_row (e : Paths.density p R = P) :
    ∃ i, 0 < (p 1).p i ∧ P ≤ rowMass p R i ∧ (p 1).p i ≤ surviving p R P := by
  let s := univ.filter (fun i => 0 < (p 1).p i)
  have f : s.Nonempty := by
    obtain ⟨i,hi,t⟩ := exists_ne_zero_of_sum_ne_zero ((p 1).total.trans_ne one_ne_zero)
    exact ⟨i,mem_filter.mpr ⟨hi,((p 1).nn i).lt_of_ne t.symm⟩⟩
  obtain ⟨i,t,u⟩ := exists_max_image s (rowMass p R) f
  have v : P ≤ rowMass p R i := by
    rw [← e,← row_mean]
    exact ((av_support_le (p 1) (g:=fun _ => rowMass p R i)
      (fun j a => u _ (mem_filter.mpr ⟨mem_univ _,a⟩))).trans_eq ((p 1).av_const _))
  refine ⟨i,(mem_filter.mp t).2,v,?_⟩
  have z (j : V) (_ : j ∈ (univ : Finset V)) : 0 ≤ highWeight (p 1) (rowMass p R) P j := by
    unfold highWeight
    split
    · exact (p 1).nn j
    exact le_rfl
  simpa only [highWeight,if_pos v,surviving,highMass] using single_le_sum z (mem_univ i)

theorem surviving_pos (e : Paths.density p R = P) : 0 < surviving p R P := by
  obtain ⟨_,u,_,h⟩ := surviving_row e
  exact u.trans_le h

theorem single_price (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    0 < starMass d p R ∧
    pointPrice (starCopies 1 d) p R = (starMass d p R)⁻¹ ∧
    Atomic (starCopies 1 d) p R (starMass d p R)⁻¹ := by
  have n := (retained_spec hd).1.trans_le (star_copy_value hd hp pl e).1
  refine ⟨n,?_,?_⟩
  · rw [star_point_price hd hp pl e,Nat.cast_one,one_mul,logTariff,exp_neg,exp_log n]
  rw [star_exp hd hp pl e,logTariff,exp_neg,exp_log n]
end FormalResearch.Discrete.Paths.Fan
