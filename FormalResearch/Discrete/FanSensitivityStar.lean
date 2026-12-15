import FormalResearch.Discrete.FanSensitivityGeneral

/-!
# An additive logarithmic price

Each copy has the same positive retention. Passing to logs
gives the exact exponent, not merely an upper guarantee.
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


def starMass (d : ℕ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :=
  instanceRetention (starCopies 1 d) p R

def logTariff (d : ℕ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :=
  -log (starMass d p R)

theorem star_copy_value (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    retained d ≤ starMass d p R ∧ starMass d p R ≤ 1 ∧
      ∀ t C, Atomic (starCopies t d) p R C ↔ exp ((t:ℝ)*logTariff d p R) ≤ C := by
  obtain ⟨B,h,k⟩ := copies_exact hd hp pl e
  have v := zero_lt_one.trans_le h
  have r : IsGreatest (inverseOffers (starCopies 1 d) p R) B⁻¹ := by
    refine ⟨Or.inr ⟨inv_pos.mpr v,(k 1 _).mpr (by rw [pow_one,inv_inv])⟩,?_⟩
    rintro x (a|⟨n,f⟩)
    · exact a.trans_le (inv_pos.mpr v).le
    have u := (k 1 _).mp f
    rw [pow_one] at u
    exact (le_inv_comm₀ n v).mpr u
  have s : starMass d p R = B⁻¹ := r.csSup_eq
  have j := rect_upper (one_copy (by omega : 0 < d)) (by rw [copies_active]; exact hd)
    p R (hp.trans_eq e.symm)
  rw [copies_active] at j
  refine ⟨inverse_feasible (retained_spec hd).1 j,(inverse_price_bound _ _ _).2,?_⟩
  intro t C
  rw [k,logTariff,s,log_inv,neg_neg,exp_nat_mul,exp_log v]

theorem star_exp (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    Atomic (starCopies 1 d) p R C ↔ exp (logTariff d p R) ≤ C := by
  simpa only [Nat.cast_one,one_mul] using (star_copy_value hd hp pl e).2.2 1 C

theorem star_unit_price (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) :
    Atomic (starCopies 1 d) p R 1 ↔ logTariff d p R ≤ 0 := by
  rw [star_exp hd hp pl e,exp_le_one_iff]
end FormalResearch.Discrete.Paths.Fan
