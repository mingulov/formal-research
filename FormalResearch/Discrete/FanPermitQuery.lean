import FormalResearch.Discrete.FanPermitBits

/-!
# One nonempty row queries a whole cube
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m] {q : Law Bool}

theorem permit_bit_paid (r : parents A j = U) (n : 0 < q.p true)
    (e : (q.p true)^U.card = 1/2)
    (s : Spread A (permitCube m q) permitBit C) : (m:ℝ) ≤ 2*C := by
  have nn := zero_le_one.trans (cap_ge_one (spread_atomic s))
  obtain ⟨μ,pay,H,all,cross⟩ := permit_spread s
  rw [permit_bit_density] at pay
  have l (z) (hz : 0 < μ.p z) : H () z := by
    obtain ⟨⟨⟩,u⟩ := all z hz
    exact u
  have one : μ.mass (H ()) = 1 := by
    rw [Law.mass]
    refine Eq.trans ?_ (μ.av_const 1)
    exact μ.av_congr fun z hz => if_pos (l z hz)
  let Y := univ.filter fun k => ∃ z, 0 < μ.p z ∧ permitRead (z 0 j) = k
  let X (x : Fin m → Bool) := ∀ k ∈ Y, x k = true
  let G (y : Fin m → Bool) := permitRead y ∈ Y
  have good (z) (hz : 0 < μ.p z) (_ : H () z) :
      permitPins (sides (fun _ => X) (fun _ => G)) (sides U {j}) z := by
    intro k i t
    fin_cases k
    · change i ∈ ({j} : Finset I) at t
      rw [mem_singleton] at t
      subst i
      exact mem_filter.mpr ⟨mem_univ _,z,hz,rfl⟩
    change i ∈ U at t
    intro a g
    obtain ⟨_,z',hz',rfl⟩ := mem_filter.mp g
    exact cross () z z' hz (l z hz) hz' (l z' hz') i j (by rwa [r])
  have b := permit_price n pay _ _ good
  have rows : Repeats A U {j} := by intro k hk; rwa [mem_singleton.mp hk]
  have left := repeat_left rows (singleton_nonempty _)
  have right := later_price A j
  rw [r] at right
  rw [one,Paths.price,Fin.sum_univ_two,Fin.prod_univ_two] at b
  obtain ⟨u,v⟩ := permit_bit_masses q Y
  change (permitCube m q 1).mass X = _ at u
  change (permitCube m q 0).mass G = _ at v
  simp only [sides,one_ne_zero,↓reduceIte,sum_singleton,prod_const,card_singleton,pow_one,
    left,right,u,v,pow_add,e,mul_one] at b
  rw [← pow_mul,Nat.mul_comm,pow_mul,e,div_mul_eq_mul_div (Y.card:ℝ) m,← mul_div_assoc C,
    le_div_iff₀ (show (0:ℝ) < m by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))] at b
  linarith only [b,mul_le_mul_of_nonneg_left (permit_bit_peak Y.card) nn]

end FormalResearch.Discrete.Paths.Fan
