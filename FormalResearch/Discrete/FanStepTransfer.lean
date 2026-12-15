import FormalResearch.Discrete.FanStepKernel

/-!
# Only the expected discarded mass needs paying

The law before the extension need not be a product, uniform on a
support, or optimal. Its simultaneous caps survive normalization.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P W : ℝ}
variable {D : Pattern 2 I E} {i j : I} {J : Finset I}
variable {ν : Law (Assignment 2 I V)}

theorem extension_cap (r : Rectangle D {i} (insert j J)) (g : J.Nonempty) (hj : j ∉ J)
    (hp : 0 < P) (h : 0 < W) (u : 0 < ν.av (stepKeep p R P i))
    (v : AcceptsBudget (crop D J) p P W ν) :
    AcceptsBudget D p P (W * ν.av (stepKeep p R P i)) (stepLaw p R hp i j ν) := by
  intro T x
  let m := ν.av (stepKeep p R P i)
  let K := withoutLeaf j T
  let q := if j ∈ T 0 then (p 0).p (x 0 j) else 1
  let b := if j ∈ T 0 then 1 else 0
  let a := Paths.price (paths (crop D J)) K
  have n : 0 ≤ q := by unfold q; split; exact Law.nn _ _; norm_num
  have c := mul_le_mul_of_nonneg_left (step_pin hp u T x j) (mul_nonneg h.le (pow_nonneg hp.le a))
  have d := mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ h).mp (v K x)) n
  rw [le_inv_mul_iff₀ (mul_pos h u),leaf_path r g hj,pow_add,leaf_prior p j]
  change W*m * (P^a * P^b * (stepLaw p R hp i j ν).mass (pin T x)) ≤
    q * (Paths.prior p).mass (pin K x)
  exact (show W*m * (P^a * P^b * (stepLaw p R hp i j ν).mass (pin T x)) =
    W*P^a * (P^b * (m * (stepLaw p R hp i j ν).mass (pin T x))) by ring).trans_le
      (c.trans (le_trans (le_of_eq (by change W*P^a*(q*ν.mass (pin K x)) =
        q * (W * (P^a * ν.mass (pin K x))); ring)) d))

theorem extension_retention (r : Rectangle D {i} (insert j J)) (g : J.Nonempty) (hj : j ∉ J)
    (hp : 0 < P) (h : 0 < W) (e : Paths.density p R = P)
    (v : ∀ z, 0 < ν.p z → fits (crop D J) R z)
    (t : AcceptsBudget (crop D J) p P W ν) :
    W * ν.av (stepKeep p R P i) ≤ instanceRetention D p R := by
  rcases le_or_gt (ν.av (stepKeep p R P i)) 0 with u|u
  · exact (mul_nonpos_of_nonneg_of_nonpos h.le u).trans (inverse_price_bound _ _ _).1
  apply inverse_feasible (mul_pos h u)
  refine ⟨stepLaw p R hp i j ν,step_valid r g hj hp v u,?_⟩
  rw [e]
  exact extension_cap r g hj hp h u t

end FormalResearch.Discrete.Paths.Fan
