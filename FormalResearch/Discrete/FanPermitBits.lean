import FormalResearch.Discrete.FanPermitLimit

/-!
# A width-adapted obstruction on the Boolean cube
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m]

def permitCode (i : Fin m) (j : Fin m) := decide (i = j)

def permitRead (x : Fin m → Bool) := Function.invFun permitCode x

theorem permit_read (k : Fin m) : permitRead (permitCode k) = k := by
  have h : Function.Injective (permitCode (m:=m)) := by
    intro i j e
    simpa [permitCode] using congrFun e j
  exact Function.leftInverse_invFun h _

def permitBit (z : Fin 2 → Fin m → Bool) := z 1 (permitRead (z 0)) = true

def permitCube (m : ℕ) [NeZero m] (q : Law Bool) :=
  sides (iid (Fin m) q) ((uniform (Fin m)).map permitCode)

theorem permit_bit_density (m : ℕ) [NeZero m] (q : Law Bool) :
    Paths.density (permitCube m q) permitBit = q.p true := by
  rw [← column_mean]
  refine Eq.trans ?_ (Law.av_const (permitCube m q 0) _)
  apply Law.av_congr
  intro y _
  change (iid (Fin m) q).mass (fun x => x (permitRead y) = true) = _
  rw [iid_slot q _ (fun t => t = true),Law.mass_single]

theorem permit_bit_masses (q : Law Bool) (Y : Finset (Fin m)) :
    (permitCube m q 1).mass (fun x => ∀ k ∈ Y, x k = true) = (q.p true)^Y.card ∧
    (permitCube m q 0).mass (fun y => permitRead y ∈ Y) = (Y.card:ℝ)/m := by
  constructor
  · change (iid (Fin m) q).mass _ = _
    rw [iid,slice_mass q _ (fun _ => true),prod_const]
  change ((uniform (Fin m)).map permitCode).mass _ = _
  rw [Law.mass_map]
  simp only [permit_read,finite_uniform]

theorem permit_bit_peak (k : ℕ) : (k:ℝ)*(1/2:ℝ)^k ≤ 1/2 := by
  induction k with
  | zero => norm_num
  | succ k h =>
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    by_cases e : k = 0
    · norm_num [e]
    have v : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith only [h,mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ (1/2:ℝ)^k)]

end FormalResearch.Discrete.Paths.Fan
