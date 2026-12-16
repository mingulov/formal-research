import FormalResearch.Discrete.FanFlipWindow

/-!
# Slack at the internal leaf levels

The full and empty leaf tests may bind; all intermediate
common pins have strict slack before the two exceptional rows.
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


theorem power_chord_lt (qn : 0 ≤ q) (ql : q < 1) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ((m:ℝ)+k)*q^m < k+m*q^(m+k) := by
  have t := one_add_mul_le_pow (show -2 ≤ 1-q by linarith) m
  have g : (1+m*(1-q))*q^m < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right t (pow_nonneg qn _)) ?_
    rw [← mul_pow]
    exact pow_lt_one₀ (mul_nonneg (by linarith) qn) (by nlinarith [sq_pos_of_pos (sub_pos.mpr ql)]) hm.ne'
  rw [pow_add]
  linarith only [mul_lt_mul_of_pos_left g (Nat.cast_pos.mpr hk : (0:ℝ) < k),
    mul_le_mul_of_nonneg_left (at_least_one_trial k qn ql.le).2
      (mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) (pow_nonneg qn m))]


def unitTop (d : ℕ) (P q : ℝ) := P*(1-q^d)

theorem internal_slack (hp : 0 < P) (qn : 0 ≤ q) (ql : q < 1) (hk : 0 < k) (kd : k < d) :
    unitTop d P q*(1-(k:ℝ)/d)+P*q^(d-k) < P := by
  have t := power_chord_lt qn ql (Nat.sub_pos_of_lt kd) hk
  rw [Nat.sub_add_cancel kd.le,Nat.cast_sub kd.le,sub_add_cancel] at t
  have n : (0:ℝ) < d := Nat.cast_pos.mpr (hk.trans kd)
  apply lt_of_mul_lt_mul_right _ n.le
  unfold unitTop
  rw [add_mul,mul_assoc,sub_mul,div_mul_cancel₀ _ n.ne']
  linarith only [mul_lt_mul_of_pos_left t hp]

def InternalSpare (d : ℕ) (P q a τ : ℝ) :=
  a + 2*τ ≤ P ∧ ∀ k : ℕ, 0 < k → k < d → a*(1-(k:ℝ)/d)+P*q^(d-k)+2*τ ≤ P

theorem internal_room (hd : 2 ≤ d) (hp : 0 < P) (qn : 0 < q) (ql : q < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ a : ℝ, τ < ε → a ≤ unitTop d P q → InternalSpare d P q a τ := by
  let f (k : ℕ) := (P-(unitTop d P q*(1-(k:ℝ)/d)+P*q^(d-k)))/2
  obtain ⟨j,hj,b⟩ := exists_min_image (Ico 1 d) f ⟨1,mem_Ico.mpr ⟨le_rfl,hd⟩⟩
  obtain ⟨u,v⟩ := mem_Ico.mp hj
  have n : 0 < f j := half_pos (sub_pos.mpr (internal_slack hp qn.le ql u v))
  refine ⟨min (f j) (P*q^d/2),lt_min n (by positivity),?_⟩
  intro t a g l
  obtain ⟨z,w⟩ := lt_min_iff.mp g
  constructor
  · unfold unitTop at l; linarith only [l,w]
  intro k hk kd
  have m := z.trans_le (b k (mem_Ico.mpr ⟨hk,kd⟩))
  have p := mul_le_mul_of_nonneg_right l
    (sub_nonneg.mpr ((div_le_one (by positivity : 0 < (d:ℝ))).mpr (Nat.cast_le.mpr kd.le)))
  unfold f at m
  linarith only [m,p]
end FormalResearch.Discrete.Paths.Fan
