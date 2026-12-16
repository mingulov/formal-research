import FormalResearch.Discrete.FanDuoScore

/-!
# A root of the binary score is the unique maximizer

Use a strict tangent in the original ratio and an ordinary power
tangent in its d-th power. No root-isolation oracle is needed.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}

theorem duo_maximum (hd : 2 ≤ d) (hk : d < k) (s : DuoRoot d k q)
    (n : 0 ≤ x) (l : x ≤ 1) (w : x ≠ q) :
    duoRatio d k x < duoRatio d k q := by
  let A := duoCurve d q
  let B := duoCurve k q
  let T := k*A*q^(k-d)-d*B
  have a : 0 < A := duo_pos d s.pos.le s.small.le
  have b : 0 < B := duo_pos k s.pos.le s.small.le
  obtain ⟨v,j⟩ := duo_contact hd hk s
  have f : (d:ℝ)*(A-B)*(x-q) < T*(x^d-q^d) := by
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left (strict_power_tangent hd s.pos n w) v)
    rw [show A-B = T*q^(d-1) from j.symm]
    ring
  have g : k*q^(k-d)*(x^d-q^d) ≤ d*(x^k-q^k) := by
    have r := wide_amgm (show 0 < d by omega) (show 0 < k-d by omega) s.pos.le n
    rw [Nat.add_sub_cancel' hk.le,Nat.cast_sub hk.le] at r
    rw [mul_sub,mul_assoc (k:ℝ) _ (q^d),← pow_add,Nat.sub_add_cancel hk.le]
    linarith only [r]
  have z : A*(1-q+q^k) = B*(1-q+q^d) := mul_comm A B
  rw [duoRatio,duoRatio,div_lt_div_iff₀ (duo_pos _ n l) b]
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  change d*((1-x+x^d)*B) < d*(A*(1-x+x^k))
  unfold T at f
  linarith only [f,mul_le_mul_of_nonneg_left g a.le,congrArg (fun y : ℝ => d*y) z]

theorem duo_unique (hd : 2 ≤ d) (hk : d < k) : ∃! q, DuoRoot d k q := by
  obtain ⟨q,s⟩ := duo_root hd hk
  refine ⟨q,s,?_⟩
  intro x t
  by_contra v
  exact (duo_maximum hd hk s t.pos.le t.small.le v).not_ge
    (duo_maximum hd hk t s.pos.le s.small.le (Ne.symm v)).le

theorem duo_upper (hd : 2 ≤ d) (hk : d < k) (s : DuoRoot d k q)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) (t : Fintype.card V ≤ 2) :
    starContrast p R d k < duoRatio d k q := by
  obtain ⟨x,n,l,w⟩ := duo_strict hd hk hp pl e t
  rcases eq_or_ne x q with h|h
  · rwa [h] at w
  exact w.trans (duo_maximum hd hk s n.le l.le h)

end FormalResearch.Discrete.Paths.Fan
