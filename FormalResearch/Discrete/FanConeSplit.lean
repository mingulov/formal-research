import FormalResearch.Discrete.FanConeFinite

/-!
# Uniform comparison even for moving rational exponents

Two probes suffice. One tests a near-diagonal power estimate.
The other absorbs the additive unit for larger degree changes.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}

theorem cone_near (t : 1 ≤ m) (hd : 0 < d) (hk : d < k)
    (p : 0 < a) (l : 1 ≤ y) {r : ℕ} (e : 2*a ≤ y^r)
    (u : r*(k-d) ≤ k) (v : 0 ≤ x) (w : x^k ≤ (1+m)^(k-d)) :
    x ≤ y*(1+1/a)*coneModel m d k := by
  have b := zero_lt_one.trans_le t
  have g := cone_pos b hd hk
  have j := zero_lt_one.trans_le l
  have c := pow_le_pow_left₀ (by positivity : 0 ≤ 2*a) e (k-d)
  rw [← pow_mul] at c
  have h := c.trans (pow_le_pow_right₀ l u)
  have f : (x*a)^k ≤ (y*((1+a)*coneModel m d k))^k := by
    calc
      _ = x^k*(a^(k-d)*a^d) := by rw [mul_pow,← pow_add,Nat.sub_add_cancel hk.le]
      _ ≤ (2*m)^(k-d)*(a^(k-d)*a^d) :=
        mul_le_mul_of_nonneg_right (w.trans (pow_le_pow_left₀ (by positivity)
          (by linarith) _)) (by positivity)
      _ = (2*a)^(k-d)*(a^d*m^(k-d)) := by rw [mul_pow,mul_pow]; ring
      _ ≤ _ := by
        rw [mul_pow y]
        exact mul_le_mul h (cone_probe b hd hk p) (by positivity) (by positivity)
  have z := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show k ≠ 0 by omega)).mp f
  apply le_of_mul_le_mul_right _ p
  refine z.trans_eq ?_
  field_simp
  ring

theorem cone_far (t : 1 ≤ m) (hd : 0 < d) (hk : d < k)
    (p : 1 ≤ a) (l : 1 ≤ y) {r : ℕ} (e : (2*a)^r ≤ m)
    (u : k ≤ r*(k-d)) (w : x ≤ 1+coneModel m d k) :
    x ≤ y*(1+1/a)*coneModel m d k := by
  have b := zero_lt_one.trans_le t
  have v := zero_lt_one.trans_le p
  have g := cone_pos b hd hk
  have f := cone_probe b hd hk (a:=1) zero_lt_one
  rw [one_pow,one_mul,one_add_one_eq_two] at f
  have j := pow_le_pow_left₀ (by positivity : 0 ≤ (2*a)^r) e (k-d)
  rw [← pow_mul] at j
  have h := (pow_le_pow_right₀ (by linarith : 1 ≤ 2*a) u).trans (j.trans f)
  have c := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show k ≠ 0 by omega)).mp h
  have z : a ≤ coneModel m d k := by linarith only [c]
  refine w.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) l) g.le))
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  linarith only [(one_le_div v).mpr z]

theorem cone_split (t : 1 ≤ m) (hd : 0 < d) (hk : d < k)
    (p : 1 ≤ a) (l : 1 ≤ y) {r : ℕ} (e : 2*a ≤ y^r) (g : (2*a)^r ≤ m)
    (v : 0 ≤ x) (w : x^k ≤ (1+m)^(k-d)) (b : x ≤ 1+coneModel m d k) :
    x ≤ y*(1+1/a)*coneModel m d k := by
  rcases le_total (r*(k-d)) k with u|u
  · exact cone_near t hd hk (zero_lt_one.trans_le p) l e u v w
  exact cone_far t hd hk p l g u b

end FormalResearch.Discrete.Paths.Fan
