import FormalResearch.Discrete.FanWideReduce

/-!
# The explicit variational model

Stop either at the unit-mass boundary or at the unique stationary
point of the power ratio. All sharpness comparisons are made with
this same scalar, without a numerical optimizer.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {m q u c z a x : ℝ} {d k h : ℕ}

def wideArg (m : ℝ) (d k : ℕ) :=
  min ((1/m)^(1/(d:ℝ))) (((d:ℝ)*retained k/((k-d:ℕ)*m))^(1/(k:ℝ)))

def wideModel (m : ℝ) (d k : ℕ) :=
  let u := wideArg m d k
  m*u^d / (retained k+m*u^k)

structure WideOpt (m c : ℝ) (d k : ℕ) (u : ℝ) : Prop where
  pos : 0 < u
  small : u ≤ 1
  bound : m*u^d ≤ 1
  slope : (k-d:ℕ)*m*u^k ≤ d*c
  touch : m*u^d = 1 ∨ (k-d:ℕ)*m*u^k = d*c

theorem wide_arg (b : 1 ≤ m) (hd : 2 ≤ d) (hk : d < k) :
    WideOpt m (retained k) d k (wideArg m d k) := by
  let c := retained k
  let a := (1/m)^(1/(d:ℝ))
  let v := ((d:ℝ)*c/((k-d:ℕ)*m))^(1/(k:ℝ))
  have p := zero_lt_one.trans_le b
  have f : 0 < c := (retained_spec (hd.trans hk.le)).1
  have g : (0:ℝ) < (k-d:ℕ) := by exact_mod_cast (show 0 < k-d by omega)
  have kpos : 0 < k := by omega
  have z : 0 < a := by unfold a; positivity
  have y : 0 < v := by unfold v; positivity
  have i : m*a^d = 1 := by
    unfold a
    rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0),
      Real.rpow_one,mul_div_cancel₀ _ p.ne']
  have j : ((k-d:ℕ):ℝ)*m*v^k = d*c := by
    unfold v
    rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0),
      Real.rpow_one,mul_div_cancel₀ _ (mul_pos g p).ne']
  have l := lt_min z y
  have u := min_le_left a v
  have t := min_le_right a v
  refine ⟨l,u.trans (Real.rpow_le_one (by positivity) ((div_le_one p).mpr b) (by positivity)),
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le u d) p.le).trans_eq i,
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le t k) (mul_pos g p).le).trans_eq j,?_⟩
  rcases le_total a v with e|e
  · left
    rwa [show wideArg m d k = a from min_eq_left e]
  right
  rwa [show wideArg m d k = v from min_eq_right e]

theorem wide_model_pos (b : 1 ≤ m) (hd : 2 ≤ d) (hk : d < k) :
    0 < wideModel m d k := by
  have z := (wide_arg b hd hk).pos
  have f := (retained_spec (hd.trans hk.le)).1
  unfold wideModel
  positivity

end FormalResearch.Discrete.Paths.Fan
