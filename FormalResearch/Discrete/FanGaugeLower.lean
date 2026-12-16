import FormalResearch.Discrete.FanGaugeInput

/-!
# The necessary logarithmic scale
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {q : Law V} {H : V → Prop} {x y z s u t w ε : ℝ} {m M : ℕ}

/-- At density 1/2 the copies jointly force an exponentially small
term in the cover. Writing C=s^d, this is the sharp necessary
scale, including the logarithm and uniformly in both widths. -/
theorem gauge_lower (r : ClusterRows A U W J i j) (n : 1 ≤ s)
    (c : C = s^J.card) (v : FiniteAt A 3 (1/2) C) :
    (W.card:ℝ)*(1/2)^U.card ≤ 16*C*s*(1+log C) := by
  have f : 1 ≤ J.card := card_pos.mpr r.nonempty
  have a : 1 ≤ C := by rw [c];exact one_le_pow₀ n
  obtain ⟨β,ε,D,h,k,p,l,o,w,e,u,t,b⟩ := gauge_inputs f n c
    (by positivity : (0:ℝ)<(1/2)^U.card) (pow_le_one₀ (by norm_num) (by norm_num))
  have z := gauge_test r (by norm_num)
    (by linarith only [o]) (by linarith only [l,w]) (by linarith only [p]) h k e v
  rw [show (1/2-D)/(1/2)=1-2*D by ring,
    show (1/2-D+(1/2+D+ε)-1)/(1/2)=2*ε by ring] at z
  have j := gauge_logarithm (b:=W.card) w a (by linarith only [u,t,z])
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg W.card),
    mul_le_mul_of_nonneg_left j (mul_nonneg (zero_le_one.trans a) (zero_le_one.trans n))]

end FormalResearch.Discrete.Paths.Fan
