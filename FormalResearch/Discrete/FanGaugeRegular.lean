import FormalResearch.Discrete.FanGaugeSurplus

/-!
# A surplus column with enough overlap pays every cylinder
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

variable {v y' : V}

theorem gauge_regular (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (n : 1 ≤ s) (c : C=s^J.card) (k : 1 ≤ K)
    (w : (W.card:ℝ)*(1/2)^U.card ≤ 4*C*s*(1+log C))
    (q : (1/2)^U.card ≤ (p 0).p v) (g : δ = 1/2-brushCol R (p 1) v)
    (o : 0 < δ) (b : (p 0).p y' ≤ gaugeCut U.card W.card s)
    (f : 1/2 < brushCol R (p 1) y')
    (u : δ ≤ K*((p 0).p y'*(brushCol R (p 1) y'-1/2)))
    (t : 4*δ ≤ 3*(brushCol R (p 1) y'-1/2)) :
    Spread A p R (gaugeBudget K C) := by
  let T := (p 1).mass (fun z => R (sides z v) ∧ R (sides z y'))
  have a : brushCol R (p 1) y' ≤ 1 := (p 1).mass_one _
  have h : δ ≤ 3/8 := by linarith only [a,t]
  have j : 1 ≤ C := by rw [c];exact one_le_pow₀ n
  rcases le_or_gt (24*(W.card:ℝ)*δ) (1+log C) with l|l
  · exact spread_enlarge (gauge_near r e j q g o.le h l) (gauge_budget k j).2.1
  have kp := zero_lt_one.trans_le k
  have y := (p 0).nn y'
  have z : 2*δ ≤ K*(p 0).p y' := by
    linarith only [u,mul_le_mul_of_nonneg_left a (mul_nonneg kp.le y)]
  have d := z.trans (mul_le_mul_of_nonneg_left
    (b.trans (gauge_price n r.size).2.1) kp.le)
  obtain ⟨_,i,p'⟩ := gauge_far _ n j w l
  refine gauge_cross r e j k q g o.le h d f.le (by linarith only [i,z,o]) ?_
  have m : brushCol R (p 1) v + brushCol R (p 1) y'-1 ≤ T :=
    spread_overlap (p 1) (fun z => R (sides z v)) (fun z => R (sides z y'))
  have x : brushCol R (p 1) y'-1/2 ≤ 4*T := by linarith only [t,m,g]
  have tp : 0 ≤ T := (p 1).mass_nonneg _
  change 1/2 ≤ 256*K*C*T
  apply le_of_mul_le_mul_left _ o
  linarith only [u,mul_le_mul_of_nonneg_left x (mul_nonneg kp.le y),
    mul_le_mul_of_nonneg_right (b.trans p') (mul_nonneg kp.le tp),o]

end FormalResearch.Discrete.Paths.Fan
