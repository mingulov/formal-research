import FormalResearch.Discrete.FanCutoffCritical

/-!
# All critical obstruction areas, without a scan
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u m c x y : ℕ} {F G : Finset (ℕ × ℕ)}

theorem cut_critical_size (v : 1 ≤ a) (u : 1 ≤ c)
    (f : 2*a*(c+1) ≤ 2^a) (size : n=c*2^a) :
    (c+1)^2 ≤ n := by
  have d := Nat.mul_le_mul_right (c+1) (show 2 ≤ 2*a by omega)
  have z := Nat.mul_le_mul_left c (d.trans f)
  have t := Nat.mul_le_mul_right (c+1) (show c+1 ≤ 2*c by omega)
  rw [size]
  linarith only [z,t]

theorem cut_critical_scan (v : 1 ≤ a) (u : 1 ≤ c)
    (f : 2*a*(c+1) ≤ 2^a) (size : n=c*2^a)
    (p : n*n < 2*e) (q : e ≤ n*n) :
    cutScan n e a = true ↔ 8*(e-n*((e-1)/n)) ≤ (c+2*n-4*((e-1)/n))^2 := by
  let l := (e-1)/n
  let P := (e:ℝ)/(n:ℝ)^2
  have nn : 1 ≤ n := by rw [size];exact Nat.mul_pos u (by positivity)
  have ne : 1 ≤ e := by omega
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n from nn)
  have a1 : n*l < e := by
    unfold l
    rw [mul_comm]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  have a2 : e ≤ (l+1)*n := by
    have j := (Nat.div_lt_iff_lt_mul nn).mp (Nat.lt_succ_self l)
    rw [Nat.succ_eq_add_one] at j
    omega
  have g : n ≤ 2*l+1 := by
    by_contra! d
    have h := Nat.mul_le_mul_right n (show 2*l+2 ≤ n by omega)
    linarith only [h,p,a2]
  have b := cut_critical_size v u f size
  have m : c ≤ l := by
    have z : 2*c+1 ≤ n := by linarith only [b,Nat.zero_le (c*c)]
    omega
  have hp : 1/2 < P := by
    unfold P
    rw [lt_div_iff₀ (by positivity)]
    linarith only [show (n:ℝ)*n<2*e by exact_mod_cast p]
  have t : P ≤ 1 := by
    unfold P
    rw [div_le_one (by positivity),pow_two]
    exact_mod_cast q
  have hn : 0 < P := by linarith only [hp]
  rw [cut_scan ne,← cut_window a1 g m b]
  constructor
  · rintro ⟨k,t',h⟩
    have pl : P < 1 := by
      rcases t.eq_or_lt with eq|z
      · have z := (div_eq_iff (by positivity : (n:ℝ)^2 ≠ 0)).mp eq
        have i : e=n*n := by exact_mod_cast (by linarith only [z] : (e:ℝ)=n*(n:ℝ))
        rw [i] at h
        exact (cut_full nn h v).elim
      exact z
    have nz : NeZero n := ⟨Nat.ne_of_gt nn⟩
    obtain ⟨R,r,w⟩ := cut_lift nn ne v rfl hn t h
    have j := cut_critical_floor nn ne v u f size rfl hp pl (cut_subcritical hn pl v r w)
    rw [j] at h
    exact ⟨k,t',h⟩
  rintro ⟨k,t',h⟩
  exact ⟨k,t',cut_widen h (cut_critical_lower nn ne v size rfl hp)⟩

/-- At the critical alphabet scale, the entire obstruction spectrum
above half consists of short arithmetic windows, not a density interval.
The subtraction on the right is truncated at zero. -/
theorem cut_bands (v : 1 ≤ a) (u : 1 ≤ c)
    (f : 2*a*(c+1) ≤ 2^a) (size : n=c*2^a) (even : n=2*m)
    (h : r < m) (w : 1 ≤ t) (d : t ≤ n) :
    ¬ cutBounded n (n*(m+r)+t) a ↔ 8*t ≤ (c-4*r)^2 := by
  have nn : 1 ≤ n := by omega
  have p : n*n < 2*(n*(m+r)+t) := by
    rw [even]
    linarith only [w,Nat.zero_le (m*r)]
  have q : n*(m+r)+t ≤ n*n := by
    linarith only [Nat.mul_le_mul_left n (show m+r+1 ≤ n by omega),d]
  have z : (n*(m+r)+t-1)/n = m+r := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul nn,Nat.succ_eq_add_one,mul_comm (m+r+1) n,
        mul_add n (m+r) 1,mul_one]
      omega
    rw [Nat.le_div_iff_mul_le nn,mul_comm (m+r)]
    omega
  rw [cut_bounded_iff nn (by omega) q v,Bool.not_eq_false,
    cut_critical_scan v u f size p q,z,Nat.add_sub_cancel_left,
    show c+2*n-4*(m+r)=c-4*r by omega]

end FormalResearch.Discrete.Paths.Fan
