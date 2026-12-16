import FormalResearch.Discrete.FanCutoffTriangles

/-!
# Arbitrarily many separated obstruction intervals, with exact cardinality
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

theorem cut_block_of_area (nn : 1 ≤ n) (p : n*m < e) (q : e ≤ n*n) :
    ∃ r t, m+r < n ∧ 1 ≤ t ∧ t ≤ n ∧ e=n*(m+r)+t := by
  let i := (e-1)/n
  have v : m ≤ i := (Nat.le_div_iff_mul_le nn).mpr (by rw [mul_comm];omega)
  have w : i < n := (Nat.div_lt_iff_lt_mul nn).mpr (by omega)
  have b := Nat.div_add_mod (e-1) n
  have h := Nat.mod_lt (e-1) nn
  refine ⟨i-m,(e-1)%n+1,by omega,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le v]
  unfold i
  omega

theorem cut_spectrum (v : 1 ≤ a) (f : 2*a*(4*d+3+1) ≤ 2^a)
    (size : n=(4*d+3)*2^a) (even : n=2*m) :
    cutSpectrum n a = cutIntervals n m d := by
  have c : 1 ≤ 4*d+3 := by omega
  have nn : 1 ≤ n := by rw [size];exact Nat.mul_pos c (by positivity)
  have g := cut_critical_size v c f size
  have s : d < m := by
    have z := Nat.mul_le_mul_left (4*d+4) (show 1 ≤ 4*d+4 by omega)
    linarith only [g,z,even]
  have i : n*n/2 = n*m := by
    have z : n*n=n*m*2 := by rw [even];ring
    rw [z,Nat.mul_div_cancel _ (by decide)]
  ext e
  rw [cutSpectrum,mem_filter,mem_Ioc,i,cutIntervals,mem_biUnion]
  constructor
  · rintro ⟨⟨p,q⟩,u⟩
    obtain ⟨r,t,h,w,b,z⟩ := cut_block_of_area nn p q
    subst e
    rw [cut_bands v c f size even (by omega : r<m) w b,cut_triangle _ _ w] at u
    exact ⟨r,mem_range.mpr (by omega),mem_Ioc.mpr (by omega)⟩
  rintro ⟨r,h,g'⟩
  have rle := mem_range.mp h
  obtain ⟨p,q⟩ := mem_Ioc.mp g'
  have b := (cut_length_bound g r).2
  have u : n*m ≤ n*(m+r) := Nat.mul_le_mul_left _ (by omega)
  have l := Nat.mul_le_mul_left n (show m+r+1 ≤ n by omega)
  rw [mul_add n (m+r),mul_one] at l
  refine ⟨⟨by omega,by omega⟩,?_⟩
  let t := e-n*(m+r)
  have w : 1 ≤ t := by unfold t;omega
  have y : t ≤ cutLength d r := by unfold t;omega
  have z : e=n*(m+r)+t := by unfold t;omega
  rw [z,cut_bands v c f size even (by omega : r<m) w (y.trans b.le),cut_triangle _ _ w]
  exact ⟨by omega,y⟩

theorem cut_spectrum_count (v : 1 ≤ a) (f : 2*a*(4*d+3+1) ≤ 2^a)
    (size : n=(4*d+3)*2^a) :
    6*(cutSpectrum n a).card = (d+1)*(d+2)*(4*d+3) := by
  have u : 1 ≤ 4*d+3 := by omega
  have w : n=2*((4*d+3)*2^(a-1)) := by
    rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel v,size]
  rw [cut_spectrum v f size w]
  exact cut_intervals_count _ (cut_critical_size v u f size)

theorem cut_many (d : ℕ) :
    ∃ a n m, 1 ≤ a ∧ n=2*m ∧ d<m ∧ (4*d+3+1)^2 ≤ n ∧
      cutSpectrum n a = cutIntervals n m d ∧
      6*(cutSpectrum n a).card = (d+1)*(d+2)*(4*d+3) := by
  have l (a : ℕ) (g : 7 ≤ a) : 2*a*a ≤ 2^a := by
    induction a,g using Nat.le_induction with
    | base => decide
    | succ a i b =>
      rw [pow_succ]
      linarith only [b,Nat.mul_le_mul_left a i,i]
  let a := 4*d+7
  let n := (4*d+3)*2^a
  let m := (4*d+3)*2^(a-1)
  have v : 1 ≤ a := by unfold a;omega
  have f : 2*a*(4*d+3+1) ≤ 2^a :=
    le_trans (Nat.mul_le_mul_left _ (show 4*d+3+1 ≤ a by unfold a;omega))
      (l a (by unfold a;omega))
  have z : n=2*m := by unfold n m;rw [mul_left_comm 2,← pow_succ',Nat.sub_add_cancel v]
  have g := cut_critical_size v (by omega : 1 ≤ 4*d+3) f (rfl : n=(4*d+3)*2^a)
  have u : d < m := by
    have w := Nat.mul_le_mul_left (4*d+4) (show 1 ≤ 4*d+4 by omega)
    linarith only [g,w,z]
  exact ⟨a,n,m,v,z,u,g,cut_spectrum v f rfl z,cut_spectrum_count v f rfl⟩

end FormalResearch.Discrete.Paths.Fan
