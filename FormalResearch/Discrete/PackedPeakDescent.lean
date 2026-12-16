import FormalResearch.Discrete.PackedPeakExact

/-!
# The ternary divisibility gap from the collision count
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

theorem peak_drop {a b n : ℤ} (h : a^2+3*b^2=3*n) :
    ∃ c : ℤ, a=3*c ∧ b^2+3*c^2=n := by
  have d : 3∣a^2 := ⟨n-b^2,by linarith⟩
  obtain ⟨c,e⟩ := (show Prime (3:ℤ) by norm_num;decide).dvd_of_dvd_pow d
  refine ⟨c,e,?_⟩
  rw [e] at h
  linarith

theorem peak_drop_nine {a b n : ℤ} (h : a^2+3*b^2=9*n) :
    ∃ c d : ℤ, a=3*c ∧ b=3*d ∧ c^2+3*d^2=n := by
  obtain ⟨c,e,g⟩ := peak_drop (n:=3*n) (a:=a) (b:=b) (by linarith only [h])
  obtain ⟨d,u,w⟩ := peak_drop g
  exact ⟨c,d,e,u,w⟩

theorem peak_descent (a b r : ℤ) (h : a^2+3*b^2=729*r) (v : r≤3) : a≤27 := by
  obtain ⟨x,y,e,_,g⟩ := peak_drop_nine (a:=a) (b:=b) (n:=81*r) (by linarith only [h])
  obtain ⟨u,w,i,_,j⟩ := peak_drop_nine (a:=x) (b:=y) (n:=9*r) (by linarith only [g])
  obtain ⟨d,t,z,_,p⟩ := peak_drop_nine j
  have s : d≤1 := by nlinarith only [p,v,sq_nonneg t]
  omega

theorem peak_gap_arith {n u v r : ℕ} (h : n+2*u+2*v=729)
    (e : 3*(n^2+(2*u)^2+(2*v)^2)=729^2+2*729*r) (w : r≤3) : 225≤n := by
  have f : (n:ℤ)+2*u+2*v=729 := by exact_mod_cast h
  have d : 3*((n:ℤ)^2+(2*u)^2+(2*v)^2)=729^2+2*729*r := by exact_mod_cast e
  have a := peak_descent (3*((u:ℤ)+v)-729) (u-v) r (by
    rw [show (n:ℤ)=729-2*u-2*v by omega] at d
    linarith only [d]) (by exact_mod_cast w)
  omega

variable {K : Type} [Field K] [CharP K 3] [Fintype K]

theorem peak_gap (q : Fintype.card K=729) {f : K → Trice} (p : Grade 2 f)
    (h : f 0=0) (e : ∀ x, f (-x)=f x) (d : stripMass f 0<225) :
    4≤(stripRadical f).card := by
  have w (x : K) (a : x= -x) : x=0 := by
    have y := add_eq_zero_iff_eq_neg.mpr a
    rw [plane_double,neg_eq_zero] at y
    exact y
  obtain ⟨u,a⟩ := peak_even f h e w (b:=1) one_ne_zero
  obtain ⟨v,b⟩ := peak_even f h e w (b:= -1) (neg_ne_zero.mpr one_ne_zero)
  have t := strip_total f
  have y := peak_collision f p h e
  rw [strip_collision] at y
  rw [a,b,q] at y t
  by_contra! c
  exact d.not_ge (peak_gap_arith t y (by omega))

end FormalResearch.Discrete.Tight.Packed
