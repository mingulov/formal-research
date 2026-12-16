import FormalResearch.Discrete.FanMesaDecay

/-!
# Every mixed price is below the explicit cap
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t s x y z g H B T N R Z F : ℝ}

theorem mesa_mixed (v : 2 ≤ a) (up : 0 < u) (i : u ≤ 1)
    (h : u*(m+1)=1) (p : 0 < P) (q : P < Q) (l : Q ≤ u)
    (g' : g=2*P+m*Q-1) (n : 0 < g)
    (b : 0 < B) (w : L=B*d) (r : 0 < x) (e : x^d=B)
    (j : T=mesaBase m u x ^ d) (t : H=mesaRise a B T)
    (f : C ≤ (g*L)^a) (k : C ≤ (u/P)^d) (z : C ≤ (g*L)*(u/Q)^d) :
    C ≤ 4^a*mesaCap a d L B T H := by
  have gp := p.trans q
  have lp : 0 ≤ L := by rw [w];positivity
  have tp : 0 < T := by rw [j];unfold mesaBase;positivity
  obtain ⟨g0,p0⟩ := mesa_excess up h p q l g' n
  have g1 := g0.trans i
  let s : ℝ := d*g
  have s0 : 0 ≤ s := by unfold s;positivity
  have s1 : g*L=B*s := by rw [w];unfold s;ring
  have m := mesa_price up p gp g' n b e r j s0 s1 k z
  obtain ⟨n',l'⟩ := mesa_rise t b tp
  rw [s1] at f
  obtain ⟨u',v'⟩ := mesa_controls v n g1 (s:=s) rfl b n' l' tp.le f m
  have a' : C ≤ L^a := by
    rw [← s1] at f
    exact f.trans (pow_le_pow_left₀ (mul_nonneg n.le lp) (mul_le_of_le_one_left lp g1) _)
  have d' := k.trans (pow_le_pow_left₀ (div_pos up p).le p0 d)
  have c : 1 ≤ (4:ℝ)^a := one_le_pow₀ (by norm_num)
  have o := zero_lt_one.trans_le c
  rw [mesaCap,← div_le_iff₀' o]
  refine le_min ?_ (le_min ?_ (le_min ?_ ((div_le_iff₀' o).mpr v')))
  · exact (div_le_iff₀' o).mpr (a'.trans (le_mul_of_one_le_left (pow_nonneg lp a) c))
  · exact (div_le_iff₀' o).mpr (d'.trans (le_mul_of_one_le_left (by positivity) c))
  exact (div_le_iff₀' o).mpr (u'.trans (le_mul_of_one_le_left tp.le c))

end FormalResearch.Discrete.Paths.Fan
