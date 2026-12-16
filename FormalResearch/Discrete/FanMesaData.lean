import FormalResearch.Discrete.FanMesaUpper

/-!
# Putting the finite input scales together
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

def mesaL (b : ℕ) := gaugeIndex b
def mesaB (b d : ℕ) := mesaL b/d
def mesaX (b d : ℕ) := mesaB b d^(1/(d:ℝ))
def mesaT (a b d : ℕ) := mesaBase (2^a-1) ((1/2)^a) (mesaX b d) ^ d
def mesaH (a b d : ℕ) := mesaRise a (mesaB b d) (mesaT a b d)

theorem mesa_data (a : ℕ) (w : 1 ≤ b) (k : 1 ≤ d) :
    1 ≤ mesaL b ∧ 0 < mesaB b d ∧ mesaL b=mesaB b d*d ∧
    0 < mesaX b d ∧ mesaX b d^d=mesaB b d ∧ 0 < mesaT a b d ∧ 1 ≤ mesaH a b d ∧
    1 ≤ gaugeFactor a b d := by
  have l : 1 ≤ mesaL b := (gauge_index (show (1:ℝ) ≤ b by exact_mod_cast w)).1
  have y := zero_lt_one.trans_le l
  have p : (0:ℝ) < d := by exact_mod_cast k
  have i : 0 < mesaB b d := div_pos y p
  have x : 0 < mesaX b d := (mesa_root i k).1
  have t : 0 < mesaT a b d := by unfold mesaT mesaBase;positivity
  have n : 1 ≤ gaugeLoad a b := le_max_left _ _
  exact ⟨l,i,(div_mul_cancel₀ _ p.ne').symm,x,(mesa_root i k).2,t,
    (mesa_rise rfl i t).1,one_le_rpow (gauge_index n).1 (by positivity)⟩

theorem mesa_upper (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) :
    saddleEnvelope a b d ≤ 4^a*mesaFactor a b d := by
  obtain ⟨_,i,h,x,e,_,_,n⟩ := mesa_data a (show 1 ≤ b by omega) k
  have l : gaugeFactor a b d ≤ 4^a*mesaFactor a b d :=
    le_trans (le_max_left _ _) (le_mul_of_one_le_left
      (le_trans (zero_le_one.trans n) (le_max_left _ _)) (one_le_pow₀ (by norm_num)))
  apply saddle_le
  refine ⟨n.trans l,l,?_⟩
  intro P Q p q u t
  have m' : 2^a-1+1=(2:ℕ)^a := Nat.sub_add_cancel (one_le_pow₀ (by decide))
  exact le_trans (mesa_mixed v (by positivity : (0:ℝ)<(1/2)^a)
    (pow_le_one₀ (by norm_num) (by norm_num)) (cusp_power a m') p q u rfl
    (sub_pos.mpr t) i h x e (T:=mesaT a b d) rfl (H:=mesaH a b d) rfl
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

end FormalResearch.Discrete.Paths.Fan
