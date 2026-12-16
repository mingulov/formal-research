import FormalResearch.Discrete.FanSaddleChoose

/-!
# Extract a second test and two affordable crossings
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x g : ℝ}

def saddleK (M : ℕ) (ε : ℝ) := 128*M/ε
def saddleBill (a : ℕ) (K t : ℝ) := max (K^a*t) (2^a*t*t*K)

/-- Rescaling by the new price slack g converts excess into
an affordable crossing. -/
theorem saddle_rescale (r : SaddleWall R v q M u P Q τ α ε)
    (l : 1 ≤ L) (s : 1/2 ≤ 32/α*L*(α*τ))
    (i : ε*τ/2 ≤ g*x) (j : K=saddleK M ε) :
    M ≤ K*(g*L)*x := by
  have n := r.cost
  have t := r.pos
  have p := zero_lt_one.trans_le l
  have k : 1 ≤ 64*L*τ := by
    field_simp at s
    linarith only [s]
  have w : ε ≤ 128*(g*L)*x := by
    linarith only [mul_le_mul_of_nonneg_left k t.le,mul_le_mul_of_nonneg_left i p.le]
  rw [j,saddleK]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) M)]

theorem saddle_certificate (r : SaddleWall R v q M u P Q τ α ε)
    (e : 1/2 ≤ brushCol R v y) (l : 1 ≤ L) (s : 1/2 ≤ 32/α*L*(α*τ))
    (j : K=saddleK M ε) :
    ∃ w g, P < q.p w ∧ q.p w ≤ u ∧ g=2*P+((M:ℝ)-2)*q.p w-1 ∧ 0 < g ∧
      1 ≤ K*(g*L) ∧ 1/4 ≤ brushCol R v w ∧
      1/2 ≤ K*(g*L)*v.mass (fun x => R (sides x w) ∧ R (sides x y)) ∧
      ∃ x, R (sides x y) ∧ u ≤ brushRow R q x ∧ 1/2 ≤ K*(g*L)*v.p x := by
  obtain ⟨z,d,b⟩ := saddle_missing r e
  obtain ⟨w,f,o,n⟩ := saddle_choose r e d
  let g := 2*P+((M:ℝ)-2)*q.p w-1
  obtain ⟨p,t,k,h⟩ := saddle_reprice r e d b n (g:=g) rfl
  obtain ⟨a,c,x,i,m,v'⟩ := saddle_connected r e d b f o
  have W := saddle_rescale r l s h j
  have b' := (saddle_error r).1
  have b'' := zero_lt_one.trans_le b'
  have hp : 0 < K*(g*L) := pos_of_mul_pos_left (b''.trans_le W) (sub_nonneg.mpr e)
  have A : brushCol R v y ≤ 1 := v.mass_one _
  refine ⟨w,g,p,t,rfl,k,?_,a,?_,x,m,?_,?_⟩
  · linarith only [W,b',hp,mul_le_mul_of_nonneg_left A hp.le]
  · linarith only [W,b',mul_le_mul_of_nonneg_left c hp.le]
  · refine (saddle_pair r f).1.trans ?_
    rw [gauge_pair_mass _ f]
    exact q.mass_le (by rintro _ (rfl|rfl);exact i;exact m)
  apply le_of_mul_le_mul_left _ b''
  linarith only [W,mul_le_mul_of_nonneg_left v' hp.le]

end FormalResearch.Discrete.Paths.Fan
