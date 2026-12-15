import FormalResearch.Discrete.FanPartition

/-!
# A second contact equation for mixed pins

The affine supporting line for the full mixed-pin price differs
from the clipping profile's contact line: its right side is p,
not one. No density regime is required for this calculation.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


def MixedContact (d : ℕ) (P u : ℝ) := 0 < u ∧ u < 1 ∧ touch d P u = P

def mixedGap (d : ℕ) (P u : ℝ) := ((d:ℝ)-1)*((1-P)/P)*u^d
def mixedBranch (d : ℕ) (P q : ℝ) :=
  universalShare P q/P + (1-universalShare P q)/P*q^d
def laterBranch (d : ℕ) (P q : ℝ) := universalShare P q/P + q^d

theorem mixed_contact (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    ∃! u, MixedContact d P u := by
  have g : Continuous (touch d P) := by unfold touch; fun_prop
  have l : touch d P 0 < P := by
    simp [touch,zero_pow (by omega : d-1 ≠ 0),zero_pow (by omega : d ≠ 0),hp]
  have r : P < touch d P 1 := by
    have q := mul_pos (by positivity : (0:ℝ) < d) (sub_pos.mpr pl)
    unfold touch
    rw [one_pow,one_pow]
    linarith
  obtain ⟨u,i,t⟩ := intermediate_value_Ioo zero_le_one g.continuousOn ⟨l,r⟩
  refine ⟨u,⟨i.1,i.2,t⟩,?_⟩
  rintro v ⟨h,k,b⟩
  rcases lt_trichotomy v u with x|x|x
  · have m := contact_strict hd pl h x i.2
    rw [t,b] at m
    exact (lt_irrefl _ m).elim
  · exact x
  · have m := contact_strict hd pl i.1 x k
    rw [t,b] at m
    exact (lt_irrefl _ m).elim

theorem power_separation (hd : 2 ≤ d) (un : 0 ≤ u) (qn : 0 ≤ q) :
    ((d:ℝ)-1)*u^(d-2)*(q-u)^2 ≤
      q^d-u^d-d*u^(d-1)*(q-u) := by
  have t := mul_le_mul_of_nonneg_left (tangent un qn (d-1)) qn
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,show d-1-1=d-2 by omega] at t
  have v : d-1=d-2+1 := by omega
  have m : d=d-2+1+1 := by omega
  rw [v,pow_succ,pow_succ] at t
  conv_rhs => rw [v,pow_succ,show q^d = q^(d-2)*q*q by
    rw [← pow_succ,← pow_succ,← m],show u^d = u^(d-2)*u*u by
    rw [← pow_succ,← pow_succ,← m]]
  linarith only [t]

theorem share_factors (hp : 0 < P) (pl : P < 1) (ql : q ≤ 1) :
    0 < 1-P*q ∧ universalShare P q/P*(1-P*q) = 1-q ∧
    (1-universalShare P q)*(1-P*q) = 1-P := by
  have n := sub_pos.mpr ((mul_le_of_le_one_right hp.le ql).trans_lt pl)
  refine ⟨n,?_,?_⟩ <;> unfold universalShare <;> field_simp
  ring

theorem mixed_line (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (t : MixedContact d P u) (ql : q ≤ 1) :
    (mixedBranch d P q-(1-mixedGap d P u))*(1-P*q) =
      (1-P)/P * (q^d-u^d-d*u^(d-1)*(q-u)) := by
  obtain ⟨_,f,g⟩ := share_factors hp pl ql
  have c := t.2.2
  unfold touch at c
  have h : d*u^(d-1)*u = d*u^d := by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have l : (1-P)/P*P = 1-P := div_mul_cancel₀ _ hp.ne'
  unfold mixedBranch mixedGap
  have k := congrArg (fun x : ℝ => x*(q^d/P)) g
  have j := congrArg (fun x : ℝ => (1-P)/P*q*x) c
  have y := congrArg (fun x : ℝ => (1-P)/P*x) h
  have a := congrArg (fun x : ℝ => x*q) l
  simp only [div_eq_mul_inv] at f k j y a ⊢
  linarith only [f,k,j,y,a]
end FormalResearch.Discrete.Paths.Fan
