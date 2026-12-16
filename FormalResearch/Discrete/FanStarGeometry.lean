import FormalResearch.Discrete.FanMixedMinimum

/-!
# A mixed cover depends only on row degrees

The upper bound uses a disjoint choice: charge the center on
high rows, or charge the full event on each remaining row.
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


def rowMass (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (i : V) :=
  (p 0).mass fun y => hit R y i

def TwoDegrees (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (b : ℝ) :=
  ∀ i, 0 < (p 1).p i → rowMass p R i = 1 ∨ rowMass p R i = b

theorem iid_slot_average (w : Law V) (i : I) (f : V → ℝ) :
    (iid I w).av (fun x => f (x i)) = w.av f := by
  rw [← Law.av_map (iid I w) (fun x => x i)]
  have t (v : V) : ((iid I w).map (fun x => x i)).p v = w.p v := by
    rw [← Law.mass_single,Law.mass_map]
    have e : (fun x : I → V => x i = v) = onSet {i} (fun _ => v) := by
      funext x; simp [onSet]
    rw [e,iid,onSet_prob,prod_singleton]
  simp only [Law.av,t]

theorem row_cover (r : Rectangle D {i} J) (e : Paths.density p R = P)
    (h : Atomic D p R C) :
    P * P^J.card ≤ C * (p 1).av (fun v =>
      min (P^J.card) (rowMass p R v ^ J.card)) := by
  have g : Fan.Repeats D {i} J := fun j k => (r.2.2 j).trans (if_pos k)
  have f (x : I → V) : volume p R {i} x = rowMass p R (x i) := by
    unfold volume rowMass
    congr 1
    funext y
    simp [common]
  have z := mixed_test g r.2.1 h
  simp only [e,card_singleton,pow_one,f] at z
  rw [← iid_slot_average (p 1) i]
  exact z

def universalRows (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :=
  (p 1).mass fun v => rowMass p R v = 1

theorem two_average {f : ℝ → ℝ} (t : TwoDegrees p R b) :
    (p 1).av (fun v => f (rowMass p R v)) =
      universalRows p R*f 1 + (1-universalRows p R)*f b := by
  let g (i : V) := if rowMass p R i = 1 then (1:ℝ) else 0
  have k : (p 1).av (fun v => f (rowMass p R v)) =
      (p 1).av (fun v => f b + (f 1 - f b)*g v) := by
    apply Law.av_congr
    intro i hi
    unfold g
    split
    next v => rw [v]; ring
    next v => rw [(t i hi).resolve_left v]; ring
  rw [k,Law.av_add,Law.av_const,Law.av_scale]
  change f b + (f 1-f b)*universalRows p R = _
  ring

theorem universal_rows (hp : 0 < P) (pl : P < 1) (ul : u ≤ 1)
    (e : Paths.density p R = P) (t : TwoDegrees p R (P*u)) :
    universalRows p R = universalShare P u := by
  have h := two_average (f:=id) t
  change (p 1).av (rowMass p R) = universalRows p R*1 + (1-universalRows p R)*(P*u) at h
  have v : (p 1).av (rowMass p R) = P := (row_mean p R).trans e
  have n := (share_factors hp pl ul).1
  apply (eq_div_iff n.ne').mpr
  linarith only [v,h]
end FormalResearch.Discrete.Paths.Fan
