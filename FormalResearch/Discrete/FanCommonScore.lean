import FormalResearch.Discrete.FanRejectionPair

/-!
# Reweighting earlier letters by rejection

The same reference distribution works for every component of a
star forest, including isolated vertices and stars of degree one.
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


def refusal (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (i : V) :=
  1 - (p 0).mass (fun y => hit R y i)

def rowPoint (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) (i : V) :=
  min 1 ((p 0).mass (fun y => hit R y i)/P)

def rejected (pl : P < 1) (e : Paths.density p R = P) : Law V :=
  ⟨fun i => (p 1).p i * (refusal p R i/(1-P)),fun i => mul_nonneg ((p 1).nn i)
    (div_nonneg (sub_nonneg.mpr (Law.mass_one _ _)) (sub_pos.mpr pl).le),by
    simp only [← mul_div_assoc,← sum_div]
    change (p 1).av (refusal p R) / (1-P) = 1
    unfold refusal
    rw [Law.av_sub,Law.av_const,row_mean,e,div_self (sub_pos.mpr pl).ne']⟩

def rowFloor (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) (d : ℕ) :=
  (p 1).av (fun i => rejectScore d P ((p 0).mass (fun y => hit R y i)))

theorem rowPoint_mem (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (hp : 0 < P) (i : V) : rowPoint p R P i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (Law.mass_nonneg _ _) hp.le),min_le_left _ _⟩

theorem floor_rejected (pl : P < 1) (e : Paths.density p R = P) (d : ℕ) :
    rowFloor p R P d = (rejected pl e).av (fun i => orValue d P (rowPoint p R P i)) := by
  simp only [rowFloor,Law.av,rejected,refusal,rowPoint,rejectScore,mul_assoc]

theorem av_all_pos (w : Law V) {f : V → ℝ} (h : ∀ i, 0 < f i) : 0 < w.av f := by
  obtain ⟨i,hi⟩ := w.exists_pos
  exact (mul_pos hi (h i)).trans_le
    (single_le_sum (f:=fun i => w.p i * f i) (fun j _ => mul_nonneg (w.nn j) (h j).le) (mem_univ i))

theorem floor_pos (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P) (d : ℕ) :
    0 < rowFloor p R P d := by
  rw [floor_rejected pl e]
  apply av_all_pos
  intro i
  have g := rowPoint_mem p R hp i
  exact orValue_pos d hp pl g.1 g.2

theorem floor_small (pl : P < 1) (e : Paths.density p R = P) (hd : ¬2 ≤ d) :
    rowFloor p R P d = 1 := by
  rw [floor_rejected pl e]
  simp [orValue,hd,Law.av_const]

theorem star_rejected (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) : Atomic D p R (rowFloor p R P J.card)⁻¹ :=
  star_prepaid r hp pl (floor_pos hp pl e _) e
    (rejection_prepaid hd hp pl (p 1) ((row_mean p R).trans e))
end FormalResearch.Discrete.Paths.Fan
