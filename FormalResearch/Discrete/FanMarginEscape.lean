import FormalResearch.Discrete.FanMarginAligned

/-!
# Escape-only low-row payments

Retain the product law on one low row except for the common
word set. This leaves its full mixed guarantee on the complement
without spending any capacity on a complete common word.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}


def escapeWeight (d : ℕ) (P q u : ℝ) :=
  q^d - ((P*q-u)/P)^d

theorem escape_pos (hd : 2 ≤ d) (hp : 0 < P) (s : SlotRoom (P*q) u) :
    0 < escapeWeight d P q u := by
  obtain ⟨un,l,_⟩ := s
  apply sub_pos.mpr
  exact pow_lt_pow_left₀ ((div_lt_iff₀ hp).mpr (by linarith))
    (div_nonneg (by linarith) hp.le) (by omega)

theorem escape_identity (hp : 0 < P) (qn : 0 < q)
    (b : β.mass H = P*q) (t : β.mass (fun y => H y ∧ F y) = P*q-u) (J : Finset I) :
    escapeWeight J.card P q u =
      q^J.card * (iid I (restrictLaw β H)).mass (fun x => ¬acceptsPin F J x) := by
  have n : 0 < β.mass H := b.symm ▸ mul_pos hp qn
  have h := (restrict_mass β n F).trans t
  rw [b] at h
  rw [escapeWeight,mass_compl,accepts_iid,mul_sub,mul_one,← mul_pow]
  have z : (P*q-u)/P = q*(restrictLaw β H).mass F := by
    rw [div_eq_iff hp.ne']
    linarith only [h]
  rw [z]

def EscapePlan (β : Law V) (J : Finset I) (H F : V → Prop) (P q u : ℝ)
    (ν : Law (I → V)) :=
  GoodRow J H ν ∧
  (∀ S ⊆ J, ∀ x, escapeWeight J.card P q u * leafCost P ν S x ≤ leafPrior β S x) ∧
  ∀ x, acceptsPin F J x → leafCost P ν J x = 0

theorem escape_plan (hd : 2 ≤ J.card) (hp : 0 < P) (qn : 0 < q) (ql : q ≤ 1)
    (s : SlotRoom (P*q) u) (b : β.mass H = P*q)
    (t : β.mass (fun y => H y ∧ F y) = P*q-u) :
    ∃ ν, EscapePlan β J H F P q u ν := by
  let μ := iid I (restrictLaw β H)
  let A (x : I → V) := ¬acceptsPin F J x
  have w := escape_identity hp qn b t J
  have a : 0 < μ.mass A :=
    pos_of_mul_pos_right (w ▸ escape_pos hd hp s) (pow_nonneg qn.le _)
  have n : 0 < β.mass H := b.symm ▸ mul_pos hp qn
  refine ⟨restrictLaw μ A,?_,?_,?_⟩
  · intro x hx j _
    exact ((restrict_pos n (x j)).mp (block_support ((restrict_pos a x).mp hx).1 j)).2
  · intro S hs x
    have e := low_charge hp n (card_le_card hs) x
    rw [b,mul_div_cancel_left₀ _ hp.ne'] at e
    refine le_trans ?_ (e.trans
      (mul_le_of_le_one_left (leaf_nonneg _ _ _) (pow_le_one₀ qn.le ql)))
    rw [w,leafCost,leafCost,mul_assoc,mul_left_comm (μ.mass A),restrict_mass μ a]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (μ.mass_le (fun _ z => z.2)) (pow_nonneg hp.le _)) (pow_nonneg qn.le _)
  intro x hx
  have z : μ.mass (fun y => A y ∧ onSet J x y) = 0 := by
    rw [Law.mass]
    conv_rhs => rw [← μ.av_const 0]
    apply Law.av_congr
    intro y _
    exact if_neg (fun l => l.1 (fun j hj => by rw [l.2 j hj]; exact hx j hj))
  rw [← restrict_mass μ a] at z
  rw [leafCost,(mul_eq_zero.mp z).resolve_left a.ne',mul_zero]
end FormalResearch.Discrete.Paths.Fan
