import FormalResearch.Discrete.FanTailDefect

/-!
# An overlap-free equality criterion

Exactly one universal row and one missing entry on every
other row. No condition on the overlaps of those entries.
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

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}



def widthRows [Nonempty V] (R : (Fin 2 → V) → Prop) :=
  ∃ v, ∀ i, rowMass (uniformPair V) R i =
    if i=v then 1 else 1 - 1/(Fintype.card V:ℝ)

theorem width_row_average [Nonempty V] (v : V) :
    (uniform V).av (fun i => if i=v then (1:ℝ) else 1-1/Fintype.card V) =
      widthP (Fintype.card V) := by
  let n := (Fintype.card V:ℝ)
  let f (i : V) := if i=v then (1:ℝ) else 1-1/n
  let g (i : V) := if i=v then (1:ℝ) else 0
  have b : f = fun i => 1-1/n+(1/n)*g i := by
    funext i; by_cases t : i=v <;> simp [f,g,t]
  have z : (uniform V).av g = 1/n := by
    change (uniform V).mass (fun i => i=v) = 1/n
    rw [Law.mass_single,one_div]; rfl
  change (uniform V).av f = widthP n
  rw [b,Law.av_add,Law.av_const,Law.av_scale,z,widthP,widthTop]
  have p : 0 < n := by unfold n; positivity
  field_simp
  ring

theorem width_regular_iff [Nontrivial V] :
    widthRegular (uniformPair V) R (Fintype.card V) ↔ widthRows R := by
  let n := (Fintype.card V:ℝ)
  let p := uniformPair V
  have h : 1 < n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have pos := zero_lt_one.trans h
  obtain ⟨a,b,c,_⟩ := width_pp h
  have l : 1-1/n < widthP n := by
    have q := (width_range h.le).2.1
    rw [← (width_parameters h).2.2]
    exact mul_lt_of_lt_one_right (a.trans b) q
  constructor
  · rintro ⟨e,w⟩
    have g : Fintype.card {i // widthP n ≤ rowMass p R i} = 1 := by
      apply (Nat.cast_injective (R:=ℝ))
      rw [Nat.cast_one,← surviving_count,w,mul_div_cancel₀ _ pos.ne']
    obtain ⟨⟨v,u⟩,j⟩ := Fintype.card_eq_one_iff.mp g
    refine ⟨v,?_⟩
    let f (i : V) := if i=v then (1:ℝ) else 1-1/n
    have t (i : V) : rowMass p R i ≤ f i := by
      unfold f
      split
      · exact Law.mass_one _ _
      next ne =>
        have k : rowMass p R i < widthP n := lt_of_not_ge
          (fun y => ne (congrArg Subtype.val (j ⟨i,y⟩)))
        exact (width_low (a.trans b) c e i k).1.trans_eq (by unfold n; field_simp)
    have m : (uniform V).av (rowMass p R) = (uniform V).av f :=
      ((row_mean p R).trans e).trans (width_row_average v).symm
    have y := (sum_eq_sum_iff_of_le (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (t i) ((uniform V).nn i))).mp m
    intro i
    exact mul_left_cancel₀ (show (uniform V).p i ≠ 0 by change n⁻¹ ≠ 0; positivity)
      (y i (mem_univ i))
  rintro ⟨v,t⟩
  refine ⟨(row_mean p R).symm.trans ?_,?_⟩
  · exact ((uniform V).av_congr fun i _ => t i).trans (width_row_average v)
  rw [surviving_event]
  have g : (fun i => widthP n ≤ rowMass (uniformPair V) R i) = (fun i => i=v) := by
    funext i
    rw [t]
    by_cases q : i=v <;> simp [q,c.le]
    simpa [n] using l
  rw [g,Law.mass_single,one_div]
  rfl
end FormalResearch.Discrete.Paths.Fan
