import FormalResearch.Discrete.FanSensitivityLog

/-!
# Cost of a single switch on an n by n matrix

Only the two removed entries need to be charged.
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


theorem switch_edited [Nonempty V] (f : OneSwitch R R') :
    Paths.density (fun _ => uniform V) (fun z => R z ∧ ¬R' z) ≤
      2 / (Fintype.card V:ℝ)^2 := by
  obtain ⟨x,x',y,y',_,_,_,_,g,k,_,_,_,_,z⟩ := f
  let μ := uniform (Fin 2 → V)
  let a := sides x y
  let b := sides x' y'
  have u : ∀ t : Fin 2 → V, R t ∧ ¬R' t → t = a ∨ t = b := by
    intro t h
    have e : sides (t 1) (t 0) = t := by funext j; fin_cases j <;> rfl
    have q : hit R (t 0) (t 1) ∧ ¬hit R' (t 0) (t 1) := by simpa only [hit,e] using h
    have i : ¬(t 1 ≠ x ∧ t 1 ≠ x' ∨ t 0 ≠ y ∧ t 0 ≠ y') :=
      fun l => q.2 ((z _ _ l).mp q.1)
    push Not at i
    rcases eq_or_ne (t 1) x with p|p
    · rcases eq_or_ne (t 0) y with r|r
      · exact Or.inl (e.symm.trans (by rw [p,r]))
      have l := q.1
      rw [p,i.2 r] at l
      exact False.elim (g l)
    rcases eq_or_ne (t 0) y with r|r
    · have l := q.1
      rw [i.1 p,r] at l
      exact False.elim (k l)
    exact Or.inr (e.symm.trans (by rw [i.1 p,i.2 r]))
  rw [Paths.density,block_uniform]
  have v : μ.mass (fun t => R t ∧ ¬R' t) ≤ μ.mass (fun t => t=a) + μ.mass (fun t => t=b) := by
    rw [Law.mass,Law.mass,Law.mass,← Law.av_add]
    apply av_support_le
    intro t _
    split
    · rename_i h
      rcases u t h with l|l <;> rw [if_pos l] <;> split_ifs <;> norm_num
    split_ifs <;> norm_num
  rw [Law.mass_single,Law.mass_single] at v
  refine v.trans_eq ?_
  simp [μ,uniform]
  ring

theorem single_switch_upper [Nonempty V] (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density (fun _ => uniform V) R = P) (s : OneSwitch R R') :
    let p := fun _ : Fin 2 => uniform V
    |logTariff d p R - logTariff d p R'| ≤ 2*editRate d P / (Fintype.card V:ℝ)^2 := by
  intro p
  have v := tariff_edit hd hp pl e ((switch_margins s).2.2.symm.trans e)
  have n : 0 ≤ editRate d P :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (retained_spec hd).1.le)
      (Nat.cast_nonneg _)) (by positivity)
  exact (v.trans (mul_le_mul_of_nonneg_left (switch_edited s) n)).trans_eq (by ring)
end FormalResearch.Discrete.Paths.Fan
