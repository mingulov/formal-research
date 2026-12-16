import FormalResearch.Discrete.FanResponseSelect

/-!
# No fewer linear measurements can distinguish all scores

Eliminate a coordinate and one measurement together.
This lower bound concerns arbitrary real scores, not a
finite set of possible integer profiles.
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


variable {F₀ : (X → ℝ) → Prop} {V₀ : Finset X} {Q₀ : Finset (X → ℝ)}
variable {u₀ v₀ w₀ f₀ : X → ℝ} {a₀ b₀ : ℝ}


theorem separator_reduce {i : X} (z : i ∉ V₀)
    (h : Separates (insert i V₀) Q₀) (e : f₀ i ≠ 0) :
    Separates V₀ ((Q₀.erase f₀).image (fun r => r - (r i / f₀ i) • f₀)) := by
  intro v g l
  let c := readout v f₀ / f₀ i
  have t : v - c • axis i = 0 := by
    apply h
    · intro j u
      simp only [mem_insert,not_or] at u
      simp [axis,u.1,g j u.2]
    intro r w
    rw [readout_sub,readout_smul,readout_axis]
    by_cases b : r = f₀
    · rw [b,show c = readout v f₀ / f₀ i from rfl,div_mul_cancel₀ _ e,sub_self]
    have k := l _ (mem_image_of_mem _ (mem_erase.mpr ⟨b,w⟩))
    rw [readout_comm,readout_sub,readout_smul,readout_comm r v,readout_comm f₀ v] at k
    unfold c
    rw [← k]
    ring
  have a := congrFun (sub_eq_zero.mp t) i
  simp [axis,g i z] at a
  exact (sub_eq_zero.mp t).trans (by rw [← a,zero_smul])

theorem separator_size (S : Finset X) (T : Finset (X → ℝ)) (h : Separates S T) :
    S.card ≤ T.card := by
  induction S using Finset.induction_on generalizing T with
  | empty => simp
  | insert i S z ih =>
    have p : ∃ r ∈ T, r i ≠ 0 := by
      by_contra! e
      have t : OnCoords (insert i S) (axis i) := by
        intro j u
        exact if_neg (fun r => u (mem_insert.mpr (Or.inl r)))
      have k := congrFun (h _ t (fun r v => by rw [readout_axis,e r v])) i
      simp [axis] at k
    obtain ⟨r,j,p⟩ := p
    have u := (ih _ (separator_reduce z h p)).trans card_image_le
    rw [card_insert_of_notMem z,← card_erase_add_one j]
    omega

theorem stable_minimal (T : Finset (X → ℝ)) (h : ∀ v, scoreSize v ≤ L * measurements T v) :
    Fintype.card X ≤ T.card := by
  rw [← card_univ]
  apply separator_size
  intro v _ l
  have t : measurements T v = 0 := sum_eq_zero fun r e => by rw [l r e,abs_zero]
  have z := h v
  rw [t,mul_zero] at z
  exact funext fun i => abs_nonpos_iff.mp ((scoreSize_single v i).trans z)
end FormalResearch.Discrete.Paths.Fan
