import FormalResearch.Discrete.FanLaterSwitch

/-!
# The sharp density criterion

At every density outside the closed-price regime, a binary
relation already falsifies the clipped-moment formula. This
criterion is for an exact individual formula, not just a worst case.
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


variable {v y₀ τ : ℝ}


theorem row_binary (hp : 0 < P) (pl : P < 1) (qn : 0 ≤ q) (ql : q ≤ 1) (d : ℕ)
    (e : Paths.density (sides α₀ β₀) binary = P) (b : β₀.p true = P*q) :
    rowValue (sides α₀ β₀) binary P d = min 1 (mixedBranch d P q) := by
  have t : TwoDegrees (sides α₀ β₀) binary (P*q) := by
    intro i _
    cases i
    · right
      change β₀.mass (fun y => false = true ∨ y = true) = P*q
      simpa [Law.mass_single] using b
    · left
      change β₀.mass (fun y => true = true ∨ y = true) = 1
      simp [Law.mass,Law.av_const]
  rw [rowValue,clippedValue,clippedMean,two_average (f:=fun y => min 1 ((y/P)^d)) t,
    universal_rows hp pl ql e t,mul_div_cancel_left₀ _ hp.ne',min_eq_right (pow_le_one₀ qn ql),
    min_eq_left (one_le_pow₀ ((one_le_div hp).mpr pl.le)),mixedBranch]
  congr 1
  ring

theorem bad_binary (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (f : ¬FullMixed J.card P) :
    ∃ α β : Law Bool, Paths.density (sides α β) binary = P ∧
      ¬Atomic D (sides α β) binary (rowValue (sides α β) binary P J.card)⁻¹ := by
  obtain ⟨q,qn,ql,j,m⟩ := later_strict hd hp pl f
  obtain ⟨an,al,k⟩ := share_spec hp pl qn.le ql.le
  let α := coin (universalShare P q) an al
  let β := coin (P*q) (mul_nonneg hp.le qn.le) ((mul_le_of_le_one_right hp.le ql.le).trans pl.le)
  have e : Paths.density (sides α β) binary = P := by
    rw [side_density,coin_density]
    exact k
  refine ⟨α,β,e,?_⟩
  intro t
  obtain ⟨g,b⟩ := single_star_forest r
  have h := (forest_binary_iff g hp pl (show q ∈ Set.Icc (0:ℝ) 1 from ⟨qn.le,ql.le⟩)
    rfl rfl e).mp t
  rw [b,inv_le_inv₀ (orValue_pos _ hp pl qn.le ql.le) (row_value_pos hp e _),
    row_binary hp pl qn.le ql.le _ e rfl,orValue,if_pos hd,orCost,← min_add_add_left] at h
  exact (lt_min j m).not_ge (h.trans ((min_le_right _ _).trans (min_le_left _ _)))

def ExactByRows (D : Pattern 2 I E) (P : ℝ) (d : ℕ) :=
  ∀ (V : Type) [Fintype V] (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop),
    Paths.density p R = P → ∀ C : ℝ, Atomic D p R C ↔ (rowValue p R P d)⁻¹ ≤ C

theorem exact_by_rows_iff (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1) :
    ExactByRows D P J.card ↔ FullMixed J.card P := by
  constructor
  · intro h
    by_contra v
    obtain ⟨α,β,e,t⟩ := bad_binary r hd hp pl v
    exact t ((h Bool _ _ e _).mpr le_rfl)
  · exact fun f _ _ _ _ e _ => clipped_exact r hd hp pl f e

theorem fork_switch (hp : 0 < P) (pl : P < 1) :
    ExactByRows (biclique 1 2) P 2 ↔ 1-P ≤ P^2 := by
  obtain ⟨U,J,r,h,d⟩ := biclique_spec (by decide : 1 ≤ 1) (by decide : 2 ≤ 2)
  obtain ⟨i,rfl⟩ := card_eq_one.mp h
  have t := exact_by_rows_iff r d.ge hp pl
  rw [d] at t
  rw [t,FullMixed]
  let v := (1-P)/P
  have g : 0 < v := div_pos (sub_pos.mpr pl) hp
  have e : 1-P = v*P := (div_mul_cancel₀ _ hp.ne').symm
  have y : (1+v)*P = 1 := by linarith
  change v < 1 ∧ 1 ≤ (1+v)*(1-v^2)^1 ↔ 1-P ≤ P^2
  rw [e,pow_two P,mul_le_mul_iff_left₀ hp,pow_one]
  have j : 1 ≤ (1+v)*(1-v^2) ↔ v ≤ P := by
    rw [← sub_nonneg,show (1+v)*(1-v^2)-1 = v*(1+v)*(P-v) by
      linarith only [congrArg (fun x : ℝ => v*x) y],
      mul_nonneg_iff_of_pos_left (by positivity : 0 < v*(1+v)),sub_nonneg]
  exact ⟨fun z => j.mp z.2,fun z => ⟨z.trans_lt pl,j.mpr z⟩⟩
end FormalResearch.Discrete.Paths.Fan
