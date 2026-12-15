import FormalResearch.Discrete.FanShapeRoot

/-!
# A sharp density threshold depending only on the largest degree

For maximum branching degree d the switch density lies strictly
between (d−1)/d and d/(d+1). The contact point itself is included.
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


theorem unique_overlap_root (hd : 2 ≤ d) :
    ∃! v : ℝ, 0 < v ∧ v < 1 ∧ overlapProfile d v = 1 := by
  have t : (2:ℝ) ≤ d := by exact_mod_cast hd
  have k : (0:ℝ) < d := by linarith
  have n : (0:ℝ) < 1/d := by positivity
  have b : (1:ℝ)/d < 1 := (div_lt_one k).mpr (by linarith)
  have f : overlapProfile d 1 = 0 := by
    simp [overlapProfile,zero_pow (by omega : d-1 ≠ 0)]
  have c : Continuous (overlapProfile d) := by unfold overlapProfile; fun_prop
  obtain ⟨x,⟨a,l⟩,e⟩ := intermediate_value_Icc' b.le c.continuousOn
    (show (1:ℝ) ∈ Set.Icc (overlapProfile d 1) (overlapProfile d (1/d))
      from ⟨by rw [f]; norm_num,(overlap_low hd).le⟩)
  have u := n.trans_le a
  have j := l.lt_of_ne (by rintro rfl; linarith)
  refine ⟨x,⟨u,j,e⟩,?_⟩
  rintro y ⟨yp,yl,z⟩
  rcases lt_trichotomy y x with h|h|h
  · exact (z.not_gt (overlap_strict hd u j e.ge yp h)).elim
  · exact h
  · exact (e.not_gt (overlap_strict hd yp yl z.ge u h)).elim

theorem overlap_threshold (hd : 2 ≤ d) {v : ℝ} (vp : 0 < v) (vl : v < 1)
    (e : overlapProfile d v = 1) :
    (d-1:ℝ)/d < 1/(1+v) ∧ 1/(1+v) < (d:ℝ)/(d+1) ∧
    ∀ P : ℝ, 0 < P → P < 1 → (FullMixed d P ↔ 1/(1+v) ≤ P) := by
  have t : (2:ℝ) ≤ d := by exact_mod_cast hd
  have k : (0:ℝ) < d := by linarith
  have s : 1/(d:ℝ) < v := by
    by_contra! h
    rcases h.eq_or_lt with q|q
    · rw [q] at e
      exact e.not_gt (overlap_low hd)
    exact e.not_gt (overlap_strict hd (by positivity) ((div_lt_one k).mpr (by linarith)) (overlap_low hd).le vp q)
  refine ⟨(div_lt_div_iff₀ k (by positivity)).mpr ?_,
    (div_lt_div_iff₀ (by positivity) (by positivity)).mpr ?_,?_⟩
  · linarith only [overlap_high hd vp vl e.ge]
  · linarith only [(div_lt_iff₀ k).mp s]
  intro P hp pl
  rw [div_le_iff₀ (by positivity : 0 < 1+v)]
  have a : 0 < (1-P)/P := div_pos (sub_pos.mpr pl) hp
  constructor
  · rintro ⟨b,h⟩
    by_contra! u
    exact e.not_gt (overlap_strict hd a b h vp ((lt_div_iff₀ hp).mpr (by linarith)))
  intro u
  have b : (1-P)/P ≤ v := (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨b.trans_lt vl,?_⟩
  change 1 ≤ overlapProfile d ((1-P)/P)
  rcases b.eq_or_lt with z|z
  · rw [z,e]
  exact (overlap_strict hd vp vl e.ge a z).le
end FormalResearch.Discrete.Paths.Fan
