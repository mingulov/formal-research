import FormalResearch.Discrete.FanRungBound

/-!
# The one-hole family can lose even on seven letters

Budget 56/55. A rectangle of five columns plus a single cell at
55→56 strictly beats every one-hole row profile at every allowed
degree pair. The comparisons are exact rational inequalities.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}
variable {e j : ℕ}
variable {t r : ℕ}

theorem rung_seven_long (g : 3 ≤ h) (b : 55*h ≤ D) :
    widthBound 7 D / widthBound 7 (D+h) < 1243/1225 := by
  have f : 2 * widthQ 7 ^ 55 ≤ 1 := by norm_num [widthQ]
  have t := rung_long (by norm_num : (2:ℝ) ≤ 7) b f (by decide : 1 ≤ 3) g
  have v : (3:ℝ)*((7-1)*widthQ 7^(55*3))*(1-widthQ 7) < 1243/1225-1 := by
    norm_num [widthQ]
  exact (sub_lt_sub_iff_right (1:ℝ)).mp (t.trans_lt v)

theorem rung_seven_bound (g : D < K) (s : 55*K ≤ 56*D) :
    widthBound 7 D / widthBound 7 K < 1243/1225 := by
  obtain ⟨h,rfl⟩ : ∃ h, K=D+h := ⟨K-D,by omega⟩
  have b : 55*h ≤ D := by omega
  rcases (show h=1 ∨ h=2 ∨ 3 ≤ h by omega) with r|r|r
  · subst h
    exact ((rung_bound (by norm_num : (2:ℝ) ≤ 7) D 1).trans
      (rung_order (by norm_num) b 1)).trans_lt (by norm_num [rungRatio,widthQ])
  · subst h
    exact ((rung_bound (by norm_num : (2:ℝ) ≤ 7) D 2).trans
      (rung_order (by norm_num) b 2)).trans_lt (by norm_num [rungRatio,widthQ])
  exact rung_seven_long r b

theorem rung_seven (V : Type) [Fintype V] [Nontrivial V] (n : Fintype.card V = 7) :
    let x := sliceValue 7 5 55 / sliceValue 7 5 56
    x ∈ coneResponses V 55 56 ∧ 1243/1225 < x ∧
    ∀ (R : (Fin 2 → V) → Prop) (D K : ℕ), 2 ≤ D → D < K → 55*K ≤ 56*D →
      widthRows R → starContrast (uniformPair V) R D K < 1243/1225 := by
  intro x
  have f := slice_feasible V (by decide : 0 < 5) (by omega)
    (by decide : 55 < 56) (by norm_num [sliceGrid] : sliceGrid 55 56 55) (by decide)
  rw [n] at f
  refine ⟨?_,?_,?_⟩
  · norm_num only [Nat.cast_ofNat] at f
    exact f
  · norm_num [x,sliceValue,sliceBase,sliceQ,min_def]
  intro R D K p q g w
  have v : 1 < (Fintype.card V:ℝ) := by rw [n]; norm_num
  rw [regular_contrast v (width_regular_iff.mpr w) p (p.trans q.le),n,Nat.cast_ofNat]
  exact rung_seven_bound q g

theorem rung_seven_excludes [Nontrivial V] (n : Fintype.card V = 7)
    (p : 2 ≤ D) (q : D < K) (g : 55*K ≤ 56*D)
    (f : starContrast (uniformPair V) R D K = conePeak V 55 56) : ¬widthRows R := by
  obtain ⟨a,b,c⟩ := rung_seven V n
  intro w
  have z := c R D K p q g w
  rw [f] at z
  exact (b.trans_le ((cone_attained V (by decide : 2 ≤ 55) (by decide : 55 < 56)).2 a)).not_ge z.le

end FormalResearch.Discrete.Paths.Fan
