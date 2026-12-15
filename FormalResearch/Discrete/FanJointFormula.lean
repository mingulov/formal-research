import FormalResearch.Discrete.FanJointSupport

/-!
# Exact occupation of every binary row offer

For two letters the joint center/leaf bill is always exact. The two
cases have different reasons: the rejection law if a row is full,
and the two dedicated columns after relabeling otherwise.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}

theorem joint_weight (t : Fintype.card V ≤ 2) (l : i ≠ j) (p : Fin 2 → Law V) :
    (p 1).p i + (p 1).p j = 1 :=
  (joint_sum t l _).symm.trans (p 1).total

theorem joint_mean (t : Fintype.card V ≤ 2) (l : i ≠ j) (e : Paths.density p R = P) :
    (p 1).p i * rowMass p R i + (p 1).p j * rowMass p R j = P := by
  rw [← joint_sum t l (fun v => (p 1).p v * rowMass p R v)]
  exact (row_mean p R).trans e

theorem joint_identity (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : Fintype.card V ≤ 2) (l : i ≠ j)
    (b : ∀ y, hit R y j ↔ ¬ hit R y i) :
    starMass d p R = min 1 (∑ v, tagBill p R P d v) := by
  let f := jointMap R i
  let w (a : Fin 2) := (p a).map (f a)
  have r : R = fun z => duoEquality (act f z) := joint_complement t l b
  have y : Paths.density w duoEquality = P := (coarse_density p f duoEquality).symm.trans
    ((congrArg (Paths.density p) r.symm).trans e)
  have g : Dedicated w duoEquality P := by
    refine ⟨fun _ => rfl,?_⟩
    intro v
    rw [tagRatio,duo_rows,mul_comm]
    exact (le_div_iff₀ hp).mp (min_le_right _ _)
  have m : starMass d p R = starMass d w duoEquality := by
    rw [r,starMass]
    exact clone_retention p f duoEquality (hp.trans_eq y.symm)
  have z (v : V) : rowMass p R v = rowMass w duoEquality (f 1 v) := by
    rw [r]
    exact cloned_row p f duoEquality v
  have a : (w 1).p true = (p 1).p i := by
    rw [← Law.mass_single]
    change ((p 1).map (fun x => decide (x=i))).mass (fun v => v = true) = _
    rw [Law.mass_map]
    simp [Law.mass_single]
  have c : (w 1).p false = (p 1).p j := by
    have u := (w 1).total
    rw [Fintype.sum_bool,a] at u
    linarith only [u,joint_weight t l p]
  rw [m,bill_exact hd hp pl y g,Fintype.sum_bool,joint_sum t l]
  simp only [tagBill,tagWeight,tagRatio,z i,z j,a,c,show f 1 i = true by simp [f,jointMap,sides],
    show f 1 j = false by simp [f,jointMap,sides,l.symm]]

theorem joint_full (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (t : Fintype.card V ≤ 2) (l : i ≠ j)
    (n : rowMass p R i < P) (b : rowMass p R j = 1) :
    starMass d p R = min 1 (∑ v, tagBill p R P d v) := by
  let q := rowMass p R i/P
  have z : 0 ≤ q := div_nonneg (Law.mass_nonneg _ _) hp.le
  have g : q < 1 := (div_lt_one hp).mpr n
  have v : P*q = rowMass p R i := mul_div_cancel₀ _ hp.ne'
  have r : universalShare P q = (p 1).p j := by
    rw [universalShare,v,div_eq_iff (sub_pos.mpr (n.trans pl)).ne']
    have a := joint_mean t l e
    rw [b] at a
    linarith only [a,congrArg (fun x : ℝ => x*rowMass p R i) (joint_weight t l p)]
  have w (u : V) (ne : u ≠ i) : P ≤ rowMass p R u := by
    rw [(joint_cases t l u).resolve_left ne,b]
    exact pl.le
  refine le_antisymm (le_min (star_copy_value hd hp pl e).2.1 (bill_upper hd hp pl e)) ?_
  refine le_trans ?_ (duo_floor hd hp pl e w)
  rw [joint_sum t l,orValue,if_pos hd,show tagRatio p R P i = q from min_eq_right g.le,
    orCost,r,show 1-(p 1).p j = (p 1).p i by linarith only [joint_weight t l p],
    show min (q^d) ((p 1).p i / P*q^d) = tagWeight p P i*q^d by
      rw [tagWeight,min_mul_of_nonneg _ _ (pow_nonneg z _),one_mul]]
  rw [tagBill,tagBill,show tagRatio p R P i = q from min_eq_right g.le,
    show tagRatio p R P j = 1 from min_eq_left ((one_le_div hp).mpr (w _ l.symm)),
    one_pow,mul_one,add_comm]
  exact min_le_min le_rfl (add_le_add_left (min_le_right _ _) _)

end FormalResearch.Discrete.Paths.Fan
