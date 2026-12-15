import FormalResearch.Discrete.FanBadge

/-!
# The tagged finite target

Away from the two exceptional events, the common volume is
exactly the ordinary permission probability raised to the row size.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {m : ℕ} [NeZero m]

theorem mark_density (m : ℕ) [NeZero m] (q b : Law Bool) :
    Paths.density (markPrior m q b) markAllows = q.p true + q.p false*b.p true := by
  rw [← column_mean]
  change (permissions m b).av (fun y => (marked m q).mass
    (fun x => markAllows (sides x y))) = _
  rw [mass_flip _ _ (fun y x => markAllows (sides x y)),marked,Law.av_map,Law.independent_av]
  conv_rhs => rw [← (printLaw m).av_const (q.p true + q.p false*b.p true)]
  apply Law.av_congr
  intro x _
  have g : (permissions m b).mass (fun y => markAllows (sides (x,false,fun _ => false) y)) =
      b.p true := by
    rw [permissions,Law.mass_map]
    simp only [markAllows,flagged,sides,one_ne_zero,↓reduceIte,Bool.false_eq_true,false_or]
    rw [iid_slot b x.1 (fun t => t = true),Law.mass_single]
  have h : (permissions m b).mass (fun y => markAllows (sides (x,true,fun _ => false) y)) =
      1 := by simp [markAllows,sides,flagged,Law.mass,Law.av_const]
  rw [Law.av,Fintype.sum_bool,h,g,mul_one]

omit [Fintype I] in
theorem mark_volume (q b : Law Bool) (U : Finset I) (x : I → Badge m)
    (hx : ¬(letterRepeat U x ∨ occurs U flagged x)) :
    volume (markPrior m q b) markAllows U x = b.p true ^ U.card := by
  let f (i : I) := (x i).1.1
  have g : Set.InjOn f (↑U : Set I) := by
    intro i hi j hj eq
    by_contra v
    exact hx (Or.inl ⟨(⟨i,hi⟩,⟨j,hj⟩),v,eq⟩)
  have no (i : I) (h : i ∈ U) : ¬flagged (x i) := fun t => hx (Or.inr ⟨⟨i,h⟩,t⟩)
  change (permissions m b).mass (common markAllows U x) = _
  rw [permissions,Law.mass_map]
  have eq : (fun y : Letter m → Bool => common markAllows U x ((0,∅),false,y)) =
      (fun y => ∀ z ∈ U.image f, y z = true) := by
    funext y
    simp only [common,hit,markAllows,sides,one_ne_zero,↓reduceIte,forall_mem_image]
    exact propext (forall_congr' (fun i => forall_congr' (fun hi => or_iff_right (no i hi))))
  rw [eq,iid,slice_mass b _ (fun _ => true),prod_const,card_image_of_injOn g]

end FormalResearch.Discrete.Paths.Fan
