import FormalResearch.Discrete.StarGuard

/-!
# A polynomial-scale finite witness inequality

All layouts have been counted before a deterministic host is chosen.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}

variable (f : Frame k d e) (J C : Type) [Fintype J] [AddCommGroup J] [Fintype C] [AddCommGroup C]

theorem guard_average (hr : r = k+3) {p : Law Trice} (hp : Tuned m p) (q : ℕ)
    (ids : (r:ℝ)*(m+2)*(m+2)*((9:ℝ)^(r-1))^q ≤ Fintype.card J*(clockFactor^d)^q) :
    (trials f q J p).av (fun T => cycleD r m (shade T C)) ≤
      2*(clockFactor^d / 9^(r*(m+2)))^q *
        ((Fintype.card C:ℝ)^r / (Fintype.card C:ℝ)^(r*(m+2))) := by
  let c := 2*(clockFactor^d / 9^(r*(m+2)))^q
  let b := uniform (Layout (m+2) r J)
  let a := trials f q J p
  let u := uniform (Layout (m+2) r C)
  have hc : 0 ≤ c := by unfold c; have := clockFactor_pos; positivity
  have cmp (z : Layout (m+2) r C) :
      a.av (fun T => b.av (tonedRate T z)) ≤ c*(if Static z then 1 else 0) := by
    by_cases h : Static z
    · rw [if_pos h,mul_one]
      refine le_trans ?_ (guarded_layout f J hr (assign k z) hp q ids)
      exact a.av_le fun T => b.av_le fun x => (toned_le hr T z x).trans_eq (if_pos h)
    rw [if_neg h,mul_zero]
    exact a.av_bound fun T => b.av_bound fun x => (toned_le hr T z x).trans_eq (if_neg h)
  simp_rw [toned_eq hr]
  rw [Law.av_comm _ _ (fun T z => b.av (tonedRate T z))]
  refine (u.av_le cmp).trans ?_
  rw [Law.av_scale]
  exact mul_le_mul_of_nonneg_left (static_mass m r C) hc

include f in
theorem finite_shade (hr : r = k+3) (m q : ℕ)
    (ids : (r:ℝ)*(m+2)*(m+2)*((9:ℝ)^(r-1))^q ≤ Fintype.card J*(clockFactor^d)^q) :
    ∃ G : Finset (Finset (Dyed C J q)), (∀ S ∈ G, S.card = r) ∧
      (1-(r:ℝ)*r/Fintype.card C)/(Fintype.card C * (9:ℝ)^q) ≤ edgeD r G ∧
      cycleD r m G ≤ 2*(Fintype.card C:ℝ)^r*(clockFactor^d)^q /
        (Fintype.card C*(9:ℝ)^q)^(r*(m+2)) := by
  obtain ⟨p,hp⟩ := tune m
  let a := trials f q J p
  let g (T : Rules q k J) := cycleD r m (shade T C)
  obtain ⟨T,_,hT⟩ := exists_min_image univ g univ_nonempty
  have lo : g T ≤ a.av g := by
    rw [← a.av_const (g T)]
    exact a.av_le fun t => hT t (mem_univ t)
  refine ⟨shade T C,fun S h => (shade_uniform T S h).trans hr.symm,
    shade_density hr _,lo.trans ((guard_average f J C hr hp q ids).trans_eq ?_)⟩
  rw [div_pow,mul_pow,← pow_mul (9:ℝ),← pow_mul (9:ℝ),Nat.mul_comm q]
  ring

end FormalResearch.Discrete.Tight.Star
