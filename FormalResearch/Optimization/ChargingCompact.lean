import FormalResearch.Optimization.ChargingPhysical
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Attainment for a continuous-time demand band

A start and the values of a cumulative trajectory lie in a product of
compact real intervals. All constraints are closed, including the guard
at every time and the no-pause floor up to reserve. A finite tariff is a
continuous objective in this product topology. Knot interpolation then
delivers a true finite-rate schedule with exactly the minimizing bill.
-/

noncomputable section
namespace FormalResearch.Optimization.Charging

variable {p : Params} {q r : Path} {s d U L B t a b A : ℝ} {xs : Tariff}

abbrev Candidate := ℝ × Path

def feasible (p : Params) (L U B : ℝ) : Set Candidate :=
  {z | Band p L U B z.1 z.2}

theorem band_iff :
    Band p L U B s q ↔
      0 ≤ s ∧ s ≤ p.F ∧ q p.F = U ∧
      (∀ t, 0 ≤ q t ∧ q t ≤ U) ∧ (∀ t, q t ≤ ramp s t) ∧ Moves q ∧
      Ready p (reserve p U) s q ∧
      (∀ d, L ≤ d → d ≤ U → Guard p d q) ∧ (∀ t, t ≤ B → t ≤ q t) := by
  constructor
  · intro h
    exact ⟨h.start,h.horizon,h.finish,h.range,h.delay,h.move,h.ready,h.guard,h.front⟩
  · rintro ⟨hs,hf,fin,range,delay,move,ready,g,front⟩
    exact ⟨⟨hs,hf,fin,range,delay,move,ready⟩,g,front⟩

theorem continuous_at_time (t : ℝ) : Continuous (fun z : Candidate => z.2 t) :=
  (continuous_apply t).comp continuous_snd

theorem continuous_ramp (t : ℝ) : Continuous (fun z : Candidate => ramp z.1 t) := by
  unfold ramp
  apply Continuous.max continuous_const
  exact (continuous_const (y := t)).sub continuous_fst

theorem feasible_closed (p : Params) (L U B : ℝ) : IsClosed (feasible p L U B) := by
  simp only [feasible, band_iff, Moves, Ready, Guard, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_le continuous_const continuous_fst) ?_
  refine IsClosed.inter (isClosed_le continuous_fst continuous_const) ?_
  refine IsClosed.inter (isClosed_eq (continuous_at_time _) continuous_const) ?_
  refine IsClosed.inter (isClosed_iInter fun t =>
    IsClosed.inter (isClosed_le continuous_const (continuous_at_time t))
      (isClosed_le (continuous_at_time t) continuous_const)) ?_
  refine IsClosed.inter (isClosed_iInter fun t =>
    isClosed_le (continuous_at_time t) (continuous_ramp t)) ?_
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    IsClosed.inter (isClosed_le (continuous_at_time a) (continuous_at_time b))
      (isClosed_le ((continuous_at_time b).sub (continuous_at_time a)) continuous_const)) ?_
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.min ((continuous_at_time a).add
      (((continuous_ramp b).sub (continuous_ramp a)).const_mul p.β))) (continuous_at_time b)) ?_
  refine IsClosed.inter (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun t => isClosed_le continuous_const (continuous_at_time t)) ?_
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_at_time t)

theorem feasible_compact (p : Params) (L U B : ℝ) : IsCompact (feasible p L U B) := by
  have box : IsCompact {q : Path | ∀ t, q t ∈ Set.Icc (0:ℝ) U} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  apply (isCompact_Icc.prod box).of_isClosed_subset (feasible_closed p L U B)
    (s := Set.Icc (0:ℝ) p.F ×ˢ {q : Path | ∀ t, q t ∈ Set.Icc (0:ℝ) U})
  intro z hz
  change Band p L U B z.1 z.2 at hz
  exact ⟨⟨hz.start,hz.horizon⟩,hz.range⟩

theorem continuous_bill (xs : Tariff) (a : ℝ) :
    Continuous (fun z : Candidate => bill z.2 a xs) := by
  induction xs generalizing a with
  | nil => exact continuous_const
  | cons cell xs ih =>
    obtain ⟨t,c⟩ := cell
    exact (((continuous_at_time t).sub (continuous_at_time a)).const_mul c).add (ih t)

/-- Existence of a *physical* optimizer, even against all relaxed competitors.
No continuity, attainment, or LP solver is supplied as a hypothesis. -/
theorem optimal_band (p : Params) (xs : Tariff) (hl : 0 ≤ L)
    (hu : 0 ≤ U) (hf : U ≤ p.F) (hb : B ≤ U) :
    ∃ (s : ℝ) (q : Path), Band p L U B s q ∧ Physical p q ∧
      ∀ (start : ℝ) (r : Path), Band p L U B start r → bill q 0 xs ≤ bill r 0 xs := by
  have ne : (feasible p L U B).Nonempty :=
    ⟨(0,full U),full_band p hu hf hb hl⟩
  obtain ⟨z,hz,best⟩ := (feasible_compact p L U B).exists_isMinOn ne
    (continuous_bill xs 0).continuousOn
  change Band p L U B z.1 z.2 at hz
  obtain ⟨q,hq,phys,eq⟩ := hz.physical_bill xs
  refine ⟨z.1,q,hq,phys,fun start r hr => ?_⟩
  rw [eq]
  exact isMinOn_iff.mp best (start,r) hr

end FormalResearch.Optimization.Charging
