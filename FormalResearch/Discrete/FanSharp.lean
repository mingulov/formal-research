import FormalResearch.Discrete.FanBinary

/-!
# The best universal constant, already forced by binary alphabets

For each d ≥ 2 and t ≥ 0 this is an iff, not an unattained
infimum. The clip law works at the stated constant. Any smaller
one fails for a finite instance of one fixed Boolean relation.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

variable {C : ℝ}

theorem obstruction (h : 2 ≤ d) (b : Binary t d C) : 1 ≤ C * (retained d)^t := by
  obtain ⟨g,f,_⟩ := corner_spec h
  let u := corner d
  let x (n : ℕ) := ((n+1:ℕ):ℝ)⁻¹
  have large : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have lim : Tendsto x atTop (𝓝 0) := large.inv_tendsto_atTop
  have norm : Tendsto (fun n => 1-u*x n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=u)).mul lim)
  have p : Tendsto (fun n => C * ((1-u)/(1-u*x n)+u^d)^t) atTop (𝓝 (C*(retained d)^t)) := by
    simpa only [retained,Pi.div_apply,u,div_one] using (tendsto_const_nhds (x:=C)).mul
      ((((tendsto_const_nhds (x:=1-u)).div norm one_ne_zero).add
        (tendsto_const_nhds (x:=u^d))).pow t)
  apply ge_of_tendsto p
  refine Eventually.of_forall fun n => binary_pay b (by unfold x; positivity) ?_ g f
  unfold x
  apply inv_le_one_of_one_le₀
  exact_mod_cast Nat.succ_pos n

theorem lower (h : 2 ≤ d) (b : Binary t d C) : loss d ^ t ≤ C := by
  have a := (retained_spec h).1
  have e := obstruction h b
  rw [loss,inv_pow,← one_div,div_le_iff₀ (pow_pos a _)]
  exact e

theorem sharp (t : ℕ) (h : 2 ≤ d) (C : ℝ) :
    Uniform t d C ↔ loss d ^ t ≤ C :=
  ⟨fun b => lower h (fun p q => b p q relation),increase (upper t h)⟩

theorem sharp_binary (t : ℕ) (h : 2 ≤ d) (C : ℝ) :
    Binary t d C ↔ loss d ^ t ≤ C :=
  ⟨lower h,fun a p q => (sharp t h C).mpr a p q relation⟩

theorem finite_witness (h : 2 ≤ d) (small : C < loss d ^ t) :
    ∃ p q : Law Bool, 0 < density p q relation ∧ ¬ Feasible t d p q relation C := by
  by_contra! e
  exact small.not_ge (lower h e)

theorem loss_two : loss 2 = 4/3 := by norm_num [loss,retained,corner]

theorem degree_two (t : ℕ) (C : ℝ) :
    Uniform t 2 C ↔ ((4:ℝ)/3)^t ≤ C := by
  rw [sharp t (by decide),loss_two]

end FormalResearch.Discrete.Paths.Fan
