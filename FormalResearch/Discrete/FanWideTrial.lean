import FormalResearch.Discrete.FanWideBlocks

/-!
# Testing a limiting price with actual finite laws

For the fixed table, the two real-valued priors depend on a
scale n. Sending n to infinity shrinks the positive edge density
to zero; the witness itself always has strictly positive density.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N d k : ℕ} {u q x n L : ℝ}

def wideTarget (N : ℕ) (u q : ℝ) (j : ℕ) :=
  min 1 (1-u+u^j + N*q^j)

def WideWitness (N d k : ℕ) (x : ℝ) :=
  ∃ a : Fin 2 → Law (JumpLabel N), 0 < Paths.density a (jumpTable N) ∧
    Paths.density a (jumpTable N) < 1 ∧ x < starContrast a (jumpTable N) d k

theorem wide_target (N : ℕ) (u q : ℝ) (j : ℕ) :
    Tendsto (fun n => min 1 (jumpCurve N (1-u) u q (wideMean N u q n) j)) atTop
      (𝓝 (wideTarget N u q j)) := by
  have g := wide_mean N u q
  have t := ((tendsto_const_nhds (x:=1-u)).div g one_ne_zero).add
    (((tendsto_const_nhds (x:=u)).div g one_ne_zero).pow j)
  have f := t.add ((((tendsto_const_nhds (x:=q)).div g one_ne_zero).pow j).const_mul (N:ℝ))
  simp only [div_one] at f
  exact (tendsto_const_nhds (x:=1)).min f

theorem wide_trial (hd : 2 ≤ d) (hk : d < k) (p : 0 < q) (l : q ≤ u) (t : u < 1)
    (w : x * wideTarget N u q k < wideTarget N u q d) :
    WideWitness N d k x := by
  obtain ⟨n,r,f⟩ := ((wide_room N p l t).and
    (((wide_target N u q k).const_mul x).eventually_lt (wide_target N u q d) w)).exists
  obtain ⟨a,b,c,h⟩ := wide_sample p l t r
  have g := hd.trans hk.le
  refine ⟨a,b,c,?_⟩
  rw [contrast_retained hd g b c rfl,lt_div_iff₀ (single_price g b c rfl).1,h _ g,h _ hd]
  exact f

theorem wide_trivial (N : ℕ) (hd : 2 ≤ d) (hk : d < k) (w : x < 1) :
    WideWitness N d k x := by
  obtain ⟨n,r⟩ := (wide_room N (by norm_num : (0:ℝ) < 1/2) le_rfl (by norm_num)).exists
  obtain ⟨a,b,c,_⟩ := wide_sample (by norm_num) le_rfl (by norm_num) r
  exact ⟨a,b,c,w.trans_le (jump_bound hd hk.le b c rfl).1⟩

end FormalResearch.Discrete.Paths.Fan
