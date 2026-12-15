import FormalResearch.Discrete.FanWideTrial

/-!
# Sharp scalar lower bound on each finite alphabet

Raise just the main diagonal ratio to the clipping corner if
necessary. It still carries at least its share of the starting
mass, and its later cost fits inside the clipping allowance.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N d k : ℕ} {u q x n L : ℝ}

theorem wide_contact (N : ℕ) (hk : 2 ≤ k) (p : 0 ≤ q) (y : q < 1)
    (w : ((N:ℝ)+1)*q^d ≤ 1) :
    let a := max (corner k) q
    a < 1 ∧ ((N:ℝ)+1)*q^d ≤ wideTarget N a q d ∧
      wideTarget N a q k ≤ retained k+((N:ℝ)+1)*q^k := by
  intro a
  obtain ⟨z,l,_⟩ := corner_spec hk
  have g : a < 1 := max_lt l y
  refine ⟨g,le_min w ?_,(min_le_right _ _).trans ?_⟩
  · have j := pow_le_pow_left₀ p (le_max_right (corner k) q) d
    unfold a at *
    linarith only [g,j]
  rcases le_total q (corner k) with b|b
  · rw [show a = corner k from max_eq_left b,retained]
    linarith only [pow_nonneg p k]
  rw [show a = q from max_eq_right b,retained]
  linarith only [b,pow_nonneg z.le k]

theorem wide_lower (N : ℕ) (hd : 2 ≤ d) (hk : d < k)
    (v : x < wideModel (N+1) d k) : WideWitness N d k x := by
  rcases lt_or_ge x 1 with j|j
  · exact wide_trivial N hd hk j
  let m := (N:ℝ)+1
  let q := wideArg m d k
  have r : 1 ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have f := wide_arg r hd hk
  have p : 0 < q := f.pos
  have g := hd.trans hk.le
  have t := (retained_spec g).1
  have a : 0 < m := zero_lt_one.trans_le r
  change x < m*q^d/(retained k+m*q^k) at v
  rw [lt_div_iff₀ (by positivity)] at v
  have y : q < 1 := by
    refine lt_of_le_of_ne f.small ?_
    intro e
    rw [e,one_pow,one_pow] at v
    exact v.not_ge ((le_add_of_nonneg_left t.le).trans (le_mul_of_one_le_left
      (by positivity) j))
  obtain ⟨u,i,b⟩ := wide_contact N g p.le y f.bound
  refine wide_trial hd hk p (le_max_right _ _) u ?_
  exact (mul_le_mul_of_nonneg_left b (zero_le_one.trans j)).trans_lt (v.trans_le i)

end FormalResearch.Discrete.Paths.Fan
