import FormalResearch.Discrete.FanSweepDefine

/-!
# Moving integer-gap witnesses

The starting degree eh is feasible for gap h. If the load is large
this comparison retains essentially the entire complementary power.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] [Nontrivial V] {d k e h : ℕ}
variable {x y a b n : ℝ}

theorem sweep_witness (V : Type) [Fintype V] [Nontrivial V]
    (hd : 2 ≤ d) (hk : d < k) (z : sliceGrid d k e) (u : 0 < h)
    (m : 2 ≤ e*h) (c : widthQ (Fintype.card V)^(e*h) < 1/2) :
    let n := (Fintype.card V:ℝ)
    (1-widthQ n^h) / sweepCost n (e*h) ≤ sweepPrice V d k := by
  intro n
  have v : 2 ≤ n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have f : 1 < n := by linarith
  have t := (width_log v).1
  have a := (width_range f.le).2.1
  have l := (pow_le_pow_of_le_one t.le a.le (Nat.le_add_right (e*h) h)).trans_lt c
  have s := Nat.mul_le_mul_right h (slice_next hk z)
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at s
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  obtain ⟨p,q,r,_⟩ := width_pp f
  have b := hole_density i f
  have g : widthBound n (e*h) / widthBound n (e*h+h) ≤ conePeak V d k :=
    (cone_attained V hd hk).2 ⟨oneHole i,e*h,e*h+h,m,Nat.lt_add_of_pos_right u,
      s,(p.trans q).trans_eq b.symm,b.trans_lt r,hole_contrast i f m (by omega)⟩
  rw [rung_clip v c,rung_clip v l] at g
  have x : 0 < tailLoad n (e*h) := mul_pos (sub_pos.mpr f) (pow_pos t _)
  have y : 0 < tailLoad n (e*h+h) := mul_pos (sub_pos.mpr f) (pow_pos t _)
  refine le_trans ?_ (sub_le_sub_left (inv_anti₀ (by positivity) g) 1)
  rw [sweepCost,show tailLoad n (e*h+h) = tailLoad n (e*h)*widthQ n^h by
    rw [tailLoad,tailLoad,pow_add,mul_assoc]]
  exact le_of_eq (by field_simp; ring)

theorem sweep_first (V : Type) [Fintype V] [Nontrivial V]
    (hd : 2 ≤ d) (hk : d < k) (z : sliceGrid d k e) (he : 2 ≤ e)
    (c : widthQ (Fintype.card V)^e < 1/2) :
    let n := (Fintype.card V:ℝ)
    1-widthQ n ≤ sweepPrice V d k * sweepCost n e := by
  have f := sweep_witness V hd hk z (by decide : 0 < 1) (by simpa using he) (by simpa using c)
  simp only [Nat.mul_one,pow_one] at f
  have v : 2 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=V))
  exact (div_le_iff₀ (sweep_pos v (show 0 < e by omega)).2.2.2).mp f

theorem sweep_exact (V : Type) [Fintype V] [Nontrivial V]
    (hd : 2 ≤ d) (hk : d < k) (z : sliceGrid d k e) (he : 2 ≤ e)
    (s : sliceRoom (Fintype.card V) e) :
    let n := (Fintype.card V:ℝ)
    sweepPrice V d k * sweepCost n e = 1-widthQ n := by
  intro n
  have v : 2 ≤ n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have t := (width_log v).1
  have a : 0 < n-1 := by linarith
  rw [sweepPrice,(slice_peak V hd hk z he s).1]
  change (1-(1+stepGain n e)⁻¹)*sweepCost n e = _
  rw [step_gain_identity v s.1,step_unclipped v s.1,
    step_unclipped v (step_room_mono v s.1 (Nat.le_succ _)),sweepCost,tailLoad,pow_succ]
  field_simp
  ring

end FormalResearch.Discrete.Paths.Fan
