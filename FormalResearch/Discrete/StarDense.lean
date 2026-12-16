import FormalResearch.Discrete.StarConst

/-!
# Linear-order witnesses at density bounded below

The multiplier and density floor are fixed before the length.
Only the finite graph and internal table bias vary with it.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


def DenseHit (r l N : ℕ) (s p₀ : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : Finset (Finset W)),
    (∀ e ∈ G, e.card = r) ∧ Fintype.card W = N ∧
    p₀ ≤ edgeD r G ∧ edgeD r G < 1 ∧ 0 < cycleD r (l-2) G ∧
    cycleD r (l-2) G < edgeD r G ^ ((r:ℝ)*l + s)

variable {s : ℝ}

theorem budget_witness {v : ℝ} (hr : r = k+3) (hs : 0 ≤ s)
    [Fintype J] [Nonempty J] {T : Law (Rules q k J)} (gain : Budget r m v T)
    (size : shades r (m+2) ≤ Fintype.card J)
    (tail : (uniform (Spot (m+2) r → J)).av (weightBad J (charge r)) ≤
      v / ((9:ℝ)^(r-1))^q)
    (cost : 2 * r.factorial * v < (tax r/9^q/4)^s * (1/4)) :
    DenseHit r (m+2) (Fintype.card J*9^q) s (tax r/9^q/4) := by
  have P := tax_pos r
  have pp : 0 < tax r/9^q := by positivity
  obtain ⟨im,ip⟩ := dense_margin (by omega) (by omega) size
  have t := (cycle_budget hr gain tail).trans_lt
    (mul_lt_mul_of_pos_right cost (pow_pos pp (r*(m+2))))
  rw [mul_assoc ((tax r/9^q/4)^s)] at t
  obtain ⟨w,pe,hit⟩ := select_sheet (withAtlas T) pp (by nlinarith : 1 ≤ r*(m+2)) hs im ip
    (fun _ => by unfold edgeD; positivity) (fun _ => by unfold cycleD; positivity)
    (edge_expectation hr T) t
  have hg (S) (h : S ∈ graphAt w) : S.card = r := (sheet_uniform w.1 w.2 _ h).trans hr.symm
  have gp := lt_of_lt_of_le (by positivity : 0 < tax r/9^q/4) pe
  unfold DenseHit
  rw [Nat.add_sub_cancel]
  rw [Nat.cast_mul] at hit
  exact ⟨Token q J,inferInstance,inferInstance,graphAt w,hg,sheet_order _ _,pe,
    edgeD_lt hg (by omega),(shadow_bounds (by omega) hg gp m).1,hit⟩

theorem gain_witness (hr : r = k+3) (hs : 0 ≤ s)
    [Fintype J] [Nonempty J] {T : Law (Rules q k J)} (gain : Gain r m d T)
    (size : shades r (m+2) ≤ Fintype.card J)
    (tail : (uniform (Spot (m+2) r → J)).av (weightBad J (charge r)) ≤
      (clockFactor^d)^q / ((9:ℝ)^(r-1))^q)
    (cost : 2 * r.factorial * (clockFactor^d)^q < (tax r/9^q/4)^s * (1/4)) :
    DenseHit r (m+2) (Fintype.card J*9^q) s (tax r/9^q/4) :=
  budget_witness hr hs (gain_budget gain) size tail cost

theorem finite_dense (f : Frame k d e) (hr : r = k+3) (hs : 0 ≤ s)
    (J : Type) [Fintype J] [Nonempty J] (m q : ℕ)
    (size : shades r (m+2) ≤ Fintype.card J)
    (tail : (uniform (Spot (m+2) r → J)).av (weightBad J (charge r)) ≤
      (clockFactor^d)^q / ((9:ℝ)^(r-1))^q)
    (cost : 2 * r.factorial * (clockFactor^d)^q < (tax r/9^q/4)^s * (1/4)) :
    DenseHit r (m+2) (Fintype.card J*9^q) s (tax r/9^q/4) := by
  obtain ⟨p,hp⟩ := tune m
  exact gain_witness hr hs (star_gain f hp q J r) size tail cost

theorem dense_witness (hr : 3 ≤ r) (hs : 0 ≤ s)
    (h : s < (((r-1)/2:ℕ):ℝ)*clockExcess) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ K : ℕ, 0 < K ∧
      ∀ l : ℕ, 2 ≤ l → DenseHit r l (K*l) s p₀ := by
  let d := (r-1)/2
  obtain ⟨q,hq⟩ := dense_clock r (d:=d) h
  obtain ⟨M,pm,mm,cost⟩ := dense_cost r d q
  have P := tax_pos r
  refine ⟨tax r/9^q/4,by positivity,M*9^q,by positivity,?_⟩
  intro l hl
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hl
  let : NeZero (M*(m+2)) := ⟨by positivity⟩
  let J := ZMod (M*(m+2))
  have card : Fintype.card J = M*(m+2) := ZMod.card _
  let f : Frame (r-3) d ((r-1)%2) := frame (by unfold d; omega)
  rw [Nat.mul_right_comm,← card]
  exact finite_dense f (by omega) hs J m q ((Nat.mul_le_mul_right _ mm).trans_eq card.symm)
    (cost _ J card.symm.le) hq

end FormalResearch.Discrete.Tight.Star
