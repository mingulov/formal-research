import FormalResearch.Discrete.FanSliceCover

/-!
# Exact binary tariffs without a binary alphabet

Among all relations with the same two row masses, coinciding low
neighborhoods cost the most. If the total low prior is at most P,
every arrangement has this price, for every degree.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b c x y : ℝ}
variable {I E : Type} [Fintype I] [DecidableEq I]
variable {J : Finset I} {L : Pattern 2 I E} {i : I}
variable {β : Law V} {G : V → V → Prop}

def sliceBill (P a b : ℝ) (d : ℕ) :=
  min 1 (a/P + min 1 ((1-a)/P) * (b/P)^d)

theorem slice_mean (bl : b < P) (ch : P < c)
    (two : ∀ v, rowMass p R v = b ∨ rowMass p R v = c) :
    Paths.density p R = surviving p R P*c + (1-surviving p R P)*b := by
  let g (v : V) := if P ≤ rowMass p R v then (1:ℝ) else 0
  have f : (p 1).av (rowMass p R) = (p 1).av (fun v => b+(c-b)*g v) := by
    apply Law.av_congr
    intro v _
    rcases two v with h|h
    · simp [g,h,not_le.mpr bl]
    simp [g,h,ch.le]
  rw [← row_mean]
  change (p 1).av (rowMass p R) = _
  rw [f,Law.av_add,Law.av_const,Law.av_scale,surviving_event]
  change b+(c-b)*(p 1).mass (fun v => P ≤ rowMass p R v) = _
  ring

theorem slice_bounds (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (n : 0 ≤ b) (bl : b < P) (ch : P < c)
    (two : ∀ v, rowMass p R v = b ∨ rowMass p R v = c) (a₀ : surviving p R P = a) :
    sliceBill P a b d ≤ starMass d p R ∧
      starMass d p R ≤ min 1 (a/P + (1-a)/P * (b/P)^d) := by
  have v := div_nonneg n hp.le
  have j := pow_nonneg v d
  have f : 0 < a := (surviving_pos e).trans_eq a₀
  have r : a ≤ 1 := a₀.symm.trans_le (surviving_one p R P)
  have z : 0 ≤ (1-a)/P := div_nonneg (sub_nonneg.mpr r) hp.le
  have l : LowRatio p R P (b/P) := by
    intro i hi
    rw [(two i).resolve_right (fun k => hi.not_ge (ch.le.trans_eq k.symm))]
  have m := (tail_envelope hd hp pl e l).2
  rw [a₀] at m
  have g : a*c+(1-a)*b = P := by rw [← a₀,← slice_mean bl ch two,e]
  constructor
  · apply slice_floor hd hp pl e _ _ bl ch g two
    · exact lt_min one_pos (add_pos_of_pos_of_nonneg (div_pos f hp)
        (mul_nonneg (le_min zero_le_one z) j))
    refine ⟨min_le_left _ _,(min_le_right _ _).trans
      (add_le_add_right (mul_le_of_le_one_left j (min_le_left _ _)) _),?_⟩
    exact (min_le_right _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) j) _)
  refine le_min (star_copy_value hd hp pl e).2.1 ?_
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_div_cancel₀ _ hp.ne',← mul_assoc,mul_div_cancel₀ _ hp.ne']
  exact m.trans (min_le_right _ _)

theorem slice_exact (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (n : 0 ≤ b) (bl : b < P) (ch : P < c)
    (two : ∀ v, rowMass p R v = b ∨ rowMass p R v = c) (a₀ : surviving p R P = a)
    (alt : 1-a ≤ P ∨ ∃ v, rowMass p R v = b ∧
      ∀ j, rowMass p R j < P → ∀ y, hit R y j → hit R y v) :
    starMass d p R = sliceBill P a b d := by
  obtain ⟨f,g⟩ := slice_bounds hd hp pl e n bl ch two a₀
  refine le_antisymm ?_ f
  rcases le_or_gt (1-a) P with l|l
  · rw [sliceBill,min_eq_right ((div_le_one hp).mpr l)]
    exact g
  obtain ⟨v,u,w⟩ := alt.resolve_left l.not_ge
  obtain ⟨h,_,ν,hν,t⟩ := single_price hd hp pl e
  rw [e] at t
  have r := slice_cover (Fan.one_copy (show 0 < d by omega)) hp h hν t v w
  rw [a₀,u,copies_active] at r
  rw [sliceBill,min_eq_left ((one_le_div hp).mpr l.le),one_mul]
  exact le_min (star_copy_value hd hp pl e).2.1 r

end FormalResearch.Discrete.Paths.Fan
