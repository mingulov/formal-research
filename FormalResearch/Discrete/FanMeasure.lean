import FormalResearch.Discrete.FanEvents

/-!
# A clipped conditional sampler

Use the observed leaf density relative to the global edge density.
A scalar tangent makes the total clipping cost independent of both alphabets.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

variable {p : Law X} {q : Law Y} {R : X → Y → Prop}

def weight (d : ℕ) (p : Law X) (q : Law Y) (R : X → Y → Prop) (x : X) :=
  clip d (q.mass (R x) / density p q R)

theorem weight_nn (d : ℕ) (p : Law X) (q : Law Y) (R : X → Y → Prop) (x : X) :
    0 ≤ weight d p q R x :=
  clip_nn (div_nonneg (q.mass_nonneg _) (av_nn p fun _ => q.mass_nonneg _))

def first (d : ℕ) (p : Law X) (q : Law Y) (R : X → Y → Prop) :=
  tilt p (weight d p q R) (weight_nn d p q R)

def row (d : ℕ) (q : Law Y) (R : X → Y → Prop) (x : X) :=
  block (fun _ : Fin d => restrictLaw q (R x))

def sample (d : ℕ) (p : Law X) (q : Law Y) (R : X → Y → Prop) :=
  draw (first d p q R) (row d q R)

theorem retains (h : 2 ≤ d) (hp : 0 < density p q R) :
    retained d ≤ p.av (weight d p q R) := by
  let v (x : X) := q.mass (R x) / density p q R
  have one : p.av v = 1 := by
    unfold Law.av v
    simp only [← mul_div_assoc,← sum_div]
    exact div_self hp.ne'
  have e := p.av_le (g:=weight d p q R)
    (f:=fun x => v x-1+retained d) (fun x =>
      clip_floor h (div_nonneg (q.mass_nonneg _) hp.le))
  rwa [Law.av_add,Law.av_sub,one,p.av_const,p.av_const,sub_self,zero_add] at e

theorem weight_pos (hp : 0 < density p q R) {x : X}
    (a : 0 < weight d p q R x) : 0 < q.mass (R x) :=
  (div_pos_iff_of_pos_right hp).mp (a.trans_le (min_le_left _ _))

theorem sample_valid (h : 2 ≤ d) (hp : 0 < density p q R) (z : Cell d X Y)
    (hz : 0 < (sample d p q R).p z) : valid R z := by
  obtain ⟨u,v⟩ := draw_pos.mp hz
  have a := (tilt_pos ((retained_spec h).1.trans_le (retains h hp)) z.1).mp u
  intro i
  exact ((restrict_pos (weight_pos hp a.2) _).mp (block_support v i)).2

theorem first_cap (h : 2 ≤ d) (hp : 0 < density p q R) (x : X) :
    retained d * (first d p q R).p x ≤ p.p x * weight d p q R x := by
  have z := (retained_spec h).1.trans_le (retains h hp)
  refine (mul_le_mul_of_nonneg_right (retains h hp) ((first d p q R).nn x)).trans_eq ?_
  unfold first tilt
  rw [dif_pos z]
  exact mul_div_cancel₀ _ z.ne'

theorem density_le (p : Law X) (q : Law Y) (R : X → Y → Prop) :
    density p q R ≤ 1 := p.av_bound (fun _ => q.mass_one _)

theorem weight_cap (hp : 0 < density p q R) (x : X) (A : Query d) (ne : 0 < price A) :
    (density p q R)^(price A) * weight d p q R x ≤ (q.mass (R x))^A.2.card := by
  have i := q.mass_nonneg (R x)
  rcases Nat.eq_zero_or_pos A.2.card with u|u
  · have g : price A = 1 := by
      cases h : A.1 <;> simp [price,h,u] at ne ⊢
    rw [g,pow_one,u,pow_zero]
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le) ?_
    rw [mul_div_cancel₀ _ hp.ne']
    exact q.mass_one _
  have j : A.2.card ≤ d := by simpa using card_le_univ A.2
  have v := clip_le (div_nonneg i hp.le) u j
  rw [div_pow,le_div_iff₀ (pow_pos hp _),mul_comm] at v
  have m : A.2.card ≤ price A := Nat.le_add_left _ _
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp.le (density_le p q R) m) (weight_nn d p q R x)).trans v

end FormalResearch.Discrete.Paths.Fan
