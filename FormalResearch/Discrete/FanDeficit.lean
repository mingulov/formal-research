import FormalResearch.Discrete.FanCollision

/-!
# Finite obstruction from a row repeated many times

A balanced incidence target handles two or more earlier neighbors.
A two-letter relation handles the single-neighbor case.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {m : ℕ} [NeZero m] {A : Pattern 2 I E} {U J : Finset I}

theorem incidence_density (m : ℕ) [NeZero m] : Paths.density (alphabet m) allow = 1/2 := by
  rw [← column_mean]
  change (readLaw m).av (fun y => (printLaw m).mass (fun x => allow (sides x y))) = _
  rw [mass_flip _ _ (fun y x => allow (sides x y))]
  conv_rhs => rw [← (printLaw m).av_const (1/2)]
  apply Law.av_congr
  intro x _
  rw [readLaw,Law.mass_map]
  have g : (fun y : Ban m => allow (sides x (0,y))) =
      (fun y => ∀ z ∈ ({x.1} : Ban m), z ∉ y) := by
    funext y
    simp [allow,sides]
  rw [g,balanced_mass,card_singleton,ratio_one (NeZero.pos _)]

omit [Fintype I] in
theorem incidence_gap (U : Finset I) (a : 2 ≤ U.card) (h : U.card ≤ m)
    (x : I → Inc m) (ne : ¬collision U x) :
    volume (alphabet m) allow U x ≤ (1-shortfall m) * (1/2:ℝ)^U.card := by
  let f (i : I) := (x i).1
  have g : Set.InjOn f (↑U : Set I) := by
    intro i hi j hj eq
    by_contra v
    exact ne ⟨(⟨i,hi⟩,⟨j,hj⟩),v,eq⟩
  change (readLaw m).mass (common allow U x) ≤ _
  rw [readLaw,Law.mass_map]
  have e : (fun y : Ban m => common allow U x (0,y)) =
      (fun y => ∀ z ∈ U.image f, z ∉ y) := by
    funext y
    simp [common,hit,allow,sides,f]
  rw [e,balanced_mass,card_image_of_injOn g]
  exact ratio_gap a h

theorem universal_ge {C : ℝ} (h : Universal A C) : 1 ≤ C :=
  cap_ge_one (h _ _ (half_density.symm ▸ (by norm_num : (0:ℝ) < 1 / 2)))

theorem repeated_many {C : ℝ} (h : Universal A C)
    (r : Repeats A U J) (ne : J.Nonempty) (a : 2 ≤ U.card) (z : U.card ≤ m) :
    (1/2:ℝ)^U.card ≤ C * ((U.card:ℝ)^2*shortfall m + (1-shortfall m)^J.card) := by
  have hp : 0 < Paths.density (alphabet m) allow := by rw [incidence_density]; norm_num
  have g := repeated_price r ne hp (h _ _ hp)
    (show 0 ≤ 1 - shortfall m by linarith [shortfall_half (NeZero.pos m)])
    (collision U) (collision_local _) (fun x hx => by
      rw [incidence_density]
      exact incidence_gap U a z x hx)
  rw [incidence_density] at g
  exact g.trans (mul_le_mul_of_nonneg_left (add_le_add_left (collision_mass m U) _)
    (zero_le_one.trans (universal_ge h)))

omit [NeZero m] in
theorem repeated_single {C : ℝ} (h : Universal A C)
    (r : Repeats A U J) (ne : J.Nonempty) (a : U.card = 1) (hm : 0 < m) :
    (1/2:ℝ)^U.card ≤ C * ((U.card:ℝ)^2*shortfall m + (1-shortfall m)^J.card) := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp a
  let v := shortfall m
  have v₀ : 0 < v := shortfall_pos hm
  have v₁ : v ≤ 1/2 := shortfall_half hm
  let p := coin (v/(1+v)) (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
  let q := coin ((1-v)/2) (by linarith) (by linarith)
  have f : Paths.density (sides p q) binary = 1/2 := by
    rw [side_density,coin_density]
    field_simp
    ring
  have hp : 0 < Paths.density (sides p q) binary := by rw [f]; norm_num
  let B (x : I → Bool) := x i = true
  have loc : confined B {i} := by
    intro x y g
    simp [B,g i (mem_singleton_self _)]
  have g := repeated_price r ne hp (h _ _ hp)
    (show 0 ≤ 1 - v by linarith) B loc (fun x hx => by
      rw [f,card_singleton,pow_one]
      have e : common binary {i} x = (fun y => y = true) := by
        funext y
        unfold B at hx
        simp [common,hit,binary,sides,relation,hx]
      rw [volume,e,Law.mass_single]
      change (1-v)/2 ≤ _
      linarith)
  have e : (iid I (sides p q 1)).mass B ≤ v := by
    change (iid I p).mass (fun x => x i = true) ≤ _
    rw [iid_slot p i (fun x => x = true),Law.mass_single]
    exact (div_le_iff₀ (by positivity : 0 < 1+v)).mpr (by nlinarith)
  rw [f] at g
  refine g.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (universal_ge h)))
  simpa only [card_singleton,Nat.cast_one,one_pow,one_mul] using
    add_le_add_left e ((1-v)^(J.card))

end FormalResearch.Discrete.Paths.Fan
