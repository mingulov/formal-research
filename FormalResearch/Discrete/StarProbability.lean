import FormalResearch.Discrete.StarUniform

/-!
# Charging the independent obstructions at a single edge price

Separate table samples per arm; the two ternary coordinates at the vertices
have not been multiplied by the number of arms.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J : Type}

variable [Fintype J] (f : Frame k d e) {u : Fin (m+2) → Role k → J}

def trialChance (loc : Role k ≃ Fin r) (u : Fin (m+2) → Role k → J) (t : Rule k J) :=
  (uniform (Phases (m+2) r)).mass (Consistent loc u t)

def signals (J : Type) [Fintype J] (p : Law Trice) : Law (TripleTable J) :=
  block (fun _ : J × J × J => p)

def signalBank (J : Type) [Fintype J] (d : ℕ) (p : Law Trice) : Law (Beacons d J) :=
  block (fun _ : Fin d => signals J p)

def trial (J : Type) [Fintype J] (p : Law Trice) : Law (Rule k J) :=
  ((signalBank J d p).independent (uniform (Bank d e (PairTable J)))).map
    (fun z => joint f z.1 z.2)

theorem chance_cap (loc : Role k ≃ Fin r) (hu : GoodIDs u) (B : Beacons d J) :
    (uniform (Bank d e (PairTable J))).av (fun M => trialChance loc u (joint f B M)) ≤
      ((9:ℝ)^(r-1)/9^(r*(m+2))) * (3^(3*d+2*e):ℝ)⁻¹ *
        (if Returns f loc u B then 1 else 0) := by
  let p := uniform (Bank d e (PairTable J))
  let c := (9:ℝ)^(r-1)/9^(r*(m+2))
  by_cases ret : Returns f loc u B
  · rw [if_pos ret,mul_one]
    have eq : p.mass (fun M => output f loc u M = target f loc u B) = (3^(3*d+2*e):ℝ)⁻¹ := by
      have g := (p.map (output f loc u)).mass_single (target f loc u B)
      rw [Law.mass_map,mask_uniform f _ (by omega) hu] at g
      simpa only [uniform,bank_card,Nat.cast_pow,Nat.cast_ofNat] using g
    rw [← eq,Law.mass,← Law.av_scale]
    apply p.av_le
    intro M
    by_cases h : output f loc u M = target f loc u B
    · simp only [h,↓reduceIte,mul_one]
      exact phase_cap _ _ _
    simp only [if_neg h,mul_zero]
    exact (Law.mass_empty _ (A:=Consistent loc u (joint f B M))
      (fun _ hy => h (forced hy).1)).le
  rw [if_neg ret,mul_zero]
  apply p.av_bound
  intro M
  exact (Law.mass_empty _ (A:=Consistent loc u (joint f B M))
    (fun _ hy => ret (forced hy).2)).le

theorem scale_factor (f : Frame k d e) (loc : Role k ≃ Fin r) (m : ℕ) :
    ((9:ℝ)^(r-1)/9^(r*(m+2))) * (3^(3*d+2*e):ℝ)⁻¹ = 3^d/9^(r*(m+2)) := by
  have v := frame_size f
  have n := role_size loc
  have a : (9:ℝ)^(r-1) = 3^d * 3^(3*d+2*e) := by
    rw [show (9:ℝ) = 3^2 by norm_num,← pow_mul,
      show 2*(r-1) = d+(3*d+2*e) by omega,pow_add]
  rw [a]
  field_simp

theorem signal_return (loc : Role k ≃ Fin r) (hu : GoodIDs u) (p : Law Trice) :
    (signals J p).mass (fun B => ∑ t, B (triggerKey loc u t) = 0) =
      (block (fun _ : Fin 3 × Fin (m+2) => p)).mass (fun x => ∑ i, x i = 0) := by
  let a := fun x : Fin 3 × Fin (m+2) → Trice => ∑ t, x t = 0
  have v := (signals J p).mass_map (fun x i => x (triggerKey loc u i)) a
  rw [signals,block_restrict p _ (trigger_distinct loc (by omega) hu)] at v
  exact v.symm

theorem returns_bound (loc : Role k ≃ Fin r) (hu : GoodIDs u) {p : Law Trice} (hp : Tuned m p) :
    3^d * (signalBank J d p).mass (Returns f loc u) ≤ clockFactor^d := by
  let ev (j : Fin d) (B : TripleTable J) :=
    ∑ t, B (triggerKey (sites f j loc) (line f j u) t) = 0
  unfold signalBank Returns
  rw [block_mass _ ev]
  have z (j : Fin d) : (signals J p).mass (ev j) =
      (block (fun _ : Fin 3 × Fin (m+2) => p)).mass (fun x => ∑ i, x i = 0) :=
    signal_return _ (line_good f j hu) p
  simp only [z,prod_const,card_univ,Fintype.card_fin,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (Law.mass_nonneg _ _)) hp _

theorem one_copy (loc : Role k ≃ Fin r) (hu : GoodIDs u) {p : Law Trice} (hp : Tuned m p) :
    (trial f J p).av (trialChance loc u) ≤ clockFactor^d / 9^(r*(m+2)) := by
  let b := signalBank J d p
  rw [trial,Law.av_map,Law.independent_av]
  refine (b.av_le (fun B => chance_cap f loc hu B)).trans ?_
  rw [scale_factor f loc,Law.av_scale]
  have eq : b.av (fun B => if Returns f loc u B then 1 else 0) =
      b.mass (Returns f loc u) := by
    apply b.av_congr
    intro B _
    by_cases h : Returns f loc u B <;> simp only [h,↓reduceIte]
  rw [eq,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (returns_bound f loc hu hp) (by positivity)

end FormalResearch.Discrete.Tight.Star
