import FormalResearch.Discrete.FanExpTransfer

/-!
# Lower bound from the missing mass of each letter

For arbitrary targets the common-neighborhood volume admits
a union lower bound, even if the letters have very uneven degrees.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem row_mean (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :
    (p 1).av (fun x => (p 0).mass (fun y => hit R y x)) = Paths.density p R :=
  (mass_flip _ _ (fun x y => hit R y x)).trans (column_mean p R)

theorem mass_compl (w : Law V) (G : V → Prop) :
    w.mass (fun y => ¬G y) = 1-w.mass G := by
  rw [Law.mass,Law.mass,← w.av_const 1,← Law.av_sub]
  apply Law.av_congr
  intro x _
  by_cases g : G x <;> simp [g,Law.av_const]

def vacancy (d : ℕ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (x : V) :=
  (d:ℝ)*(1-(p 0).mass (fun y => hit R y x))

theorem vacancy_nn (d : ℕ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (x : V) :
    0 ≤ vacancy d p R x :=
  mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr (Law.mass_one _ _))

theorem vacancy_mean (d : ℕ) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :
    (p 1).av (vacancy d p R) = scaleLoss d (Paths.density p R) := by
  unfold vacancy scaleLoss
  rw [Law.av_scale,Law.av_sub,Law.av_const,row_mean]

omit [Fintype I] [DecidableEq I] in
theorem vacancy_volume (hd : 2 ≤ d) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (U : Finset I) (x : I → V) :
    1-(∑ i ∈ U, vacancy d p R (x i))/d ≤ volume p R U x := by
  let G (i : ↥U) (y : V) := ¬hit R y (x i.val)
  have e : (fun y => ∃ i, G i y) = (fun y => ¬common R U x y) := by
    funext y
    simp [G,common]
  have z := (p 0).mass_any G
  rw [e,mass_compl,sum_coe_sort U (fun i => (p 0).mass (fun y => ¬hit R y (x i)))] at z
  simp only [mass_compl] at z
  unfold vacancy volume
  rw [← mul_sum,mul_div_cancel_left₀ _ (show (d:ℝ) ≠ 0 by positivity)]
  linarith only [z]

theorem vacancy_bound (hd : 2 ≤ d) (hp : 0 < Paths.density p R) (U : Finset I) :
    let L := totalLoss U.card d (Paths.density p R)
    iidValue U.card L - (L+1)/d*L ≤ normal d p R U := by
  intro L
  let f := vacancy d p R
  let C := (L+1)/d
  have n : ∀ i, 0 ≤ f i := vacancy_nn d p R
  have mean : U.card*(p 1).av f = L := by unfold f; rw [vacancy_mean]; rfl
  have l : 0 ≤ L := mean ▸ mul_nonneg (Nat.cast_nonneg _) (av_nn _ n)
  have z : (iid I (p 1)).av (fun x => payoff L (∑ i ∈ U, f (x i)) -
      C * (∑ i ∈ U, f (x i))) ≤ normal d p R U := by
    apply Law.av_le
    intro x
    exact exp_transfer hd l (sum_nonneg (fun _ _ => n _)) (volume_nn _ _ _ _)
      (pow_pos hp _) (vacancy_volume hd p R U x) (cost_exp _ _ hp (Law.mass_one _ _)).2
  rw [Law.av_sub,Law.av_scale,iid_av_total,mean,
    iid_reindex U rfl (p 1) f (payoff L)] at z
  exact (sub_le_sub (iid_test n mean) (le_refl _)).trans z

end FormalResearch.Discrete.Paths.Fan
