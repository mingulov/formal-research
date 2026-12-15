import FormalResearch.Discrete.FanSoftConstants

/-!
# Binary optimization throughout a nontrivial critical window

The same four-fifths jump proves the required benchmark for
every width. Its optimal replacement may depend on both parameters.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem soft_witness (hs : 1 ≤ s) (h : 0 < L) (u : L ≤ 1/4) :
    L < 2*(1-oneHit s L (4/5)) := by
  let a := 1-exp (-(4/5:ℝ))
  let x := L/(s*(4/5))
  have sp : (1:ℝ) ≤ s := by exact_mod_cast hs
  have b : 11/20 ≤ a := by unfold a; linarith only [soft_exp_jump]
  have ap : 0 ≤ a := by linarith
  have al : a ≤ 1 := sub_le_self _ (exp_pos _).le
  have xp : 0 ≤ x := by unfold x; positivity
  have xl : x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have f : exp L - 1 ≤ exp L * a^2 := by
    have d : 1-exp (-L) ≤ a^2 := by
      nlinarith only [b,add_one_le_exp (-L),u]
    have g := mul_le_mul_of_nonneg_left d (exp_pos L).le
    rwa [mul_sub,mul_one,← exp_add,add_neg_cancel,exp_zero] at g
  have z := power_poisson ap al xp xl s f
  have e : s*x = 5*L/4 := by unfold x; field_simp
  rw [mul_left_comm (s:ℝ) a,e] at z
  have r : exp (L-a*(5*L/4)) ≤ exp (5*L/16) := by
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right b h.le]
  have v : oneHit s L (4/5) = exp L*(1-a*x)^s - (exp L-1)*(1-x)^s := by
    change exp L*(1-x+x*exp (-(4/5)))^s - _ = _
    rw [show 1-x+x*exp (-(4/5)) = 1-a*x by unfold a; ring]
  rw [v]
  linarith only [z,r,soft_exp_margin h u]

theorem iid_binary (hs : 1 ≤ s) (h : 0 < L) (u : L ≤ 1/4) :
    ∃ x ∈ Set.Ico L 2, iidValue s L = oneHit s L x ∧
      ∀ a : ℝ, L ≤ a → oneHit s L x ≤ oneHit s L a :=
  competitive_minimum hs h (one_hit_mem hs h (by linarith : L ≤ 4/5)) (soft_witness hs h u)

theorem critical_binary (hs : 1 ≤ s) (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (u : (s:ℝ)*d*(1-P) ≤ 1/4) :
    let L := (s:ℝ)*d*(1-P)
    ∃ x ∈ Set.Ico L 2,
      |(priceAt s d P)⁻¹-oneHit s L x| ≤ L*(L+2)/d ∧
      ∀ a : ℝ, L ≤ a → oneHit s L x ≤ oneHit s L a := by
  intro L
  have n : 0 < L := by unfold L; have := sub_pos.mpr pl; positivity
  obtain ⟨x,g,e,b⟩ := iid_binary hs n u
  refine ⟨x,g,?_,b⟩
  rw [← e]
  exact critical_window hs hd hp pl

theorem limit_binary (hs : 1 ≤ s) (P : ℕ → ℝ)
    (hp : ∀ᶠ d in atTop, 0 < P d ∧ P d < 1)
    (h : 0 < L) (u : L ≤ 1/4)
    (lim : Tendsto (fun d : ℕ => (s:ℝ)*d*(1-P d)) atTop (𝓝 L)) :
    ∃ x ∈ Set.Ico L 2, Tendsto (fun d => priceAt s d (P d))
        atTop (𝓝 (oneHit s L x)⁻¹) ∧
      ∀ a : ℝ, L ≤ a → oneHit s L x ≤ oneHit s L a := by
  obtain ⟨x,g,e,b⟩ := iid_binary hs h u
  refine ⟨x,g,?_,b⟩
  rw [← e]
  exact critical_limit hs P hp h.le lim

end FormalResearch.Discrete.Paths.Fan
