import FormalResearch.Discrete.FanMergeJumps

/-!
# An exact one-variable reduction above half the mean

If one finite test beats the half-mean benchmark, each
competitive law can be replaced by a single positive jump size.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem competitive (h : 0 < L)
    {z : ℝ} (m : z ∈ iidValues s L) (g : L < 2*(1-z)) :
    ∃ x : ℝ, L ≤ x ∧ oneHit s L x ≤ z := by
  obtain ⟨V,inst,w,f,n,e,rfl⟩ := m
  obtain ⟨Y,inst',v,j,a,b,c,d⟩ := sorted_trial n h e g
  obtain ⟨x,p,t⟩ := merge_jumps a h b (fun i r u => (d i r u).le)
  exact ⟨x,p,t.trans c⟩

theorem hit_floor (hs : 1 ≤ s) (h : 0 < L) (e : L ≤ x) :
    1-L/x ≤ oneHit s L x := by
  let b := L/(s*x)
  have g := h.trans_le e
  have sp : (0:ℝ) < s := by positivity
  have n : 0 < b := div_pos h (by positivity)
  have t : b ≤ 1 := (div_le_one (by positivity)).mpr
    (e.trans (le_mul_of_one_le_left g.le (by exact_mod_cast hs)))
  have y : (1-b)^s ≤ (1-b+b*exp (-x))^s := pow_le_pow_left₀ (by linarith)
    (le_add_of_nonneg_right (by positivity)) _
  have f : 1-(1-b)^s ≤ s*b := by
    simpa only [sub_sub_cancel] using
      (at_least_one_trial s (sub_nonneg.mpr t) (sub_le_self 1 n.le)).2
  have k : L/x = s*b := by unfold b; field_simp
  rw [k]
  change 1-s*b ≤ exp L*(1-b+b*exp (-x))^s - (exp L-1)*(1-b)^s
  linarith only [f,mul_le_mul_of_nonneg_left y (exp_pos L).le]

theorem competitive_minimum (hs : 1 ≤ s) (h : 0 < L)
    {z : ℝ} (m : z ∈ iidValues s L) (g : L < 2*(1-z)) :
    ∃ x ∈ Set.Ico L 2, iidValue s L = oneHit s L x ∧
      ∀ a : ℝ, L ≤ a → oneHit s L x ≤ oneHit s L a := by
  have short {v : ℝ} (u : L ≤ v) (b : L < 2*(1-oneHit s L v)) : v < 2 := by
    by_contra! p
    have e : L/v ≤ L/2 := div_le_div_of_nonneg_left h.le (by norm_num) p
    linarith only [hit_floor hs h u,e,b]
  obtain ⟨v,q,r⟩ := competitive h m g
  have a : v < 2 := short q (by linarith)
  have c : ContinuousOn (oneHit s L) (Set.Icc L 2) := by
    have b : ∀ x ∈ Set.Icc L 2, (s:ℝ)*x ≠ 0 :=
      fun x hx => (mul_pos (by positivity) (h.trans_le hx.1)).ne'
    unfold oneHit
    fun_prop (disch := assumption)
  obtain ⟨x,k,b⟩ := isCompact_Icc.exists_isMinOn ⟨v,q,a.le⟩ c
  have y : oneHit s L x ≤ z := (b (show v ∈ Set.Icc L 2 from ⟨q,a.le⟩)).trans r
  have w : x < 2 := short k.1 (by linarith)
  have f : iidValue s L = oneHit s L x := by
    refine le_antisymm (iid_lowest (one_hit_mem hs h k.1)) (le_csInf ⟨_,m⟩ ?_)
    intro z' u
    by_cases t : L < 2*(1-z')
    · obtain ⟨x',n,j⟩ := competitive h u t
      have p : x' < 2 := short n (by linarith)
      exact (b (show x' ∈ Set.Icc L 2 from ⟨n,p.le⟩)).trans j
    linarith
  exact ⟨x,⟨k.1,w⟩,f,fun a q => f.symm.le.trans (iid_lowest (one_hit_mem hs h q))⟩

end FormalResearch.Discrete.Paths.Fan
