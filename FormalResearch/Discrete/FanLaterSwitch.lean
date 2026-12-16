import FormalResearch.Discrete.FanClippedExact

/-!
# A strict later-only test below the switch

Start at the meeting of the two prices or at zero and move
slightly to the right. The later-only price then beats both the
empty pin and the mixed price.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


variable {v y₀ τ : ℝ}


theorem left_of_switch (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (f : ¬FullMixed d P) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ 1-P*x ≤ (1-P)/P ∧
      x^(d-1)*(1-P*x) < 1-P := by
  let v := (1-P)/P
  have vp : 0 < v := div_pos (sub_pos.mpr pl) hp
  rcases le_or_gt 1 v with k|k
  · exact ⟨0,le_rfl,zero_lt_one,by simpa using k,by
      simp [zero_pow (by omega : d-1 ≠ 0),sub_pos.mpr pl]⟩
  have e : P*v = 1-P := mul_div_cancel₀ _ hp.ne'
  have u : 1-P*(1-v^2) = v := by
    linarith only [e,congrArg (fun x : ℝ => x*v) e]
  have z : (1+v)*(1-v^2)^(d-1) < 1 := lt_of_not_ge (fun h => f ⟨k,h⟩)
  have w : (1-v^2)^(d-1) < P := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 1+v)
    linarith only [z,e]
  exact ⟨1-v^2,sub_nonneg.mpr (pow_le_one₀ vp.le k.le),sub_lt_self _ (by positivity),u.le,
    by rw [u]; exact (mul_lt_mul_of_pos_right w vp).trans_eq e⟩

theorem later_strict (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (f : ¬FullMixed d P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ laterBranch d P q < 1 ∧
      laterBranch d P q < mixedBranch d P q := by
  obtain ⟨x,n,l,v,t⟩ := left_of_switch hd hp pl f
  have c : Continuous (fun q : ℝ => q^(d-1)*(1-P*q)) := by fun_prop
  have j : ∀ᶠ q : ℝ in 𝓝[>] x, q^(d-1)*(1-P*q) < 1-P :=
    (c.continuousAt.eventually_lt continuousAt_const t).filter_mono nhdsWithin_le_nhds
  have h : ∀ᶠ q : ℝ in 𝓝[>] x, q < 1 :=
    (gt_mem_nhds l : ∀ᶠ q in 𝓝 x, q < 1).filter_mono nhdsWithin_le_nhds
  have g : ∀ᶠ q : ℝ in 𝓝[>] x, x < q := self_mem_nhdsWithin
  obtain ⟨q,k,a,b⟩ := (j.and (g.and h)).exists
  have p := n.trans_lt a
  obtain ⟨m,y,z⟩ := share_factors hp pl b.le
  have s : 1-P*q < (1-P)/P :=
    (sub_lt_sub_left (mul_lt_mul_of_pos_left a hp) _).trans_le v
  have r : 1 < (1-universalShare P q)/P := by
    rw [one_lt_div hp]
    apply lt_of_mul_lt_mul_right _ m.le
    rw [z,mul_comm]
    exact (lt_div_iff₀ hp).mp s
  refine ⟨q,p,b,?_,add_lt_add_right (lt_mul_of_one_lt_left (pow_pos p _) r) _⟩
  apply lt_of_mul_lt_mul_right _ m.le
  rw [laterBranch,add_mul,y,one_mul]
  have u : q^(d-1)*q = q^d := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  linarith only [mul_lt_mul_of_pos_right k p,congrArg (fun x : ℝ => x*(1-P*q)) u]
end FormalResearch.Discrete.Paths.Fan
