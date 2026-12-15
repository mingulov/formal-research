import FormalResearch.Discrete.FanMixedContact

/-!
# Quadratic separation at the mixed optimum

For a sufficiently dense star the later-only price is either
dominated by the mixed price or already at least one.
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


theorem mixed_attains (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (t : MixedContact d P u) :
    mixedBranch d P u = 1-mixedGap d P u ∧ 0 < mixedGap d P u ∧ mixedGap d P u < 1 := by
  obtain ⟨n,f,g⟩ := share_factors hp pl t.2.1.le
  have v := mixed_line hd hp pl t t.2.1.le
  rw [sub_self,sub_self,mul_zero,sub_zero,mul_zero] at v
  have e := sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_right n.ne')
  have k : 0 < (d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))
  have a := sub_pos.mpr pl
  have b := t.1
  refine ⟨e,by unfold mixedGap; positivity,?_⟩
  apply sub_pos.mp
  rw [← e,mixedBranch]
  exact add_pos_of_pos_of_nonneg
    (pos_of_mul_pos_left (f.trans_gt (sub_pos.mpr t.2.1)) n.le)
    (mul_nonneg (div_nonneg (pos_of_mul_pos_left (g.trans_gt a) n.le).le hp.le)
      (pow_nonneg b.le _))

theorem mixed_quadratic (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (t : MixedContact d P u) (qn : 0 ≤ q) (ql : q ≤ 1) :
    1-mixedGap d P u + mixedGap d P u*(q-u)^2 ≤ mixedBranch d P q := by
  have n := (share_factors hp pl ql).1
  have a := sub_pos.mpr pl
  have b := t.1
  have dp : 0 < (d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))
  rw [← le_sub_iff_add_le',← mul_le_mul_iff_left₀ n,mixed_line hd hp pl t ql]
  refine (mul_le_of_le_one_right (mul_nonneg (mixed_attains hd hp pl t).2.1.le
    (sq_nonneg _)) (sub_le_self _ (mul_nonneg hp.le qn))).trans ?_
  have l := pow_le_pow_of_le_one b.le t.2.1.le (Nat.sub_le d 2)
  unfold mixedGap
  rw [mul_comm _ ((1-P)/P),mul_assoc,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg a.le hp.le)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l dp.le)
    (sq_nonneg _)).trans (power_separation hd b.le qn)

theorem later_or_mixed (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (dense : ((d:ℝ)-1)*(1-P) ≤ P^2) (qn : 0 ≤ q) (ql : q ≤ 1) :
    mixedBranch d P q ≤ laterBranch d P q ∨ 1 ≤ laterBranch d P q := by
  rcases le_or_gt (1-universalShare P q) P with k|k
  · exact Or.inl (add_le_add_right
      (mul_le_of_le_one_left (pow_nonneg qn _) ((div_le_one hp).mpr k)) _)
  right
  obtain ⟨n,f,g⟩ := share_factors hp pl ql
  have v : P*(1-P*q) ≤ 1-P := (mul_le_mul_of_nonneg_right k.le n.le).trans_eq g
  have dp : 0 < (d:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < d by omega))
  have h : ((d:ℝ)-1)*(1-P*q) ≤ P := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left v dp.le,dense]
  have z := one_add_mul_le_pow (show -2 ≤ q-1 by linarith) (d-1)
  rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,show 1+(q-1)=q by ring] at z
  have m : 1-P ≤ q^(d-1)*(1-P*q) := by
    linarith only [mul_le_mul_of_nonneg_right z n.le,
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ql)]
  apply le_of_mul_le_mul_right _ n
  unfold laterBranch
  rw [add_mul,f,one_mul]
  have r : q^(d-1)*q = q^d := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  linarith only [mul_le_mul_of_nonneg_right m qn,congrArg (fun x : ℝ => x*(1-P*q)) r]
end FormalResearch.Discrete.Paths.Fan
