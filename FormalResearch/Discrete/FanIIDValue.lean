import FormalResearch.Discrete.FanTransition

/-!
# A one-parameter iid optimization

The scalar variable is allowed any finite law on the nonnegative
reals. No state space size or maximum value is prescribed.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


def payoff (L t : ℝ) : ℝ := min 1 (exp (L-t))

def trialValue (s : ℕ) (L : ℝ) (w : Law V) (f : V → ℝ) :=
  (iid (Fin s) w).av (fun x => payoff L (∑ i, f (x i)))

def iidValues (s : ℕ) (L : ℝ) : Set ℝ :=
  {z | ∃ (V : Type) (_ : Fintype V) (w : Law V) (f : V → ℝ),
    (∀ i, 0 ≤ f i) ∧ s*w.av f = L ∧ z = trialValue s L w f}

def iidValue (s : ℕ) (L : ℝ) := sInf (iidValues s L)

theorem payoff_nn (L t : ℝ) : 0 ≤ payoff L t :=
  le_min zero_le_one (exp_pos _).le

theorem iid_test (n : ∀ i, 0 ≤ f i) (e : s*w.av f = L) :
    iidValue s L ≤ trialValue s L w f := by
  refine csInf_le (show BddBelow (iidValues s L) from ⟨0,?_⟩)
    ⟨V,_,w,f,n,e,rfl⟩
  rintro z ⟨V,inst,v,g,_,_,rfl⟩
  exact av_nn _ (fun x => payoff_nn _ _)

theorem iid_const (hs : 1 ≤ s) (h : 0 ≤ L) : 1 ∈ iidValues s L := by
  let v := uniform Bool
  refine ⟨Bool,_,v,fun _ => L/s,fun _ => by positivity,?_,?_⟩
  · rw [Law.av_const,mul_div_cancel₀ _ (by positivity)]
  unfold trialValue payoff
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ L (show (s:ℝ) ≠ 0 by positivity),sub_self,exp_zero,min_self,Law.av_const]

theorem iid_reindex (U : Finset I) (u : U.card = s) (w : Law V)
    (f : V → ℝ) (g : ℝ → ℝ) :
    (iid I w).av (fun x => g (∑ i ∈ U, f (x i))) =
      (iid (Fin s) w).av (fun x => g (∑ i, f (x i))) := by
  let e := (equivFinOfCardEq u).symm
  let j : Fin s → I := fun i => (e i).val
  have n : Function.Injective j := fun _ _ h => e.injective (Subtype.ext h)
  have r : (iid I w).map (fun x i => x (j i)) = iid (Fin s) w := block_restrict w j n
  rw [← r,Law.av_map]
  apply Law.av_congr
  intro x _
  refine congrArg g ?_
  rw [← sum_coe_sort]
  exact (Equiv.sum_comp e (fun i => f (x i.val))).symm

theorem iid_av (w : Law V) (i : I) (f : V → ℝ) :
    (iid I w).av (fun x => f (x i)) = w.av f := by
  have e : (iid I w).map (fun x => x i) = w := by
    apply Law.ext_p
    intro x
    rw [← Law.mass_single,Law.mass_map]
    exact (iid_slot w i (fun v => v = x)).trans (w.mass_single x)
  exact (Law.av_map _ _ f).symm.trans (congrArg (fun q : Law V => q.av f) e)

theorem iid_av_total (w : Law V) (U : Finset I) (f : V → ℝ) :
    (iid I w).av (fun x => ∑ i ∈ U, f (x i)) = U.card*w.av f := by
  rw [av_sum (iid I w) U (fun x i => f (x i))]
  simp only [iid_av,sum_const,nsmul_eq_mul]

end FormalResearch.Discrete.Paths.Fan
