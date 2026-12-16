import FormalResearch.Discrete.TightUniform
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The supremum over actual simple finite hosts

Lee 2509.08680v2, Definition 1.2. The supremum is of nonnegative
real exponents attained with positive density. It is not assumed to be
attained. We prove that it controls every positive-density host.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {V : Type} [Fintype V] {r m : ℕ}

def edgeD (r : ℕ) (G : Finset (Finset V)) :=
  ((r.factorial * G.card : ℕ):ℝ) / (Fintype.card V:ℝ)^r

def cycleD (r m : ℕ) (G : Finset (Finset V)) :=
  (cycleHoms r m G:ℝ) / (Fintype.card V:ℝ)^((m+2)*r)

def spectrum (r m : ℕ) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : Finset (Finset W)),
    (∀ e ∈ G, e.card = r) ∧ 0 < cycleD r m G ∧ cycleD r m G = edgeD r G ^ s}

def sidorenko (r m : ℕ) := sSup (spectrum r m)

theorem sidorenko_nonneg (r m : ℕ) : 0 ≤ sidorenko r m :=
  Real.sSup_nonneg (fun _ h => h.1)

theorem edgeD_lt [Nonempty V] {G : Finset (Finset V)}
    (hg : ∀ e ∈ G, e.card = r) (hr : 2 ≤ r) : edgeD r G < 1 := by
  let : NeZero r := ⟨by omega⟩
  let v : V := Classical.arbitrary V
  have missing : (fun _ : Fin r => v) ∉ ordered r G := by
    intro h
    have e := hg _ (mem_filter.mp h).2
    rw [image_const univ_nonempty,card_singleton] at e
    omega
  have v := card_lt_univ_of_notMem missing
  rw [Fintype.card_fun,Fintype.card_fin] at v
  rw [edgeD,← ordered_card hg,div_lt_one (by positivity)]
  exact_mod_cast v

theorem cycleD_le [Nonempty V] (r m : ℕ) (G : Finset (Finset V)) : cycleD r m G ≤ 1 := by
  have v := Fintype.card_subtype_le (Flat (r:=r) (m:=m) G)
  rw [Fintype.card_fun,Fintype.card_fin] at v
  rw [cycleD,cycleHoms,div_le_one (by positivity)]
  exact_mod_cast v

theorem spectrum_le (hr : 2 ≤ r) (m : ℕ) :
    ∀ s ∈ spectrum r m, s ≤ ((r*m+(r+3)*2^(r-2):ℕ):ℝ) := by
  rintro s ⟨_,W,fw,nw,G,hg,hc,e⟩
  by_contra! h
  have hs : 0 < s := lt_of_le_of_lt (by positivity) h
  have hp : 0 < edgeD r G := by
    apply lt_of_le_of_ne (by unfold edgeD; positivity)
    intro z
    rw [e,← z,Real.zero_rpow hs.ne'] at hc
    exact lt_irrefl _ hc
  have lt := Real.rpow_lt_rpow_of_exponent_gt hp (edgeD_lt hg hr) h
  rw [← e,Real.rpow_natCast] at lt
  exact lt.not_ge (tight_uniform hg hr m)

theorem sidorenko_upper (hr : 2 ≤ r) (m : ℕ) :
    sidorenko r m ≤ ((r*m+(r+3)*2^(r-2):ℕ):ℝ) :=
  Real.sSup_le (spectrum_le hr m) (by positivity)

theorem sidorenko_forall [Nonempty V] {G : Finset (Finset V)}
    (hg : ∀ e ∈ G, e.card = r) (hr : 2 ≤ r) (hp : 0 < edgeD r G) (m : ℕ) :
    edgeD r G ^ sidorenko r m ≤ cycleD r m G := by
  have lp := Real.log_neg hp (edgeD_lt hg hr)
  have hc : 0 < cycleD r m G := (pow_pos hp _).trans_le (tight_uniform hg hr m)
  let s := log (cycleD r m G) / log (edgeD r G)
  have e : cycleD r m G = edgeD r G ^ s := by
    unfold s
    rw [Real.rpow_def_of_pos hp,mul_div_cancel₀ _ lp.ne,Real.exp_log hc]
  have hs : s ∈ spectrum r m :=
    ⟨div_nonneg_of_nonpos (Real.log_nonpos hc.le (cycleD_le _ _ _)) lp.le,V,inferInstance,inferInstance,G,hg,hc,e⟩
  have h : s ≤ sidorenko r m := le_csSup ⟨_,spectrum_le hr m⟩ hs
  exact (Real.rpow_le_rpow_of_exponent_ge hp (edgeD_lt hg hr).le h).trans_eq e.symm

end FormalResearch.Discrete.Tight
