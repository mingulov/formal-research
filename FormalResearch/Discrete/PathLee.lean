import FormalResearch.Discrete.PathHost

/-!
# Lee’s Problem 6.3 in the domain of Definition 1.2

s(F) is the supremum of nonnegative real exponents obtained at
positive homomorphism density. The path count and then the explicit
function fᵣ(Δ) bound this supremum over all actual finite simple hosts.
The partite condition is retained explicitly.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths
open FormalResearch.Discrete.Tight Real Finset
open scoped Classical

variable {r Δ : ℕ} {I V : Type} [Fintype I] [Fintype V]
    {F : Finset (Finset I)} {part : I → Fin r}

def spectrum (r : ℕ) (F : Finset (Finset I)) : Set ℝ :=
  {s | 0 ≤ s ∧ ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : Finset (Finset W)),
    (∀ e ∈ G, e.card = r) ∧ 0 < homD F G ∧ homD F G = edgeD r G ^ s}

def exponent (r : ℕ) (F : Finset (Finset I)) := sSup (spectrum r F)

theorem spectrum_le (hr : 2 ≤ r) (h : Partite F part) :
    ∀ s ∈ spectrum r F, s ≤ (count (slots h) : ℝ) := by
  rintro s ⟨_,W,fw,nw,G,hg,hc,e⟩
  by_contra! gt
  have hs : 0 < s := lt_of_le_of_lt (by positivity) gt
  have hp : 0 < edgeD r G := by
    apply lt_of_le_of_ne (by unfold edgeD; positivity)
    intro z
    rw [e,← z,Real.zero_rpow hs.ne'] at hc
    exact lt_irrefl _ hc
  have lt := Real.rpow_lt_rpow_of_exponent_gt hp (edgeD_lt hg hr) gt
  rw [← e,Real.rpow_natCast] at lt
  exact lt.not_ge (hom_bound (by omega) h hg)

theorem exponent_le (hr : 2 ≤ r) (h : Partite F part) :
    exponent r F ≤ (count (slots h) : ℝ) :=
  Real.sSup_le (spectrum_le hr h) (by positivity)

theorem exponent_linear (hr : 2 ≤ r) (h : Partite F part)
    (hd : ∀ v, 0 < (part v).val → (part v).val + 1 < r → degree F v ≤ Δ) :
    exponent r F ≤ (factor r Δ : ℝ) * (F.card : ℝ) := by
  refine (exponent_le hr h).trans ?_
  rw [mul_comm,← Fintype.card_coe F]
  exact_mod_cast count_le _ (slots_middle h hd)

/-- The existential form of Problem 6.3, retaining Definition 1.2. -/
theorem lee_63 (hr : 2 ≤ r) :
    ∃ f : ℕ → ℕ, ∀ Δ, ∀ (I : Type) (_ : Fintype I) (F : Finset (Finset I)),
      (∃ part : I → Fin r, Partite F part) →
      (∀ v, degree F v ≤ Δ) → exponent r F ≤ (f Δ : ℝ) * (F.card : ℝ) := by
  refine ⟨factor r,?_⟩
  rintro Δ J _ G ⟨c,h⟩ hd
  exact exponent_linear hr h (fun v _ _ => hd v)

theorem homD_le [Nonempty V] (F : Finset (Finset I)) (G : Finset (Finset V)) :
    homD F G ≤ 1 := by
  have v := Fintype.card_subtype_le (Hom F G)
  rw [Fintype.card_fun] at v
  rw [homD,div_le_one (by positivity)]
  exact_mod_cast v

theorem positive_exponent [Nonempty V] {G : Finset (Finset V)}
    (hr : 2 ≤ r) (hg : ∀ e ∈ G, e.card = r) (hp : 0 < edgeD r G)
    (hc : 0 < homD F G) :
    log (homD F G) / log (edgeD r G) ∈ spectrum r F := by
  have lp := Real.log_neg hp (edgeD_lt hg hr)
  refine ⟨div_nonneg_of_nonpos (Real.log_nonpos hc.le (homD_le _ _)) lp.le,
    V,inferInstance,inferInstance,G,hg,hc,?_⟩
  rw [Real.rpow_def_of_pos hp,mul_div_cancel₀ _ lp.ne,Real.exp_log hc]

theorem exponent_forall [Nonempty V] {G : Finset (Finset V)}
    (hr : 2 ≤ r) (h : Partite F part) (hg : ∀ e ∈ G, e.card = r)
    (hp : 0 < edgeD r G) :
    edgeD r G ^ exponent r F ≤ homD F G := by
  have hc : 0 < homD F G := (pow_pos hp _).trans_le (hom_bound (by omega) h hg)
  have he := le_csSup ⟨_,spectrum_le hr h⟩ (positive_exponent hr hg hp hc)
  refine (Real.rpow_le_rpow_of_exponent_ge hp (edgeD_lt hg hr).le he).trans_eq ?_
  rw [Real.rpow_def_of_pos hp,mul_div_cancel₀ _ (Real.log_neg hp (edgeD_lt hg hr)).ne,
    Real.exp_log hc]

end FormalResearch.Discrete.Paths
