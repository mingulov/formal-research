import FormalResearch.Discrete.PackedReturn

/-!
# Successive independent charges

The required value of the last mask may depend on all previous
draws. It need not be independent of the earlier constraints.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


theorem price_chain {α β : Type} [Fintype α] [Fintype β] (p : Law α) (q : Law β)
    (A : α → Prop) (B : α → β → Prop) {b : ℝ} (h : ∀ x, q.mass (B x) = b) :
    (p.independent q).mass (fun z => A z.1 ∧ B z.1 z.2) = b * p.mass A := by
  rw [Law.independent_mass]
  conv_rhs => rw [Law.mass,← Law.av_scale]
  apply p.av_congr
  intro x _
  by_cases a : A x
  · simp only [a,true_and,↓reduceIte,mul_one]
    exact h x
  rw [if_neg a,mul_zero]
  exact q.mass_empty (fun _ hx => a hx.1)

variable [Fintype J] [NeZero l] (loc : Role k ≃ Fin r) {u : Fin l → Role k → J}

theorem array_uniform {W : Type} [Fintype W] [DecidableEq W] (a b : W → Role k) (h : ∀ i, a i ≠ b i)
    (hl : 2 ≤ l) (hu : LocallyClean u) (goal : W → Trice) :
    (uniform (W → PairTable J)).mass
      (fun M => (fun i => pairDiff loc u (a i) (b i) (M i)) = goal) =
      ((3:ℝ)^Fintype.card W)⁻¹ := by
  let f (M : W → PairTable J) (i : W) := pairDiff loc u (a i) (b i) (M i)
  have plus (M N : W → PairTable J) : f (M+N) = f M + f N :=
    funext (fun i => pairDiff_add _ _ _ _ _ _)
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨M,hM⟩ := Classical.axiomOfChoice fun i => near_pair_onto loc hl hu (h i) (z i)
    exact ⟨M,funext hM⟩
  have g := ((uniform _).map f).mass_single goal
  rw [Law.mass_map,uniform_add f plus onto] at g
  simpa only [uniform,Trice,Fintype.card_fun,ZMod.card,Nat.cast_pow,Nat.cast_ofNat] using g

abbrev Half (s : ℕ) (J : Type) := Lights s J × Covers s J × Spokes s J

def lightLaw (s : ℕ) (J : Type) [Fintype J] (p : Law Trice) : Law (Lights s J) :=
  block (fun _ : Pair s => signals J p)

def halfLaw (s : ℕ) (J : Type) [Fintype J] (p : Law Trice) : Law (Half s J) :=
  (lightLaw s J p).independent ((uniform (Covers s J)).independent (uniform (Spokes s J)))

def Passed (f : LayoutOf k s) (loc : Role k ≃ Fin r) (u : Fin l → Role k → J) (x : Half s J) :=
  AllReturn f loc u x.1 ∧ differences f loc u x.2.1 = wanted f loc u x.1 ∧
    rays f loc u x.2.2 = owed f loc u x.1 x.2.1

theorem mask_given (f : LayoutOf k s) (hl : 2 ≤ l) (hu : LocallyClean u)
    (B : Lights s J) :
    ((uniform (Covers s J)).independent (uniform (Spokes s J))).mass (fun z =>
      differences f loc u z.1 = wanted f loc u B ∧ rays f loc u z.2 = owed f loc u B z.1) =
      ((3:ℝ)^s)⁻¹ * (3^count s)⁻¹ := by
  have a (M : Covers s J) : (uniform (Spokes s J)).mass
      (fun N => rays f loc u N = owed f loc u B M) = ((3:ℝ)^s)⁻¹ := by
    have z := array_uniform loc (atLeaf f) (fun _ => center f) (center_ne f) hl hu (owed f loc u B M)
    rw [Fintype.card_fin] at z
    exact z
  have b : (uniform (Covers s J)).mass (fun M => differences f loc u M = wanted f loc u B) =
      ((3:ℝ)^count s)⁻¹ :=
    array_uniform loc (fun g : Pair s => atLeaf f (lo g)) (fun g => atLeaf f (hi g))
      (fun g => leaf_ne f g.property.ne) hl hu (wanted f loc u B)
  rw [← b]
  exact price_chain (uniform (Covers s J)) (uniform (Spokes s J))
    (fun M => differences f loc u M = wanted f loc u B) (fun M N => rays f loc u N = owed f loc u B M) a

theorem pass_factor (f : LayoutOf k s) (hl : 2 ≤ l) (hu : LocallyClean u) (p : Law Trice) :
    (halfLaw s J p).mass (Passed f loc u) =
      ((3:ℝ)^s)⁻¹ * (3^count s)⁻¹ * (lightLaw s J p).mass (AllReturn f loc u) := by
  refine price_chain (lightLaw s J p)
    ((uniform (Covers s J)).independent (uniform (Spokes s J)))
    (AllReturn f loc u) (b:=((3:ℝ)^s)⁻¹ * (3^count s)⁻¹) (fun B z =>
    differences f loc u z.1 = wanted f loc u B ∧ rays f loc u z.2 = owed f loc u B z.1) ?_
  exact mask_given loc f hl hu

end FormalResearch.Discrete.Tight.Packed
