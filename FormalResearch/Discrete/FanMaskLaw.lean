import FormalResearch.Discrete.FanMixedTest

/-!
# A heterogeneous mask target

Each earlier letter carries a type and an independent uniform
identifier. Each later letter is an independent permission table,
with the acceptance rate allowed to depend on the type.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


abbrev CardKey (V : Type) (m : ℕ) := Letter m × V

abbrev CardTag (V : Type) (m : ℕ) := Inc m × V × (CardKey V m → Bool)

variable {m : ℕ} [NeZero m]

def tagLaw (m : ℕ) [NeZero m] (w : Law V) : Law (CardTag V m) :=
  ((printLaw m).independent w).map (fun z => (z.1,z.2,fun _ => false))

def tableLaw (m : ℕ) [NeZero m] (v : V) (q : V → Law Bool) : Law (CardTag V m) :=
  (block (fun k : CardKey V m => q k.2)).map (fun y => ((0,∅),v,y))

def maskPrior (m : ℕ) [NeZero m] (w : Law V) (v : V) (q : V → Law Bool) :=
  sides (tagLaw m w) (tableLaw m v q)

def readTag (x : CardTag V m) : V := x.2.1

def readKey (x : CardTag V m) : CardKey V m := (x.1.1,x.2.1)

def maskPair (z : Fin 2 → CardTag V m) := (z 0).2.2 (readKey (z 1)) = true

theorem tag_type (m : ℕ) [NeZero m] (w : Law V) :
    (tagLaw m w).map readTag = w := by
  apply Law.ext_p
  intro x
  rw [← Law.mass_single,Law.mass_map,tagLaw,Law.mass_map,Law.independent_mass]
  change (printLaw m).av (fun _ => w.mass (fun y => y = x)) = _
  rw [Law.av_const,Law.mass_single]

theorem tag_label (m : ℕ) [NeZero m] (w : Law V) :
    (tagLaw m w).map Prod.fst = printLaw m := by
  apply Law.ext_p
  intro x
  rw [← Law.mass_single,Law.mass_map,tagLaw,Law.mass_map,Law.independent_mass]
  change (printLaw m).av (fun z => w.mass (fun _ => z = x)) = _
  rw [← (printLaw m).mass_single x]
  apply Law.av_congr
  intro z _
  by_cases h : z = x <;> simp [h,Law.mass,Law.av_const]

def tagRepeat (U : Finset I) (x : I → CardTag V m) :=
  collision U fun i => (x i).1

theorem tag_repeat_cost (m : ℕ) [NeZero m] (w : Law V) (U : Finset I) :
    (iid I (tagLaw m w)).mass (tagRepeat U) ≤ (U.card:ℝ)^2*shortfall m := by
  let g := fun _ : I => (Prod.fst : CardTag V m → Inc m)
  have e := block_map (fun _ : I => tagLaw m w) g
  change block (fun _ : I => (tagLaw m w).map Prod.fst) = _ at e
  rw [tag_label] at e
  have v := collision_mass m U
  rw [iid,e,Law.mass_map] at v
  exact v

theorem tag_trial (m : ℕ) [NeZero m] (w : Law V) (U : Finset I)
    (f : V → ℝ) (L : ℝ) :
    (iid I (tagLaw m w)).av (fun x => payoff L (∑ i ∈ U, f (readTag (x i)))) =
      trialValue U.card L w f := by
  let g := fun _ : I => (readTag : CardTag V m → V)
  have e := block_map (fun _ : I => tagLaw m w) g
  change block (fun _ : I => (tagLaw m w).map readTag) = _ at e
  rw [tag_type] at e
  have z := iid_reindex U rfl w f (payoff L)
  rw [iid,e,Law.av_map] at z
  exact z

end FormalResearch.Discrete.Paths.Fan
