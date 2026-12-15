import FormalResearch.Discrete.FanMaskLaw

/-!
# Exact common volume of a masked target

On collision-free assignments every required key in a table
is distinct. Consequently their permissions multiply.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {m : ℕ} [NeZero m]

theorem table_slice (v : V) (q : V → Law Bool) (Y : Finset (CardKey V m)) :
    (tableLaw m v q).mass (fun y => ∀ k ∈ Y, y.2.2 k = true) =
      ∏ k ∈ Y, (q k.2).p true := by
  let G (k : CardKey V m) (b : Bool) := k ∈ Y → b = true
  rw [tableLaw,Law.mass_map]
  refine (block_mass (fun k : CardKey V m => q k.2) G).trans ?_
  rw [← prod_subset (subset_univ Y) ?_]
  · apply prod_congr rfl
    intro k hk
    simp only [G,hk,true_implies,Law.mass_single]
  · intro k _ h
    simp [G,h,Law.mass,Law.av_const]

theorem mask_density (m : ℕ) [NeZero m] (w : Law V) (v : V) (q : V → Law Bool) :
    Paths.density (maskPrior m w v q) maskPair = w.av (fun a => (q a).p true) := by
  rw [← row_mean]
  have z := Law.av_map (tagLaw m w) readTag (fun a => (q a).p true)
  rw [tag_type] at z
  refine Eq.trans ?_ z.symm
  apply Law.av_congr
  intro x _
  have g := table_slice v q ({readKey x} : Finset (CardKey V m))
  simp at g
  exact g

omit [Fintype I] [DecidableEq I] in
theorem mask_volume (w : Law V) (v : V) (q : V → Law Bool) (U : Finset I)
    (x : I → CardTag V m) (n : ¬ tagRepeat U x) :
    volume (maskPrior m w v q) maskPair U x = ∏ i ∈ U, (q (readTag (x i))).p true := by
  let j (i : I) := readKey (x i)
  have f : Set.InjOn j (↑U : Set I) := by
    intro i hi k hk e
    by_contra g
    exact n ⟨(⟨i,hi⟩,⟨k,hk⟩),g,congrArg (Prod.fst : CardKey V m → Letter m) e⟩
  have t := table_slice v q (U.image j)
  rw [prod_image f] at t
  simp only [forall_mem_image] at t
  exact t

end FormalResearch.Discrete.Paths.Fan
