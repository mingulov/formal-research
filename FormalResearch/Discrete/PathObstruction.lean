import FormalResearch.Discrete.PathLee

/-!
# Why the partite domain cannot be discarded

A zero-density obstruction alone would not answer the question:
Definition 1.2 keeps *positive* densities. Use a complete r-partite
core with a thin extra layer containing a copy of the pattern. Every
nonpartite solution must hit the thin layer at least once.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths
open FormalResearch.Discrete.Tight Real Finset
open scoped Classical

variable {r n : ℕ} {I X : Type} [Fintype I] [Fintype X]

theorem union_mass (p : Law X) (A : I → X → Prop) :
    p.mass (fun x => ∃ i, A i x) ≤ ∑ i, p.mass (A i) := by
  unfold Law.mass
  rw [← av_sum p univ (fun x i => if A i x then 1 else 0)]
  apply p.av_le
  intro x
  have nn (i : I) (_ : i ∈ univ) : (0 : ℝ) ≤ if A i x then 1 else 0 := by split <;> simp
  by_cases h : ∃ i, A i x
  · rw [if_pos h]
    obtain ⟨i,hi⟩ := h
    simpa only [hi,if_true] using single_le_sum nn (mem_univ i)
  rw [if_neg h]
  exact sum_nonneg nn

theorem uniform_coordinate [Nonempty X] (i : I) (B : X → Prop) :
    (uniform (I → X)).mass (fun x => B (x i)) = (uniform X).mass B := by
  let A (j : I) (x : X) := j = i → B x
  have all : (fun x => B (x i)) = (fun x : I → X => ∀ j, A j (x j)) := by
    funext x
    exact propext ⟨fun h j e => e.symm ▸ h,fun h => h i rfl⟩
  rw [all,← block_uniform,block_mass,prod_eq_single i]
  · simp [A]
  · intro j _ hj
    simp [A,hj,Law.mass,Law.av_const]
  exact fun h => (h (mem_univ _)).elim

abbrev Layer (r : ℕ) (I : Type) (n : ℕ) := Fin r × Option I × Fin (n+1)

def thin (v : Layer r I n) := v.2.2 = 0

def obstruction (r : ℕ) (I : Type) [Fintype I] (n : ℕ) : Finset (Finset (Layer r I n)) :=
  univ.filter fun e => e.card = r ∧
    ((∀ i : Fin r, ∃ v ∈ e, v.1 = i) ∨ (∀ v ∈ e, thin v))

theorem mem_obstruction {e : Finset (Layer r I n)} :
    e ∈ obstruction r I n ↔ e.card = r ∧
      ((∀ i : Fin r, ∃ v ∈ e, v.1 = i) ∨ (∀ v ∈ e, thin v)) := by
  simp [obstruction]

theorem obstruction_uniform (r : ℕ) (I : Type) [Fintype I] (n : ℕ) :
    ∀ e ∈ obstruction r I n, e.card = r := fun _ h => (mem_filter.mp h).2.1

theorem thin_mass [NeZero r] (I : Type) [Fintype I] (n : ℕ) :
    (uniform (Layer r I n)).mass thin = ((n:ℝ)+1)⁻¹ := by
  rw [← independent_uniform,Law.independent_mass]
  simp only [thin]
  rw [← independent_uniform (X := Option I) (Y := Fin (n+1))]
  simp only [Law.independent_mass,Law.mass_single,Law.av_const]
  simp [uniform]

theorem obstruction_edge [NeZero r] (I : Type) [Fintype I] (n : ℕ) :
    (1 / (r:ℝ))^r ≤ edgeD r (obstruction r I n) := by
  let X := Option I × Fin (n+1)
  let : DecidableEq (Layer r I n) := fun _ _ => Classical.propDecidable _
  let a (z : Fin r → X) : Fin r → Layer r I n := fun i => (i,z i)
  have m (z : Fin r → X) : a z ∈ ordered r (obstruction r I n) := by
    refine mem_filter.mpr ⟨mem_univ _,mem_obstruction.mpr ⟨?_,Or.inl ?_⟩⟩
    · have inj : Function.Injective (a z) := fun _ _ e => congrArg Prod.fst e
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    exact fun i => ⟨a z i,mem_image_of_mem _ (mem_univ i),rfl⟩
  have inj : Function.Injective a := fun _ _ e =>
    funext fun i => congrArg Prod.snd (congrFun e i)
  have cmp := card_le_card_of_injOn (s := univ) a (fun z _ => m z) inj.injOn
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at cmp
  rw [edgeD,← ordered_card (obstruction_uniform r I n)]
  have eq : Fintype.card (Layer r I n) = r * Fintype.card X := by
    rw [Fintype.card_prod,Fintype.card_fin]
  rw [eq,Nat.cast_mul,mul_pow,div_pow,one_pow]
  have hr : 0 < r := NeZero.pos r
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have le : (Fintype.card X:ℝ)^r ≤ ((ordered r (obstruction r I n)).card : ℝ) := by
    exact_mod_cast cmp
  rw [one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right le (by positivity)

variable {F : Finset (Finset I)}

theorem obstruction_pos [NeZero r] (hf : ∀ e ∈ F, e.card = r) (n : ℕ) :
    0 < homD F (obstruction r I n) := by
  let : DecidableEq (Layer r I n) := fun _ _ => Classical.propDecidable _
  let a : I → Layer r I n := fun v => (0,some v,0)
  have inj : Function.Injective a := fun _ _ e => Option.some.inj (congrArg (fun z => z.2.1) e)
  have h : Hom F (obstruction r I n) a := by
    intro e he
    refine mem_obstruction.mpr ⟨?_,Or.inr ?_⟩
    · rw [card_image_of_injective _ inj,hf _ he]
    intro z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    rfl
  have hn : Nonempty {x // Hom F (obstruction r I n) x} := ⟨⟨a,h⟩⟩
  unfold homD
  positivity

theorem must_hit (hf : ∀ e ∈ F, e.card = r)
    (np : ¬∃ part : I → Fin r, Partite F part)
    (x : I → Layer r I n) (hx : Hom F (obstruction r I n) x) :
    ∃ i, thin (x i) := by
  let : DecidableEq (Layer r I n) := fun _ _ => Classical.propDecidable _
  by_contra! h
  apply np
  refine ⟨fun i => (x i).1,?_⟩
  intro e he i
  have surj : Function.Surjective (fun v : ↥e => (x v.val).1) := by
    intro j
    rcases (mem_obstruction.mp (hx e he)).2 with good|bad
    · obtain ⟨z,hz,hj⟩ := good j
      obtain ⟨v,m,rfl⟩ := mem_image.mp hz
      exact ⟨⟨v,m⟩,hj⟩
    have pos : 0 < e.card := (hf _ he).symm ▸ Fin.pos j
    obtain ⟨v,m⟩ := card_pos.mp pos
    exact (h v (bad _ (mem_image_of_mem _ m))).elim
  have inj := ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨surj,by rw [Fintype.card_coe,Fintype.card_fin,hf _ he]⟩).1
  obtain ⟨v,hv⟩ := surj i
  exact ⟨v.val,⟨v.property,hv⟩,fun w hw =>
    congrArg Subtype.val (inj (a₁ := ⟨w,hw.1⟩) (hw.2.trans hv.symm))⟩

theorem obstruction_upper [NeZero r] (hf : ∀ e ∈ F, e.card = r)
    (np : ¬∃ part : I → Fin r, Partite F part) (n : ℕ) :
    homD F (obstruction r I n) ≤ (Fintype.card I:ℝ) / ((n:ℝ)+1) := by
  let p := uniform (I → Layer r I n)
  have eq : homD F (obstruction r I n) = p.mass (Hom F (obstruction r I n)) := by
    rw [homD,mass_uniform,Fintype.card_fun,Nat.cast_pow]
  rw [eq]
  refine ((p.mass_le (must_hit hf np)).trans
    (union_mass p (fun i x => thin (x i)))).trans_eq ?_
  simp only [p,uniform_coordinate,thin_mass,sum_const,card_univ,nsmul_eq_mul,div_eq_mul_inv]

theorem obstruction_gap (hr : 2 ≤ r) (hf : ∀ e ∈ F, e.card = r)
    (np : ¬∃ part : I → Fin r, Partite F part) (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : Finset (Finset V)),
      (∀ e ∈ G, e.card = r) ∧ 0 < edgeD r G ∧ 0 < homD F G ∧
        homD F G < edgeD r G ^ k := by
  let : NeZero r := ⟨by omega⟩
  let c := (1 / (r:ℝ))^r
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((Fintype.card I:ℝ) / c^k)
  have he := obstruction_edge (r := r) I n
  refine ⟨Layer r I n,inferInstance,inferInstance,obstruction r I n,obstruction_uniform _ _ _,
    hc.trans_le he,obstruction_pos hf n,(obstruction_upper hf np n).trans_lt ?_⟩
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ hc.le he k)
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ (pow_pos hc k)).mp (hn.trans (by linarith))

theorem unbounded_nonpartite (hr : 2 ≤ r) (hf : ∀ e ∈ F, e.card = r)
    (np : ¬∃ part : I → Fin r, Partite F part) :
    ∀ b : ℝ, ∃ s ∈ spectrum r F, b < s := by
  intro b
  obtain ⟨k,hk⟩ := exists_nat_gt b
  obtain ⟨W,fw,nw,G,hg,hp,hc,small⟩ := obstruction_gap hr hf np k
  let s := log (homD F G) / log (edgeD r G)
  refine ⟨s,positive_exponent hr hg hp hc,hk.trans ?_⟩
  by_contra! h
  have le := Real.rpow_le_rpow_of_exponent_ge hp (edgeD_lt hg hr).le h
  unfold s at le
  rw [Real.rpow_natCast,Real.rpow_def_of_pos hp,
    mul_div_cancel₀ _ (Real.log_neg hp (edgeD_lt hg hr)).ne,Real.exp_log hc] at le
  exact small.not_ge le

/-- Boundedness is exactly partiteness, even though the defining
spectrum omits all hosts with zero homomorphism density. -/
theorem bounded_iff_partite (hr : 2 ≤ r) (hf : ∀ e ∈ F, e.card = r) :
    BddAbove (spectrum r F) ↔ ∃ part : I → Fin r, Partite F part := by
  constructor
  · rintro ⟨b,hb⟩
    by_contra np
    obtain ⟨s,hs,gt⟩ := unbounded_nonpartite hr hf np b
    exact gt.not_ge (hb hs)
  rintro ⟨_,h⟩
  exact ⟨_,spectrum_le hr h⟩

end FormalResearch.Discrete.Paths
