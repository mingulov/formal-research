import FormalResearch.Discrete.PathDegree
import FormalResearch.Discrete.TightExponent

/-!
# From product relations to ordinary hypergraph homomorphisms

The pattern and host are finite sets of unordered edges. A partite
coloring is a bijection from each edge onto the r colors; arbitrary
isolated vertices are allowed. A homomorphism assigns all vertices,
not merely those in edges. The diagonal projection below discards
only the artificial unused slots in the rectangular sampler.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths
open FormalResearch.Discrete.Tight Real Finset
open scoped Classical

variable {r Δ : ℕ} {I V : Type} {F : Finset (Finset I)} {part : I → Fin r}

def Partite (F : Finset (Finset I)) (part : I → Fin r) :=
  ∀ e ∈ F, ∀ i, ∃! v, v ∈ e ∧ part v = i

def degree (F : Finset (Finset I)) (v : I) := (F.filter (fun e => v ∈ e)).card

def slots (h : Partite F part) : Pattern r I ↥F :=
  fun i e => Classical.choose (h e.val e.property i).exists

theorem slots_spec (h : Partite F part) (i : Fin r) (e : ↥F) :
    slots h i e ∈ e.val ∧ part (slots h i e) = i :=
  Classical.choose_spec (h e.val e.property i).exists

theorem slots_all (h : Partite F part) (e : ↥F) {v : I} (hv : v ∈ e.val) :
    slots h (part v) e = v :=
  (h e.val e.property _).unique (slots_spec h _ _) ⟨hv,rfl⟩

theorem partite_uniform (h : Partite F part) : ∀ e ∈ F, e.card = r := by
  intro e he
  let a := fun i => slots h i ⟨e,he⟩
  have inv (i : Fin r) : part (a i) = i := (slots_spec h i _).2
  have eq : univ.image a = e := by
    ext v
    constructor
    · intro m
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact (slots_spec h i _).1
    exact fun m => mem_image.mpr ⟨part v,mem_univ _,slots_all h _ m⟩
  exact eq ▸ (card_image_of_injective _ (Function.LeftInverse.injective inv)).trans
    (by simp)

theorem slots_middle (h : Partite F part)
    (hd : ∀ v, 0 < (part v).val → (part v).val + 1 < r → degree F v ≤ Δ) :
    Middle (slots h) Δ := by
  intro i hi hj v
  by_cases hv : part v = i
  · have cmp : (star (slots h) i v).card ≤ degree F v := by
      apply card_le_card_of_injOn Subtype.val
      · intro e he
        exact mem_filter.mpr ⟨e.property,(mem_filter.mp he).2 ▸ (slots_spec h i e).1⟩
      exact Subtype.val_injective.injOn
    exact cmp.trans (hd v (hv.symm ▸ hi) (hv.symm ▸ hj))
  have z : star (slots h) i v = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    exact hv ((mem_filter.mp he).2 ▸ (slots_spec h i e).2)
  simp [z]

def Hom (F : Finset (Finset I)) (G : Finset (Finset V)) (x : I → V) :=
  ∀ e ∈ F, e.image x ∈ G

def diagonal (part : I → Fin r) (x : Assignment r I V) := fun v => x (part v) v

variable [Fintype V] {G : Finset (Finset V)}

theorem slots_fits (h : Partite F part) (x : Assignment r I V) :
    fits (slots h) (fun u => u ∈ ordered r G) x ↔ Hom F G (diagonal part x) := by
  have images (e : ↥F) :
      univ.image (fun i => x i (slots h i e)) = e.val.image (diagonal part x) := by
    ext z
    constructor
    · intro m
      obtain ⟨i,_,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨slots h i e,(slots_spec h i e).1,by
        dsimp only [diagonal]; rw [(slots_spec h i e).2]⟩
    intro m
    obtain ⟨v,hv,rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨part v,mem_univ _,by rw [slots_all h e hv]; rfl⟩
  constructor
  · intro a e he
    rw [← images ⟨e,he⟩]
    exact (mem_filter.mp (a ⟨e,he⟩)).2
  intro a e
  exact mem_filter.mpr ⟨mem_univ _,(images e).symm ▸ a e.val e.property⟩

variable [Fintype I]

def homD (F : Finset (Finset I)) (G : Finset (Finset V)) :=
  (Fintype.card {x // Hom F G x} : ℝ) / (Fintype.card V:ℝ)^Fintype.card I

variable [Nonempty V]

omit [Fintype I] in
theorem ordered_density (hg : ∀ e ∈ G, e.card = r) :
    density (fun _ : Fin r => uniform V) (fun x => x ∈ ordered r G) = edgeD r G := by
  rw [density,block_uniform,mass_uniform,Fintype.card_coe,Fintype.card_fun,
    Fintype.card_fin,ordered_card hg,edgeD,Nat.cast_pow]

theorem diagonal_mass (part : I → Fin r) (B : (I → V) → Prop) :
    (prior (fun _ : Fin r => uniform V)).mass (fun x => B (diagonal part x)) =
      (uniform (I → V)).mass B := by
  let g (v : I) := (part v,v)
  have inj : Function.Injective g := fun _ _ e => congrArg Prod.snd e
  have eq := block_restrict (uniform V) g inj
  rw [block_uniform,block_uniform] at eq
  simp only [prior,block_uniform]
  rw [← uniform_equiv (Equiv.curry (Fin r) I V),Law.mass_map,← eq,Law.mass_map]
  rfl

theorem pattern_density (h : Partite F part) (G : Finset (Finset V)) :
    (prior (fun _ : Fin r => uniform V)).mass (fits (slots h) (fun u => u ∈ ordered r G)) =
      homD F G := by
  have eq : fits (slots h) (fun u => u ∈ ordered r G) =
      fun x => Hom F G (diagonal part x) := funext fun x => propext (slots_fits h x)
  rw [eq,diagonal_mass,mass_uniform,Fintype.card_fun,Nat.cast_pow,homD]

theorem hom_bound (hr : 0 < r) (h : Partite F part) (hg : ∀ e ∈ G, e.card = r) :
    edgeD r G ^ count (slots h) ≤ homD F G := by
  rw [← ordered_density hg,← pattern_density h G]
  exact path_bound hr _ _ _

theorem hom_linear (hr : 0 < r) (h : Partite F part) (hg : ∀ e ∈ G, e.card = r)
    (hd : ∀ v, 0 < (part v).val → (part v).val + 1 < r → degree F v ≤ Δ) :
    edgeD r G ^ (F.card * factor r Δ) ≤ homD F G := by
  rw [← ordered_density hg,← pattern_density h G,← Fintype.card_coe F]
  exact bounded_relations hr _ (slots_middle h hd) _ _

end FormalResearch.Discrete.Paths
