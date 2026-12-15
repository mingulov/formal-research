import FormalResearch.Discrete.StarLinearIDs

/-!
# Random role charts on all shadows

Each proper shadow has r! possible injections into r roles. Include
one blank in the support so that a chart is just a permutation.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


abbrev Chart (k : ℕ) := Equiv.Perm (Role k)
abbrev Atlas (k : ℕ) (J : Type) := Finset (Option J) → Chart k

def omitID (x : Role k → J) (a b : Role k) := if b = a then none else some (x b)

def paper (x : Role k → J) (a : Role k) : Finset (Option J) :=
  univ.image (omitID x a)

def serial (k : ℕ) (S : Finset (Option J)) (v : Option J) : Role k :=
  if h : v ∈ S ∧ Fintype.card ↥S = Fintype.card (Role k) then
    Fintype.equivOfCardEq h.2 ⟨v,h.1⟩
  else core 0

def pose (x : Role k → J) (a b : Role k) : Role k :=
  serial k (paper x a) (omitID x a b)

def chart (x : Role k → J) (a : Role k) : Chart k :=
  if h : Function.Bijective (pose x a) then Equiv.ofBijective (pose x a) h
  else Equiv.refl _

def Mapped (σ : Atlas k J) (x : Role k → J) :=
  Function.Injective x ∧ ∀ a, σ (paper x a) = chart x a

variable {x y : Role k → J} {a b : Role k}

theorem omit_inj (h : Function.Injective x) (a : Role k) :
    Function.Injective (omitID x a) := by
  intro i j e
  by_cases u : i = a <;> by_cases v : j = a <;> simp [omitID,u,v,h.eq_iff] at e ⊢
  exact e

theorem paper_size (h : Function.Injective x) (a : Role k) :
    Fintype.card ↥(paper x a) = Fintype.card (Role k) := by
  rw [Fintype.card_coe,paper,card_image_of_injective _ (omit_inj h a),card_univ]

theorem serial_inj {S : Finset (Option J)} {u v : Option J}
    (h : Fintype.card ↥S = Fintype.card (Role k)) (a : u ∈ S) (b : v ∈ S)
    (e : serial k S u = serial k S v) : u = v := by
  rw [serial,serial,dif_pos ⟨a,h⟩,dif_pos ⟨b,h⟩] at e
  exact congrArg Subtype.val ((Fintype.equivOfCardEq h).injective e)

theorem chart_eval (h : Function.Injective x) (a b : Role k) :
    chart x a b = serial k (paper x a) (omitID x a b) := by
  have inj : Function.Injective (pose x a) := fun i j he => omit_inj h a
    (serial_inj (paper_size h a) (mem_image_of_mem _ (mem_univ i))
      (mem_image_of_mem _ (mem_univ j)) he)
  rw [chart,dif_pos (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨inj,rfl⟩)]
  rfl

theorem chart_equal (hx : Function.Injective x) (hy : Function.Injective y)
    (e : paper x a = paper y b) (g : chart x a = chart y b) :
    omitID x a = omitID y b := by
  funext i
  have t := Equiv.ext_iff.mp g i
  rw [chart_eval hx,chart_eval hy,← e] at t
  exact serial_inj (paper_size hx a) (mem_image_of_mem _ (mem_univ i))
    (by rw [e]; exact mem_image_of_mem _ (mem_univ i)) t

theorem paper_mem (v : J) : some v ∈ paper x a ↔ ∃ b, b ≠ a ∧ x b = v := by
  rw [paper,mem_image]
  constructor
  · rintro ⟨i,_,e⟩
    by_cases h : i = a
    · simp [omitID,h] at e
    exact ⟨i,h,by simpa [omitID,h] using e⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨i,mem_univ _,by simp [omitID,h]⟩

theorem paper_inj (h : Function.Injective x) : Function.Injective (paper x) := by
  intro a b e
  by_contra v
  obtain ⟨i,n,g⟩ := (paper_mem (x a)).mp
    (show some (x a) ∈ paper x a by rw [e]; exact (paper_mem _).mpr ⟨a,v,rfl⟩)
  exact n (h g)

end FormalResearch.Discrete.Tight.Star
