import FormalResearch.Discrete.TightCycle

/-!
# Consecutive r-windows on the ordinary cyclic vertex set

Flat labels are assigned on Fin ((m+2)*r). A hyperedge is a set of
labels; membership of each set of r consecutive labels is required.
No division by the dihedral symmetries, no exclusion of repetitions
between windows, and no independence assumption on windows.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Finset
open scoped Classical

variable {V : Type} {r m : ℕ}

def shift (i : Fin ((m+2)*r)) (k : Fin r) : Fin ((m+2)*r) :=
  i + finProdFinEquiv ((0 : Fin (m+2)),k)

theorem shift_val (i : Fin ((m+2)*r)) (k : Fin r) :
    (shift i k).val = (i.val+k.val) % ((m+2)*r) := by
  rw [shift,Fin.val_add]
  change (i.val + (k.val + r*0)) % _ = _
  simp

theorem shift_block (i : Fin (m+2)) (j k : Fin r) :
    shift (finProdFinEquiv (i,j)) k =
      finProdFinEquiv (if (j+k).val < j.val then i+1 else i, j+k) := by
  apply Fin.ext
  rw [shift_val]
  change (j.val + r*i.val + k.val) % ((m+2)*r) =
    (j+k).val + r * (if (j+k).val < j.val then i+1 else i).val
  have bounds : r*(i.val+1) ≤ (m+2)*r := by
    rw [mul_comm (m+2)]
    exact Nat.mul_le_mul_left _ i.isLt
  have jr := j.isLt
  have kr := k.isLt
  rw [Fin.val_add]
  by_cases small : j.val+k.val < r
  · rw [Nat.mod_eq_of_lt small,if_neg (by omega),Nat.mod_eq_of_lt (by nlinarith)]
    omega
  have wrap : (j.val+k.val)%r = j.val+k.val-r := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [wrap,if_pos (by omega)]
  by_cases last : i < Fin.last (m+1)
  · rw [Fin.val_add_one_of_lt last]
    have room : r*(i.val+2) ≤ (m+2)*r := by
      rw [mul_comm (m+2)]
      apply Nat.mul_le_mul_left
      rw [Fin.lt_def,Fin.val_last] at last
      omega
    rw [Nat.mod_eq_of_lt (by nlinarith)]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have e : i = Fin.last (m+1) := Fin.eq_last_of_not_lt last
  rw [e,Fin.last_add_one,Fin.val_zero,mul_zero,add_zero,Fin.val_last]
  rw [Nat.mul_comm (m+2) r,Nat.mul_add r m 2,Nat.mul_add r m 1,Nat.mul_one]
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

def blocks (m r : ℕ) (V : Type) :
    (Fin ((m+2)*r) → V) ≃ (Fin (m+2) → Fin r → V) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl V)).trans (Equiv.curry _ _ _)

def Flat (G : Finset (Finset V)) (x : Fin ((m+2)*r) → V) : Prop :=
  ∀ i, univ.image (fun k : Fin r => x (shift i k)) ∈ G

def ordered [Fintype V] (r : ℕ) (G : Finset (Finset V)) :=
  univ.filter (fun x : Fin r → V => univ.image x ∈ G)

def cycleHoms [Fintype V] (r m : ℕ) (G : Finset (Finset V)) :=
  Fintype.card {x : Fin ((m+2)*r) → V // Flat (r:=r) (m:=m) G x}

theorem shift_image [NeZero r] (x : Fin ((m+2)*r) → V) (i : Fin (m+2)) (j : Fin r) :
    (univ.image (fun k => x (shift (finProdFinEquiv (i,j)) k))) =
      univ.image (mixedWord (blocks m r V x i) (blocks m r V x (i+1)) j.val) := by
  let f := mixedWord (blocks m r V x i) (blocks m r V x (i+1)) j.val
  have e : (fun k => x (shift (finProdFinEquiv (i,j)) k)) = f ∘ (fun k => j+k) := by
    funext k
    rw [shift_block,Function.comp_apply]
    unfold f mixedWord
    split <;> rfl
  rw [e,← image_image,image_univ_of_surjective (fun b => ⟨b-j,add_sub_cancel j b⟩)]

theorem flat_iff [Fintype V] [NeZero r] (G : Finset (Finset V)) (x : Fin ((m+2)*r) → V) :
    Flat (r:=r) (m:=m) G x ↔ Windows (ordered r G) m (blocks m r V x) := by
  constructor
  · intro h i j
    have := h (finProdFinEquiv (i,j))
    rw [shift_image] at this
    exact mem_filter.mpr ⟨mem_univ _,this⟩
  intro h i
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [shift_image]
  exact (mem_filter.mp (h a b)).2

/-- For an r-uniform hypergraph the numerator on the left counts all
orderings of its edges; the right counts literal labelled homomorphisms. -/
theorem tight_hypergraph [Fintype V] [Nonempty V] (G : Finset (Finset V))
    (hr : 2 ≤ r) (m : ℕ) :
    (((ordered r G).card:ℝ) / (Fintype.card V:ℝ)^r) ^ (r*(m+2) + (r+1)*2^r - 4*r) ≤
      (cycleHoms r m G : ℝ) / (Fintype.card V:ℝ)^((m+2)*r) := by
  let : NeZero r := ⟨by omega⟩
  have e : cycleHoms r m G = homCount (ordered r G) m :=
    Fintype.card_congr (Equiv.subtypeEquiv (blocks m r V) (flat_iff G))
  rw [e,Nat.mul_comm (m+2) r]
  exact tight_cycle _ hr m

end FormalResearch.Discrete.Tight
