import FormalResearch.Discrete.TightBound

/-!
# Tight-cycle inequality in terms of actual label assignments

Block i contains r physical labels in fixed part order. A window
starting at offset k uses suffix [k,r) of block i and prefix [0,k)
of its cyclic successor. Membership is tested in fixed part order,
even if the ordered relation is not invariant under permutations.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {E V : Type} {r : ℕ}

theorem follows_iff (adj : E → E → Prop) (goal : E → Prop) (m : ℕ)
    (u : Fin (m+1) → E) :
    follows adj goal m (u 0) (fun j => u j.succ) ↔
      (∀ j : Fin m, adj (u j.castSucc) (u j.succ)) ∧ goal (u (Fin.last m)) := by
  induction m with
  | zero => simp [follows]
  | succ m ih =>
    rw [follows,Fin.forall_fin_succ,and_assoc]
    have h := ih (fun i => u i.succ)
    simp only [Fin.succ_last,Fin.succ_castSucc] at h
    simpa only [Fin.castSucc_zero,and_assoc] using and_congr_right (fun _ => h)

theorem ring_iff (adj : E → E → Prop) (m : ℕ) (u : Fin (m+2) → E) :
    ringOK adj m u ↔ ∀ i : Fin (m+2), adj (u i) (u (i+1)) := by
  have h := follows_iff adj (fun y => adj y (u 0)) m (fun j => u j.succ)
  have succ (i : Fin (m+1)) : i.castSucc + 1 = i.succ :=
    Fin.ext (Fin.val_add_one_of_lt (Fin.castSucc_lt_last i))
  rw [ringOK,Fin.forall_fin_succ']
  simp only [succ,Fin.last_add_one]
  rw [Fin.forall_fin_succ]
  simp only [Fin.succ_last,Fin.succ_castSucc] at h
  simp only [Fin.castSucc_zero,and_assoc,h]

def Windows (R : Finset (Fin r → V)) (m : ℕ) (u : Fin (m+2) → Fin r → V) : Prop :=
  ∀ i : Fin (m+2), ∀ k : Fin r, mixedWord (u i) (u (i+1)) k.val ∈ R

def homCount (R : Finset (Fin r → V)) (m : ℕ) [Fintype V] :=
  Fintype.card {u : Fin (m+2) → Fin r → V // Windows R m u}

variable {R : Finset (Fin r → V)} {m : ℕ}

theorem Windows.member (hr : 2 ≤ r) {u : Fin (m+2) → Fin r → V}
    (h : Windows R m u) (i : Fin (m+2)) : u i ∈ R := by
  have e : mixedWord (u i) (u (i+1)) 0 = u i := funext fun j => by simp [mixedWord]
  rw [← e]
  exact h i ⟨0,by omega⟩

theorem ordered_iff (u : Fin (m+2) → ↥R) :
    ringOK (Link (Subtype.val : ↥R → Fin r → V)) m u ↔ Windows R m (fun i => (u i).val) := by
  rw [ring_iff]
  constructor
  · intro h i k
    obtain ⟨z,hz⟩ := h i k.val k.isLt.le
    rw [← hz]
    exact z.property
  intro h i k hk
  by_cases e : k < r
  · exact ⟨⟨_,h i ⟨k,e⟩⟩,rfl⟩
  have v : k = r := by omega
  exact ⟨u (i+1),funext fun j => by simp [mixedWord,v,j.isLt]⟩

def labeling (R : Finset (Fin r → V)) (m : ℕ) (hr : 2 ≤ r) :
    {u : Fin (m+2) → ↥R // ringOK (Link (Subtype.val : ↥R → Fin r → V)) m u} ≃
      {u : Fin (m+2) → Fin r → V // Windows R m u} where
  toFun u := ⟨fun i => (u.val i).val,(ordered_iff _).mp u.property⟩
  invFun u := ⟨fun i => ⟨u.val i,u.property.member hr i⟩,(ordered_iff _).mpr u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Additive-constant Sidorenko exponent bound for arbitrary finite relations.
The number of blocks is m+2; there are r*(m+2) windows including wrap-around. -/
theorem tight_cycle [Fintype V] [Nonempty V] (R : Finset (Fin r → V))
    (hr : 2 ≤ r) (m : ℕ) :
    ((R.card:ℝ) / (Fintype.card V:ℝ)^r) ^ (r*(m+2) + (r+1)*2^r - 4*r) ≤
      (homCount R m : ℝ) / (Fintype.card V:ℝ)^(r*(m+2)) := by
  by_cases h : R.Nonempty
  · let : Nonempty ↥R := ⟨⟨h.choose,h.choose_spec⟩⟩
    have e := indexed_bound (w:=Subtype.val) (E:=↥R) Subtype.val_injective hr m
    rw [Fintype.card_coe,Fintype.card_congr (labeling R m hr)] at e
    exact e
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_div,
    zero_pow (show r*(m+2) + (r+1)*2^r - 4*r ≠ 0 from (exponent_pos hr m).ne')]
  positivity

end FormalResearch.Discrete.Tight
