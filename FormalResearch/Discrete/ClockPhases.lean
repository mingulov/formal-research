import FormalResearch.Discrete.ClockSolvability

/-!
# Counting the possible vertex phases

If all window sums are prescribed, one initial block with its sum
prescribed determines all the phases. Also, summing over blocks gives
exactly the same sum for every cut, regardless of the initial block.
Thus phase constraints force the mask and trigger conditions.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

abbrev Phases (l r : ℕ) := Fin l → Fin r → Duo

/-- A response can read all IDs, but must be a fixed function of them.
The single-clock and multi-clock experiments instantiate this same interface. -/
class Readout (T : Type) (k : outParam ℕ) (J : outParam Type) where
  read : T → (Role k → J) → Duo

instance {k : ℕ} {J : Type} : Readout (Tables k J) k J :=
  ⟨fun T => response T.1 T.2⟩

instance {k : ℕ} {J : Type} : Readout ((Role k → J) → Duo) k J :=
  ⟨id⟩

variable {k r l : ℕ} [NeZero l] {J : Type} {loc : Role k ≃ Fin r}
variable {u : Fin l → Role k → J} {W : Type} [Readout W k J] {T : W}

def Consistent (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (T : W) (Y : Phases l r) : Prop :=
  ∀ i, ∀ h ≤ r, ∑ j, mixedWord (Y i) (Y (i+1)) h j = Readout.read T (seen loc u h i)

theorem Consistent.total {Y : Phases l r} (h : Consistent loc u T Y) (d : ℕ) (hd : d ≤ r) :
    (∑ i, Readout.read T (seen loc u d i)) = ∑ j, ∑ i, Y i j := by
  simp_rw [← h _ d hd]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases e : j.val < d
  · simp only [mixedWord,if_pos e]
    exact Equiv.sum_comp (Equiv.addRight 1) (fun i => Y i j)
  simp only [mixedWord,if_neg e]

theorem Consistent.no_changes {T : Tables k J} {Y : Phases l r} (h : Consistent loc u T Y) :
    ∀ a, changes loc u T.1 T.2 a = 0 := by
  intro a
  have e := (h.total ((loc a).val+1) (loc a).isLt).trans
    (h.total (loc a).val (loc a).isLt.le).symm
  change (∑ i, response T.1 T.2 (seen loc u ((loc a).val+1) i)) =
    ∑ i, response T.1 T.2 (seen loc u (loc a).val i) at e
  simp only [changes,stepDiff,← Prod.fst_sum,← Prod.snd_sum,e,sub_self,Prod.mk_zero_zero]

theorem one_missing {A : Type} [AddCommGroup A] {x y : Fin r → A}
    (j : Fin r) (s : ∑ u, x u = ∑ u, y u) (h : ∀ i, i ≠ j → x i = y i) : x j = y j := by
  have t : ∑ i ∈ univ.erase j, x i = ∑ i ∈ univ.erase j, y i :=
    sum_congr rfl fun i hi => h i (mem_erase.mp hi).1
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add univ y (mem_univ j),t] at s
  exact add_left_cancel s

theorem phase_next {x y z : Fin r → Duo}
    (h : ∀ d ≤ r, ∑ j, mixedWord x y d j = ∑ j, mixedWord x z d j) : y = z := by
  have eq (d : ℕ) (hd : d ≤ r) : ∀ j : Fin r, j.val < d → y j = z j := by
    induction d with
    | zero => intro j hj; omega
    | succ d ih =>
      intro j hj
      by_cases small : j.val < d
      · exact ih (by omega) j small
      have e := one_missing j (h (d+1) hd) (by
        intro i hi
        have v : i.val ≠ j.val := fun t => hi (Fin.ext t)
        unfold mixedWord
        split
        · exact ih (by omega) i (by omega)
        rfl)
      simpa only [mixedWord,if_pos hj] using e
  exact funext fun j => eq r le_rfl j j.isLt

theorem phase_det {m : ℕ} {u : Fin (m+2) → Role k → J} {Y Z : Phases (m+2) r}
    (h : Consistent loc u T Y) (g : Consistent loc u T Z)
    (j : Fin r) (e : ∀ i, i ≠ j → Y 0 i = Z 0 i) : Y = Z := by
  have start : Y 0 = Z 0 := by
    have same := (h 0 0 (Nat.zero_le _)).trans (g 0 0 (Nat.zero_le _)).symm
    simp [mixedWord] at same
    funext i
    by_cases v : i = j
    · exact v ▸ one_missing j same e
    exact e i v
  funext i
  induction i using Fin.induction with
  | zero => exact start
  | succ i ih =>
    have v : i.castSucc + 1 = i.succ := Fin.ext
      (Fin.val_add_one_of_lt (Fin.castSucc_lt_last i))
    apply phase_next (x:=Z i.castSucc)
    intro d hd
    have same := (h i.castSucc d hd).trans (g i.castSucc d hd).symm
    rwa [v,ih] at same

theorem phase_cap {m : ℕ} (loc : Role k ≃ Fin r) (u : Fin (m+2) → Role k → J)
    (T : W) :
    (uniform (Phases (m+2) r)).mass (Consistent loc u T) ≤
      (9:ℝ)^(r-1) / 9^(r*(m+2)) := by
  let j := loc (core 0)
  let f : {Y // Consistent loc u T Y} → Outside j → Duo := fun Y a => Y.val 0 a.val
  have inject : Function.Injective f := by
    intro x y he
    exact Subtype.ext (phase_det x.property y.property j (fun i hi =>
      congrFun he ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩))
  have card := Fintype.card_le_of_injective f inject
  have d : Fintype.card Duo = 9 := by rw [Fintype.card_prod,ZMod.card]
  rw [Fintype.card_fun,d,Fintype.card_coe,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at card
  rw [mass_uniform]
  have size : Fintype.card (Phases (m+2) r) = 9^(r*(m+2)) := by
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,d,← pow_mul]
  rw [size,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)

end FormalResearch.Discrete.Tight
