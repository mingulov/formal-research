import FormalResearch.Discrete.StarSheetMean

/-!
# One order for the full physical cycle

Adjacent r-windows have a common chart on the shared r−1 IDs.
The overlap induces a unique order even with remote repetitions.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


variable {W : Type} [Readout W k J] {T : Fin q → W} {σ : Atlas k J}
variable {g : Role k ≃ Fin r} [Fintype J] {v : Layout (m+2) r (Token q J)}

theorem realized_run (hr : r = k+3) (hit : Windows (ordered r (sheet σ T)) m v)
    (i : Fin (m+2)) (start : Realizes σ T (v i ∘ g)) (d : ℕ) (hd : d ≤ r) :
    Realizes σ T (mixedWord (v i) (v (i+1)) d ∘ g) := by
  induction d with
  | zero =>
    rw [show mixedWord (v i) (v (i+1)) 0 = v i from funext fun a => by simp [mixedWord]]
    exact start
  | succ d ih =>
    have next : mixedWord (v i) (v (i+1)) (d+1) ∈ ordered r (sheet σ T) := by
      rcases hd.eq_or_lt with h|h
      · rw [h,show mixedWord (v i) (v (i+1)) r = v (i+1) from
          funext fun a => by simp [mixedWord,a.isLt]]
        exact hit.member (by omega) _
      exact hit i ⟨d+1,h⟩
    obtain ⟨h,hh⟩ := (sheet_iff hr _).mp next
    have e : g = h := by
      refine mapped_agree (x:=Prod.fst ∘ mixedWord (v i) (v (i+1)) d)
        (y:=Prod.fst ∘ mixedWord (v i) (v (i+1)) (d+1))
        (ih (by omega)).1 hh.1 ⟨d,hd⟩ ?_
      intro j hj
      have ne : j.val ≠ d := fun z => hj (Fin.ext z)
      simp [mixedWord,show j.val < d+1 ↔ j.val < d by omega]
    rwa [e]

theorem realized_cycle (hr : r = k+3) (hit : Windows (ordered r (sheet σ T)) m v) :
    ∃ loc : Role k ≃ Fin r, ∀ i d, d ≤ r →
      Realizes σ T (mixedWord (v i) (v (i+1)) d ∘ loc) := by
  obtain ⟨loc,h⟩ := (sheet_iff hr _).mp (hit.member (by omega) 0)
  refine ⟨loc,fun i => realized_run hr hit i ?_⟩
  induction i using Fin.induction with
  | zero => exact h
  | succ i ih =>
    have z := realized_run hr hit i.castSucc ih r le_rfl
    have u : i.castSucc + 1 = i.succ := Fin.ext
      (Fin.val_add_one_of_lt (Fin.castSucc_lt_last i))
    rwa [show mixedWord (v i.castSucc) (v (i.castSucc+1)) r = v (i.castSucc+1) from
      funext fun a => by simp [mixedWord,a.isLt],u] at z

def attach (x : Spot l r → J) (Y : Codes q l r) : Layout l r (Token q J) :=
  fun i j => (x (i,j),fun t => Y t i j)

def refit (l r q : ℕ) (J : Type) :
    (Spot l r → J) × Codes q l r ≃ Layout l r (Token q J) where
  toFun p := attach p.1 p.2
  invFun v := (fun z => (v z.1 z.2).1,fun t i j => (v i j).2 t)
  left_inv _ := rfl
  right_inv _ := rfl

def Sealed [NeZero l] (x : Spot l r → J) (g : Role k ≃ Fin r) (σ : Atlas k J) :=
  ∀ i : Fin l, ∀ j : Fin r, Mapped σ ((x ∘ visible i j.val) ∘ g)

def ReturnRun (x : Spot (m+2) r → J) (g : Role k ≃ Fin r) (T : Fin q → W)
    (Y : Codes q (m+2) r) :=
  ∀ t, Consistent g (byRole g (rows x)) (T t) (Y t)

theorem required (hr : r = k+3) (x : Spot (m+2) r → J) (Y : Codes q (m+2) r)
    (hit : Windows (ordered r (sheet σ T)) m (attach x Y)) :
    ∃ g : Role k ≃ Fin r, Sealed x g σ ∧ ReturnRun x g T Y := by
  obtain ⟨g,hg⟩ := realized_cycle hr hit
  let z (i : Fin (m+2)) (d : ℕ) := mixedWord (attach x Y i) (attach x Y (i+1)) d
  have eq (i : Fin (m+2)) (d : ℕ) : Prod.fst ∘ (z i d ∘ g) = (x ∘ visible i d) ∘ g := by
    funext j
    simp only [Function.comp_apply,z,mixedWord,attach,visible]
    split <;> rfl
  refine ⟨g,?_,?_⟩
  · intro i j
    rw [← eq]
    exact (hg i j.val j.isLt.le).1
  intro t i d hd
  have sum := (hg i d hd).2 t
  have phase (a : Role k) :
      ((z i d ∘ g) a).2 t = mixedWord (Y t i) (Y t (i+1)) d (g a) := by
    unfold z
    simp only [Function.comp_apply,mixedWord]
    split <;> rfl
  have ids : Prod.fst ∘ (z i d ∘ g) = seen g (byRole g (rows x)) d i := by
    rw [eq]
    funext a
    simp only [Function.comp_apply,seen,byRole,rows,visible]
    split <;> rfl
  rw [← ids,← g.sum_comp (mixedWord (Y t i) (Y t (i+1)) d)]
  simp_rw [← phase]
  exact sum

theorem cycle_mean [Nonempty J] (hr : r = k+3) (m : ℕ) (σ : Atlas k J) (T : Fin q → W) :
    cycleD r m (sheet σ T) =
      (uniform (Spot (m+2) r → J)).av (fun x =>
        (uniform (Codes q (m+2) r)).mass
          (fun Y => Windows (ordered r (sheet σ T)) m (attach x Y))) := by
  have e : cycleHoms r m (sheet σ T) = homCount (ordered r (sheet σ T)) m := by
    let : NeZero r := ⟨by omega⟩
    exact Fintype.card_congr (Equiv.subtypeEquiv (blocks m r (Token q J)) (flat_iff _))
  have d := mass_uniform (Windows (ordered r (sheet σ T)) m)
  rw [← uniform_equiv (refit (m+2) r q J),Law.mass_map,← independent_uniform,
    Law.independent_mass] at d
  rw [Fintype.card_fun (α:=Fin (m+2)),Fintype.card_fun (α:=Fin r),
    Fintype.card_fin,Fintype.card_fin,← pow_mul,Nat.cast_pow,Nat.mul_comm] at d
  rw [cycleD,e]
  exact d.symm

end FormalResearch.Discrete.Tight.Star
