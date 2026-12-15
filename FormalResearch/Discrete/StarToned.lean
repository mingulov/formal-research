import FormalResearch.Discrete.StarFrozen

/-!
# Averaging the static colors

Refold all assignments, not just assignments without ID collisions.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}

variable [Fintype C] [AddCommGroup C] [Fintype J] {W : Type} [Readout W k J]

theorem static_mass (m r : ℕ) (C : Type) [Fintype C] [Nonempty C] :
    (uniform (Layout (m+2) r C)).mass Static ≤
      (Fintype.card C:ℝ)^r / (Fintype.card C:ℝ)^(r*(m+2)) := by
  let g : {z : Layout (m+2) r C // Static z} → Fin r → C := fun z => z.val 0
  have inj : Function.Injective g := fun x y e => Subtype.ext (funext fun i =>
    (x.property i).trans (e.trans (y.property i).symm))
  have card := Fintype.card_le_of_injective g inj
  rw [Fintype.card_fun (α:=Fin r),Fintype.card_fin] at card
  rw [mass_uniform,Fintype.card_fun (α:=Fin (m+2)),Fintype.card_fun (α:=Fin r),
    Fintype.card_fin,Fintype.card_fin,← pow_mul,Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)

def tonedRate (T : Fin q → W) (z : Layout (m+2) r C) (x : Layout (m+2) r J) :=
  (uniform (Codes q (m+2) r)).mass (fun Y => Windows (ordered r (shade T C)) m (blend z x Y))

theorem toned_eq [Nonempty J] (hr : r = k+3) (T : Fin q → W) (m : ℕ) :
    cycleD r m (shade T C) = (uniform (Layout (m+2) r C)).av (fun z =>
      (uniform (Layout (m+2) r J)).av (tonedRate T z)) := by
  have e : cycleHoms r m (shade T C) = homCount (ordered r (shade T C)) m := by
    let : NeZero r := ⟨by omega⟩
    exact Fintype.card_congr (Equiv.subtypeEquiv (blocks m r (Dyed C J q)) (flat_iff (shade T C)))
  have d := mass_uniform (Windows (ordered r (shade T C)) m)
  rw [← uniform_equiv (refold (m+2) r q C J),Law.mass_map,← independent_uniform,
    ← independent_uniform,Law.independent_mass] at d
  simp only [Law.independent_mass] at d
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    ← pow_mul,Nat.cast_pow,Nat.mul_comm] at d
  rw [cycleD,e]
  exact d.symm

theorem toned_le (hr : r = k+3) (T : Fin q → W) (z : Layout (m+2) r C)
    (x : Layout (m+2) r J) :
    tonedRate T z x ≤ (if Static z then passRate T (assign k z) x else 0) := by
  split
  · exact Law.mass_le _ fun Y h => (pass_static hr z x Y h).2
  next h => exact (Law.mass_empty _ fun Y a => h (pass_static hr z x Y a).1).le

end FormalResearch.Discrete.Tight.Star
