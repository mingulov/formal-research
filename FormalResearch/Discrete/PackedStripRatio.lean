import FormalResearch.Discrete.PackedStripMinimum

/-!
# The ordered error ratio detects exactly the size of the norm kernel
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra Trice K]
  {s t l : ℕ} (β : K ≃ₗ[Trice] Signal (2*s))

theorem strip_order_ratio (h : 2*(3*l-1)=3^s+1) (p : 2≤s) {f : K → Signal t}
    {B : normFixed K s →+ Signal t} (e : FactorsOn β l f B) :
    (3^s-1)*stripMiss l f + Fintype.card (StripReturns K l) =
      Fintype.card (StripReturns K l)*stripMass B 0 := by
  let R := (3:ℕ)^s
  let N := Fintype.card (StripReturns K l)
  let D := stripMiss l f
  have y := strip_order_exact β h p e
  have c : 3^(2*s)-1=(R+1)*(R-1) := by
    have g : 0<R := by unfold R;positivity
    rw [two_mul,pow_add]
    change R*R-1=(R+1)*(R-1)
    rw [Nat.mul_sub,Nat.add_mul,one_mul,mul_one]
    omega
  rw [c,← strip_mass] at y
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos R)
  change (R+1)*((R-1)*D+N)=(R+1)*(N*stripMass B 0)
  rw [mul_add,← mul_assoc,mul_left_comm (R+1) N]
  exact y

include β in
theorem strip_size (h : 2*(3*l-1)=3^s+1) (p : 2≤s) (d : t≤s)
    (B : normFixed K s →+ Signal t) :
    3^(s-t) ≤ stripMass B 0 ∧ (stripMass B 0=3^(s-t) ↔ Function.Surjective B) := by
  have b (y) : stripMass B y ≤ stripMass B 0 := by
    rw [strip_kernel_iff B y]
    split <;> omega
  have w := sum_le_sum (s:=univ) (fun y _ => b y)
  have u := strip_onto B
  rw [strip_all_mass,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,strip_card,
    strip_fixed β h p] at w
  rw [strip_card,strip_fixed β h p] at u
  have v : (3:ℕ)^s=3^t*3^(s-t) := by rw [← pow_add,Nat.add_sub_of_le d]
  rw [v] at w u
  have r : 0<(3:ℕ)^t := by positivity
  exact ⟨Nat.le_of_mul_le_mul_left w r,by rw [← u];exact
    ⟨fun c => by rw [c],fun c => Nat.eq_of_mul_eq_mul_left r c⟩⟩

end FormalResearch.Discrete.Tight.Packed
