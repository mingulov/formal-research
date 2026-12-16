import FormalResearch.Discrete.PackedAllowance

/-!
# Independent products of correlated triggers

Flatten a vector of vector-valued signals. The normalized return
probability is multiplicative for this product operation.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r s t l m q : ℕ} {J : Type}


def trans (I B A : Type) : (I → B → A) ≃ (B → I → A) where
  toFun x j i := x i j
  invFun x i j := x j i
  left_inv _ := rfl
  right_inv _ := rfl

def flatten (a : Fin q → Signal t) : Signal (t*q) :=
  fun i => a (grid t q i).1 (grid t q i).2

def amplify (p : Law (Signal t)) (q : ℕ) : Law (Signal (t*q)) :=
  (block (fun _ : Fin q => p)).map flatten

theorem flatten_zero {I : Type} [Fintype I] (x : I → Fin q → Signal t) :
    (∑ i, flatten (x i)) = 0 ↔ ∀ j, (∑ i, x i j) = 0 := by
  constructor
  · intro h j
    funext a
    have H := congrFun h ((grid t q).symm (j,a))
    simp only [Finset.sum_apply,flatten,Equiv.apply_symm_apply,Pi.zero_apply] at H ⊢
    exact H
  intro h
  funext a
  simpa only [Finset.sum_apply,flatten,Pi.zero_apply] using
    congrFun (h (grid t q a).1) (grid t q a).2

theorem volume_power (p : Law (Signal t)) (l q : ℕ) :
    volume l (amplify p q) = volume l p ^ q := by
  let I := Fin 3 × Fin l
  let A (x : I → Signal t) := ∑ i, x i = 0
  let C := block (fun _ : I => p)
  let T := trans I (Fin q) (Signal t)
  have sw : (block (fun _ : I => block (fun _ : Fin q => p))).mass
      (fun x => (∑ i, flatten (x i)) = 0) =
      (block (fun _ : Fin q => C)).mass (fun x => ∀ j, A (x j)) := by
    unfold Law.mass Law.av
    rw [← Equiv.sum_comp T]
    apply sum_congr rfl
    intro x _
    simp only [block,C,prod_comm (s:=univ (α:=I)) (t:=univ (α:=Fin q)),flatten_zero]
    by_cases z : ∀ j, (∑ i, x i j) = 0
    · rw [if_pos z,if_pos (show ∀ j, A (T x j) from z)]
      rfl
    rw [if_neg z,if_neg (show ¬ ∀ j, A (T x j) from z)]
    rfl
  rw [volume,amplify,block_map (fun _ : I => block (fun _ : Fin q => p))
    (fun _ => flatten),Law.mass_map]
  change (3:ℝ)^(t*q) * (block (fun _ : I => block (fun _ : Fin q => p))).mass
    (fun x => (∑ i, flatten (x i)) = 0) = _
  rw [sw,block_mass _ (fun _ => A),prod_const,card_univ,Fintype.card_fin,
    pow_mul,← mul_pow]
  rfl

theorem volume_pos (l : ℕ) (p : Law (Signal t)) : 0 < volume l p := by
  obtain ⟨x,hx⟩ := p.exists_pos
  let I := Fin 3 × Fin l
  let D := block (fun _ : I => p)
  have z : ∑ _ : I, x = 0 := by
    funext j
    rw [Finset.sum_apply,sum_const,card_univ]
    simp [I,nsmul_eq_mul,show (3:Trice) = 0 by decide]
  have ok : D.mass (fun y => ∑ i, y i = 0) ≥ D.mass (fun y => y = fun _ => x) :=
    D.mass_le fun y e => by rw [e]; exact z
  rw [Law.mass_single] at ok
  have pos : 0 < D.p (fun _ => x) := prod_pos (s:=univ (α:=I)) (fun _ _ => hx)
  exact mul_pos (by positivity) (pos.trans_le ok)

end FormalResearch.Discrete.Tight.Packed
