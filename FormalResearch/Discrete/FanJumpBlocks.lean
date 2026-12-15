import FormalResearch.Discrete.FanJumpFormula

/-!
# Realizing the comparison on any sufficiently large square table

One full row, a main singleton, and N tagged singletons. Make the
earlier and later multiplicities different on the same alphabet.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V X : Type} [Fintype V] [Fintype X] [Nonempty X]
variable {N H S C T n : ℕ}

theorem count_clones (X : Type) [Fintype X] [Nonempty X] (m : V → ℕ)
    (a : ∑ v, m v = Fintype.card X) :
    ∃ f : X → V, ∀ v, ((uniform X).map f).p v = (m v:ℝ)/(Fintype.card X:ℝ) := by
  let e : X ≃ Σ v, Fin (m v) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma,a])
  refine ⟨fun x => (e x).1,fun v => ?_⟩
  have b := e.sum_comp (fun i => if i.1 = v then (Fintype.card X:ℝ)⁻¹ else 0)
  rw [Fintype.sum_sigma] at b
  have z : ((uniform X).map (fun x => (e x).1)).p v =
      ∑ i : X, if (e i).1 = v then (Fintype.card X:ℝ)⁻¹ else 0 := by simp [Law.map,uniform]
  rw [z,b,sum_eq_single v]
  · simp [div_eq_mul_inv]
  · intro j _ h
    simp [h]
  simp

abbrev JumpLabel (N : ℕ) := Unit ⊕ Unit ⊕ Fin N

def jumpVector (N : ℕ) {A : Type} (h s t : A) : JumpLabel N → A
  | .inl _ => h
  | .inr (.inl _) => s
  | .inr (.inr _) => t

def jumpTable (N : ℕ) (z : Fin 2 → JumpLabel N) := z 1 = .inl () ∨ z 0 = z 1

theorem jump_sum {A : Type} [AddCommMonoid A] (N : ℕ) (h s t : A) :
    ∑ v, jumpVector N h s t v = h + (s + N • t) := by
  simp [Fintype.sum_sum_type,jumpVector]

def JumpBlocks (p : Fin 2 → Law (JumpLabel N)) (n H S C T : ℝ) :=
  (p 1).p = jumpVector N (H/n) ((n-H-N*C)/n) (C/n) ∧
  (p 0).p = jumpVector N ((n-S-N*T)/n) (S/n) (T/n)

theorem jump_clones (X : Type) [Fintype X] [Nonempty X]
    (a : H + N*C ≤ Fintype.card X) (b : S + N*T ≤ Fintype.card X) :
    ∃ f : Fin 2 → X → JumpLabel N,
      JumpBlocks (fun j => (uniformPair X j).map (f j)) (Fintype.card X) H S C T := by
  let n := Fintype.card X
  have u : H + N*C ≤ n := a
  have v : S + N*T ≤ n := b
  obtain ⟨i,g⟩ := count_clones X (jumpVector N H (n-H-N*C) C) (by
    rw [jump_sum,smul_eq_mul]; change _ = n; omega)
  obtain ⟨j,l⟩ := count_clones X (jumpVector N (n-S-N*T) S T) (by
    rw [jump_sum,smul_eq_mul]; change _ = n; omega)
  refine ⟨sides i j,?_,?_⟩
  · funext x
    refine (g x).trans ?_
    have e : ((n-H-N*C:ℕ):ℝ) = (n:ℝ)-H-N*C := by
      rw [Nat.cast_sub (by omega : N*C ≤ n-H),Nat.cast_sub (by omega : H ≤ n),Nat.cast_mul]
    rcases x with _|(_|_) <;> simp only [jumpVector,e,n]
  funext x
  refine (l x).trans ?_
  have e : ((n-S-N*T:ℕ):ℝ) = (n:ℝ)-S-N*T := by
    rw [Nat.cast_sub (by omega : N*T ≤ n-S),Nat.cast_sub (by omega : S ≤ n),Nat.cast_mul]
  rcases x with _|(_|_) <;> simp only [jumpVector,e,n]

end FormalResearch.Discrete.Paths.Fan
