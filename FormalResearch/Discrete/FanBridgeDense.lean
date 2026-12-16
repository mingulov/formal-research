import FormalResearch.Discrete.FanBridgeTree

/-!
# Dense central trees: conditioning alone pays for every cylinder
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}
variable {t k : ℕ} {F : V → V → ℝ} {T : Scope 2 I} {z : Assignment 2 I V}

omit [Fintype V] in
theorem brush_mark_one (R : (Fin 2 → V) → Prop) (x y : V) :
    brushMark R x y ≤ 1 := by
  unfold brushMark
  split <;> norm_num

theorem brush_dense_mark (hp : 0 < P) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (s t k : ℕ) (x y : V) :
    brushBill s P p R (fun _ _ => 1) t k x y ≤ P^(t+k) * brushMark R x y := by
  obtain ⟨a,b⟩ := brush_row (R:=R) (p 0) x
  obtain ⟨c,d⟩ := brush_col (R:=R) (p 1) y
  have n := brush_mark_nn R x y
  have u : P^t * brushRow R (p 0) x ^ (1-t) ≤ P^t :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ a b)
  have v : P^k * brushCol R (p 1) y ^ (s-1-k) ≤ P^k :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ c d)
  unfold brushBill
  rw [mul_one,mul_assoc,pow_add,mul_comm (_*_) (brushMark R x y)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul u v (by positivity) (by positivity)) n

theorem brush_dense_one (hp : 0 < P) (pl : P ≤ 1) (p : Fin 2 → Law V)
    (R : (Fin 2 → V) → Prop) (s t k : ℕ) (x y : V) :
    brushBill s P p R (fun _ _ => 1) t k x y ≤ 1 :=
  (brush_dense_mark hp p R s t k x y).trans
    ((mul_le_of_le_one_right (by positivity) (brush_mark_one R x y)).trans
      (pow_le_one₀ hp.le pl))

theorem brush_dense_leaf (hs : 2 ≤ s) (hp : 0 < P) (pl : P ≤ 1)
    (e : Paths.density p R = P) (t k : ℕ) (x : V) :
    (p 0).av (brushBill s P p R (fun _ _ => 1) t k x) ≤ P := by
  rcases Nat.eq_zero_or_pos (t+k) with z|z
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp z
    refine le_trans ?_ ((brush_means p R).2.trans e).le
    apply Law.av_le
    intro y
    simp only [brushBill,pow_zero,one_mul,mul_one,Nat.sub_zero,pow_one]
    obtain ⟨n,l⟩ := brush_col (R:=R) (p 1) y
    have m := (mul_le_of_le_one_right (brush_mark_nn R x y)
      (brush_row (R:=R) (p 0) x).2).trans (brush_mark_one R x y)
    refine (mul_le_of_le_one_left (pow_nonneg n _) m).trans ?_
    simpa only [pow_one] using pow_le_pow_of_le_one n l (show 1 ≤ s-1 by omega)
  apply Law.av_bound
  intro y
  refine (brush_dense_mark hp p R s t k x y).trans
    ((mul_le_of_le_one_right (by positivity) (brush_mark_one R x y)).trans ?_)
  simpa only [pow_one] using pow_le_pow_of_le_one hp.le pl (show 1 ≤ t+k from z)

theorem brush_dense_offer (hs : 2 ≤ s) (hp : 0 < P) (pl : P ≤ 1)
    (e : Paths.density p R = P) (b : retained s ≤ P^(s-1)) :
    BrushOffer s P p R (fun _ _ => 1) (loss s * brushTotal s P p R (fun _ _ => 1)) := by
  have u := brush_tree hs hp e
  have g : P^2 ≤ loss s * brushTotal s P p R (fun _ _ => 1) := by
    rw [loss,le_inv_mul_iff₀ (retained_spec hs).1]
    refine le_trans ?_ u
    rw [show s+1 = (s-1)+2 by omega,pow_add]
    exact mul_le_mul_of_nonneg_right b (by positivity)
  constructor
  · intro t k _ _
    rcases Nat.eq_zero_or_pos (t+k) with z|z
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp z
      exact le_mul_of_one_le_left ((pow_nonneg hp.le _).trans u) (loss_ge hs)
    apply le_trans _ g
    have j : P^(t+k) ≤ P := by
      simpa only [pow_one] using pow_le_pow_of_le_one hp.le pl (show 1 ≤ t+k from z)
    have a := (p 1).av_le (f:=fun x => (p 0).av (brushBill s P p R (fun _ _ => 1) t k x))
      (g:=fun x => (p 0).av (fun y => P^(t+k) * brushMark R x y))
      (fun x => Law.av_le _ (brush_dense_mark hp p R s t k x))
    refine a.trans ?_
    simp only [Law.av_scale]
    rw [← show brushRow R (p 0) = fun x => (p 0).av (brushMark R x) from rfl,
      (brush_means p R).1,e,sq]
    exact mul_le_mul_of_nonneg_right j hp.le
  · intro t k _ _ x
    refine le_trans ?_ g
    rw [sq]
    exact mul_le_mul_of_nonneg_left (brush_dense_leaf hs hp pl e t k x) hp.le
  · intro t k _ _ y
    exact (mul_le_of_le_one_right (by positivity)
      (Law.av_bound _ (fun x => brush_dense_one hp pl p R s t k x y))).trans
        ((pow_le_pow_of_le_one hp.le pl hs).trans g)
  intro t k _ _ x y
  exact (mul_le_of_le_one_right (by positivity) (brush_dense_one hp pl p R s t k x y)).trans
    ((pow_le_pow_of_le_one hp.le pl (show 2 ≤ 1+s by omega)).trans g)

end FormalResearch.Discrete.Paths.Fan
