import FormalResearch.Discrete.FanReservedMarks

/-!
# The binary lower bound multiplies pointwise

The remaining mass after paying for a true center is constrained
both by an all-leaf pin and by a mixed pin on that same component.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


theorem scale_orValue (hp : 0 < P) {X Y Z N Q : ℝ} (xn : 0 ≤ X) (x : X ≤ N)
    (cover : X ≤ Y+Z) (low : Z ≤ Q)
    (hi : P*Y ≤ N*universalShare P q) (l : P^d*Q ≤ N*(P*q)^d)
    (m : P^(d+1)*Z ≤ N*((P*q)^d*(1-universalShare P q))) :
    X ≤ N * orValue d P q := by
  have n := xn.trans x
  have u : Y ≤ N*(universalShare P q/P) := by
    rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm]
    exact hi
  have v : Z ≤ N*q^d := by
    apply low.trans
    apply le_of_mul_le_mul_left _ (pow_pos hp d)
    rw [mul_pow,mul_left_comm] at l
    exact l
  have w : Z ≤ N*((1-universalShare P q)/P*q^d) := by
    apply le_of_mul_le_mul_left _ (pow_pos hp (d+1))
    refine m.trans_eq ?_
    rw [mul_pow,pow_succ]
    field_simp
  have z : X ≤ N*orCost d P q := by
    rw [orCost]
    simp only [mul_add,mul_min_of_nonneg _ _ n]
    exact cover.trans (add_le_add u (le_min v w))
  unfold orValue
  split
  · rw [mul_min_of_nonneg _ _ n,mul_one]
    exact le_min x z
  · rwa [mul_one]

theorem reserved_insert (g : DisjointStars D) (n : i ∉ S) (hp : 0 < P)
    (a : α₀.p true = universalShare P q) (b : β₀.p true = P*q)
    (ok : ∀ z, 0 < μ.p z → fits D binary z)
    (h : ReservedBound D S (sides α₀ β₀) P C μ) :
    ReservedBound D (insert i S) (sides α₀ β₀) P (C * orValue (children D i).card P q) μ := by
  intro T r x
  rw [mul_right_comm C]
  have z := h T (fun j hj => r j (mem_insert_of_mem hj)) x
  by_cases hd : 2 ≤ (children D i).card
  · have ne : (children D i).Nonempty := card_pos.mp (by omega)
    have t := reserved_mark g ne n r h (U:={i}) (J:=∅) Subset.rfl (empty_subset _) x true
    have l := reserved_mark g ne n r h (U:=∅) (J:=children D i) (empty_subset _) Subset.rfl x true
    have m := reserved_mark g ne n r h (U:={i}) (J:=children D i) Subset.rfl Subset.rfl x false
    have f : α₀.p false = 1-universalShare P q := by
      have j := α₀.total
      rw [Fintype.sum_bool,a] at j
      linarith
    simp only [card_empty,card_singleton,zero_add,add_zero,pow_one,pow_zero,one_mul,mul_one,
      a,b,f] at t l m
    obtain ⟨k,y⟩ := marked_split g i ok T x
    have pn := pow_nonneg hp.le (Paths.price (paths D) T)
    have c := mul_le_mul_of_nonneg_left k pn
    rw [mul_add] at c
    exact scale_orValue hp (mul_nonneg pn (Law.mass_nonneg _ _)) z c
      (mul_le_mul_of_nonneg_left y pn) t l m
  rw [orValue,if_neg hd,mul_one]
  exact z
end FormalResearch.Discrete.Paths.Fan
