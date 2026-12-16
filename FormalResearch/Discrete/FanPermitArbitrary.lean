import FormalResearch.Discrete.FanPermitQuery

/-!
# Independent sampling with arbitrary, possibly unbounded, alphabet caps
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem permit_cap (r : parents A j = U) (ne : U.Nonempty) (v : SpreadAll A n C)
    {m : ℕ} [NeZero m] (size : 2^m ≤ n) : (m:ℝ) ≤ 2*C := by
  obtain ⟨P,lo,hi,b⟩ := permit_half_root (show 1 ≤ U.card from card_pos.mpr ne)
  have hp : 0 < P := by linarith
  have pl : P ≤ 1 := hi.trans (sub_le_self _ (by positivity))
  let q := coin P hp.le pl
  have z : Fintype.card (Fin m → Bool) ≤ n := by simpa [Fintype.card_fun] using size
  exact permit_bit_paid r hp (q:=q) b (v hp z (permitCube m q) permitBit (permit_bit_density m q))

variable {ι : Type} {m n copies N : ι → ℕ}

theorem permit_cap_required (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (v : ∀ k, SpreadAll (clusterPattern (copies k) (m k) (n k)) (N k) C) :
    ∃ M : ℕ, ∀ k, N k ≤ M := by
  obtain ⟨b,h⟩ := exists_nat_gt (max (2*C) 0)
  have c : 2*C < b := (le_max_left _ _).trans_lt h
  have z : (0:ℝ) < b := (le_max_right _ _).trans_lt h
  let _ : NeZero b := ⟨(Nat.cast_pos.mp z).ne'⟩
  refine ⟨2^b,?_⟩
  intro k
  have r := cluster_shape (hd k) (s k)
  obtain ⟨i,t⟩ := r.nonempty
  exact le_of_not_gt fun e => c.not_ge (permit_cap (cluster_repeats r i t)
    ⟨_,(cluster_shared r).1⟩ (v k) e.le)

/-- No a priori cap bound. Even a single row of arbitrary positive width
forces bounded alphabet caps for independent sampling. -/
theorem permit_all_iff (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k) :
    (∃ C : ℝ, ∀ k, SpreadAll (clusterPattern (copies k) (m k) (n k)) (N k) C) ↔
      (∃ M : ℕ, ∀ k, N k ≤ M) ∧ spreadRates m n copies N := by
  constructor
  · rintro ⟨C,v⟩
    have b := permit_cap_required hd s v
    obtain ⟨M,size⟩ := b
    exact ⟨⟨M,size⟩,(spread_finite_iff hd s size).mp
      ((spread_finite_independent hd s size).mpr ⟨C,v⟩)⟩
  rintro ⟨⟨M,size⟩,u⟩
  exact spread_sufficient hd s size u

end FormalResearch.Discrete.Paths.Fan
