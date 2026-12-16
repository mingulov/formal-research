import FormalResearch.Discrete.FanPairs

/-!
# The branching count governs the logarithmic loss

At fixed maximum degree the log of the optimal simultaneous loss
is of the order of the number of branching earlier vertices. Even
the lower test uses one pair of binary laws for all patterns.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def penalty (k : ℕ) := (1 - (1-height k)^2/16)⁻¹

theorem height_lt (k : ℕ) : height k < 1 := by
  unfold height
  exact sub_lt_self _ (by positivity)

theorem penalty_pos (k : ℕ) : 0 < 1 - (1-height k)^2/16 := by
  nlinarith [height_lt k,height_lower k]

theorem penalty_gt (k : ℕ) : 1 < penalty k := by
  rw [penalty,one_lt_inv₀ (penalty_pos k)]
  exact sub_lt_self _ (by have g := sub_pos.mpr (height_lt k); positivity)

theorem fee_cut (k : ℕ) {a b : ℝ} (eq : a * (1-b) = height k - b)
    (link : b = (1-height k)/8) :
    a/height k + (b/height k^k)^2 ≤ 1 - (1-height k)^2/16 := by
  let P := height k
  have g : (1:ℝ)/2 ≤ P := height_lower _
  have f : P < 1 := height_lt _
  have p : 0 < P := by linarith
  have c : b = (1-P)/8 := link
  have n : 0 < b := by linarith
  have v : b < 1 := by linarith
  have w : P*(1-b) ≤ 1 := (mul_le_of_le_one_right p.le (by linarith)).trans f.le
  have a₀ : a/P ≤ 1-(1-P)*b := by
    rw [div_le_iff₀ p]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr v)
    have z := mul_le_mul_of_nonneg_left w (mul_nonneg (sub_nonneg.mpr f.le) n.le)
    change a*(1-b) = P-b at eq
    linarith only [eq,z]
  have v₀ : b/(P^k) ≤ 2*b := by
    rw [div_le_iff₀ (pow_pos p k)]
    nlinarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ P^k from height_power k le_rfl) n.le]
  have z := pow_le_pow_left₀ (div_nonneg n.le (pow_nonneg p.le _)) v₀ 2
  change a/P + (b/P^k)^2 ≤ 1 - (1-P)^2/16
  rw [c] at a₀ z ⊢
  linarith only [a₀,z]

theorem binary_uniform_lower (k : ℕ) :
    ∃ p q : Law Bool, Paths.density (sides p q) binary = height k ∧
      ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
      (∀ j, (parents A j).card ≤ k) → ∀ C, Atomic A (sides p q) binary C →
      penalty k ^ (forks A).card ≤ C^(2*k) := by
  let P := height k
  have g : (1:ℝ)/2 ≤ P := height_lower _
  have f : P < 1 := height_lt _
  have hp : 0 < P := by linarith
  let b := (1-P)/8
  have b₀ : 0 < b := by unfold b; linarith
  have b₁ : b < P := by unfold b; linarith
  have n : 0 < 1-b := by linarith
  let a := (P-b)/(1-b)
  have e : a*(1-b) = P-b := div_mul_cancel₀ _ n.ne'
  have a₀ : 0 ≤ a := div_nonneg (sub_nonneg.mpr b₁.le) n.le
  have a₁ : a ≤ 1 := (div_le_iff₀ n).mpr (by linarith)
  let p := coin a a₀ a₁
  let q := coin b b₀.le (b₁.trans f).le
  have dens : density p q relation = P := by
    rw [coin_density]
    linarith only [e]
  refine ⟨p,q,(side_density _ _).trans dens,?_⟩
  intro I E _ _ A h C caps
  obtain ⟨t,⟨w⟩,s⟩ := many_pairs A h
  have z := charge_packing w (by rw [dens]; exact hp) caps
  rw [dens,show p.p true = a from rfl,show q.p true = b from rfl] at z
  have r : 0 ≤ a/P + (b/P^k)^2 := by positivity
  have nn := nonneg_of_mul_nonneg_left (zero_le_one.trans z) (by positivity)
  have j := z.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r (fee_cut k e rfl) t) nn)
  have lower : penalty k ^ t ≤ C := by
    rw [penalty,inv_pow,← one_div,div_le_iff₀ (pow_pos (penalty_pos _) _)]
    exact j
  exact (pow_le_pow_right₀ (penalty_gt k).le s).trans
    (by rw [pow_mul]; exact pow_le_pow_left₀ (by have := penalty_gt k; positivity) lower _)

def Universal (A : Pattern 2 I E) (C : ℝ) :=
  ∀ {V : Type} [Fintype V] (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop),
    0 < Paths.density p R → Atomic A p R C

theorem fork_rate {A : Pattern 2 I E} (h : Bounded A k) :
    Universal A (UnitPrice k ^ ((forks A).card * k)) ∧
    ∀ C, Universal A C → penalty k ^ (forks A).card ≤ C^(2*k) := by
  refine ⟨fun _ _ hp => fork_upper h hp,?_⟩
  intro C hc
  obtain ⟨p,q,dens,m⟩ := binary_uniform_lower k
  exact m A h.1 C (hc _ _ (by rw [dens]; linarith [height_lower k]))

abbrev Family :=
  ∀ {I E : Type} [Fintype I] [DecidableEq I], Pattern 2 I E → Prop

theorem bounded_iff_forks (F : Family) (k : ℕ)
    (degree : ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
      F A → Bounded A k) :
    (∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
      F A → Universal A C) ↔
    (∃ b : ℕ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E),
      F A → (forks A).card ≤ b) := by
  constructor
  · rintro ⟨C,c⟩
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C^(2*k)) (penalty_gt k)
    refine ⟨n,?_⟩
    intro I E _ _ A h
    by_contra! e
    have low := (fork_rate (degree A h)).2 _ (c A h)
    exact hn.not_ge ((pow_le_pow_right₀ (penalty_gt k).le e.le).trans low)
  · rintro ⟨b,t⟩
    refine ⟨UnitPrice k ^ (b*k),?_⟩
    intro I E _ _ A h V _ p R hp
    exact enlarge (fork_upper (degree A h) hp)
      (pow_le_pow_right₀ (unit_ge k) (Nat.mul_le_mul_right k (t A h)))

end FormalResearch.Discrete.Paths.Fan
