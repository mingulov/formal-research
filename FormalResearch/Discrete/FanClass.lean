import FormalResearch.Discrete.FanDelete

/-!
# Unit-loss classification for every bipartite pattern

Success conditioning achieves the unit cap whenever each earlier
slot sees at most one later slot. One binary half-density test family
suffices to detect every exception.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {A : Pattern 2 I E}

theorem count_deletions (h : WithoutFork A) (T : Scope 2 I) :
    (∑ j, ((parents A j).card - (keep (parents A) T j).card)) ≤
      Paths.price (paths A) T := by
  let U (j : I) := parents A j ∩ T 1
  have split : Split U := by
    intro i _ j _ ne
    exact Disjoint.mono inter_subset_left inter_subset_left (row_disjoint h ne)
  have pay : (∑ j, (U j).card) ≤ ∑ i ∈ T 1, paths A 1 i := by
    calc
      _ = ∑ i ∈ univ.biUnion U, paths A 1 i := by
        rw [sum_biUnion split]
        apply sum_congr rfl
        intro j _
        rw [sum_congr rfl (fun i (hi : i ∈ U j) => active_price (mem_inter.mp hi).1)]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
        intro i hi
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
        exact (mem_inter.mp hj).2) (fun _ _ _ => Nat.zero_le _)
  rw [Paths.price,Fin.sum_univ_two]
  refine le_trans ?_ (Nat.add_le_add_left pay _)
  rw [← univ_inter (T 0),show univ ∩ T 0 = univ.filter (fun j => j ∈ T 0) by ext; simp,
    sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [later_price]
  by_cases a : j ∈ T 0
  · simp [keep,a]
  · have g := card_sdiff_add_card_inter (parents A j) (T 1)
    simp only [keep,a,↓reduceIte,U,zero_add]
    omega

theorem restrict_mass {X : Type} [Fintype X] (p : Law X) {B : X → Prop}
    (b : 0 < p.mass B) (H : X → Prop) :
    p.mass B * (restrictLaw p B).mass H = p.mass (fun x => B x ∧ H x) := by
  unfold restrictLaw tilt
  unfold Law.mass at *
  rw [dif_pos b]
  simp only [Law.av,mul_sum] at b ⊢
  apply sum_congr rfl
  intro x _
  rw [← mul_assoc,mul_div_cancel₀ _ b.ne']
  by_cases h : B x <;> simp [h]

theorem scan_pos {U : I → Finset I} (d : Split U)
    (p : Fin 2 → Law V) {R : (Fin 2 → V) → Prop} (hp : 0 < Paths.density p R) :
    0 < (Paths.prior p).mass (scan U R) := by
  rw [scan_mass d]
  apply prod_pos
  intro j _
  have g := moment_gap (p 0) (q:=column p R) (fun _ => Law.mass_nonneg _ _) 0 (U j).card
  rw [column_mean,zero_add] at g
  refine lt_of_lt_of_le ?_ g
  simpa [moment,Law.av_const] using pow_pos hp (U j).card

theorem unit_law (h : WithoutFork A) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (hp : 0 < Paths.density p R) : Atomic A p R 1 := by
  let μ : Law (Assignment 2 I V) := Paths.prior p
  let B := scan (parents A) R
  have b : 0 < μ.mass B := scan_pos (split_parents h) p hp
  refine ⟨restrictLaw μ B,?_,?_⟩
  · intro z hz
    rw [← scan_parents]
    exact ((restrict_pos b z).mp hz).2
  intro T a
  let U := keep (parents A) T
  have top : μ.mass (fun z => B z ∧ pin T a z) ≤ μ.mass (scan U R) * μ.mass (pin T a) := by
    rw [← independent_pin p T a _ (keep_free (parents A) T R)]
    exact μ.mass_le fun z hz => ⟨fun i j hi => hz.1 i j (keep_sub _ _ j hi),hz.2⟩
  have g : Paths.density p R ^ Paths.price (paths A) T * μ.mass (scan U R) ≤ μ.mass B :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le (Law.mass_one _ _)
      (count_deletions h T)) (μ.mass_nonneg _)).trans (scan_gap (split_parents h) T p R)
  rw [one_mul]
  apply le_of_mul_le_mul_left _ b
  rw [mul_left_comm,restrict_mass μ b]
  refine (mul_le_mul_of_nonneg_left top (pow_nonneg hp.le _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right g (μ.mass_nonneg _)

def UnitCap (A : Pattern 2 I E) :=
  ∀ {V : Type} [Fintype V] (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop),
    0 < Paths.density p R → Atomic A p R 1

theorem unit_binary (A : Pattern 2 I E) :
    (∀ p q : Law Bool, Paths.density (sides p q) binary = 1/2 →
      Atomic A (sides p q) binary 1) ↔ WithoutFork A := by
  constructor
  · intro b
    by_contra v
    obtain ⟨p,q,h,m⟩ := fork_obstruction v
    exact m (b p q h)
  · intro h p q e
    exact unit_law h _ _ (by rw [e]; norm_num)

theorem unit_iff (A : Pattern 2 I E) : UnitCap A ↔ WithoutFork A := by
  constructor
  · intro b
    exact (unit_binary A).mp fun p q e => b _ _ (by rw [e]; norm_num)
  · intro h V _ p R hp
    exact unit_law h p R hp

end FormalResearch.Discrete.Paths.Fan
