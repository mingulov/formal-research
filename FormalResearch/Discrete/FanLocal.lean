import FormalResearch.Discrete.FanClass

/-!
# A finite local lemma with an explicit cost

The induction controls the probability lost to each additional bad
event. An event needs independence only from joint avoidance outside
its dependency neighborhood. No positivity is hidden in a conditional.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d : ℕ} {I V : Type} [DecidableEq I] [Fintype V]

def avoid (B : I → V → Prop) (s : Finset I) (x : V) := ∀ j ∈ s, ¬B j x

variable {μ : Law V} {B : I → V → Prop} {r : ℝ} {S : Finset I}

theorem reduce_many (a : 0 ≤ r)
    (step : ∀ t, t ⊂ S → ∀ i ∈ S, i ∉ t →
      r * μ.mass (avoid B t) ≤ μ.mass (avoid B (insert i t)))
    (u : Finset I) (sub : u ⊆ S) :
    r^(S \ u).card * μ.mass (avoid B u) ≤ μ.mass (avoid B S) := by
  have g : ∀ t : Finset I, t ⊆ S \ u →
      r^t.card * μ.mass (avoid B u) ≤ μ.mass (avoid B (t ∪ u)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro; simp
    | @insert i t hi ih =>
      intro e
      have v := mem_sdiff.mp (e (mem_insert_self _ _))
      have m : t ⊆ S \ u := (subset_insert i t).trans e
      have n : i ∉ t ∪ u := by simp [hi,v.2]
      have h : t ∪ u ⊂ S := ⟨union_subset (m.trans sdiff_subset) sub,fun w => n (w v.1)⟩
      rw [card_insert_of_notMem hi,pow_succ',mul_assoc,insert_union]
      exact (mul_le_mul_of_nonneg_left (ih m) a).trans (step _ h i v.1 n)
  simpa [sdiff_union_of_subset sub] using g (S \ u) Subset.rfl

theorem avoid_split (μ : Law V) (B : I → V → Prop) (i : I) (s : Finset I) :
    μ.mass (avoid B (insert i s)) + μ.mass (fun x => avoid B s x ∧ B i x) =
      μ.mass (avoid B s) := by
  rw [Law.mass,Law.mass,← Law.av_add]
  apply μ.av_congr
  intro x _
  have f : avoid B (insert i s) x ↔ ¬B i x ∧ avoid B s x := by simp [avoid]
  by_cases b : B i x <;> by_cases e : avoid B s x <;> simp [f,b,e]

theorem local_step {N : I → Finset I} {J : Finset I}
    (a : 0 ≤ r) (b : r ≤ 1) (sz : ∀ i ∈ J, (N i).card ≤ d)
    (ind : ∀ i ∈ J, ∀ t ⊆ J, Disjoint t (N i) → i ∉ t →
      μ.mass (fun x => avoid B t x ∧ B i x) = μ.mass (avoid B t) * μ.mass (B i))
    (small : ∀ i ∈ J, μ.mass (B i) ≤ (1-r)*r^d)
    (s : Finset I) (sub : s ⊆ J) (i : I) (hi : i ∈ J) (hn : i ∉ s) :
    r * μ.mass (avoid B s) ≤ μ.mass (avoid B (insert i s)) := by
  induction s using Finset.strongInductionOn generalizing i with
  | _ s ih =>
    let t := s \ N i
    have ts : t ⊆ s := sdiff_subset
    have big := reduce_many (μ:=μ) (B:=B) a (S:=s)
      (fun u hu j hj hj' => ih u hu (hu.1.trans sub) j (sub hj) hj') t ts
    have bound : (s \ t).card ≤ d := by
      refine (card_le_card ?_).trans (sz i hi)
      intro j hj
      simpa [t,(mem_sdiff.mp hj).1] using (mem_sdiff.mp hj).2
    have h : r^d * μ.mass (avoid B t) ≤ μ.mass (avoid B s) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one a b bound)
        (μ.mass_nonneg _)).trans big
    have lost : μ.mass (fun x => avoid B s x ∧ B i x) ≤ (1-r)*μ.mass (avoid B s) := by
      calc
        _ ≤ μ.mass (fun x => avoid B t x ∧ B i x) :=
          μ.mass_le fun x hx => ⟨fun j hj => hx.1 j (ts hj),hx.2⟩
        _ = _ := ind i hi _ (ts.trans sub) sdiff_disjoint (fun h => hn (ts h))
        _ ≤ μ.mass (avoid B t) * ((1-r)*r^d) :=
          mul_le_mul_of_nonneg_left (small i hi) (μ.mass_nonneg _)
        _ ≤ _ := by
          rw [mul_comm,mul_assoc]
          exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr b)
    linarith only [avoid_split μ B i s,lost]

def threshold (d : ℕ) : ℝ := 1/(4*((d:ℝ)+1))

theorem threshold_pos (d : ℕ) : 0 < threshold d := by unfold threshold; positivity

theorem finite_local {N : I → Finset I} {J : Finset I}
    (sz : ∀ i ∈ J, (N i).card ≤ d)
    (ind : ∀ i ∈ J, ∀ t ⊆ J, Disjoint t (N i) → i ∉ t →
      μ.mass (fun x => avoid B t x ∧ B i x) = μ.mass (avoid B t) * μ.mass (B i))
    (small : ∀ i ∈ J, μ.mass (B i) ≤ threshold d) :
    (1/2:ℝ)^J.card ≤ μ.mass (avoid B J) := by
  let a := 1/(2*((d:ℝ)+1))
  have g : a*(2*((d:ℝ)+1)) = 1 := div_mul_cancel₀ _ (by positivity)
  have f : 0 < a := by unfold a; positivity
  have v : a ≤ 1/2 := by nlinarith [mul_nonneg f.le (Nat.cast_nonneg (α:=ℝ) d)]
  have l : 1/2 ≤ (1-a)^d := by
    have e := one_add_mul_le_pow (show (-2:ℝ) ≤ -a by linarith) d
    rw [← sub_eq_add_neg] at e
    linarith
  have c : threshold d ≤ (1-(1-a))*(1-a)^d := by
    rw [sub_sub_cancel,show threshold d = a*(1/2) by unfold threshold a; field_simp; ring]
    exact mul_le_mul_of_nonneg_left l f.le
  have e := local_step (r:=1-a) (by linarith) (by linarith) sz ind
    (fun i hi => (small i hi).trans c)
  have k := reduce_many (μ:=μ) (B:=B) (r:=1-a) (S:=J) (by linarith)
    (fun s hs j hj h => e s hs.1 j hj h) ∅ (empty_subset _)
  have n : μ.mass (avoid B ∅) = 1 := by simp [Law.mass,avoid,Law.av_const]
  rw [sdiff_empty,n,mul_one] at k
  exact (pow_le_pow_left₀ (by norm_num) (by linarith) _).trans k

end FormalResearch.Discrete.Paths.Fan
