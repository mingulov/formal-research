import FormalResearch.Discrete.FanSliceExact

/-!
# A rectangle of columns plus one cell

The response is governed by the total number of allowed cells,
not by the number of ambient pairs.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b c x y : ℝ}
variable {I E : Type} [Fintype I] [DecidableEq I]
variable {J : Finset I} {L : Pattern 2 I E} {i : I}
variable {β : Law V} {G : V → V → Prop}

def sliceTable (v : V) (S : Finset V) (z : Fin 2 → V) :=
  z 0 ∈ S ∨ (z 1 = v ∧ z 0 = v)

def sliceQ (n b : ℝ) := n*b/(n*b+1)

def sliceP (n b : ℝ) := (n*b+1)/n^2

def sliceBase (n b : ℝ) := n/(n*b+1)

def sliceValue (n b : ℝ) (d : ℕ) := min 1 (sliceBase n b + sliceQ n b^d)

theorem slice_params (f : 1 < n) (u : 0 < b) (l : b+2 ≤ n) :
    0 < sliceP n b ∧ sliceP n b < 1 ∧ b/n < sliceP n b ∧ sliceP n b < (b+1)/n ∧
      sliceP n b ≤ 1-1/n := by
  have t := zero_lt_one.trans f
  have g : sliceP n b ≤ 1-1/n := by
    unfold sliceP
    field_simp
    linarith only [mul_le_mul_of_nonneg_left l t.le,f]
  refine ⟨by unfold sliceP; positivity, g.trans_lt (sub_lt_self _ (by positivity)),?_,?_,g⟩
  · unfold sliceP
    field_simp
    linarith
  unfold sliceP
  field_simp
  linarith

theorem slice_degree [Nonempty V] (v : V) (S : Finset V) (o : v ∉ S) (j : V) :
    rowMass (uniformPair V) (sliceTable v S) j =
      if j=v then (S.card+1:ℝ)/Fintype.card V else (S.card:ℝ)/Fintype.card V := by
  change (uniform V).mass (fun y => y ∈ S ∨ j=v ∧ y=v) = _
  by_cases e : j = v
  · have r : (fun y => y ∈ S ∨ j=v ∧ y=v) = (fun y => y ∈ insert v S) := by
      funext y
      simp [e,or_comm]
    rw [if_pos e,r,mass_uniform,Fintype.card_coe,card_insert_of_notMem o,Nat.cast_add,Nat.cast_one]
  have r : (fun y => y ∈ S ∨ j=v ∧ y=v) = (fun y => y ∈ S) := by simp [e]
  rw [if_neg e,r,mass_uniform,Fintype.card_coe]

theorem slice_table [Nontrivial V] (v : V) (S : Finset V) (o : v ∉ S)
    (u : 0 < S.card) (l : S.card+2 ≤ Fintype.card V) :
    let n := (Fintype.card V:ℝ)
    let b := (S.card:ℝ)
    Paths.density (uniformPair V) (sliceTable v S) = sliceP n b ∧
      ∀ d : ℕ, 2 ≤ d → starMass d (uniformPair V) (sliceTable v S) = sliceValue n b d := by
  intro n b
  have h : 1 < n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have p := zero_lt_one.trans h
  have q : 0 < b := by unfold b; exact_mod_cast u
  obtain ⟨hp,pl,bl,ch,r⟩ := slice_params h q (by unfold b n; exact_mod_cast l)
  have f (j : V) : rowMass (uniformPair V) (sliceTable v S) j = b/n ∨
      rowMass (uniformPair V) (sliceTable v S) j = (b+1)/n := by
    rw [slice_degree v S o]
    split <;> first | exact Or.inl rfl | exact Or.inr rfl
  have a : surviving (uniformPair V) (sliceTable v S) (sliceP n b) = 1/n := by
    have e : (fun j => sliceP n b ≤ rowMass (uniformPair V) (sliceTable v S) j) =
        (fun j => j=v) := by
      funext j
      rw [slice_degree v S o]
      by_cases g : j=v
      · exact propext (iff_of_true (by rw [if_pos g]; exact ch.le) g)
      exact propext (iff_of_false (by rw [if_neg g]; exact bl.not_ge) g)
    rw [surviving_event,e,Law.mass_single,one_div]
    rfl
  have e : Paths.density (uniformPair V) (sliceTable v S) = sliceP n b := by
    rw [slice_mean bl ch f,a,sliceP]
    field_simp
    ring
  refine ⟨e,?_⟩
  intro d hd
  obtain ⟨j,t⟩ := exists_ne v
  have k : rowMass (uniformPair V) (sliceTable v S) j = b/n := by
    rw [slice_degree v S o,if_neg t]
  have z : ∀ i, rowMass (uniformPair V) (sliceTable v S) i < sliceP n b →
      ∀ y, hit (sliceTable v S) y i → hit (sliceTable v S) y j := by
    intro i hi y hy
    rcases (show y ∈ S ∨ i=v ∧ y=v from hy) with g|⟨g,_⟩
    · exact Or.inl g
    rw [slice_degree v S o,if_pos g] at hi
    exact False.elim (hi.not_ge ch.le)
  rw [slice_exact hd hp pl e (by positivity) bl ch f a (Or.inr ⟨j,k,z⟩),
    sliceBill,min_eq_left ((one_le_div hp).mpr r),one_mul,sliceValue]
  have i : 1/n/sliceP n b = sliceBase n b := by unfold sliceP sliceBase; field_simp
  have m : b/n/sliceP n b = sliceQ n b := by unfold sliceP sliceQ; field_simp
  rw [i,m]

end FormalResearch.Discrete.Paths.Fan
