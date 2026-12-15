import FormalResearch.Discrete.TourSymmetric
import FormalResearch.Discrete.TourStripes
import Mathlib.Data.ZMod.Basic

/-!
# Sharp six-point symmetric example

The two LP conventions and the actual optimum are explicit. The
tour lower bound pairs consecutive edges: none can backtrack. A
total of nine would give three odd displacements, contradicting
closure in the six-cycle.
-/

noncomputable section
namespace FormalResearch.Discrete.AbelianTSP

variable {G : Type} [AddCommGroup G]

theorem Cycle.no_backtrack [Fintype G] {u v : List G} {x y : G}
    (h : Cycle ⊥ (u++x::y::v)) (hn : 3 ≤ Nat.card G) : x+y ≠ 0 := by
  intro cancel
  have nd := h.hamiltonian.1
  rw [starts_append,List.nodup_append] at nd
  by_cases hv : v = []
  · subst v
    have size := h.size
    rw [AddSubgroup.index_bot] at size
    have hu : u ≠ [] := by intro e; rw [e] at size; change 2 = Nat.card G at size; omega
    have closed := h.hamiltonian.2.2
    rw [List.sum_append,List.sum_cons,List.sum_singleton,cancel,add_zero] at closed
    have hz : (0:G) ∈ starts u := by
      cases u with
      | nil => contradiction
      | cons a l => simp [starts]
    exact nd.2.2 0 hz 0 (List.mem_map.mpr ⟨0,by simp [starts],by simp [closed]⟩) rfl
  have hz : (0:G) ∈ starts v := by
    cases v with
    | nil => contradiction
    | cons a l => simp [starts]
  have sep := nd.2.1.of_map
  rw [starts,List.nodup_cons] at sep
  exact sep.1 (List.mem_map.mpr ⟨y,by
    rw [starts]; exact .tail _ (List.mem_map.mpr ⟨0,hz,by simp⟩),cancel⟩)

theorem Holds.full {n : ℕ} [NeZero n] {S : Set (ZMod n)}
    (h : Holds S 1) (hs : S.Nonempty) : S = Set.univ := by
  obtain ⟨x,hx⟩ := hs
  apply Set.eq_univ_of_forall
  intro y
  have he := h.nsmul (y-x).val x hx
  simpa [nsmul_eq_mul,ZMod.natCast_zmod_val] using he

def sixW (x : ZMod 6) : ℕ := if x = 0 then 0 else
  if x = 3 then 1 else if x = 2 ∨ x = 4 then 2 else 3

def six : Metric (ZMod 6) where
  w x := sixW x
  zero := by norm_num [sixW]
  pos := by
    have h : ∀ x : ZMod 6, x ≠ 0 → 0 < sixW x := by decide +kernel
    intro x hx
    exact_mod_cast h x hx
  triangle := by
    have h : ∀ x y : ZMod 6, sixW (x+y) ≤ sixW x + sixW y := by decide +kernel
    intro x y
    exact_mod_cast h x y

theorem six_sym : six.Symmetric := by
  have h : ∀ x : ZMod 6, sixW (-x) = sixW x := by decide +kernel
  intro x
  exact congrArg Nat.cast (h x)

theorem six_lp : ∃ p, Undirected p ∧ price six p = 9 := by
  let p := stripes 2 (3:ZMod 6) 2
  have feasible : Feasible p := by
    apply stripes_feasible (by decide) (by decide) (by decide)
    · intro i j
      revert i j
      decide +kernel
    intro S ha hb hs
    have h := ha.add hb.neg
    rw [show (3:ZMod 6)+ -2 = 1 by decide] at h
    exact h.full hs
  have cap (x y) : 2*p x y ≤ 1 := by
    have ne : x+(3:ZMod 6) ≠ x+2 := fun e => (by decide : (3:ZMod 6) ≠ 2)
      (add_left_cancel e)
    unfold p stripes weightA weightB
    split <;> split <;> norm_num
    grind
  refine ⟨mirror p,mirror_undirected feasible cap,?_⟩
  rw [mirror_price _ six_sym,stripe_price]
  have e3 : six.w 3 = 1 := by change (sixW 3:ℝ) = 1; norm_num [show sixW 3 = 1 by decide]
  have e2 : six.w 2 = 2 := by change (sixW 2:ℝ) = 2; norm_num [show sixW 2 = 2 by decide]
  rw [e3,e2,Nat.card_eq_fintype_card,ZMod.card]
  norm_num [weightA,weightB]

def oddSix (x : ZMod 6) := x = 1 ∨ x = 3 ∨ x = 5

instance (x : ZMod 6) : Decidable (oddSix x) := by unfold oddSix; infer_instance

theorem six_pair :
    ∀ x y : ZMod 6, x ≠ 0 → y ≠ 0 → x+y ≠ 0 →
      3 ≤ sixW x + sixW y ∧ (sixW x + sixW y = 3 → oddSix (x+y)) := by
  decide +kernel

theorem six_odd :
    ∀ x y z : ZMod 6, oddSix x → oddSix y → oddSix z → x+y+z ≠ 0 := by
  decide +kernel

theorem six_lower (l : List (ZMod 6)) (h : Cycle ⊥ l) : 10 ≤ cost six l := by
  have size := h.size
  rw [AddSubgroup.index_bot,Nat.card_eq_fintype_card,ZMod.card] at size
  have hn : 3 ≤ Nat.card (ZMod 6) := by rw [Nat.card_eq_fintype_card,ZMod.card]; decide
  obtain ⟨a,b,c,d,e,f,rfl⟩ : ∃ a b c d e f, l = [a,b,c,d,e,f] := by
    rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨x,l⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at size ⊢
  have ne := h.no_zero (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  obtain ⟨na,nb,nc,nd,ne,nf⟩ := ne
  have ha := six_pair a b (Ne.symm na) (Ne.symm nb)
    (Cycle.no_backtrack (u:=[]) (v:=[c,d,e,f]) h hn)
  have hc := six_pair c d (Ne.symm nc) (Ne.symm nd)
    (Cycle.no_backtrack (u:=[a,b]) (v:=[e,f]) h hn)
  have he := six_pair e f (Ne.symm ne) (Ne.symm nf)
    (Cycle.no_backtrack (u:=[a,b,c,d]) (v:=[]) h hn)
  have lb : 10 ≤ sixW a + (sixW b + (sixW c + (sixW d + (sixW e + sixW f)))) := by
    by_contra ht
    have no := six_odd _ _ _ (ha.2 (by omega)) (hc.2 (by omega)) (he.2 (by omega))
    have closed := h.hamiltonian.2.2
    simp only [List.sum_cons,List.sum_nil,add_zero] at closed
    exact no (by simpa [add_assoc] using closed)
  simp only [cost_cons,show cost six [] = 0 by rfl,add_zero]
  change 10 ≤ (sixW a:ℝ) + ((sixW b:ℝ) + ((sixW c:ℝ) + ((sixW d:ℝ) +
    ((sixW e:ℝ) + (sixW f:ℝ)))))
  exact_mod_cast lb

/-- An optimal LP witness and an optimal tour, with the matching
universal lower bounds for every feasible point and every tour. -/
theorem symmetric_sharp :
    (∃ p, Undirected p ∧ price six p = 9) ∧
    (∀ p, Undirected p → 9 ≤ price six p) ∧
    (∃ l, Cycle ⊥ l ∧ cost six l = 10) ∧
    (∀ l, Cycle ⊥ l → 10 ≤ cost six l) := by
  have hn : 3 ≤ Nat.card (ZMod 6) := by rw [Nat.card_eq_fintype_card,ZMod.card]; decide
  refine ⟨six_lp,?_,?_,six_lower⟩
  · intro p hp
    obtain ⟨l,tour,le⟩ := symmetric_upper six_sym hn hp.toFeasible
    linarith [six_lower _ tour]
  obtain ⟨p,hp,eq⟩ := six_lp
  obtain ⟨l,tour,le⟩ := symmetric_upper six_sym hn hp.toFeasible
  exact ⟨l,tour,by linarith [six_lower _ tour]⟩


end FormalResearch.Discrete.AbelianTSP
