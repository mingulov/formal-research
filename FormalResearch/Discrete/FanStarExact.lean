import FormalResearch.Discrete.FanPrepaidLaw

/-!
# Sharp sufficiency on an arbitrary active star

Restore isolated coordinates independently. This gives one supported
law controlling all pins, including partly observed leaves and isolates.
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


theorem star_prepaid (r : Rectangle D {i} J) (hp : 0 < P) (pl : P < 1)
    (wp : 0 < W) (e : Paths.density p R = P)
    (g : Prepaid (p 0) (fun v y => hit R y v) J P W (p 1).p) : Atomic D p R W⁻¹ := by
  obtain ⟨ν,s,k⟩ := active_row r hp wp g
  let S := sides ({i} : Finset I) J
  let μ : Law (Assignment 2 I V) := Paths.prior p
  refine ⟨glue S μ ν,?_,?_⟩
  · intro z hz
    obtain ⟨⟨x,y⟩,h,rfl⟩ := (μ.independent ν).preimage_pos (fun z => cut S z.1 z.2) z hz
    have q := s y ((strict_mul (μ.nn x) (ν.nn y)).mp h).2
    rw [← scan_parents] at q ⊢
    intro a b hb
    have u := q a b hb
    rw [r.2.2] at hb
    split at hb
    · rename_i hJ
      have ha : a ∈ S 1 := hb
      have hy : b ∈ S 0 := hJ
      simp only [cut,if_pos ha,if_pos hy]
      exact u
    · simp at hb
  intro T z
  rw [e]
  apply glue_cap p T S z (w:=paths D) (v:=paths D) (fun _ _ => le_rfl) (fun _ _ => le_rfl) hp pl.le
  · rw [one_mul]
    exact mul_le_of_le_one_left (Law.mass_nonneg _ _) (pow_le_one₀ hp.le pl.le)
  · exact k _ inter_subset_right inter_subset_right _

theorem star_sufficient (r : Rectangle D {i} J) (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (wp : 0 < W) (budget : StarBudget J.card P W) : AtDensity D P W⁻¹ := by
  intro V _ p R e
  have g : Prepaid (p 0) (fun v y => hit R y v) J P W (p 1).p :=
    prepaid_all hd hp pl budget (p 1) ((row_mean p R).trans e)
  exact star_prepaid r hp pl wp e g

theorem star_budget_iff (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) :
    AtDensity (biclique 1 d) P C ↔ 0 < C ∧ StarBudget d P C⁻¹ := by
  constructor
  · intro h
    have pc := zero_lt_one.trans_le (at_least_one h hp pl.le)
    have z : C⁻¹ ≤ inversePrice 1 d P := (inv_le_inv₀ pc
      (zero_lt_one.trans_le (generic_price le_rfl hd hp pl).1)).mpr (optimumAt_le h hp pl.le)
    have b := test_star hd hp pl
    exact ⟨pc,z.trans b.1,fun v q => z.trans (b.2 v q)⟩
  rintro ⟨pc,b⟩
  obtain ⟨U,J,r,u,j⟩ := biclique_spec le_rfl hd
  obtain ⟨i,rfl⟩ := card_eq_one.mp u
  rw [← inv_inv C]
  exact star_sufficient r (by omega) hp pl (inv_pos.mpr pc) (by rwa [j])
end FormalResearch.Discrete.Paths.Fan
