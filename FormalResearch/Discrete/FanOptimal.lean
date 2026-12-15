import FormalResearch.Discrete.FanWindow

/-!
# The infimal universal cap for a complete bipartite pattern

Pin the asymptotic to the original universal all-cylinder predicate.
Unused slots on the two sides are isolated, as in the path model.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {A : Pattern 2 I E} {U J : Finset I} {ε : ℝ} {s : ℕ}

def optimal (A : Pattern 2 I E) := sInf {C : ℝ | Universal A C}

theorem optimal_le {C : ℝ} (h : Universal A C) : optimal A ≤ C :=
  csInf_le ⟨1,fun _ g => universal_ge g⟩ h

theorem opt_repeated (r : Rectangle A U J) (hd : 2 ≤ J.card) {C : ℝ}
    (b : ∀ B, Universal A B → C ≤ B) : C ≤ optimal A :=
  le_csInf ⟨loss J.card,rect_upper r hd⟩ (fun _ g => b _ g)

theorem rectangle_leading (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ {I E : Type} [Fintype I] [DecidableEq I] {A : Pattern 2 I E} {U J : Finset I},
      Rectangle A U J → N ≤ J.card → (U.card:ℝ) ≤ δ * log J.card →
      (1-ε)*J.card/log J.card ≤ optimal A ∧ optimal A ≤ loss J.card ∧
        Universal A ((1+ε)*J.card/log J.card) := by
  obtain ⟨δ,p,N,n,b⟩ := repeated_leading he
  obtain ⟨M,w⟩ := eventually_atTop.1 (growth.eventually
    (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith)))
  refine ⟨δ,p,N+M,by omega,?_⟩
  intro I E _ _ A U J r h thin
  have hn : 2 ≤ J.card := by omega
  have up : Universal A (loss J.card) := rect_upper r hn
  refine ⟨opt_repeated r hn (b (A:=A) r.1 (by omega) thin (fun j hj => by rw [r.2.2,if_pos hj])),
    optimal_le up,?_⟩
  have z : loss J.card * log J.card / J.card < 1+ε := w J.card (by omega)
  rw [div_lt_iff₀ (by positivity)] at z
  have g : loss J.card ≤ (1+ε)*J.card/log J.card :=
    (le_div_iff₀ (log_pos (by exact_mod_cast (show 1 < J.card by omega)))).mpr z.le
  intro X _ q R hp
  exact enlarge (up q R hp) g

def biclique (s d : ℕ) : Pattern 2 (Fin s ⊕ Fin d) (Fin s × Fin d) :=
  sides (fun e => Sum.inl e.1) (fun e => Sum.inr e.2)

theorem biclique_spec (hs : 1 ≤ s) (hd : 2 ≤ d) :
    ∃ U J : Finset (Fin s ⊕ Fin d), Rectangle (biclique s d) U J ∧ U.card = s ∧ J.card = d := by
  let U := (univ : Finset (Fin s)).image (Sum.inl : Fin s → Fin s ⊕ Fin d)
  let J := (univ : Finset (Fin d)).image (Sum.inr : Fin d → Fin s ⊕ Fin d)
  have a : U.card = s := by rw [card_image_of_injective _ Sum.inl_injective,
    card_univ,Fintype.card_fin]
  have b : J.card = d := by rw [card_image_of_injective _ Sum.inr_injective,
    card_univ,Fintype.card_fin]
  refine ⟨U,J,⟨card_pos.mp (by omega),card_pos.mp (by omega),?_⟩,a,b⟩
  intro i
  ext j
  rw [mem_row]
  cases i <;> cases j <;> simp [biclique,sides,U,J]

end FormalResearch.Discrete.Paths.Fan
