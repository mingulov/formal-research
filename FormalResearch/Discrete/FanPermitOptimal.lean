import FormalResearch.Discrete.FanPermitFibre

/-!
# Exact two-set test at each instance and factor
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem permit_five_sufficient (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P)
    (v : permitFive p R P U.card W.card J.card C) : Spread A p R C := by
  obtain ⟨Y,H,x,w,z,y,t,nx,nw,nz,ny,nt,cx,cw,cz,cy,ct,b⟩ := v
  let X := permitFibre R Y
  let Z := permitFibre R H
  let F := spreadEarlier U W i X Z (fun s => X s ∧ Z s)
  obtain ⟨ui,wi⟩ := cluster_shared r
  have l (k) (a : k ∈ U) : paths A 1 k = 1 := by
    obtain ⟨v,t⟩ := r.nonempty
    exact active_price (show k ∈ parents A v by rwa [cluster_repeats r v t])
  have o (k) (a : k ∈ W) : paths A 1 k = 1 :=
    active_price (show k ∈ parents A j by rwa [r.rows,if_neg r.separate,if_pos rfl])
  have u (k) : P^(paths A 1 k) ≤
      spreadLeft (U.erase i) (W.erase i) i x w z k * (p 1).mass (F k) := by
    by_cases h : k = i
    · simpa [spreadLeft,h,F,spreadEarlier,l i ui,X,Z] using cz
    by_cases a : k ∈ U
    · have q : k ∉ W := fun g => h (mem_singleton.mp (r.shared ▸ mem_inter.mpr ⟨a,g⟩))
      simpa [spreadLeft,h,F,spreadEarlier,l k a,a,q,X] using cx
    by_cases m : k ∈ W
    · simpa [spreadLeft,h,F,spreadEarlier,o k m,a,m,Z] using cw
    have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
    simpa [spreadLeft,h,F,spreadEarlier,a,m,Law.mass,Law.av_const] using
      pow_le_one₀ hp.le pl (n:=paths A 1 k)
  refine spread_enlarge (spread_product hp e (spread_left_one _ _ _ nx nw nz)
    (spread_right_one _ _ ny nt) u (spread_right_cap r cy ct) ?_) ?_
  · intro k g kg s m _ _ ds dm
    rw [r.rows] at kg
    split_ifs at kg with a q
    · have d : X s := by
        by_cases h : k = i
        · exact (show X s ∧ Z s by simpa [F,spreadEarlier,h] using ds).1
        simpa [F,spreadEarlier,h,kg] using ds
      exact d m (by simpa [spreadLater,a] using dm)
    · have d : Z s := by
        by_cases h : k = i
        · exact (show X s ∧ Z s by simpa [F,spreadEarlier,h] using ds).2
        have v : k ∉ U := fun c => h (mem_singleton.mp (r.shared ▸ mem_inter.mpr ⟨c,kg⟩))
        simpa [F,spreadEarlier,h,kg,v] using ds
      exact d m (by simpa [spreadLater,q,r.separate] using dm)
    exact (notMem_empty _ kg).elim
  rwa [spread_total,card_erase_of_mem ui,card_erase_of_mem wi]

/-- Two subsets of the alphabet determine all five projection masses.
For each positive mass m the least fee is max(1, nominal power / m). -/
theorem permit_five_iff (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P) :
    Spread A p R C ↔ permitFive p R P U.card W.card J.card C :=
  ⟨permit_five_necessary r hp e,permit_five_sufficient r hp e⟩

end FormalResearch.Discrete.Paths.Fan
