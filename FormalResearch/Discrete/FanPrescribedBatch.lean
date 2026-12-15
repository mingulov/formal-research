import FormalResearch.Discrete.FanLowBatch

/-!
# One OR point from the prescribed earlier law

The row cutoff is independent of the number of leaves. Whenever
it already pays one whole unit, choose the empty subset instead.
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


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


theorem premium_prepaid_with (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (plan :
      let b₀ := degrees β G
      let a := highMass w b₀ P
      let h := highWeight w b₀ P
      let l := lowWeight w b₀ P
      ∃ r : ℝ, ∃ θ : Law V,
        (∀ i, 0 < θ.p i → b₀ i < P) ∧
        (∀ i, l i*(1-(b₀ i/P)^J.card) = θ.p i * ((1-a)-lowMoment l b₀ J.card P)) ∧
        0 ≤ r ∧ r ≤ 1 ∧ r*(1-a) ≤ P-a+rateSum h b₀ J.card P ∧
        a+r*lowMoment l b₀ J.card P ≤ P ∧
        P*W ≤ a+r*lowMoment l b₀ J.card P) :
    Prepaid β G J P W w.p := by
  let b₀ := degrees β G
  let a := highMass w b₀ P
  let h := highWeight w b₀ P
  let l := lowWeight w b₀ P
  let z := rateSum h b₀ J.card P
  let M := lowMoment l b₀ J.card P
  have t := weight_split w b₀ P
  obtain ⟨r,θ,f,share,rn,rl,rj,rp,rs⟩ := plan
  let B := P - (a+r*M)
  have bn : 0 ≤ B := sub_nonneg.mpr rp
  have pay (i) : r*l i*(1-(b₀ i/P)^J.card) ≤ θ.p i * (B+z) := by
    have s : l i*(1-(b₀ i/P)^J.card) = θ.p i * (1-a-M) := share i
    rw [mul_assoc,s,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (θ.nn _)
    change r*(1-a-M) ≤ P-(a+r*M)+z
    change r*(1-a) ≤ P-a+z at rj
    linarith
  obtain ⟨σ,g,u⟩ := high_batch (G:=G) (β:=β) (h:=h) hd hp pl f (fun i => (t i).1)
  obtain ⟨L,ρ,k,m,v⟩ := low_batch (G:=G) (β:=β) (l:=l) hd hp rn rl bn
    (fun i => (t i).2.1) pay
  refine matrix_prepaid hp g k (by rw [m]; exact rs) ?_
  intro S hs x
  obtain ⟨hh,ht⟩ := u S hs x
  obtain ⟨ll,lt⟩ := v S hs x
  constructor
  · intro i
    refine (add_le_add (hh i) (ll i)).trans_eq ?_
    rw [← add_mul,(t i).2.2]
  · rw [sum_add_distrib]
    refine (add_le_add ht lt).trans_eq ?_
    rw [← add_mul,m]
    change (a - _ * _ * z + (r*M + (P - (a+r*M)) + _ * _ * z)) * _ = _
    ring

theorem premium_prepaid (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (e : w.av (degrees β G) = P) (ap : highMass w (degrees β G) P < P) :
    Prepaid β G J P (orValue J.card P (remainingPoint P (highMass w (degrees β G) P))) w.p := by
  exact premium_prepaid_with hd hp pl (premium_plan (b₀:=degrees β G) hd hp pl
    (fun _ => Law.mass_nonneg _ _) (fun _ => Law.mass_one _ _) e ap)

def selectedMass (w : Law V) (b : V → ℝ) (P : ℝ) :=
  if highMass w b P < P then highMass w b P else 0

theorem selected_spec (w : Law V) (b : V → ℝ) (hp : 0 < P) :
    0 ≤ selectedMass w b P ∧ selectedMass w b P < P ∧
      ∃ S : Finset V, w.mass (fun i => i ∈ S) = selectedMass w b P := by
  unfold selectedMass
  split
  next v =>
    refine ⟨sum_nonneg fun i _ => (weight_split w b P i).1.elim Eq.ge (fun j => j.1.le),v,
      univ.filter (fun i => P ≤ b i),?_⟩
    simp only [Law.mass,Law.av,highMass,highWeight,mem_filter,mem_univ,true_and]
    exact sum_congr rfl fun i _ => by split <;> simp
  next =>
    exact ⟨le_rfl,hp,∅,by simp [Law.mass,Law.av_const]⟩

theorem prescribed_prepaid (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (e : w.av (degrees β G) = P) :
    Prepaid β G J P (orValue J.card P (remainingPoint P (selectedMass w (degrees β G) P))) w.p := by
  unfold selectedMass
  split
  next v => exact premium_prepaid hd hp pl e v
  next v =>
    rw [remaining_zero hp,orValue_end _ hp pl]
    exact all_high hp (le_of_not_gt v) J
end FormalResearch.Discrete.Paths.Fan
