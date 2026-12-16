import FormalResearch.Discrete.FanPermitRoot

/-!
# Five types of coordinates suffice for the optimal independent price
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {Y H : V → Prop} {x w z y t : ℝ} {f g : I → ℝ}

/-- Largest earlier support compatible with an entire later set. -/
def permitFibre (R : (Fin 2 → V) → Prop) (Y : V → Prop) (u : V) :=
  ∀ v, Y v → R (sides u v)

def permitFive (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ)
    (a b d : ℕ) (C : ℝ) :=
  ∃ (Y H : V → Prop) (x w z y t : ℝ), 1 ≤ x ∧ 1 ≤ w ∧ 1 ≤ z ∧ 1 ≤ y ∧ 1 ≤ t ∧
    P ≤ x * (p 1).mass (permitFibre R Y) ∧
    P ≤ w * (p 1).mass (permitFibre R H) ∧
    P ≤ z * (p 1).mass (fun u => permitFibre R Y u ∧ permitFibre R H u) ∧
    P^a ≤ y * (p 0).mass Y ∧ P^b ≤ t * (p 0).mass H ∧
    (x^(a-1)*w^(b-1)*z)*(y^d*t) ≤ C

omit [Fintype I] [DecidableEq I] in
theorem permit_best (h : U.Nonempty) (nf : ∀ k, 1 ≤ f k) (m : ℝ)
    (b : ∀ k ∈ U, P ≤ f k * m) :
    ∃ x, 1 ≤ x ∧ P ≤ x * m ∧ ∀ k ∈ U, x ≤ f k := by
  obtain ⟨k,hk,l⟩ := exists_min_image U f h
  exact ⟨_,nf k,b k hk,l⟩

theorem permit_left_bill (r : ClusterRows A U W J i j) (nf : ∀ k, 1 ≤ f k)
    (u : ∀ k ∈ U, x ≤ f k) (v : ∀ k ∈ W, w ≤ f k) (s : z ≤ f i)
    (nx : 1 ≤ x) (nw : 1 ≤ w) (nz : 1 ≤ z) :
    x^(U.card-1)*w^(W.card-1)*z ≤ ∏ k, f k := by
  obtain ⟨ui,wi⟩ := cluster_shared r
  have b (k) : spreadLeft (U.erase i) (W.erase i) i x w z k ≤ f k := by
    by_cases g : k = i
    · simpa [spreadLeft,g] using s
    by_cases l : k ∈ U
    · have q : k ∉ W := fun v => g (mem_singleton.mp (r.shared ▸ mem_inter.mpr ⟨l,v⟩))
      simpa [spreadLeft,g,l,q] using u k l
    by_cases m : k ∈ W
    · simpa [spreadLeft,g,l,m] using v k m
    simpa [spreadLeft,g,l,m] using nf k
  have p := prod_le_prod (s:=univ) (fun k _ =>
    zero_le_one.trans (spread_left_one (U.erase i) (W.erase i) i nx nw nz k)) (fun k _ => b k)
  simp only [spreadLeft,prod_mul_distrib,prod_ite_mem,univ_inter,prod_const] at p
  simpa [card_erase_of_mem ui,
    card_erase_of_mem wi] using p

theorem permit_right_bill (r : ClusterRows A U W J i j) (ng : ∀ k, 1 ≤ g k)
    (u : ∀ k ∈ J, y ≤ g k) (s : t ≤ g j) (ny : 1 ≤ y) (nt : 1 ≤ t) :
    y^J.card*t ≤ ∏ k, g k := by
  have b (k) : spreadRight J j y t k ≤ g k := by
    by_cases h : k = j
    · simpa [spreadRight,h,r.separate] using s
    by_cases l : k ∈ J
    · simpa [spreadRight,h,l] using u k l
    simpa [spreadRight,h,l] using ng k
  have p := prod_le_prod (s:=univ) (fun k _ =>
    zero_le_one.trans (spread_right_one J j ny nt k)) (fun k _ => b k)
  simp only [spreadRight,prod_mul_distrib,prod_ite_mem,univ_inter,prod_const] at p
  simpa using p

end FormalResearch.Discrete.Paths.Fan
