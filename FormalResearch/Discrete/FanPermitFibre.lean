import FormalResearch.Discrete.FanPermitFive

/-!
# Recover the two later support sets without changing the factor
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem permit_five_necessary (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P) (v : Spread A p R C) :
    permitFive p R P U.card W.card J.card C := by
  obtain ⟨μ,pay,B,all,cross⟩ := permit_spread v
  have n : μ.mass (B ()) = 1 := by
    rw [Law.mass]
    refine Eq.trans ?_ (μ.av_const 1)
    apply Law.av_congr
    intro z hz
    obtain ⟨⟨⟩,u⟩ := all z hz
    exact if_pos u
  rw [e] at pay
  obtain ⟨f,nf,b,c⟩ := permit_fees hp pay (show 0 < μ.mass (B ()) by rw [n]; norm_num)
  rw [n,mul_one] at c
  let D := permitDomain μ (B ())
  let Y v := ∃ l ∈ J, D 0 l v
  let H := D 0 j
  have u (k) (a : k ∈ U) (s) (d : D 1 k s) : permitFibre R Y s := by
    obtain ⟨z,hz,w,rfl⟩ := d
    rintro _ ⟨l,hl,z',hz',w',rfl⟩
    exact cross () z z' hz w hz' w' k l (by rwa [cluster_repeats r l hl])
  have h (k) (a : k ∈ W) (s) (d : D 1 k s) : permitFibre R H s := by
    obtain ⟨z,hz,w,rfl⟩ := d
    rintro _ ⟨z',hz',w',rfl⟩
    exact cross () z z' hz w hz' w' k j (by rwa [r.rows,if_neg r.separate,if_pos rfl])
  have l (k) (a : k ∈ U) : paths A 1 k = 1 := by
    obtain ⟨v,t⟩ := r.nonempty
    exact active_price (show k ∈ parents A v by rwa [cluster_repeats r v t])
  have t (k) (a : k ∈ W) : paths A 1 k = 1 :=
    active_price (show k ∈ parents A j by rwa [r.rows,if_neg r.separate,if_pos rfl])
  have left (k) (a : paths A 1 k = 1) (F : V → Prop) (q : ∀ s, D 1 k s → F s) :
      P ≤ f 1 k * (p 1).mass F := by
    have g := b 1 k
    rw [a,pow_one] at g
    exact g.trans (mul_le_mul_of_nonneg_left (Law.mass_le _ q) (zero_le_one.trans (nf 1 k)))
  obtain ⟨ui,wi⟩ := cluster_shared r
  obtain ⟨x,nx,cx,bx⟩ := permit_best ⟨i,ui⟩ (nf 1) _ (fun k a => left k (l k a) _ (u k a))
  obtain ⟨w,nw,cw,bw⟩ := permit_best ⟨i,wi⟩ (nf 1) _ (fun k a => left k (t k a) _ (h k a))
  have right (k) (a : k ∈ J) : P^U.card ≤ f 0 k * (p 0).mass Y := by
    have g := b 0 k
    rw [later_price,cluster_repeats r k a] at g
    exact g.trans (mul_le_mul_of_nonneg_left (Law.mass_le _ (fun s d => ⟨k,a,d⟩))
      (zero_le_one.trans (nf 0 k)))
  obtain ⟨y,ny,cy,by'⟩ := permit_best r.nonempty (nf 0) _ right
  have g := b 0 j
  rw [later_price,r.rows,if_neg r.separate,if_pos rfl] at g
  refine ⟨Y,H,x,w,f 1 i,y,f 0 j,nx,nw,nf 1 i,ny,nf 0 j,cx,cw,?_,cy,g,?_⟩
  · exact left i (l i ui) _ (fun s d => ⟨u i ui s d,h i wi s d⟩)
  exact le_trans (mul_le_mul (permit_left_bill r (nf 1) bx bw le_rfl nx nw (nf 1 i))
    (permit_right_bill r (nf 0) by' le_rfl ny (nf 0 j))
    (mul_nonneg (pow_nonneg (zero_le_one.trans ny) _) (zero_le_one.trans (nf 0 j)))
    (prod_nonneg fun _ _ => zero_le_one.trans (nf 1 _))) c

end FormalResearch.Discrete.Paths.Fan
