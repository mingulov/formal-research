import FormalResearch.Discrete.FanApertureArea

/-!
# Five necessary projection inequalities from an independent sampler
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {Y H : V → Prop}

structure ApertureDemand (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (P C : ℝ) (a b : ℕ) (Y H : V → Prop) : Prop where
  shared : P ≤ C * (p 1).mass (fun x => permitFibre R Y x ∧ permitFibre R H x)
  repeated : P^a ≤ C * (p 0).mass Y
  hub : P^b ≤ C * (p 0).mass H
  short : P^a ≤ C * ((p 1).mass (permitFibre R Y))^a
  long : P^b ≤ C * ((p 1).mass (permitFibre R H))^b

theorem aperture_demands (hp : 0 < P) (na : 1 ≤ a) (nb : 1 ≤ b) (hd : 1 ≤ d)
    (g : permitFive p R P a b d C) : ∃ Y H, ApertureDemand p R P C a b Y H := by
  obtain ⟨Y,H,x,w,z,y,t,nx,nw,nz,ny,nt,cx,cw,cz,cy,ct,u⟩ := g
  have m := one_le_pow₀ (n:=a-1) nx
  have n := one_le_pow₀ (n:=b-1) nw
  have k := one_le_pow₀ (n:=d) ny
  have e := one_le_mul_of_one_le_of_one_le m n
  have r := one_le_mul_of_one_le_of_one_le e nz
  have s := one_le_mul_of_one_le_of_one_le k nt
  have l := (le_mul_of_one_le_right (zero_le_one.trans r) s).trans u
  have v := (le_mul_of_one_le_left (zero_le_one.trans s) r).trans u
  have vp : z ≤ C := (le_mul_of_one_le_left (zero_le_one.trans nz) e).trans l
  have vy : y ≤ C := (le_self_pow₀ ny (by omega : d ≠ 0)).trans
    ((le_mul_of_one_le_right (zero_le_one.trans k) nt).trans v)
  have vt : t ≤ C := (le_mul_of_one_le_left (zero_le_one.trans nt) k).trans v
  have f := cz.trans (mul_le_mul_of_nonneg_right vp (Law.mass_nonneg _ _))
  refine ⟨Y,H,f,cy.trans (mul_le_mul_of_nonneg_right vy (Law.mass_nonneg _ _)),
    ct.trans (mul_le_mul_of_nonneg_right vt (Law.mass_nonneg _ _)),?_,?_⟩
  · refine aperture_power na hp (Law.mass_nonneg _ _) nx cx
      (cz.trans (mul_le_mul_of_nonneg_left (Law.mass_le _ (fun _ h => h.1)) (zero_le_one.trans nz))) ?_
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans m) n)
      (zero_le_one.trans nz)).trans l
  · refine aperture_power nb hp (Law.mass_nonneg _ _) nw cw
      (cz.trans (mul_le_mul_of_nonneg_left (Law.mass_le _ (fun _ h => h.2)) (zero_le_one.trans nz))) ?_
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (zero_le_one.trans n) m)
      (zero_le_one.trans nz)).trans l

theorem aperture_demand (r : ClusterRows A U W J i j) (hp : 0 < P)
    (e : Paths.density p R = P) (v : Spread A p R C) :
    ∃ Y H, ApertureDemand p R P C U.card W.card Y H := by
  obtain ⟨u,w⟩ := cluster_shared r
  exact aperture_demands hp (card_pos.mpr ⟨_,u⟩) (card_pos.mpr ⟨_,w⟩)
    (card_pos.mpr r.nonempty) (permit_five_necessary r hp e v)

end FormalResearch.Discrete.Paths.Fan
