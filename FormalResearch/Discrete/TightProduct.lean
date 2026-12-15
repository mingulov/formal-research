import FormalResearch.Discrete.TightModel

/-!
# Product laws, relabelling and finite events
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset Filter Topology
open scoped Classical

variable {ι W V : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [Fintype V]

def block (p : ι → Law V) : Law (ι → V) where
  p x := ∏ j, (p j).p (x j)
  nn _ := prod_nonneg fun j _ => (p j).nn _
  total := by
    rw [← Fintype.prod_sum]
    simp [Law.total]

def act (f : ι → W → V) (x : ι → W) : ι → V := fun j => f j (x j)

theorem block_map (p : ι → Law W) (f : ι → W → V) :
    block (fun j => (p j).map (f j)) = (block p).map (act f) := by
  apply Law.ext_p
  intro x
  simp only [block,Law.map]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro y _
  rw [Fintype.prod_ite_zero]
  by_cases e : act f y = x
  · rw [if_pos e,if_pos (show ∀ j, f j (y j) = x j from funext_iff.mp e)]
  rw [if_neg e]
  exact if_neg (fun h => e (funext h))

theorem block_uniform [Nonempty V] :
    block (fun _ : ι => uniform V) = uniform (ι → V) := by
  apply Law.ext_p
  intro x
  simp [block,uniform]

def Law.mass (p : Law V) (q : V → Prop) := p.av (fun x => if q x then 1 else 0)

theorem Law.mass_map (p : Law W) (f : W → V) (q : V → Prop) :
    (p.map f).mass q = p.mass (fun x => q (f x)) := by
  rw [mass,av_map,mass]

theorem mass_uniform [Nonempty V] (q : V → Prop) :
    (uniform V).mass q = (Fintype.card {x // q x} : ℝ) / Fintype.card V := by
  rw [Law.mass,Law.av,Fintype.card_subtype]
  change (∑ x, (Fintype.card V:ℝ)⁻¹ * (if q x then 1 else 0)) = _
  rw [← mul_sum,sum_boole,div_eq_mul_inv,mul_comm]

def Converges (a : ℕ → Law V) (p : Law V) := ∀ x, Tendsto (fun n => (a n).p x) atTop (𝓝 (p.p x))

theorem Converges.block {a : ℕ → ι → Law V} {p : ι → Law V}
    (h : ∀ i, Converges (fun n => a n i) (p i)) :
    Converges (fun n => block (a n)) (block p) :=
  fun x => tendsto_finsetProd univ (fun j _ => h j (x j))

theorem Converges.mass {a : ℕ → Law V} {p : Law V}
    (h : Converges a p) (q : V → Prop) :
    Tendsto (fun n => (a n).mass q) atTop (𝓝 (p.mass q)) := by
  apply tendsto_finsetSum
  intro x _
  exact (h x).mul tendsto_const_nhds

end FormalResearch.Discrete.Tight
