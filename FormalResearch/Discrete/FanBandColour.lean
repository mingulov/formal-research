import FormalResearch.Discrete.FanBandPotential

/-!
# Colouring factor-two intervals and telescoping along each colour
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {κ : Type} {S : Finset κ} {x : κ → ℝ} {B : ℕ} {P : ℝ}

theorem band_colours (z : bandLimit S x B) (p : ∀ i ∈ S, 0 < x i) :
    ∃ f : κ → ℕ, (∀ i ∈ S, f i ∈ range B) ∧
      ∀ i ∈ S, ∀ j ∈ S, f i = f j → x i < 2*x j → x j < 2*x i → i = j := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|e
    · exact ⟨fun _ => 0,by simp [e],by simp [e]⟩
    obtain ⟨i,hi,a⟩ := exists_min_image S x e
    obtain ⟨f,h,b⟩ := ih _ (erase_ssubset hi)
      (fun T t => z T (t.trans (erase_subset _ _))) (fun j hj => p j (mem_erase.mp hj).2)
    let T := S.filter fun j => x j < 2*x i
    have t : T ⊆ S := filter_subset _ _
    have g := z T t fun j hj k hk => (mem_filter.mp hj).2.trans_le
      (mul_le_mul_of_nonneg_left (a k (t hk)) (by norm_num))
    have u : i ∈ T := mem_filter.mpr ⟨hi,by linarith [p i hi]⟩
    have q : ((T.erase i).image f).card < (range B).card := by
      rw [card_range]
      exact card_image_le.trans_lt ((card_lt_card (erase_ssubset u)).trans_le g)
    obtain ⟨c,hc,d⟩ := exists_mem_notMem_of_card_lt_card q
    refine ⟨fun j => if j = i then c else f j,?_,?_⟩
    · intro j hj
      dsimp only
      split
      · exact hc
      exact h j (mem_erase.mpr ⟨by assumption,hj⟩)
    intro j hj k hk r s w
    dsimp only at r
    by_cases ji : j = i
    · subst j
      by_cases ki : k = i
      · exact ki.symm
      rw [if_pos rfl,if_neg ki] at r
      exact (d (mem_image.mpr ⟨k,mem_erase.mpr ⟨ki,mem_filter.mpr ⟨hk,w⟩⟩,r.symm⟩)).elim
    rw [if_neg ji] at r
    by_cases ki : k = i
    · subst k
      rw [if_pos rfl] at r
      exact (d (mem_image.mpr ⟨j,mem_erase.mpr ⟨ji,mem_filter.mpr ⟨hj,s⟩⟩,r⟩)).elim
    rw [if_neg ki] at r
    exact b j (mem_erase.mpr ⟨ji,hj⟩) k (mem_erase.mpr ⟨ki,hk⟩) r s w

def bandQuotient (P : ℝ) (w : ℕ) := bandTank P w / bandTank P (2*w)

theorem band_quotient_pos (hp : 0 < P) (pl : P ≤ 1) (w : ℕ) :
    0 < bandQuotient P w :=
  div_pos (zero_lt_one.trans_le (band_tank hp pl w).1)
    (zero_lt_one.trans_le (band_tank hp pl _).1)

theorem band_chain (hp : 0 < P) (pl : P ≤ 1) (v : κ → ℕ)
    (k : ∀ i ∈ S, ∀ j ∈ S, v i < 2*v j → v j < 2*v i → i = j)
    {r : ℕ} (u : 1 ≤ r) (l : ∀ i ∈ S, r ≤ v i) :
    ∏ i ∈ S, bandQuotient P (v i) ≤ bandTank P r := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|e
    · simpa [e] using (band_tank hp pl r).1
    obtain ⟨i,hi,a⟩ := exists_min_image S v e
    have b := l i hi
    have c : ∀ j ∈ S.erase i, 2*v i ≤ v j := by
      intro j hj
      obtain ⟨n,h⟩ := mem_erase.mp hj
      by_contra! m
      exact n (k j h i hi m (by have := a j h; omega))
    have h := ih _ (erase_ssubset hi)
      (fun j hj t ht => k j (mem_erase.mp hj).2 t (mem_erase.mp ht).2)
      (by omega : 1 ≤ 2*v i) c
    rw [← mul_prod_erase _ _ hi]
    refine (mul_le_mul_of_nonneg_left h (band_quotient_pos hp pl (v i)).le).trans ?_
    rw [bandQuotient,div_mul_cancel₀ _ (zero_lt_one.trans_le (band_tank hp pl _).1).ne']
    exact band_tank_le hp pl u b

theorem band_telescope (hp : 0 < P) (pl : P ≤ 1) (v : κ → ℕ)
    (z : bandLimit S (fun i => (v i : ℝ)) B) (p : ∀ i ∈ S, 1 ≤ v i) :
    ∏ i ∈ S, bandQuotient P (v i) ≤ (4:ℝ)^B := by
  obtain ⟨f,h,a⟩ := band_colours z (fun i hi => by exact_mod_cast p i hi)
  rw [← prod_fiberwise_of_maps_to h]
  conv_rhs => rw [← card_range B,← prod_const]
  refine prod_le_prod (fun _ _ => (prod_pos fun _ _ => band_quotient_pos hp pl _).le) ?_
  intro c _
  refine (band_chain hp pl v ?_ (r:=1) le_rfl
    (fun i hi => p i (mem_filter.mp hi).1)).trans (band_tank hp pl 1).2
  intro i hi j hj l r
  obtain ⟨m,b⟩ := mem_filter.mp hi
  obtain ⟨n,d⟩ := mem_filter.mp hj
  exact a i m j n (b.trans d.symm) (by exact_mod_cast l) (by exact_mod_cast r)

end FormalResearch.Discrete.Paths.Fan
