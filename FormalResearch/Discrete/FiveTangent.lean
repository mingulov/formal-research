import FormalResearch.Discrete.FiveScreen

/-!
At the threshold 234 the radical of the pencil can be a line, and
the strict-period argument by itself no longer applies. A putative
aperiodic example at the threshold would have an axis with vanishing
odd coordinates and at most 36 misses. This reduction keeps the
period of the responses separate from periodicity of the function.
-/
namespace FormalResearch.Discrete.FiveTangent
open FiveCycle FiveField FiveReturns FiveBlocks FiveDegree FiveGap FiveSpectrum
open FivePlane FivePolar FiveIntersection FiveNarrow FiveQuarticSpan FiveQuartic
open FiveScreen

theorem sum_layers (a b : Key → Nat) (h : Bool) :
    layer (fun k => a k + b k) h = layer a h + layer b h := by
  dsimp only [layer,four]
  omega

theorem flat_layer (k : Nat) (h : Bool) : layer (fun _ => k) h = 8*k := by
  dsimp only [layer,four]
  omega

theorem light_line {f : K → F} (hf : AdditiveDegree 4 f) (r : Rigid f)
    (small : missed f ≤ 234) (line : vol (core f) = 3) :
    ∃ h, layer (fee f) h ≤ 36 := by
  obtain ⟨b,lo,hi,bd⟩ := line_core hf line
  obtain ⟨u,v,ne⟩ := witness (show 1 < vol (core f) by omega)
  have e (k : Key) : b (direction k) + 9 * pulse f u k ≤ fee f k := by
    by_cases a : pulse f u k = 0
    · simpa [a] using bd k
    rw [moving hf v k a]
    have t := hi (direction k)
    have w : pulse f u k ≤ 1 := (by decide : ∀ a : F, bit a ≤ 1) _
    omega
  have s := tally_mono e
  rw [tally_add,tally_scale,tally_dir,total_fee] at s
  have w := weight hf r v ne
  obtain ⟨z',q⟩ := pulse_shape hf u
  have six := (min_weight z').2
  rw [← q] at six
  obtain ⟨h,a⟩ := six (by omega)
  refine ⟨h,?_⟩
  have p : layer (pulse f u) (!h) = 6 := by
    rw [← layers _ h,layer_zero a] at w s
    omega
  let d := b (group h false) + b (group h true)
  have rel : four b = d + (b (group (!h) false) + b (group (!h) true)) := by
    cases h <;> simp [d,four,group] <;> omega
  have bound (i : Row) (s : Bool) : 27 ≤ b (direction (!h,i,s)) + d := by
    have a := hi (group (!h) false)
    have t := hi (group (!h) true)
    have et : direction (!h,i,s) = group (!h) false ∨ direction (!h,i,s) = group (!h) true :=
      (by decide : ∀ h i s, direction (h,i,s) = group h false ∨ direction (h,i,s) = group h true)
        _ _ _
    rcases et with z|z <;> rw [z] <;> omega
  have unit (i : Row) (s : Bool) :
      27 + d * pulse f u (!h,i,s) ≤ fee f (!h,i,s) + d := by
    by_cases x : pulse f u (!h,i,s) = 0
    · rw [x,Nat.mul_zero,Nat.add_zero]
      exact Nat.le_trans (bound i s) (Nat.add_le_add_right (bd _) d)
    have one : pulse f u (!h,i,s) = 1 :=
      (by decide : ∀ a : F, bit a ≠ 0 → bit a = 1) _ x
    rw [moving hf v _ x,one,Nat.mul_one]
    exact Nat.le_refl _
  have t : layer (fun k => 27 + d * pulse f u k) (!h) ≤ layer (fun k => fee f k + d) (!h) :=
    layer_mono unit
  rw [sum_layers,flat_layer,layer_scale,p,sum_layers,flat_layer] at t
  have silent : layer (fun k => b (direction k)) h ≤ layer (fee f) h :=
    layer_mono fun i s => bd (h,i,s)
  rw [dir_layer] at silent
  have total := (layers (fee f) h).trans (total_fee f)
  change 4 * d ≤ _ at silent
  omega

theorem full_word {f : K → F} (hf : AdditiveDegree 4 f)
    (r : Rigid f) (v : vol (core f)=9) (w : tally (movingBit f) = 8) {u : K}
    (p : core f u) (n : u≠0) : tally (pulse f u)=6 := by
  have a := active_count hf
  rw [v,w] at a
  have q : mass (fun x => 6 * flag (core f) x) =
      mass (fun x => tally (FiveIntersection.hit f x) + 6 * flag (fun y => y=0) x) := by
    rw [mass_scale,mass_add,mass_scale]
    change 6 * vol (core f) = mass (fun x => tally (FiveIntersection.hit f x)) + 6 * vol (fun y => y=0)
    rw [v,singleton]
    omega
  have t := mass_ext (each_weight hf r) q u
  have e : FiveIntersection.hit f u = pulse f u := by
    funext k
    simp [FiveIntersection.hit,flag,p]
  simpa [e,flag,p,n] using t.symm

theorem active_side {f : K → F} (hf : AdditiveDegree 4 f)
    (r : Rigid f) (vol9 : vol (core f)=9) (moves : tally (movingBit f)=8) {h : Bool} {i : Row} {s : Bool}
    (a : active f (h,i,s)) : 6 ≤ layer (movingBit f) h := by
  obtain ⟨u,p,e⟩ := a
  have n : u ≠ 0 := by
    intro eq
    subst u
    apply e
    change bit (col f (h,i,s) (0+0) - col f (h,i,s) 0) = 0
    rw [show (0:K)+0=0 by grind]
    exact (by decide : ∀ a : F, bit (a-a)=0) _
  have six := full_word hf r vol9 moves p n
  obtain ⟨c,t⟩ := pulse_shape hf u
  have y := (min_weight c).2
  rw [← t] at y
  obtain ⟨b,hb⟩ := y six
  have nb : b ≠ h := by
    intro eq
    subst b
    exact e (hb i s)
  have bb : b = !h := (by decide : ∀ x y : Bool, x≠y → x = !y) b h nb
  rw [bb] at hb
  rw [← layers _ h,layer_zero hb,Nat.add_zero] at six
  exact Nat.le_trans (Nat.le_of_eq six.symm)
    (layer_mono (fun i s => pulse_le p (h,i,s)))

theorem light_plane {f : K → F} (hf : AdditiveDegree 4 f)
    (r : Rigid f) (small : missed f ≤ 234) (nc : 9 ≤ vol (core f)) :
    vol (core f) = 9 ∧ ∃ h : Bool, layer (fee f) h ≤ 18 := by
  have a := packing hf r
  have mc := moving_cost hf
  have b : tally (movingBit f) ≤ 8 := by omega
  have c := Nat.mul_le_mul_left (2 * vol (core f)) b
  have v : vol (core f) = 9 := by omega
  rw [v] at a
  have e : tally (movingBit f) = 8 := by omega
  refine ⟨v,?_⟩
  have t : ∃ h : Bool, layer (movingBit f) h < 6 := by
    unfold tally at e
    by_cases a : layer (movingBit f) false < 6
    · exact ⟨false,a⟩
    · exact ⟨true,by omega⟩
  obtain ⟨h,w⟩ := t
  have zc (i : Row) (s : Bool) : movingBit f (h,i,s) = 0 := by
    have ne : ¬ active f (h,i,s) := fun a => Nat.not_le_of_gt w (active_side hf r v e a)
    simp [movingBit,ne]
  have q : layer (fun k => 27 * movingBit f k) (!h) ≤ layer (fee f) (!h) :=
    layer_mono (fun i s => moving_bound hf (!h,i,s))
  rw [← layers _ h,layer_zero zc,Nat.zero_add] at e
  rw [layer_scale,e] at q
  rw [← total_fee,← layers _ h] at small
  exact ⟨h,by omega⟩


def Quiet (f : K → F) (h : Bool) := ∀ u, odd f h u r0 = z ∧ odd f h u r1 = z

theorem partition (g : Key → Nat) (h : Bool) :
    FiveScreen.block g h false + FiveScreen.block g h true = layer g h := by
  change g (h,r0,false) + g (h,r0,true) + (g (h,r2,false)+g (h,r2,true)) +
    (g (h,r1,false) + g (h,r1,true) + (g (h,r3,false)+g (h,r3,true))) =
    g (h,r0,false) + g (h,r0,true) + (g (h,r1,false)+g (h,r1,true)) +
    (g (h,r2,false)+g (h,r2,true)) + (g (h,r3,false)+g (h,r3,true))
  omega

theorem quiet_on {f : K → F} (hf : AdditiveDegree 4 f)
    {h : Bool} (w : layer (fee f) h ≤ 36) {j : Bool} {u : K}
    (p : part f (group h j) u) : odd f h u r0 = z ∧ odd f h u r1 = z := by
  have no (q : odd f h u r0 ≠ z ∨ odd f h u r1 ≠ z) : False := by
    have e := motion_fee hf p q (d := 0) (by decide) (fun _ _ => Nat.zero_le _)
    have c := partition (fee f) h
    cases j <;> omega
  exact ⟨Classical.byContradiction (fun x => no (.inl x)),
    Classical.byContradiction (fun x => no (.inr x))⟩

private theorem sizes {x y r : Nat} (a : x=1 ∨ x=3 ∨ x=9 ∨ x=27 ∨ x=81)
    (b : y=1 ∨ y=3 ∨ y=9 ∨ y=27 ∨ y=81)
    (e : x*y ≤ 81*r) (d : (r=3 ∧ 4*(tariff x + tariff y) ≤ 36) ∨
      (r=9 ∧ 4*(tariff x + tariff y) ≤ 18)) : x*y = 81*r := by
  rcases a with rfl|rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl|rfl <;>
    simp [tariff] at d <;> omega

theorem quiet_axis {f : K → F} (hf : AdditiveDegree 4 f)
    {h : Bool} (w : (vol (core f)=3 ∧ layer (fee f) h ≤ 36) ∨
      (vol (core f)=9 ∧ layer (fee f) h ≤ 18)) : Quiet f h := by
  have ub : layer (fee f) h ≤ 36 := by omega
  obtain ⟨e,r⟩ := incidence (part_subspace f _) (part_subspace f _) (inter hf (distinct h))
  have k : layer (fun i => cost f (direction i)) h ≤ layer (fee f) h :=
    layer_mono fun i s => column_bound hf (h,i,s)
  rw [dir_layer] at k
  unfold cost at k
  have a := sizes (dimensions (part_subspace f _)) (dimensions (part_subspace f _)) e (by omega)
  intro u
  obtain ⟨x,p,q⟩ := r a u
  have s := quiet_on hf ub p
  have t := quiet_on hf ub q
  have d (i : Row) (p : odd f h x i=z) (q : odd f h (u-x) i=z) : odd f h u i = z := by
    have b := odd_add hf h x (u-x) i
    rw [show x+(u-x)=u by grind,p,q] at b
    exact b.trans (by decide)
  exact ⟨d _ s.1 t.1,d _ s.2 t.2⟩

theorem light_quiet {f : K → F} (hf : AdditiveDegree 4 f) (r : Rigid f)
    (small : missed f ≤ 234) : ∃ h, layer (fee f) h ≤ 36 ∧ Quiet f h := by
  have s := dimensions (core_subspace hf)
  by_cases c : vol (core f)=3
  · obtain ⟨h,e⟩ := light_line hf r small c
    exact ⟨h,e,quiet_axis hf (.inl ⟨c,e⟩)⟩
  have n : vol (core f) ≠ 1 := fun v => Nat.not_le_of_gt
    (show missed f < 240 by omega) (trivial_core hf v)
  obtain ⟨a,h,t⟩ := light_plane hf r small (by omega)
  exact ⟨h,by omega,quiet_axis hf (.inr ⟨a,t⟩)⟩

theorem rotate_rigid {f : K → F} (r : Rigid f) {a : K} (na : a≠0) :
    Rigid (FiveNormalize.rescale f a) := by
  obtain ⟨p,q,e,s⟩ := FiveNormalize.rotate_keys na
  intro u y
  have per : Period f (u*a) := by
    intro k x
    have h := y (q k) (x * inv a)
    rw [FiveNormalize.transport na (s _),FiveNormalize.transport na (s _),
      (e (q k) k).mpr rfl] at h
    have j := inv_right na
    rw [show (x * inv a + u)*a=x+u*a by grind,show x*inv a*a=x by grind] at h
    exact h
  have n := product_zero.mp (r _ per)
  exact n.resolve_right na

theorem rotate_core {f : K → F} (hf : AdditiveDegree 4 f)
    {a : K} (na : a≠0) (x : core f (basis r0 * a)) :
    core (FiveNormalize.rescale f a) (basis r0) := by
  have g := (FiveNormalize.degree na).mpr hf
  obtain ⟨p,_,_,s⟩ := FiveNormalize.rotate_keys na
  have a' (i : Row) : part (FiveNormalize.rescale f a) i (basis r0) := by
    let k := sample i
    change Radical (col (FiveNormalize.rescale f a) k) _
    intro v
    have d := common hf x (p k) (v*a)
    have zero (x : K) : 0+x=x := by grind
    simp only [diff,zero,FiveNormalize.transport na (s k)] at d ⊢
    rw [show (v + basis r0)*a=v*a+basis r0*a by grind,
      show (0:K)*a=0 by grind]
    exact d
  exact (inter g (show r0≠r1 by decide) _).mpr ⟨a' _,a' _⟩

/-- All forms on the silent axis have first coordinate in their
radical, and the two odd coordinates vanish on every direction. -/
theorem chart_reduction {f : K → F} (hf : AdditiveDegree 4 f)
    (nf : ¬ AdditiveDegree 3 f) (r : Rigid f)
    (small : missed f ≤ 234) :
    ∃ (g : K → F) (h : Bool), AdditiveDegree 4 g ∧ ¬ AdditiveDegree 3 g ∧ Rigid g ∧ missed g = missed f ∧
      core g (basis r0) ∧ layer (fee g) h ≤ 36 ∧ Quiet g h := by
  have k := dimensions (core_subspace hf)
  have n : vol (core f) ≠ 1 := fun v => Nat.not_le_of_gt
    (show missed f < 240 by omega) (trivial_core hf v)
  obtain ⟨u,v,ne⟩ := witness (show 1 < vol (core f) by omega)
  let a := inv (basis r0) * u
  have e : basis r0 * a = u := by
    unfold a
    rw [← Lean.Grind.Semiring.mul_assoc,inv_right (by decide),Lean.Grind.Semiring.one_mul]
  have t : a≠0 := by
    intro h
    rw [h,Lean.Grind.Semiring.mul_zero] at e
    exact ne e.symm
  have good := (FiveNormalize.degree t).mpr hf
  have rigid := rotate_rigid r t
  have same := FiveNormalize.cost t f
  obtain ⟨h,l,q⟩ := light_quiet good rigid (by omega)
  exact ⟨_,h,good,fun e => nf ((FiveNormalize.degree t).mp e),rigid,same,
    rotate_core hf t (by rw [e]; exact v),l,q⟩

end FormalResearch.Discrete.FiveTangent
