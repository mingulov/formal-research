import FormalResearch.Discrete.FanJointSharp

/-!
# One extra letter suffices for all binary tests

The three-letter full-row plus diagonal support contains the two binary
supports as induced subtables. Zero prior mass outside a selected subtable
is allowed; the density of each lifted witness remains positive.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}
variable {S : Finset ℕ} {f : ℕ → ℝ}

theorem joint_lift {G : (Fin 2 → Bool) → Prop} (c : Fin 2 → Bool → V)
    (e : G = fun z => R (act c z)) (w : JointFit G f) : JointFit R f := by
  obtain ⟨p,h,l,g⟩ := w
  rw [e,coarse_density] at h l
  refine ⟨fun j => (p j).map (c j),h,l,?_⟩
  intro j hj
  rw [← g _ hj,e,starMass,starMass,clone_retention p c R h]

def jointEmbed (w : Bool) (x : Bool) : JumpLabel 1 :=
  if x then (if w then .inl () else .inr (.inr 0)) else .inr (.inl ())

theorem joint_ternary (w : JointTrace f) : JointFit (jumpTable 1) f := by
  rcases (joint_supports_iff f).mp w with h|h
  · refine joint_lift (fun _ => jointEmbed false) ?_ h
    funext z
    unfold duoEquality jumpTable act
    cases z 0 <;> cases z 1 <;> simp [jointEmbed]
  refine joint_lift (sides (jointEmbed true) (fun x => jointEmbed true (!x))) ?_ h
  funext z
  change (z 1 = true ∨ z 0 = true) =
    (jointEmbed true (z 1) = .inl () ∨ jointEmbed true (!(z 0)) = jointEmbed true (z 1))
  cases z 0 <;> cases z 1 <;> simp [jointEmbed]

theorem joint_ternary_forest (g : ∀ j ∈ S, 2 ≤ j) :
    JointFamilies (jumpTable 1) S := by
  rw [joint_families]
  intro U _ w G c n l
  obtain ⟨p,h,b,t⟩ := joint_ternary (f:=fun d => starMass d w G)
    ⟨U,inferInstance,w,G,c,n,l,fun _ _ => rfl⟩
  refine ⟨p,h,b,?_⟩
  intro j hj C
  have v := g _ hj
  rw [star_exp v h b rfl,star_exp v n l rfl,logTariff,logTariff,t _ v]

theorem joint_optimal_support (g : ∀ j ∈ S, 2 ≤ j) (t : 2 < S.card) :
    IsLeast {n : ℕ | ∃ (V : Type) (_ : Fintype V) (R : (Fin 2 → V) → Prop),
      Fintype.card V = n ∧ JointFamilies R S} 3 := by
  refine ⟨⟨JumpLabel 1,inferInstance,jumpTable 1,by simp [JumpLabel],joint_ternary_forest g⟩,?_⟩
  rintro n ⟨V,_,R,c,y⟩
  by_contra! h
  exact t.not_ge ((joint_families_iff g).mp ⟨V,inferInstance,R,by omega,y⟩)

end FormalResearch.Discrete.Paths.Fan
