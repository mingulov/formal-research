import FormalResearch.Discrete.PackedStripWide

/-!
# A quadratic packet missing exactly two points beyond the threshold
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] [CharP K 3] [CharP F 3]
  [Algebra Trice K] [Algebra Trice F] [Fintype F] {s k l : ℕ}
  (γ : F ≃ₗ[Trice] Signal (2*s)) (β : K ≃ₗ[Trice] Signal k)

include γ β in
theorem strip_holes (e : F →+* K) (d : ¬Function.Surjective e)
    (h : 2*(3*l-1)=3^s+1) (p : 2≤s) :
    ∃ x : StripReturns K l, ∃ g : K → Signal (s+1), (∀ i, Grade 2 (fun z => g z i)) ∧
      ∀ b : Trice, ∀ y : Signal s,
        ((∃ z, stripSamples x.val g z=Fin.cons b y) ↔ (y=0 → b=0)) := by
  obtain ⟨x⟩ := strip_witness γ h
  obtain ⟨f,D,v⟩ := strip_safe γ h p
  obtain ⟨onto,zero,η0⟩ := strip_tail γ h p D v x
  obtain ⟨U,q,w,u,r,n⟩ := strip_split e d
  let η := e (∑ i, x.val i^(3^s+1))
  obtain ⟨T,t⟩ := strip_detect β (mul_ne_zero n ((map_ne_zero_iff e e.injective).mpr η0))
  refine ⟨⟨fun i => e (x.val i),strip_embedded e x.property.1,e.injective.comp x.property.2⟩,
    stripWide e U T f,strip_wide_grade e U T f D,?_⟩
  intro b y
  simp only [strip_wide e U T f w]
  constructor
  · rintro ⟨z,j⟩ a
    have c : stripSamples x.val f (U z)=y := by
      funext i
      simpa only [Fin.cons_succ] using congrFun j i.succ
    have m := (zero _).mp (c.trans a)
    simpa only [Fin.cons_zero,strip_twist_zero e U s m,zero_mul,map_zero] using
      (congrFun j 0).symm
  intro a
  by_cases c : y=0
  · refine ⟨0,?_⟩
    rw [strip_twist_zero e U s (map_zero _),zero_mul,map_zero,(zero _).mpr (map_zero _),a c,c]
  obtain ⟨v',b'⟩ := onto y
  have m : v'≠0 := fun d => c (b'.symm.trans ((zero _).mpr d))
  obtain ⟨u',r',t'⟩ := strip_third U T η u r t b
  obtain ⟨z,bz,wz⟩ := strip_twist_onto e U s q w r' m
  refine ⟨z,?_⟩
  rw [wz,bz,b',show T (u' * e (∑ i, x.val i^(3^s+1)))=b from t']

end FormalResearch.Discrete.Tight.Packed
