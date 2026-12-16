import FormalResearch.Discrete.PackedPeakCap

/-!
# At most two low-error directions on a genuine projective line
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra Trice K]
  {T : K →+ Trice}

def peakWeight (T : K →+ Trice) (A B : K) := stripMass (peakForm T A B) 0

theorem peak_weight (q : Fintype.card K=729) (r : PeakReader T)
    (A : K) {B : K} (g : B^27=B) :
    189≤peakWeight T A B ∧
    (peakWeight T A B<225 → peakDelta A B=0) ∧
    (peakDelta A B=0 → B=0 → peakWeight T A B=729) := by
  have d := peak_scalar_gap q r A g
  unfold peakWeight peakDelta
  refine ⟨by rcases d with h|h <;> omega,?_,?_⟩
  · intro e
    exact sub_eq_zero.mpr ((d.resolve_right fun h => e.not_ge h.1).2.1)
  intro e b
  have a : A=0 := by
    by_contra z
    exact pow_ne_zero 28 z (by rw [sub_eq_zero.mp e,b,zero_pow (by decide)])
  simp [a,b,peakForm,strip_mass,q]

theorem peak_four (q : Fintype.card K=729) (r : PeakReader T)
    (A C : K) {B D : K} (p : B^27=B) (v : D^27=D) :
    828 ≤ peakWeight T A B+peakWeight T C D+
      peakWeight T (A+C) (B+D)+peakWeight T (A-C) (B-D) := by
  have s : (B+D)^27=B+D := by
    rw [show (B+D)^27=B^27+D^27 from add_pow_char_pow _ _ 3 3,p,v]
  have t : (B-D)^27=B-D := by
    rw [show (B-D)^27=B^27-D^27 from sub_pow_char_pow (p:=3) _ _ 3,p,v]
  obtain ⟨a,h,j⟩ := peak_weight q r A p
  obtain ⟨b,i,k⟩ := peak_weight q r C v
  obtain ⟨c,l,m⟩ := peak_weight q r (A+C) s
  obtain ⟨d,n,o⟩ := peak_weight q r (A-C) t
  by_contra! bad
  have u := peak_parallelogram A B C D
  have e : peakDelta A B=0 := by
    by_cases y : peakWeight T A B<225
    · exact h y
    simpa only [i (by omega),l (by omega),n (by omega),add_zero] using u
  have f : peakDelta C D=0 := by
    by_cases y : peakWeight T C D<225
    · exact i y
    simpa only [e,l (by omega),n (by omega),zero_add,add_zero] using u
  have w : peakDelta (A+C) (B+D)=0 := by
    by_cases y : peakWeight T (A+C) (B+D)<225
    · exact l y
    simpa only [e,f,n (by omega),zero_add,add_zero] using u
  have z : peakDelta (A-C) (B-D)=0 := by simpa only [e,f,w,zero_add] using u
  have g : B≠0 := by intro r;have := j e r;omega
  have y : D≠0 := by intro r;have := k f r;omega
  rcases peak_cap p v (sub_eq_zero.mp e) (sub_eq_zero.mp f) (sub_eq_zero.mp w) g y with x|x
  · have := m w x;omega
  have := o z x;omega

end FormalResearch.Discrete.Tight.Packed
