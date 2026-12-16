import FormalResearch.Discrete.PackedPeakRotate

/-!
# Two simultaneous diagonal equations
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

abbrev PeakFour := Trice × Trice × Trice × Trice
abbrev PeakPair := Trice × Trice

def peakPrepare : (PeakFour × PeakPair) ≃ PeakSpace where
  toFun p :=
    let (a,b,r,d) := p.1
    let C := a+r+d
    let u := p.2.2+C-a-b-r-(d+d)
    let v := p.2.1-C-u-a+r
    ((u,v,a),(b,r,d))
  invFun p :=
    let (u,v,a) := p.1
    let (b,r,d) := p.2
    let C := a+r+d
    ((a,b,r,d),(u+v+a-r+C,u+a+b+r+(d+d)-C))
  left_inv := by
    rintro ⟨⟨a,b,r,d⟩,u,v⟩
    dsimp
    congr 2 <;> ring
  right_inv := by
    rintro ⟨⟨u,v,a⟩,b,r,d⟩
    dsimp
    congr 3 <;> ring

def peakLeft (x : PeakFour) := x.1^2+x.2.2.1^2-x.2.1*x.2.2.2

def peakRight (x : PeakFour) :=
  let C := x.1+x.2.2.1+x.2.2.2
  C*(C+x.2.1)

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] {i t : K}
  {T : K →+ Trice}

theorem peak_two (r : PeakReader T) (h : t^3=t+1) (p : i^2= -1)
    (x : PeakFour × PeakPair) :
    peakQ T (peakSpace t i (peakPrepare x))=peakLeft x.1 ∧
    peakQ T (peakFactor t i*peakSpace t i (peakPrepare x))=
      x.2.1^2+x.2.2^2+peakRight x.1 := by
  rw [peak_coord r h p,← peak_turn h p,peak_coord r h p]
  refine ⟨rfl,?_⟩
  rcases x with ⟨⟨a,b,c,d⟩,e,f⟩
  let C := a+c+d
  let u := f+C-a-b-c-(d+d)
  let v := e-C-u-a+c
  change (v+(u+a)-c)^2+((u+a+(b+d))+(d+c))^2-(a+d+c)*(v+c+(b+d))=e^2+f^2+C*(C+b)
  calc
    _ = e^2+f^2+C*(C+b)-3*C*(v+a) := by unfold v u C;ring
    _ = _ := by rw [show (3:Trice)=0 by decide];ring

end FormalResearch.Discrete.Tight.Packed
