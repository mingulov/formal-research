import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic

namespace FormalResearch.Quantum.Lift

abbrev A := Fin 2 × Fin 2
abbrev B := Fin 3 × Fin 3
abbrev E := Fin 10
abbrev Row := A × A × B
abbrev Pair := E × B

def bit0 : A := (0,0)
def bit1 : A := (0,1)
def bit2 : A := (1,0)
def bit3 : A := (1,1)

def pair : E → A × A :=
  ![(bit0,bit0),(bit0,bit1),(bit0,bit2),(bit0,bit3),(bit1,bit1),
    (bit1,bit2),(bit1,bit3),(bit2,bit2),(bit2,bit3),(bit3,bit3)]

def singlePair (e : E) := (pair e).1 = (pair e).2
instance singleDec (e : E) : Decidable (singlePair e) := inferInstanceAs (Decidable (_ = (_ : A)))

def first (p : Pair) : Row := ((pair p.1).1,(pair p.1).2,p.2)
def second (p : Pair) : Row := ((pair p.1).2,(pair p.1).1,p.2)

end FormalResearch.Quantum.Lift
