import FormalResearch.Quantum.SixMultipliers

/-!
# Integer evaluation of the two residuals

All expressions are homogeneous of degree one in each lift,
and of degree two on the triangle. Clear the common factors before
checking individual entries.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


def riseSignal := (inkR 3).coeff 30 - inkR 4 + (inkR 0).coeff 42 + (inkR 1).coeff 6
def fallSignal := (inkR 3).coeff 465 + (inkR 1).coeff 78 + (inkR 0).coeff 690 - riseSignal.coeff 16

def tilt : Ink paired :=
  ((inkL 7).coeff 16 + inkL 8).mix riseSignal +
  (inkL 7 + (inkL 8).coeff 2).mix fallSignal -
  ((((inkL 0).coeff 16 + inkL 2).mix (inkR 0) +
     (inkL 0 + (inkL 2).coeff 2).mix (inkR 1)).coeff 15)

def big (z : Ink paired) := (z.mix flat).coeff 1000000000000

def leftTax (y : Rod) := big (((inkL 0).coeff (15*y.a) + (inkL 1).coeff y.b).mix (inkR 0))
def rightTax (x : Rod) := big ((inkL 0).mix ((inkR 0).coeff (15*x.a) + (inkR 1).coeff x.b))
def cornerTax := big (((inkL 0).mix (inkR 3)).coeff 15 + (inkL 1).mix (inkR 4))

def marginRow (y : Rod) :=
  leftTax y - multiplex leftCap (channels (inkR 0) (inkR 2) y) lowNet

def marginColumn (x : Rod) :=
  rightTax x - multiplex (channels (inkL 0) (inkL 2) x) rightCap lowNet

def marginCorner := cornerTax - multiplex leftCap rightCap lowNet

def change (x y : Rod) : Ink finished :=
  ((marginRow y).coeff (8*x.c) + (marginColumn x).coeff (8*y.c) -
    marginCorner.coeff (x.c*y.c)).coeff 18600 - (big tilt).coeff (8*y.c*x.turn.c)

def lowPoly (x y : Rod) :=
  (multiplex (channels (inkL 0) (inkL 2) x) (channels (inkR 0) (inkR 2) y) lowNet).coeff
    1190400 + change x y

def highPoly (x y : Rod) :=
  multiplex (channels (inkL 0) (inkL 1) x) (channels (inkR 0) (inkR 1) y) highNet

def lossInk (x y : Rod) : Ink finished :=
  -((big ((inkL 0).mix (inkR 0))).coeff (744000*x.dot y.turn) +
    (big tilt).coeff (1440000*x.c*y.turn.c) + lowPoly x.turn y.turn +
    (highPoly x y).coeff 214272000000)

def lowScale : ℕ := 1190400000000000000
def highScale : ℕ := 214272000000000000000000


end FormalResearch.Quantum.Renyi.Lower.Six
