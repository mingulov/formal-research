import FormalResearch.Quantum.SevenMultipliers

/-!
# Integer evaluation of the two residuals

All expressions are homogeneous of degree one in each lift,
and of degree two on the triangle. Clear the common factors before
checking individual entries.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)


def riseSignal := (inkR 3).coeff 24 - (inkR 4).coeff 3 + (inkR 1).coeff 24 + (inkR 0).coeff 56
def fallSignal := (inkR 3).coeff 135 + (inkR 1).coeff 120 + (inkR 0).coeff 360 - riseSignal.coeff 6

def tilt : Ink paired :=
  ((((inkL 7).coeff 18 + (inkL 8).coeff 3).mix riseSignal +
     ((inkL 7).coeff 3 + (inkL 8).coeff 8).mix fallSignal -
     ((((inkL 0).coeff 18 + (inkL 2).coeff 3).mix (inkR 0) +
       ((inkL 0).coeff 3 + (inkL 2).coeff 8).mix (inkR 1)).coeff 15)).coeff 7)

def big (z : Ink paired) := (z.mix flat).coeff 900000000000000000

def leftTax (y : Rod) := big (((inkL 0).coeff (21*y.a) + (inkL 1).coeff (7*y.b)).mix (inkR 0))
def rightTax (x : Rod) := big ((inkL 0).mix ((inkR 0).coeff (21*x.a) + (inkR 1).coeff (7*x.b)))
def cornerTax := big (((inkL 0).mix (inkR 3)).coeff 21 + ((inkL 1).mix (inkR 4)).coeff 7)

def marginRow (y : Rod) :=
  leftTax y - multiplex leftCap (channels (inkR 0) (inkR 2) y) lowNet

def marginColumn (x : Rod) :=
  rightTax x - multiplex (channels (inkL 0) (inkL 2) x) rightCap lowNet

def marginCorner := cornerTax - multiplex leftCap rightCap lowNet

def change (x y : Rod) : Ink finished :=
  ((marginRow y).coeff (16*x.c) + (marginColumn x).coeff (16*y.c) -
    marginCorner.coeff (x.c*y.c)).coeff 6075 - (big tilt).coeff (y.c*x.turn.c)

def lowPoly (x y : Rod) :=
  (multiplex (channels (inkL 0) (inkL 2) x) (channels (inkR 0) (inkR 2) y) lowNet).coeff
    1555200 + change x y

def highPoly (x y : Rod) :=
  multiplex (channels (inkL 0) (inkL 1) x) (channels (inkR 0) (inkR 1) y) highNet

def lossInk (x y : Rod) : Ink finished :=
  -((big ((inkL 0).mix (inkR 0))).coeff (583200*x.dot y.turn) +
    (big tilt).coeff (129600*x.c*y.turn.c) + lowPoly x.turn y.turn +
    (highPoly x y).coeff 201553920000)

def lowScale : ℕ := 1399680000000000000000000
def highScale : ℕ := 181398528000000000000000000000


end FormalResearch.Quantum.Renyi.Lower.Seven
