import FormalResearch.Quantum.PackedForm

/-!
# A common rational sextic for the lifted curve

These integer homogeneous polynomials are evaluated at (z,1−z).\nThe auxiliary enclosure is computed at x=z/(1−z), so z=x/(1+x).
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


def chart (u w : Tile) : ℕ → Tile
  | 0 => 10000000000*w^6+37892888880*u*w^5+58358066040*u^2*w^4+46597669600*u^3*w^3+20250819495*u^4*w^2+4521048966*u^5*w+404045223*u^6
  | 1 => 10000000000*w^6+30292889934*u*w^5+37159391655*u^2*w^4+23444586860*u^3*w^3+7989257850*u^4*w^2+1392116376*u^5*w+96970934*u^6
  | 2 => 759999924*u*w^5+2711958600*u^2*w^4+3787075700*u^3*w^3+2570888520*u^4*w^2+837552684*u^5*w+103469378*u^6
  | 3 => 6688001910*u*w^5+21938548515*u^2*w^4+28144226040*u^3*w^3+17520297420*u^4*w^2+5238670020*u^5*w+596381240*u^6
  | 4 => -2388*u*w^5+5591220045*u^2*w^4+14032187000*u^3*w^3+13064492640*u^4*w^2+5277414864*u^5*w+768622903*u^6
  | 5 => 1641599958*u*w^5+4329318360*u^2*w^4+4457066540*u^3*w^3+2261366640*u^4*w^2+593989734*u^5*w+68627586*u^6
  | 6 => 2492799156*u*w^5+8353183080*u^2*w^4+11247335000*u^3*w^3+7640058630*u^4*w^2+2629590966*u^5*w+362512196*u^6
  | 7 => 3125000000*w^6+10832153208*u*w^5+15142553580*u^2*w^4+10929349780*u^3*w^3+4289622585*u^4*w^2+867351084*u^5*w+70622012*u^6
  | 8 => 3125000000*w^6+8457150354*u*w^5+9285172980*u^2*w^4+5278127200*u^3*w^3+1634888625*u^4*w^2+261846984*u^5*w+16949220*u^6
  | _ => 0

def chartX (i : ℕ) := chart colX 1 i

def scaleX := 1+colX
def denX := 25*scaleX
def tX := 25+6*colX
def dX := 19*colX
def hX := denX^3 + 15*tX*denX^2 + 15*tX^2*denX + tX^3

def jNum := 10250000002+26130349380*colX+23835751020*colX^2+
  9226487820*colX^3+1271099514*colX^4
def jDen := 100000000000+185220320336*colX+126813833148*colX^2+
  37661094168*colX^3+4076917778*colX^4
def gDen := denX*200000000*jDen
def gNum (j : Tile) := denX*jDen*20000000+dX*(200000000*jNum+j*jDen)

def eqNum (j : Tile) :=
  hX*gNum j*(15*denX^2*gDen^2+15*dX*gNum j*denX*gDen+dX^2*(gNum j)^2)
    - (31*denX^2+16*tX*denX+tX^2)*denX^3*gDen^3

def smallBase := 5*tX*denX^3*gDen^3
def capBase := denX*smallBase
def capANum (j : Tile) :=
  (5*hX*gNum j-(tX^2+10*tX*denX+5*denX^2)*denX*gDen)*denX^2*gDen^2
def capBNum (j : Tile) := 5*dX^2*(denX^3*gDen^3-hX*(gNum j)^3)
def ratioNum (j : Tile) :=
  30*capANum j - capBNum j + 42*capBase + 6*tX*smallBase

def extraDen := 100*denX^2*gDen*capBase
def extraZero (j : Tile) :=
  (60*dX*gNum j + 30*denX*gDen)*denX*capANum j - 2*denX^2*gDen*capBNum j
    - dX*gNum (-j)*(240*denX+48*tX)*capBase + 24*dX*denX*gDen*capBase
def extraOne (j : Tile) :=
  (180*dX*gNum j + 90*denX*gDen)*denX*capANum j - 6*denX^2*gDen*capBNum j
    - dX*gNum (-j)*(360*denX+24*tX)*capBase - 8*dX*denX*gDen*capBase

def upperNum (j : Tile) : ℕ → Tile
  | 1 => tX
  | 2 => dX*gNum j
  | 3 => capANum j
  | 4 => capBNum (-j)
  | 5 => extraZero j
  | 6 => extraOne j
  | 7 => 15*capBase
  | 8 => 15*tX*capBase
  | _ => 0

def upperDen (j : Tile) : ℕ → Tile
  | 1 => denX
  | 2 => denX*gDen
  | 3 | 4 => capBase
  | 5 | 6 => extraDen
  | 7 => ratioNum (-j)
  | 8 => denX*ratioNum (-j)
  | _ => 1

def errorExpr (j : Tile) (i : ℕ) :=
  colX*upperDen j i*chartX 0 + j*1500000*scaleX*
    (chartX i*upperDen j i - chartX 0*upperNum j i)

def certified (p : Tile) := p.check (2^512) 64

theorem certified.nonneg {p : Tile} (a : certified p) {x : ℝ} (f : 0 ≤ x) :
    0 ≤ val x 0 p := Tile.nonneg a (by norm_num) f le_rfl

theorem gNumerators : certified (gNum (-1)-1) ∧ certified (gNum 1-1) := by decide +kernel

theorem equation_test : certified (-eqNum (-1)) ∧ certified (eqNum 1) := by decide +kernel

theorem A_test : certified (capANum (-1)) ∧ certified (capANum 1) := by decide +kernel

theorem ratio_test : certified (ratioNum (-1)-1) ∧ certified (ratioNum 1-1) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem error_test (i : ℕ) (a : 1 ≤ i) (b : i ≤ 8) :
    certified (scaleX^20 * errorExpr (-1) i) ∧ certified (scaleX^20 * errorExpr 1 i) := by
  interval_cases i <;> decide +kernel


end FormalResearch.Quantum.Renyi.Lower.Six
