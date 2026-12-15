import FormalResearch.Quantum.SevenPin
import FormalResearch.Quantum.PackedForm

/-!
# Explicit degree-twelve lifts with a common denominator

The degree-ten auxiliary bracket and all real lifts are continuous up
to either endpoint. At t=1 the separate endpoint proof applies.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)

def chart (u w : Tile) : ℕ → Tile
  | 0 => 480000000000*w^12+9160188717564*u*w^11+72312543961482*u^2*w^10+309150754369600*u^3*w^9+792241713653445*u^4*w^8+1282984218470592*u^5*w^7+1358754196224348*u^6*w^6+962604924222744*u^7*w^5+460067785990560*u^8*w^4+146658012787000*u^9*w^3+29897053122288*u^10*w^2+3522497692944*u^11*w+182098056240*u^12
  | 1 => 119999999988*u*w^11+2260047181326*u^2*w^10+17513124130920*u^3*w^9+72909408213675*u^4*w^8+179833073706792*u^5*w^7+275787790980240*u^6*w^6+270741597269616*u^7*w^5+172965833339805*u^8*w^4+71775487876400*u^9*w^3+18720631248396*u^10*w^2+2794105467996*u^11*w+182098056240*u^12
  | 2 => 480000000000*w^12+7720188717528*u*w^11+49991977816110*u^2*w^10+169985150914260*u^3*w^9+335353664628180*u^4*w^8+405372095170416*u^5*w^7+311764220974668*u^6*w^6+155966300561808*u^7*w^5+50686671862530*u^8*w^4+10333914177840*u^9*w^3+1201143384672*u^10*w^2+60699352092*u^11*w
  | 3 => 3200000000000*w^12+55307924784012*u*w^11+387761361695928*u^2*w^10+1440650642013220*u^3*w^9+3140057577210345*u^4*w^8+4244065225699464*u^5*w^7+3686292084231372*u^6*w^6+2095301623696776*u^7*w^5+776573037477765*u^8*w^4+181085901089060*u^9*w^3+24138779678838*u^10*w^2+1402829470188*u^11*w
  | 4 => 5760000000000*w^12+88802264610948*u*w^11+543662223900444*u^2*w^10+1722038164258500*u^3*w^9+3121565389842735*u^4*w^8+3425623420993488*u^5*w^7+2356845906399600*u^6*w^6+1027925527233528*u^7*w^5+277338409773480*u^8*w^4+42366490232220*u^9*w^3+2805658964658*u^10*w^2-72*u^11*w
  | 5 => 119999999964*u*w^11+1900047187302*u^2*w^10+12022982400660*u^3*w^9+39490544703555*u^4*w^8+73965769749432*u^5*w^7+82851599385324*u^6*w^6+57228140600136*u^7*w^5+24684545669850*u^8*w^4+6500530569280*u^9*w^3+958345970208*u^10*w^2+60699352116*u^11*w
  | 6 => 3200000000000*w^12+45707924783364*u*w^11+256237587593592*u^2*w^10+733926729703640*u^3*w^9+1189636603093620*u^4*w^8+1157958045219888*u^5*w^7+702098295930108*u^6*w^6+267964509384792*u^7*w^5+62754628297185*u^8*w^4+8254086482400*u^9*w^3+467609823054*u^10*w^2
  | 7 => 40000000000*w^12+796682393124*u*w^11+6626613993186*u^2*w^10+30147702315940*u^3*w^9+82943587300860*u^4*w^8+145044780449976*u^5*w^7+166171080797568*u^6*w^6+127240126851816*u^7*w^5+65626934504670*u^8*w^4+22536554122720*u^9*w^3+4938444454152*u^10*w^2+622531222368*u^11*w+34143385545*u^12
  | 8 => 9999999996*u*w^11+196670598630*u^2*w^10+1607485837540*u^3*w^9+7135054237575*u^4*w^8+18952132766688*u^5*w^7+31523162861652*u^6*w^6+33661978650432*u^7*w^5+23394537397935*u^8*w^4+10558099211220*u^9*w^3+2994613732902*u^10*w^2+485957680200*u^11*w+34143385545*u^12
  | _ => 0

def chartX (i : ℕ) := chart colX 1 i

def scaleX := 1+colX
def denX := 4+colX
def priceNum (u w : Tile) := w^3+21*u*w^2+35*u^2*w+7*u^3
def factorNum (u w : Tile) := (3*w^2+5*u*w+u^2)*(3*w+u)^2
def hX := priceNum colX denX
def jNum := 100000000000000+1479902613577380*colX+8666775941957955*colX^2+26006779230389280*colX^3+43695426687624390*colX^4+42749084995768872*colX^5+24823925895204240*colX^6+8507080806513000*colX^7+1600125575444730*colX^8+128069426823920*colX^9
def jDen := 100000000000000+1779902613577360*colX+12931483782702465*colX^2+49979777480649720*colX^3+112996796293213560*colX^4+156114143142016500*colX^5+134776843780491570*colX^6+73156349896729080*colX^7+24436013638972365*colX^8+4629617490465170*colX^9+384208280471976*colX^10

def gDen := 50000000000*scaleX^2*jDen
def gNum (j : Tile) := 50000000000*scaleX^2*jNum+j*colX*jDen
def eqNum (j : Tile) := hX*priceNum (gNum j) gDen-64*denX^3*gDen^3

def ratioNum := 64*factorNum colX denX*gDen^4
def ratioDen (j : Tile) := denX*hX*factorNum (gNum (-j)) gDen
def capBase (j : Tile) := 9*gDen*ratioDen j*denX
def capANum (j : Tile) :=
  ratioNum*(6*gDen+gNum j)*denX-(8*colX+24*denX)*gDen*ratioDen j
def capBNum (j : Tile) :=
  ratioNum*(3*gDen+8*gNum j)*denX+(8*colX-24*denX)*gDen*ratioDen j

def upperNum (j : Tile) : ℕ → Tile
  | 1 => colX
  | 2 => gNum j
  | 3 => capANum j
  | 4 => capBNum j
  | 5 => colX*gNum j
  | 6 => gNum j*capANum j
  | 7 => ratioDen (-j)
  | 8 => colX*ratioDen (-j)
  | _ => 0

def upperDen (j : Tile) : ℕ → Tile
  | 1 => denX
  | 2 => gDen
  | 3 | 4 => capBase j
  | 5 => denX*gDen
  | 6 => gDen*capBase j
  | 7 => ratioNum
  | 8 => denX*ratioNum
  | _ => 1

def errorExpr (j : Tile) (i : ℕ) :=
  colX*upperDen j i*chartX 0 + j*500000000*scaleX^2*
    (chartX i*upperDen j i - chartX 0*upperNum j i)

def certified (p : Tile) := p.check (2^832) 128

theorem certified.nonneg {p : Tile} (a : certified p) {x : ℝ} (f : 0 ≤ x) :
    0 ≤ val x 0 p := Tile.nonneg a (by norm_num) f le_rfl

theorem gNumerators : certified (gNum (-1)) ∧ certified (gNum 1) := by decide +kernel

theorem equation_test : certified (-eqNum (-1)) ∧ certified (eqNum 1) := by decide +kernel

theorem denominator_test : certified (gDen-1) ∧ certified (chartX 0-1) := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem error_test (i : ℕ) (a : 1 ≤ i) (b : i ≤ 8) :
    certified (scaleX^16 * errorExpr (-1) i) ∧ certified (scaleX^16 * errorExpr 1 i) := by
  interval_cases i <;> decide +kernel


end FormalResearch.Quantum.Renyi.Lower.Seven
