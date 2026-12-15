import FormalResearch.Quantum.SixCenterPoint

/-!
# Exact multipliers for the midpoint certificate, block 1

Each polynomial has degree at most five after reduction modulo
h(z)²−32. Strict positivity follows by rational power bounds.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {z : ℝ}

def midScale (z : ℝ) :=
  38589706516977394560000+196890308924206550400000*z+142310309199332656896000*z^2+24661084348292444928000*z^3+10965923372266392960000*z^4+707130581354448768000*z^5

theorem Middle.midScale_pos (a : Middle z) : 0 < midScale z := by
  unfold midScale
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL0 (z : ℝ) :=
  147947538623542832988000-130163820302559266676000*z-851100856698877544448000*z^2-1881247512929523584184000*z^3-1160954929693150733268000*z^4-73572315298487666316000*z^5

theorem Middle.midL0_pos (a : Middle z) : 0 < midL0 z := by
  unfold midL0
  linarith only [a.power_hi 1,a.power_hi 2,a.power_hi 3,a.power_hi 4,a.power_hi 5]

def midL1 (z : ℝ) :=
  8803170534800205216000+17049840545259882576000*z+18210860190681638472000*z^2+8854613868000253464000*z^3+1023846565603334616000*z^4+34164685401338520000*z^5

theorem Middle.midL1_pos (a : Middle z) : 0 < midL1 z := by
  unfold midL1
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL2 (z : ℝ) :=
  648951098178702824640+2219271913787835556800*z-4904705472364522969920*z^2-5293665046830259892160*z^3-643038823976692176000*z^4-20766362406251938560*z^5

theorem Middle.midL2_pos (a : Middle z) : 0 < midL2 z := by
  unfold midL2
  linarith only [a.power_lo 1,a.power_hi 2,a.power_hi 3,a.power_hi 4,a.power_hi 5]

def midL3 (z : ℝ) :=
  708218570472481372752+625410719106143090688*z+1266127610571714804192*z^2+818836584684079588992*z^3+108865326739083053904*z^4+4031701420487330304*z^5

theorem Middle.midL3_pos (a : Middle z) : 0 < midL3 z := by
  unfold midL3
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL4 (z : ℝ) :=
  194300726753641891392000+190562496555572467200000*z-432332397122978232576000*z^2-570914736164874730368000*z^3-528078527967890435904000*z^4-34940178249816417408000*z^5

theorem Middle.midL4_pos (a : Middle z) : 0 < midL4 z := by
  unfold midL4
  linarith only [a.power_lo 1,a.power_hi 2,a.power_hi 3,a.power_hi 4,a.power_hi 5]

def midL5 (z : ℝ) :=
  715593450565281166456+2983454862249121922648*z+4125005130545685917984*z^2+1926039734047434143168*z^3+249020250284275379304*z^4+9386220359921214824*z^5

theorem Middle.midL5_pos (a : Middle z) : 0 < midL5 z := by
  unfold midL5
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL6 (z : ℝ) :=
  1581732831385221817600+5272705209560621126400*z+14907859932334645337600*z^2+9329270282921058265600*z^3+1123990554517817120000*z^4+37985719764960531200*z^5

theorem Middle.midL6_pos (a : Middle z) : 0 < midL6 z := by
  unfold midL6
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL7 (z : ℝ) :=
  107200470420671670498+219579888637467540576*z+263516663311060372716*z^2+180816562681419347760*z^3+13514245251589698978*z^4+134167500784593408*z^5

theorem Middle.midL7_pos (a : Middle z) : 0 < midL7 z := by
  unfold midL7
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]


end FormalResearch.Quantum.Renyi.Lower.Six
