import FormalResearch.Quantum.SixCenterEarly

/-!
# Exact multipliers for the midpoint certificate, block 2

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

def midL8 (z : ℝ) :=
  -103653828132216846624000+788987022420962071584000*z+1645922097532946975040000*z^2+415426303581218882496000*z^3-492093823774784498208000*z^4-33111364212779486688000*z^5

theorem Middle.midL8_pos (a : Middle z) : 0 < midL8 z := by
  unfold midL8
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_hi 4,a.power_hi 5]

def midL9 (z : ℝ) :=
  12371138175735307265400+28281622123578330322200*z+28706280983529615428400*z^2+13181200463661425982000*z^3+1884847008325146874200*z^4+77105363369868156600*z^5

theorem Middle.midL9_pos (a : Middle z) : 0 < midL9 z := by
  unfold midL9
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL10 (z : ℝ) :=
  617693986175931572688+3313484943161622449544*z+8572709249016406817376*z^2+5586384215401997149488*z^3+865500410708540225424*z^4+36125194342071594888*z^5

theorem Middle.midL10_pos (a : Middle z) : 0 < midL10 z := by
  unfold midL10
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL11 (z : ℝ) :=
  1883053578810612945600+5934117028045467662400*z+13842033615635341161600*z^2+7815091716578990313600*z^3+791963805254170680000*z^4+21547817207347003200*z^5

theorem Middle.midL11_pos (a : Middle z) : 0 < midL11 z := by
  unfold midL11
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL12 (z : ℝ) :=
  (21621466543055019891805440000-21459471065362712387750400000*z-175016424176149073893456896000*z^2-303809751529786730566844928000*z^3-155095886734113532897992960000*z^4-9599676132481597772448768000*z^5)/1000000

theorem Middle.midL12_pos (a : Middle z) : 0 < midL12 z := by
  unfold midL12
  linarith only [a.power_hi 1,a.power_hi 2,a.power_hi 3,a.power_hi 4,a.power_hi 5]

def midL13 (z : ℝ) :=
  -38334068940722579046000+157606115009704882308000*z+42442336535212732428000*z^2+190352779247483477928000*z^3+115610184548760748842000*z^4+7332302008866421764000*z^5

theorem Middle.midL13_pos (a : Middle z) : 0 < midL13 z := by
  unfold midL13
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL14 (z : ℝ) :=
  2285794617406558086600+8826455169043442310600*z+15227976172669020363600*z^2+8158483997649512182800*z^3+943049984922146932200*z^4+31058023082178364200*z^5

theorem Middle.midL14_pos (a : Middle z) : 0 < midL14 z := by
  unfold midL14
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL15 (z : ℝ) :=
  1843065402218148168000+2870604832567367448000*z+2400561547937910576000*z^2+1164709271024984880000*z^3+137378752956864072000*z^4+4675071208239288000*z^5

theorem Middle.midL15_pos (a : Middle z) : 0 < midL15 z := by
  unfold midL15
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL16 (z : ℝ) :=
  36957780544189119682500+114967064601166490406000*z-889764420029218749873000*z^2-248814895671659007702000*z^3+10511472267509761210500*z^4+1504862076379485204000*z^5

theorem Middle.midL16_pos (a : Middle z) : 0 < midL16 z := by
  unfold midL16
  linarith only [a.power_lo 1,a.power_hi 2,a.power_hi 3,a.power_lo 4,a.power_lo 5]


end FormalResearch.Quantum.Renyi.Lower.Six
