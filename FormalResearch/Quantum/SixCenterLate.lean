import FormalResearch.Quantum.SixCenterMiddle

/-!
# Exact multipliers for the midpoint certificate, block 3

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

def midL17 (z : ℝ) :=
  229002081483487344597+629182904293746733041*z+545909571785850343614*z^2+238307103232919526222*z^3+29428300040632628301*z^4+1066894438051671777*z^5

theorem Middle.midL17_pos (a : Middle z) : 0 < midL17 z := by
  unfold midL17
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL18 (z : ℝ) :=
  32457919819590880528500-25789874115909446271000*z-205236858941589239685000*z^2-8993594644891202880000*z^3+46522026423356535400500*z^4+3293955211660936155000*z^5

theorem Middle.midL18_pos (a : Middle z) : 0 < midL18 z := by
  unfold midL18
  linarith only [a.power_hi 1,a.power_hi 2,a.power_hi 3,a.power_lo 4,a.power_lo 5]

def midL19 (z : ℝ) :=
  431010989451023663232+2096527881042081502848*z+3701057112488416477824*z^2+2120860426552252769664*z^3+247398532894318622976*z^4+8145521139569476608*z^5

theorem Middle.midL19_pos (a : Middle z) : 0 < midL19 z := by
  unfold midL19
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL20 (z : ℝ) :=
  13893082822705339227+80998545014500656015*z+258254708265253137762*z^2+150868359587905168434*z^3+13650929022708201699*z^4+301180755955382175*z^5

theorem Middle.midL20_pos (a : Middle z) : 0 < midL20 z := by
  unfold midL20
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL21 (z : ℝ) :=
  -2302656512832613815075+484010993458435406625*z+23598397220536486970550*z^2+43094613233780523089550*z^3+21970624001947373191725*z^4+1357258402615147916625*z^5

theorem Middle.midL21_pos (a : Middle z) : 0 < midL21 z := by
  unfold midL21
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL22 (z : ℝ) :=
  -330514703587410822000+539077361403264804000*z+3409063038246003408000*z^2+5657355410684068980000*z^3+2884122810644577030000*z^4+178362622338286968000*z^5

theorem Middle.midL22_pos (a : Middle z) : 0 < midL22 z := by
  unfold midL22
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]

def midL23 (z : ℝ) :=
  99391569263961732582+1223061597126230185116*z+1060335983189515772814*z^2+84403825056921127482*z^3-21051404312358695964*z^4-1564764095065117518*z^5

theorem Middle.midL23_pos (a : Middle z) : 0 < midL23 z := by
  unfold midL23
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_hi 4,a.power_hi 5]

def midL24 (z : ℝ) :=
  2826762902675011675200-5702501929754501772150*z-16074892459218435083850*z^2-10001074612613024723550*z^3-1200013368907368721350*z^4-40391270139373819500*z^5

theorem Middle.midL24_pos (a : Middle z) : 0 < midL24 z := by
  unfold midL24
  linarith only [a.power_hi 1,a.power_hi 2,a.power_hi 3,a.power_hi 4,a.power_hi 5]

def midL25 (z : ℝ) :=
  1808075026134967827+16113901917701095848*z+16275703040397934002*z^2+5955579612629358792*z^3+521306622496647459*z^4+12456323272709544*z^5

theorem Middle.midL25_pos (a : Middle z) : 0 < midL25 z := by
  unfold midL25
  linarith only [a.power_lo 1,a.power_lo 2,a.power_lo 3,a.power_lo 4,a.power_lo 5]


end FormalResearch.Quantum.Renyi.Lower.Six
