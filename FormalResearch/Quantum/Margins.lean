import FormalResearch.Quantum.Spectral
import FormalResearch.Quantum.TableT
import FormalResearch.Quantum.TableD
import FormalResearch.Quantum.TableH
import FormalResearch.Quantum.TableG
import FormalResearch.Quantum.TableR
import FormalResearch.Quantum.TableP
import FormalResearch.Quantum.TableS

/-! Seven exact complex positive-definiteness certificates.
The next stage identifies D, G, P and the tensor square entry by entry. -/

noncomputable section
namespace FormalResearch.Quantum.Data23

open Matrix FormalResearch.Quantum.Packed
open scoped MatrixOrder ComplexOrder

theorem marginT : (table 6 aT - ((1:ℕ):ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)).PosDef :=
  checked_posdef checkedT (by decide) (by decide)

theorem psdT : (table 6 aT).PosSemidef :=
  checked_psd checkedT (by decide) (by decide)

theorem marginD : (table 6 aD - ((1:ℕ):ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)).PosDef :=
  checked_posdef checkedD (by decide) (by decide)

theorem psdD : (table 6 aD).PosSemidef :=
  checked_psd checkedD (by decide) (by decide)

theorem marginH : (table 36 aH - ((16:ℕ):ℂ) • (1 : Matrix (Fin 36) (Fin 36) ℂ)).PosDef :=
  checked_posdef checkedH (by decide) (by decide)

theorem psdH : (table 36 aH).PosSemidef :=
  checked_psd checkedH (by decide) (by decide)

theorem marginG : (table 36 aG - ((16:ℕ):ℂ) • (1 : Matrix (Fin 36) (Fin 36) ℂ)).PosDef :=
  checked_posdef checkedG (by decide) (by decide)

theorem psdG : (table 36 aG).PosSemidef :=
  checked_psd checkedG (by decide) (by decide)

theorem marginR : (table 90 aR - ((8:ℕ):ℂ) • (1 : Matrix (Fin 90) (Fin 90) ℂ)).PosDef :=
  checked_posdef checkedR (by decide) (by decide)

theorem psdR : (table 90 aR).PosSemidef :=
  checked_psd checkedR (by decide) (by decide)

theorem marginP : (table 90 aP - ((8:ℕ):ℂ) • (1 : Matrix (Fin 90) (Fin 90) ℂ)).PosDef :=
  checked_posdef checkedP (by decide) (by decide)

theorem psdP : (table 90 aP).PosSemidef :=
  checked_psd checkedP (by decide) (by decide)

theorem marginS : (table 144 aS - ((8:ℕ):ℂ) • (1 : Matrix (Fin 144) (Fin 144) ℂ)).PosDef :=
  checked_posdef checkedS (by decide) (by decide)

theorem psdS : (table 144 aS).PosSemidef :=
  checked_psd checkedS (by decide) (by decide)

end FormalResearch.Quantum.Data23
