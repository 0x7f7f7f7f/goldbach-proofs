import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.SevenDefs
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.GMatrix

/-!
Reading the given root matrices in the seven dimensional model.
The bit masks are the verified positive-root coefficients from
ExceptionalCoadjointOrbit. A column has at most one entry, except for the two
Cartan rows in an opposite-root column.
-/
noncomputable section
namespace Shift.Seven
open ECO Matrix

def slot : Fin 14 → GIdx :=
  ![.inl 0,.inl 1,.inr (false,0),.inr (false,1),.inr (false,2),.inr (false,3),
    .inr (false,4),.inr (false,5),.inr (true,0),.inr (true,1),.inr (true,2),
    .inr (true,3),.inr (true,4),.inr (true,5)]

def code : Fin 14 ≃ GIdx :=
  ⟨slot,gIndex,by change ∀ i, gIndex (slot i) = i; decide +kernel,
    by change ∀ i, slot (gIndex i) = i; decide +kernel⟩

theorem idx_slot (i : Fin 14) : gIndex (slot i) = i := code.left_inv i

variable {F : Type} [Field F]
def read (y : GIdx → F) (i : Fin 14) := y (slot i)

private def extract (y : Fin 14 → F) : ℕ → F
  | 1 => y 0
  | 2 => y 1
  | 3 => y 0 + y 1
  | 4 => y 2
  | 8 => y 3
  | 16 => y 4
  | 32 => y 5
  | 64 => y 6
  | 128 => y 7
  | 256 => y 8
  | 512 => y 9
  | 1024 => y 10
  | 2048 => y 11
  | 4096 => y 12
  | 8192 => y 13
  | _ => 0

private theorem masks :
    ∀ (i : Fin 6) (d : Fin 4) (j : Fin 14),
      let m := gMasks i d j
      m = 0 ∨ m = 3 ∨ ∃ l : Fin 14, m = 2^l.val := by
  decide +kernel

private theorem extract_eq (y : Fin 14 → F) (m : ℕ)
    (hm : m = 0 ∨ m = 3 ∨ ∃ l : Fin 14, m = 2^l.val) :
    ∑ l : Fin 14, y l * (if m.testBit l.val then (1:F) else 0) = extract y m := by
  rcases hm with rfl | rfl | ⟨j,rfl⟩
  · simp [extract]
  · have h : ∀ l : Fin 14, (3:ℕ).testBit l.val = true ↔ l = 0 ∨ l = 1 := by decide +kernel
    have hl (l : Fin 14) :
        y l * (if (3:ℕ).testBit l.val then (1:F) else 0) =
          (if l = 0 then y l else 0) + (if l = 1 then y l else 0) := by
      rw [if_congr (h l) rfl rfl]
      split_ifs <;> simp_all
    simp only [hl,Finset.sum_add_distrib]
    simp [extract]
  · have h : ∀ j l : Fin 14, (2^j.val : ℕ).testBit l.val = true ↔ l = j := by decide +kernel
    simp only [h,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    fin_cases j <;> rfl

theorem read_mask (y : GIdx → F) (i : Fin 6) (d : Fin 4) (j : Fin 14) :
    vecMul y (gCoeff F i d) (slot j) = extract (read y) (gMasks i d j) := by
  rw [vecMul,dotProduct,← Equiv.sum_comp code]
  change ∑ l : Fin 14, y (slot l) * gCoeff F i d (slot l) (slot j) = _
  simp only [gCoeff,gMaskMat,Matrix.of_apply,idx_slot]
  exact extract_eq (read y) _ (masks i d j)

private def raw (i : Fin 6) (t : F) (y : Fin 14 → F) (j : Fin 14) :=
  y j + t * extract y (gMasks i 1 j) + t^2 * extract y (gMasks i 2 j) +
    t^3 * extract y (gMasks i 3 j)

set_option maxHeartbeats 3000000 in
private theorem raw_eq (i : Fin 6) (t : F) (y : Fin 14 → F) :
    raw i t y = co i t y := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [raw,gMasks,extract,co] <;> ring

theorem read_step [CharP F 2] (y : GIdx → F) (i : Fin 6) (t : F)
    (hmask : step gList 2 i t = (1 : Matrix GIdx GIdx F) + t • gCoeff F i 1 +
      t^2 • gCoeff F i 2 + t^3 • gCoeff F i 3) :
    read (vecMul y (step gList 2 i t)) = co i t (read y) := by
  rw [hmask,← raw_eq]
  funext j
  unfold read
  simp only [vecMul_add,vecMul_one,vecMul_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    read_mask]
  rfl

end Shift.Seven
