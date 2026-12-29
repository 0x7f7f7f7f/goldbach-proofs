import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.Signed
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EightBridge
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EicConjugate

noncomputable section
namespace Shift.Eight
open EIC Matrix
abbrev J := ECO.Slot 8 120

variable {F : Type} [Field F] {a : Fin 120 → L}

def twist : Op F where
  toFun v := (-v.1,fun b => v.2 ⟨-b.val,rt_neg b.property⟩)
  map_add' _ _ := Prod.ext (neg_add _ _) rfl
  map_smul' z _ := Prod.ext (smul_neg z _).symm rfl

theorem twist_twist (v : Space F) : twist (twist v) = v := by
  apply Prod.ext
  · exact neg_neg _
  · funext b
    exact congrArg v.2 (Subtype.ext (neg_neg b.val))

theorem twist_coord (v : Space F) (b : L) : coord (twist v) b = coord v (-b) := by
  by_cases h : Rt b
  · rw [coord_rt _ h,coord_rt _ (rt_neg h)]
    rfl
  · rw [coord_not _ h,coord_not _ (fun h' => h (by simpa using rt_neg h'))]

theorem twist_rv (F : Type) [Field F] (a : L) : twist (rv F a) = rv F (-a) := by
  apply space_ext
  · intro i
    change -(0 : F) = 0
    exact neg_zero
  · intro b hb
    rw [twist_coord,coord_rv F _ (rt_neg hb),coord_rv F _ hb]
    simp only [neg_eq_iff_eq_neg]

theorem twist_root (v : Space F) (a : L) :
    twist (rootOp F a v) = rootOp F (-a) (twist v) := by
  apply space_ext
  · intro i
    change -(-(coord v (-a) * (a i : F))) = -(coord (twist v) (- -a) * ((-a) i : F))
    rw [neg_neg,neg_neg,twist_coord,Pi.neg_apply,Int.cast_neg,mul_neg,neg_neg]
  · intro b hb
    have hc : (twist v).1 = -v.1 := rfl
    have hq : charge (-a) (-v.1) = charge a v.1 := by
      simp [charge,ip_neg_left]
    rw [twist_coord,coord_rootOp _ _ (rt_neg hb),coord_rootOp _ _ hb,hc,hq,
      twist_coord,sign_neg_left,show -b - a = -(b - -a) by abel,
      sign_neg_right]
    simp only [neg_eq_iff_eq_neg]

theorem twist_x (v : Space F) (a : L) (t : F) :
    twist (x a t v) = x (-a) t (twist v) := by
  rw [x_apply,x_apply,map_add,map_add,map_smul,map_smul,map_smul,twist_root,
    twist_rv,neg_neg,twist_coord]

theorem divEight (ha : ECO.Good 5 a) : DivNeg 5 a := by
  intro i q
  have hu : ECO.B 5 (a i) (a i) = 1 := by
    rw [ECO.B_eight]
    exact ECO.rt_eight ha i
  simp [ECO.len_eight,hu,add_comm]

theorem root_slot (ha : ECO.Good 5 a) {b : L} (hb : Rt b) :
    ∃ j : Bool × Fin 120, ECO.root a (.inr j) = b := by
  rcases (ECO.isRoot_eight ha b).mpr hb with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact ⟨(true,i),hi⟩
  · exact ⟨(false,i),by rw [ECO.root_neg,hi,neg_neg]⟩

def flipVec (v : J → F) (j : J) := eps F j * v (flip j)

theorem bridge_flip (ha : ECO.Good 5 a) (v : J → F) :
    ECO.eightBridge ha F (flipVec v) = twist (ECO.eightBridge ha F v) := by
  apply space_ext
  · intro i
    change -1 * v (.inl i) = -v (.inl i)
    rw [neg_one_mul]
  · intro b hb
    obtain ⟨j,rfl⟩ := root_slot ha hb
    rw [ECO.eightBridge_coord,twist_coord,← root_sw,ECO.eightBridge_coord]
    exact one_mul _

theorem neg_vec (ha : ECO.Good 5 a) (i : Fin 120) (t : F) (v : J → F) :
    flipVec ((signed a 5 (false,i,t)).mulVec v) =
      (ECO.step a 5 i t).mulVec (flipVec v) := by
  funext l
  rw [flipVec,mulVec,dotProduct,← Equiv.sum_comp (flip (r:=8) (n:=120)),
    Finset.mul_sum,mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [signed_neg (divEight ha) ha,flipVec]
  cases l <;> simp only [eps,Sum.elim_inr,Sum.elim_inl] <;> ring

theorem neg_bridge (ha : ECO.Good 5 a) (i : Fin 120) (t : F) (v : J → F) :
    ECO.eightBridge ha F ((signed a 5 (false,i,t)).mulVec v) =
      x (-a i) t (ECO.eightBridge ha F v) := by
  rw [← twist_twist (ECO.eightBridge ha F ((signed a 5 (false,i,t)).mulVec v)),
    ← bridge_flip,neg_vec ha,ECO.eightBridge_step,bridge_flip,twist_x,twist_twist]

end Shift.Eight
