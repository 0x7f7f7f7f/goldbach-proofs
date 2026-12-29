import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.Signed
import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.SevenRead
import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.SevenMove
import Conjectures.LanglandsBridges.AffineOppositionShiftObstruction.Seven

noncomputable section
namespace Shift.Seven
open ECO Matrix
variable {F : Type} [Field F] [CharP F 2] {a : Fin 6 → Vec 2}

def coord (ha : Good 2 a) (y : GIdx → F) :=
  read (fun j => y (gSlot ha j))

omit [CharP F 2] [Field F] in
theorem coord_opp (ha : Good 2 a) (y : GIdx → F) :
    coord ha (fun j => y (flip j)) = opp (coord ha y) := by
  funext j
  fin_cases j <;> rfl

theorem divG (ha : Good 2 a) : DivNeg 2 a := by
  have h : DivNeg 2 gList := by
    unfold DivNeg
    simp only [g_B]
    decide +kernel
  intro i q
  obtain ⟨i,rfl⟩ := (gEquiv ha).surjective i
  rw [gEquiv_eq ha i]
  exact h i q

theorem plus (ha : Good 2 a) (y : GIdx → F) (i : Fin 6) (t : F)
    (mask : ∀ (i : Fin 6) (t : F), step gList 2 i t =
      (1 : Matrix GIdx GIdx F) + t • gCoeff F i 1 + t^2 • gCoeff F i 2 + t^3 • gCoeff F i 3) :
    Link (coord ha y) (coord ha (vecMul y (step a 2 i t))) := by
  obtain ⟨i,rfl⟩ := (gEquiv ha).surjective i
  have h (j : GIdx) : vecMul y (step a 2 (gEquiv ha i) t) (gSlot ha j) =
      vecMul (fun l => y (gSlot ha l)) (step gList 2 i t) j := by
    rw [vecMul,dotProduct,← Equiv.sum_comp (gSlot ha)]
    simp only [g_step,vecMul,dotProduct]
  unfold coord
  simp_rw [h]
  rw [read_step _ i t (mask i t)]
  exact Link.co _ _ _

theorem minus (ha : Good 2 a) (y : GIdx → F) (i : Fin 6) (t : F)
    (mask : ∀ (i : Fin 6) (t : F), step gList 2 i t =
      (1 : Matrix GIdx GIdx F) + t • gCoeff F i 1 + t^2 • gCoeff F i 2 + t^3 • gCoeff F i 3) :
    Link (coord ha y) (coord ha (vecMul y (signed a 2 (false,i,t)))) := by
  let z := vecMul y (signed a 2 (false,i,t))
  have h : (fun j => z (flip j)) = vecMul (fun l => y (flip l)) (step a 2 i t) := by
    have he : ∀ j : GIdx, eps F j = 1 := by
      intro j
      cases j <;> simp [eps,CharTwo.neg_eq]
    funext j
    unfold z
    rw [vecMul,dotProduct,← Equiv.sum_comp (flip (r:=2) (n:=6))]
    simp only [signed_neg (divG ha) ha,he,mul_one,one_mul,vecMul,dotProduct]
  have h' := plus ha (fun l => y (flip l)) i t mask
  rw [← h,coord_opp,coord_opp] at h'
  have ho := Link.opp (coord ha z)
  exact ((Link.opp _).trans h').trans ⟨ho.2,ho.1⟩

theorem words (ha : Good 2 a) (y : GIdx → F) (g : List (Bool × Fin 6 × F))
    (mask : ∀ (i : Fin 6) (t : F), step gList 2 i t =
      (1 : Matrix GIdx GIdx F) + t • gCoeff F i 1 + t^2 • gCoeff F i 2 + t^3 • gCoeff F i 3) :
    Link (coord ha y) (coord ha (vecMul y (g.map (signed a 2)).prod)) := by
  induction g generalizing y with
  | nil => simpa using (Link.refl (coord ha y))
  | cons d g ih =>
    rw [List.map_cons,List.prod_cons,← vecMul_vecMul]
    apply Link.trans _ (ih _)
    rcases d with ⟨_ | _,i,t⟩
    · exact minus ha y i t mask
    · exact plus ha y i t mask

theorem height_eq (ha : Good 2 a) :
    (fun i => ht (root a (gSlot ha (slot i)))) = rh := by
  simp only [g_root ha]
  funext i
  revert i
  decide +kernel

theorem no_shift {k : Type} [Field k] [CharP (K k) 2] (ha : Good 2 a)
    (y : GIdx → K k) (hy : Generic 6 1 (fun j => ht (root a j)) y)
    (g : List (Bool × Fin 6 × K k)) (d : ℤ) (hd : d % 6 = 5)
    (hz : Generic 6 d (fun j => ht (root a j)) (vecMul y (g.map (signed a 2)).prod))
    (mask : ∀ (i : Fin 6) (t : K k), step gList 2 i t =
      (1 : Matrix GIdx GIdx (K k)) + t • gCoeff (K k) i 1 +
      t^2 • gCoeff (K k) i 2 + t^3 • gCoeff (K k) i 3) :
    False := by
  have hy' := hy.reindex (fun i => gSlot ha (slot i))
  have hz' := hz.reindex (fun i => gSlot ha (slot i))
  rw [height_eq ha] at hy' hz'
  exact obstruction (by decide) hd hy' hz' (words ha y g mask)

end Shift.Seven
