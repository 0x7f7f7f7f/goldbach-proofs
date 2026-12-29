import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Common
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Data
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Basic

noncomputable section
open scoped Classical
namespace ECO

def gList : Fin 6 → Vec 2 := ![![1,0],![0,1],![1,1],![2,1],![3,1],![3,2]]

def gRoot (v : Vec 2) : Bool :=
  let x := v 0
  let y := v 1
  let q := x * x - 3 * x * y + 3 * y * y
  decide (q = 1 ∨ q = 3)

theorem g_B (x y : Vec 2) :
    B 2 x y = x 0 * y 0 + 3 * x 1 * y 1 - 3 * x 0 * y 1 := by
  norm_num [B, Fin.sum_univ_two, len, edge]

private theorem g_norm (v : Vec 2) :
    B 2 v v = v 0 * v 0 - 3 * v 0 * v 1 + 3 * v 1 * v 1 := by
  rw [g_B]
  ring

private theorem g_bounds (v : Vec 2) (hb : B 2 v v ≤ 3) :
    v 0 < 4 ∧ v 1 < 3 := by
  rw [g_norm] at hb
  constructor
  · by_contra! h
    nlinarith [sq_nonneg (v 0 - 2 * v 1)]
  · by_contra! h
    nlinarith [sq_nonneg (2 * v 0 - 3 * v 1)]

private theorem g_box :
    ∀ i : Fin 4, ∀ j : Fin 3,
      let v : Vec 2 := ![(i.val : ℤ), (j.val : ℤ)]
      B 2 v v = 1 ∨ B 2 v v = 3 → ∃ k, gList k = v := by
  simp only [g_norm]
  decide +kernel

theorem g_good : Good 2 gList := by
  constructor
  · unfold Function.Injective
    decide +kernel
  intro v
  constructor
  · rintro ⟨i, rfl⟩
    rw [g_norm]
    revert i
    decide +kernel
  · rintro ⟨hv, hb⟩
    obtain ⟨hx, hy⟩ := g_bounds v (by omega)
    have h₀ := hv 0
    have h₁ := hv 1
    let i : Fin 4 := ⟨(v 0).toNat, by omega⟩
    let j : Fin 3 := ⟨(v 1).toNat, by omega⟩
    have he : v = ![(i.val : ℤ), (j.val : ℤ)] := by
      funext l
      fin_cases l
      · exact (Int.toNat_of_nonneg h₀).symm
      · exact (Int.toNat_of_nonneg h₁).symm
    rw [he] at hb ⊢
    exact g_box i j (hb.imp_right And.right)

variable {a : Fin 6 → Vec 2}

private theorem g_preimage (ha : Good 2 a) (i : Fin 6) : ∃ j, a j = gList i :=
  (ha.2 _).mpr ((g_good.2 _).mp ⟨i, rfl⟩)

def gEquiv (ha : Good 2 a) : Fin 6 ≃ Fin 6 :=
  Equiv.ofBijective (fun i => (g_preimage ha i).choose) (by
    apply Finite.injective_iff_bijective.mp
    intro i j hij
    apply g_good.1
    exact (g_preimage ha i).choose_spec.symm.trans
      ((congrArg a hij).trans (g_preimage ha j).choose_spec))

theorem gEquiv_eq (ha : Good 2 a) (i : Fin 6) : a (gEquiv ha i) = gList i :=
  (g_preimage ha i).choose_spec

def gSlot (ha : Good 2 a) : Slot 2 6 ≃ Slot 2 6 :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (gEquiv ha))

private theorem g_nonneg_or_nonpos (v : Vec 2) (hb : B 2 v v ≤ 3) :
    (∀ i, 0 ≤ v i) ∨ (∀ i, 0 ≤ (-v) i) := by
  rw [g_norm] at hb
  have hd : (0 ≤ v 0 ∧ 0 ≤ v 1) ∨ (v 0 ≤ 0 ∧ v 1 ≤ 0) := by
    by_contra! hn
    have hcases : (1 ≤ v 0 ∧ v 1 ≤ -1) ∨ (v 0 ≤ -1 ∧ 1 ≤ v 1) := by omega
    rcases hcases with ⟨h, k⟩ | ⟨h, k⟩ <;> nlinarith
  rcases hd with ⟨h, k⟩ | ⟨h, k⟩
  · left
    intro i
    fin_cases i
    · exact h
    · exact k
  · right
    intro i
    rw [Pi.neg_apply, neg_nonneg]
    fin_cases i
    · exact h
    · exact k

theorem g_root_iff (ha : Good 2 a) (v : Vec 2) : isRoot a v ↔ gRoot v = true := by
  have hnorm : B 2 (-v) (-v) = B 2 v v := by
    rw [g_norm, g_norm, Pi.neg_apply, Pi.neg_apply]
    ring
  have htest : gRoot v = true ↔ B 2 v v = 1 ∨ B 2 v v = 3 := by
    rw [g_norm]
    exact decide_eq_true_iff
  rw [htest, isRoot, ha.2, ha.2, hnorm]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h.imp_right And.right
  · intro h
    have he : B 2 v v = 1 ∨ 2 = 2 ∧ B 2 v v = 3 := h.imp_right (fun t => ⟨rfl, t⟩)
    exact (g_nonneg_or_nonpos v (by omega)).imp (fun hn => ⟨hn, he⟩) (fun hn => ⟨hn, he⟩)

theorem g_wt (ha : Good 2 a) (i : Fin 6) : wt a (gEquiv ha i) = wt gList i := by
  rw [wt, gEquiv_eq ha, wt]

theorem g_wt_lt (ha : Good 2 a) (i : Fin 6) : wt a i < 6 := by
  obtain ⟨j, rfl⟩ := (gEquiv ha).surjective i
  rw [g_wt]
  revert j
  decide +kernel

theorem g_root (ha : Good 2 a) (j : Slot 2 6) : root a (gSlot ha j) = root gList j := by
  rcases j with q | ⟨s, i⟩
  · rfl
  · change (if s then a (gEquiv ha i) else -a (gEquiv ha i)) =
      (if s then gList i else -gList i)
    rw [gEquiv_eq ha]

theorem g_ow (ha : Good 2 a) (j : Slot 2 6) : ow a (gSlot ha j) = ow gList j := by
  rw [ow, g_root, ow]

theorem g_xi (ha : Good 2 a) (S : Type) [CommRing S] (j : Slot 2 6) :
    xi a S (gSlot ha j) = xi gList S j := by
  rw [xi, g_root, xi]

private theorem g_isRoot (ha : Good 2 a) : isRoot a = isRoot gList := by
  funext v
  exact propext ((g_root_iff ha v).trans (g_root_iff g_good v).symm)

theorem g_gen (ha : Good 2 a) (S : Type) [CommRing S] (i : Fin 6) (l j : Slot 2 6) :
    gen a S 2 (gEquiv ha i) (gSlot ha l) (gSlot ha j) = gen gList S 2 i l j := by
  simp only [gen, Matrix.of_apply, g_root ha, gEquiv_eq ha, g_isRoot ha]
  cases j <;> cases l <;> rfl

theorem g_step (ha : Good 2 a) {S : Type} [CommRing S] (i : Fin 6) (t : S) (l j : Slot 2 6) :
    step a 2 (gEquiv ha i) t (gSlot ha l) (gSlot ha j) = step gList 2 i t l j := by
  simp only [step, Matrix.of_apply, g_root ha, gEquiv_eq ha, g_isRoot ha, Equiv.apply_eq_iff_eq]
  cases j <;> cases l <;> rfl

theorem g_br (ha : Good 2 a) (i j l : Fin 6) :
    br a 2 (gEquiv ha i) (gEquiv ha j) (gEquiv ha l) = br gList 2 i j l := by
  simp only [br, gEquiv_eq ha, g_isRoot ha]

theorem g_tangent (ha : Good 2 a) (S : Type) [CommRing S] (i : Fin 6) (j : Slot 2 6) :
    tangent a S 2 (gEquiv ha i) (gSlot ha j) = tangent gList S 2 i j := by
  rw [tangent, tangent, ← Equiv.sum_comp (gSlot ha)]
  simp only [g_xi, g_gen]

end ECO
