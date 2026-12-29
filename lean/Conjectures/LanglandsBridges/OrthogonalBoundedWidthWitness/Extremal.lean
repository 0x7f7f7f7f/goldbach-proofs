import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Conjectures.LanglandsBridges.OrthogonalBoundedWidthWitness.Tensor

/- 固定次数后，在等变前后复合可以检测的行列分块中，先取格数最少者，再使行标之和最小。由此得到交换递推和收缩消失。 -/

-- 行标成本和分拆。
section
namespace OW
open Finset

variable {r M : ℕ} {A : Type} [Fintype A]

def rowCost (a : A → Fin r) : ℕ := ∑ x, (a x).val

theorem rowCost_update [DecidableEq A] (a : A → Fin r) (x : A) (i : Fin r) (hi : i < a x) :
    rowCost (Function.update a x i) < rowCost a := by
  have hs : (∑ y ∈ univ.erase x, (Function.update a x i y).val) =
      ∑ y ∈ univ.erase x, (a y).val := by
    refine sum_congr rfl ?_
    intro y hy
    rw [Function.update_of_ne (mem_erase.mp hy).1]
  unfold rowCost
  rw [← add_sum_erase _ (fun y => (Function.update a x i y).val) (mem_univ x),
    ← add_sum_erase _ (fun y => (a y).val) (mem_univ x), hs, Function.update_self]
  exact Nat.add_lt_add_right hi _

lemma rowCost_formula (a : A → Fin r) (l : Fin r → ℕ) (e : A ≃ Box l)
    (he : ∀ x, (e x).1 = a x) (p : Fin r → Fin r) :
    rowCost (p ∘ a) = ∑ i, l i * (p i).val := by
  calc
    _ = ∑ x : Box l, (p x.1).val := by
      rw [← e.sum_comp (fun x => (p x.1).val)]
      simp only [he, rowCost, Function.comp_apply]
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp

lemma rowCost_sorted (l : Fin r → ℕ)
    (hmin : ∀ p : Equiv.Perm (Fin r), (∑ i, l i * i.val) ≤ ∑ i, l i * (p i).val) :
    Antitone l := by
  intro i j hij
  rcases hij.eq_or_lt with he | hlt
  · rw [he]
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hlt.ne', mem_univ _⟩
  have hs : (∑ k ∈ (univ.erase i).erase j, l k * ((Equiv.swap i j) k).val) =
      ∑ k ∈ (univ.erase i).erase j, l k * k.val := by
    refine sum_congr rfl ?_
    intro k hk
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
  have h := hmin (Equiv.swap i j)
  rw [← add_sum_erase _ (fun k => l k * k.val) (mem_univ i),
    ← add_sum_erase _ (fun k => l k * ((Equiv.swap i j) k).val) (mem_univ i),
    ← add_sum_erase _ (fun k => l k * k.val) hj,
    ← add_sum_erase _ (fun k => l k * ((Equiv.swap i j) k).val) hj,
    hs, Equiv.swap_apply_left, Equiv.swap_apply_right, ← add_assoc, ← add_assoc] at h
  have hp := Nat.le_of_add_le_add_right h
  by_contra! hbad
  have hip : (i.val : ℤ) < j.val := by exact_mod_cast (show i.val < j.val from hlt)
  have hlp : (l i : ℤ) < l j := by exact_mod_cast hbad
  have he : (l i : ℤ) * i.val + (l j : ℤ) * j.val ≤ (l i : ℤ) * j.val + (l j : ℤ) * i.val := by
    exact_mod_cast hp
  linarith [mul_pos (sub_pos.mpr hlp) (sub_pos.mpr hip)]

theorem row_shape [DecidableEq A] (a : A → Fin r) (b : A → ℕ) (hb : ∀ z, b z < M)
    (hne : ∀ x y, a x = a y → b x = b y → x = y)
    (hmin : ∀ p : Equiv.Perm (Fin r), rowCost a ≤ rowCost (p ∘ a)) :
    ∃ l : Fin r → ℕ, Antitone l ∧ (∀ i, l i ≤ M) ∧ ∃ e : A ≃ Box l, ∀ x, (e x).1 = a x := by
  let l : Fin r → ℕ := fun i => Fintype.card {x : A // a x = i}
  let e : A ≃ Box l := (Equiv.sigmaFiberEquiv a).symm.trans
    (Equiv.sigmaCongrRight (fun i => Fintype.equivFin {x : A // a x = i}))
  have he : ∀ x, (e x).1 = a x := fun _ => rfl
  refine ⟨l, rowCost_sorted l ?_, ?_, e, he⟩
  · intro p
    exact (rowCost_formula a l e he id).symm.trans_le ((hmin p).trans_eq (rowCost_formula a l e he p))
  · intro i
    let g : {x : A // a x = i} → Fin M := fun x => ⟨b x.val, hb _⟩
    have hg : Function.Injective g := by
      intro x y h
      exact Subtype.ext (hne _ _ (x.property.trans y.property.symm) (congrArg Fin.val h))
    exact (Fintype.card_le_of_injective g hg).trans_eq (Fintype.card_fin M)

end OW
end

-- 只改变位置名称时的相容性。
section
noncomputable section
open Equiv Finset
open scoped Classical
namespace OW

variable {A B J K : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem blocks_transport (e : A ≃ B) (a : A → J) (b : B → K)
    (h : ∀ x y, a x = a y ↔ b (e x) = b (e y)) (s : Perm A) :
    s ∈ blocks a ↔ e.permCongr s ∈ blocks b := by
  rw [mem_blocks, mem_blocks]
  constructor
  · intro hs y
    obtain ⟨x, rfl⟩ := e.surjective y
    simpa using (h (s x) x).mp (hs x)
  · intro hs x
    apply (h (s x) x).mpr
    simpa using hs (e x)

theorem permM_transport (E : Type) [Field E] (I : Type) [Fintype I] [DecidableEq I]
    (e : A ≃ B) (s : Perm A) :
    permM E I e * permM E I s = permM E I (e.permCongr s) * permM E I e := by
  rw [permM_comp, permM_comp]
  congr 1
  ext x
  simp

theorem rows_transport (E : Type) [Field E] (I : Type) [Fintype I] [DecidableEq I]
    (e : A ≃ B) (a : A → J) (b : B → K)
    (h : ∀ x y, a x = a y ↔ b (e x) = b (e y)) :
    permM E I e * rows E I a = rows E I b * permM E I e := by
  rw [rows, rows, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_equiv e.permCongr (blocks_transport e a b h) ?_
  intro s _
  exact permM_transport E I e s

theorem cols_transport (E : Type) [Field E] (I : Type) [Fintype I] [DecidableEq I]
    (e : A ≃ B) (a : A → J) (b : B → K)
    (h : ∀ x y, a x = a y ↔ b (e x) = b (e y)) :
    permM E I e * cols E I a = cols E I b * permM E I e := by
  rw [cols, cols, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_equiv e.permCongr (blocks_transport e a b h) ?_
  intro s _
  rw [Matrix.mul_smul, Matrix.smul_mul, permM_transport]
  simp only [sgn, Perm.sign_permCongr]

theorem rows_relabel (E : Type) [Field E] (I : Type) [Fintype I] [DecidableEq I]
    (a : A → J) (b : A → K) (h : ∀ x y, a x = a y ↔ b x = b y) :
    rows E I a = rows E I b := by
  simpa only [permM_refl, Matrix.one_mul, Matrix.mul_one] using
    rows_transport E I (Equiv.refl A) a b h

theorem cols_relabel (E : Type) [Field E] (I : Type) [Fintype I] [DecidableEq I]
    (a : A → J) (b : A → K) (h : ∀ x y, a x = a y ↔ b x = b y) :
    cols E I a = cols E I b := by
  simpa only [permM_refl, Matrix.one_mul, Matrix.mul_one] using
    cols_transport E I (Equiv.refl A) a b h

end OW
end
end

-- 按移动格的像分解行群。
section
namespace OW

variable {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}

theorem row_average (a : A → Fin r) (b : A) (i : Fin r) (hne : i ≠ a b) :
    ∃ k : ℕ, 0 < k ∧ ∀ (W : Type) [AddCommGroup W] (f : Equiv.Perm A → W),
      (∀ s t : Equiv.Perm A, (∀ x, a (t x) = a x) → f (s * t) = f s) →
      (∑ s ∈ Finset.univ.filter (fun s : Equiv.Perm A =>
        ∀ x, Function.update a b i (s x) = Function.update a b i x), f s) =
      k • (f 1 + ∑ z ∈ Finset.univ.filter (fun z => a z = i), f (Equiv.swap z b)) := by
  let d := Function.update a b i
  let U := Finset.univ.filter (fun x => a x = i)
  let S := Finset.univ.filter (fun s : Equiv.Perm A => ∀ x, d (s x) = d x)
  let K := S.filter (fun s => s b = b)
  have hb : d b = i := Function.update_self b i a
  have memU (z : A) : z ∈ insert b U ↔ d z = i := by
    by_cases hz : z = b
    · subst z
      simp [hb]
    · simp [U, d, hz]
  have memS (s : Equiv.Perm A) : s ∈ S ↔ ∀ x, d (s x) = d x := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have shift (z : A) (hz : z ∈ insert b U) (s : Equiv.Perm A) (hs : s ∈ S) :
      Equiv.swap z b * s ∈ S := by
    refine (memS _).mpr fun x => ?_
    rw [Equiv.Perm.mul_apply, ← (memS s).mp hs x]
    have hd := (memU _).mp hz
    by_cases h : s x = z
    · rw [h, Equiv.swap_apply_left, hb, hd]
    by_cases h' : s x = b
    · rw [h', Equiv.swap_apply_right, hb, hd]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  have fix (s : Equiv.Perm A) (hs : s ∈ K) : ∀ x, a (s x) = a x := by
    obtain ⟨hu, hv⟩ := Finset.mem_filter.mp hs
    intro x
    by_cases h : x = b
    · rw [h, hv]
    have h' : s x ≠ b := fun he => h (s.injective (he.trans hv.symm))
    simpa only [d, Function.update_of_ne h, Function.update_of_ne h'] using (memS s).mp hu x
  have hK : 1 ∈ K := Finset.mem_filter.mpr ⟨(memS 1).mpr fun _ => rfl, rfl⟩
  refine ⟨K.card, Finset.card_pos.mpr ⟨1,hK⟩, ?_⟩
  intro W _ f hf
  have hzS (s : Equiv.Perm A) (hs : s ∈ S) : s b ∈ insert b U :=
    (memU _).mpr (((memS _).mp hs b).trans hb)
  have hbn : b ∉ U := fun h => hne (Finset.mem_filter.mp h).2.symm
  calc
    ∑ s ∈ S, f s =
        ∑ x ∈ (insert b U) ×ˢ K, f (Equiv.swap x.1 b) := by
      apply Finset.sum_nbij' (fun s => (s b, Equiv.swap (s b) b * s))
        (fun x => Equiv.swap x.1 b * x.2)
      · intro s hs
        refine Finset.mem_product.mpr ⟨hzS s hs, Finset.mem_filter.mpr
          ⟨shift _ (hzS s hs) s hs, ?_⟩⟩
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      · rintro ⟨z, u⟩ h
        obtain ⟨hz, hu⟩ := Finset.mem_product.mp h
        exact shift z hz u (Finset.mem_filter.mp hu).1
      · intro s _
        exact Equiv.swap_mul_self_mul _ _ _
      · rintro ⟨z, u⟩ h
        have hfix : u b = b := (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2
        simp only [Equiv.Perm.mul_apply, hfix, Equiv.swap_apply_right, Equiv.swap_mul_self_mul]
      · intro s hs
        have hK' : Equiv.swap (s b) b * s ∈ K :=
          Finset.mem_filter.mpr ⟨shift _ (hzS s hs) s hs, by
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]⟩
        simpa only [Equiv.swap_mul_self_mul] using
          hf (Equiv.swap (s b) b) (Equiv.swap (s b) b * s) (fix _ hK')
    _ = K.card • (f 1 + ∑ z ∈ U, f (Equiv.swap z b)) := by
      rw [Finset.sum_product]
      simp only [Finset.sum_const, ← Finset.smul_sum, Finset.sum_insert hbn, Equiv.swap_self]
      exact (smul_add K.card _ _).symm

end OW
end

-- 交换递推的系数只依赖行标和置换。
section
namespace OW

variable {A : Type} [Fintype A] [DecidableEq A] {r : ℕ}

namespace RowSteps

def drift (a : A → Fin r) (p : Equiv.Perm A) : ℕ :=
  ∑ x, ((a (p x)).val - (a x).val)

omit [DecidableEq A] in
theorem descent (a : A → Fin r) (p : Equiv.Perm A) (h : ¬∀ x, a (p x) = a x) :
    ∃ b : A, a (p b) < a b ∧ ∀ z : A, a z = a (p b) → a (p b) ≤ a (p z) := by
  let D := Finset.univ.filter (fun x => a (p x) < a x)
  have hD : D.Nonempty := by
    by_contra hemp
    have hs (x : A) : a x ≤ a (p x) :=
      le_of_not_gt fun hh => hemp ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩⟩
    obtain ⟨x,hx⟩ := not_forall.mp h
    have hlt : (∑ z, (a z).val) < ∑ z, (a (p z)).val :=
      Finset.sum_lt_sum (fun y _ => (hs y)) ⟨x, Finset.mem_univ _, (hs x).lt_of_ne (Ne.symm hx)⟩
    exact hlt.ne (Equiv.sum_comp p (fun z => (a z).val)).symm
  obtain ⟨b, hb, hmin⟩ := D.exists_min_image (fun x => a (p x)) hD
  refine ⟨b, (Finset.mem_filter.mp hb).2, ?_⟩
  intro z hz
  by_contra! hlt
  exact hlt.not_ge (hmin z (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hlt.trans_eq hz.symm⟩))

theorem drift_swap (a : A → Fin r) (p : Equiv.Perm A) (z b : A)
    (hb : a (p b) < a b) (hz : a z = a (p b)) (hpz : a (p b) < a (p z)) :
    drift a (p * Equiv.swap z b) < drift a p := by
  have hz' : z ≠ b := fun h => hb.ne (hz.symm.trans (congrArg a h))
  let S := (Finset.univ.erase b).erase z
  have split (f : A → ℕ) : ∑ x, f x = f b + (f z + ∑ x ∈ S, f x) := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ b),
      ← Finset.add_sum_erase (Finset.univ.erase b) f
        (Finset.mem_erase.mpr ⟨hz', Finset.mem_univ z⟩)]
  have same : (∑ x ∈ S, ((a ((p * Equiv.swap z b) x)).val - (a x).val)) =
      ∑ x ∈ S, ((a (p x)).val - (a x).val) := by
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hxz, hxb⟩ := Finset.mem_erase.mp hx
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxz (Finset.mem_erase.mp hxb).1]
  unfold drift
  rw [split, split (fun x => (a (p x)).val - (a x).val), same]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  omega

def Universal (a : A → Fin r) (p : Equiv.Perm A) (c : ℚ) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℚ W] (f : Equiv.Perm A → W),
    (∀ (s t : Equiv.Perm A), (∀ x, a (s x) = a x) → f (s * t) = f t) →
    (∀ (t : Equiv.Perm A) (b : A) (i : Fin r), i < a b →
      f t + (∑ z ∈ Finset.univ.filter (fun z => a z = i), f (t * Equiv.swap z b)) = 0) →
    f p = c • f 1

theorem solve (a : A → Fin r) (p : Equiv.Perm A) : ∃ c : ℚ, Universal a p c := by
  classical
  induction p using (measure (drift a)).wf.induction with
  | h p ih =>
    by_cases h : ∀ x, a (p x) = a x
    · refine ⟨1, ?_⟩
      intro W _ _ f hinv _
      simpa only [mul_one, one_smul] using hinv p 1 h
    obtain ⟨b, hb, hm⟩ := descent a p h
    let i := a (p b)
    let S := Finset.univ.filter (fun z => a z = i)
    let K := S.filter (fun z => a (p z) = i)
    let L := S.filter (fun z => ¬a (p z) = i)
    have coeff (z : A) : ∃ c : ℚ, z ∈ L → Universal a (p * Equiv.swap z b) c := by
      by_cases hz : z ∈ L
      · obtain ⟨hzS, hp⟩ := Finset.mem_filter.mp hz
        have hzi := (Finset.mem_filter.mp hzS).2
        have hlt : a (p b) < a (p z) := (hm z hzi).lt_of_ne (Ne.symm hp)
        obtain ⟨c, hc⟩ := ih _ (drift_swap a p z b hb hzi hlt)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun hh => (hz hh).elim⟩
    let c := fun z => (coeff z).choose
    let n : ℚ := 1 + (K.card : ℚ)
    refine ⟨n⁻¹ * (-(∑ z ∈ L, c z)), ?_⟩
    intro W _ _ f hinv hrel
    have hfix : (∑ z ∈ K, f (p * Equiv.swap z b)) = (K.card : ℚ) • f p := by
      calc
        _ = ∑ _z ∈ K, f p := by
          refine Finset.sum_congr rfl fun z hz => ?_
          have he : a (p z) = a (p b) := (Finset.mem_filter.mp hz).2
          rw [Equiv.mul_swap_eq_swap_mul]
          refine hinv _ _ (fun x => ?_)
          by_cases hx : x = p z
          · rw [hx, Equiv.swap_apply_left, he]
          by_cases hx' : x = p b
          · rw [hx', Equiv.swap_apply_right, he]
          rw [Equiv.swap_apply_of_ne_of_ne hx hx']
        _ = _ := by rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
    have hdown : (∑ z ∈ L, f (p * Equiv.swap z b)) = (∑ z ∈ L, c z) • f 1 := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun z hz => (coeff z).choose_spec hz W f hinv hrel
    have hs : f p + (∑ z ∈ S, f (p * Equiv.swap z b)) = 0 := hrel p b i hb
    rw [← Finset.sum_filter_add_sum_filter_not S (fun z => a (p z) = i),
      hfix, hdown, ← add_assoc] at hs
    have hsolve : n • f p = (-(∑ z ∈ L, c z)) • f 1 := by
      rw [neg_smul, ← eq_neg_iff_add_eq_zero.mpr hs]
      simp only [n, add_smul, one_smul]
    have hn : n ≠ 0 := by
      have hcast : (((K.card + 1 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      simpa only [n, Nat.cast_add, Nat.cast_one, add_comm] using hcast
    rw [mul_smul, ← hsolve, inv_smul_smul₀ hn]

end RowSteps

theorem row_recursion (a : A → Fin r) (p : Equiv.Perm A) :
    ∃ c : ℚ, ∀ (W : Type) [AddCommGroup W] [Module ℚ W] (f : Equiv.Perm A → W),
      (∀ (s t : Equiv.Perm A), (∀ x, a (s x) = a x) → f (s * t) = f t) →
      (∀ (t : Equiv.Perm A) (b : A) (i : Fin r), i < a b →
        f t + (∑ z ∈ Finset.univ.filter (fun z => a z = i), f (t * Equiv.swap z b)) = 0) →
      f p = c • f 1 :=
  RowSteps.solve a p

end OW
end

-- 两格冲突消去与标准分拆的交换关系。
section
namespace OW

variable {A : Type} [Fintype A] [DecidableEq A] {J K : Type}

theorem swap_in_blocks {a : A → J} {x y : A} (h : a x = a y) :
    Equiv.swap x y ∈ blocks a := by
  rw [mem_blocks]
  intro z
  by_cases hx : z = x
  · rw [hx, Equiv.swap_apply_left, h]
  by_cases hy : z = y
  · rw [hy, Equiv.swap_apply_right, h]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem row_perm_clash (E : Type) [Field E] [CharZero E] (I : Type) [Fintype I] [DecidableEq I]
    (a : A → J) (b : A → K) (p : Equiv.Perm A)
    {x y : A} (h : x ≠ y) (ha : a (p x) = a (p y)) (hb : b x = b y) :
    rows E I a * permM E I p * cols E I b = 0 := by
  have hs : sgn E (Equiv.swap x y) = -1 := by simp [sgn, Equiv.Perm.sign_swap h]
  have hp : rows E I a * permM E I p * permM E I (Equiv.swap x y) =
      rows E I a * permM E I p := by
    rw [Matrix.mul_assoc, permM_prod, Equiv.mul_swap_eq_swap_mul,
      ← permM_prod, ← Matrix.mul_assoc, rows_permM (swap_in_blocks ha)]
  have hm : rows E I a * permM E I p * cols E I b =
      -(rows E I a * permM E I p * cols E I b) := by
    calc
      _ = rows E I a * permM E I p * permM E I (Equiv.swap x y) * cols E I b := by rw [hp]
      _ = _ := by
        rw [Matrix.mul_assoc, permM_cols (swap_in_blocks hb), hs, neg_one_smul, Matrix.mul_neg]
  ext i j
  have hv := congrArg (fun X => X i j) hm
  rw [Matrix.neg_apply] at hv
  have hz := eq_neg_iff_add_eq_zero.mp hv
  rw [← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

theorem row_clash (E : Type) [Field E] [CharZero E] (I : Type) [Fintype I] [DecidableEq I]
    (a : A → J) (b : A → K) {x y : A} (h : x ≠ y) (ha : a x = a y) (hb : b x = b y) :
    rows E I a * cols E I b = 0 := by
  simpa using row_perm_clash E I a b 1 h ha hb

theorem model_garnir (E : Type) [Field E] [CharZero E] (I : Type) [Fintype I] [DecidableEq I]
    {r : ℕ} (l : Fin r → ℕ) (hl : Antitone l) (z : Box l) (i : Fin r) (hi : i < z.1) :
    rows E I (Function.update (fun u : Box l => u.1) z i) * Y E I l = 0 := by
  let a := fun u : Box l => u.1
  let c := fun u : Box l => u.2.val
  let d := Function.update a z i
  change rows E I d * (rows E I a * cols E I c) = 0
  rw [← Matrix.mul_assoc]
  conv_lhs => arg 1; arg 2; unfold rows
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  let x := p.symm z
  have hpx : p x = z := p.apply_symm_apply z
  have hx : x.1 = z.1 := by
    have h := ((mem_blocks _ _).mp hp x).symm
    rw [hpx] at h
    exact h
  let y : Box l := ⟨i, ⟨x.2.val, x.2.isLt.trans_le (hl (hi.trans_eq hx.symm).le)⟩⟩
  have hy : (p y).1 = i := (mem_blocks _ _).mp hp y
  have hpy : p y ≠ z := fun he => hi.ne (hy.symm.trans (congrArg Sigma.fst he))
  have hxy : x ≠ y := fun he => hpy ((congrArg p he).symm.trans hpx)
  refine row_perm_clash E I d c p hxy ?_ rfl
  unfold d
  rw [hpx, Function.update_self, Function.update_of_ne hpy]
  exact hy.symm

end OW
end

-- 余下位置上的行列平均可提升到原位置集。
section
namespace OW

open Equiv Finset

variable {A U I J : Type} {E : Type} [Field E]

namespace CapSlots

def liftPerm (e : (U ⊕ Bool) ≃ A) (s : Perm U) : Perm A :=
  e.permCongr (Perm.sumCongr s (1 : Perm Bool))

theorem old (e : (U ⊕ Bool) ≃ A) (s : Perm U) (x : U) :
    liftPerm e s (e (.inl x)) = e (.inl (s x)) := by
  simp [liftPerm]

theorem newSlot (e : (U ⊕ Bool) ≃ A) (s : Perm U) (x : Bool) :
    liftPerm e s (e (.inr x)) = e (.inr x) := by
  simp [liftPerm]

theorem old_inv (e : (U ⊕ Bool) ≃ A) (s : Perm U) (x : U) :
    (liftPerm e s).symm (e (.inl x)) = e (.inl (s.symm x)) :=
  (liftPerm e s).symm_apply_eq.mpr (by rw [old, s.apply_symm_apply])

theorem new_inv (e : (U ⊕ Bool) ≃ A) (s : Perm U) (x : Bool) :
    (liftPerm e s).symm (e (.inr x)) = e (.inr x) :=
  (liftPerm e s).symm_apply_eq.mpr (newSlot e s x).symm

variable [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A]

theorem lift_sgn (E : Type) [Field E] (e : (U ⊕ Bool) ≃ A) (s : Perm U) :
    sgn E (liftPerm e s) = sgn E s := by
  simp [sgn, liftPerm]

theorem lift_blocks (e : (U ⊕ Bool) ≃ A) (a : A → J) {s : Perm U}
    (hs : s ∈ blocks (fun x : U => a (e (.inl x)))) : liftPerm e s ∈ blocks a := by
  rw [mem_blocks] at hs ⊢
  intro x
  obtain ⟨z, rfl⟩ := e.surjective x
  cases z with
  | inl u => rw [old]; exact hs u
  | inr y => rw [newSlot]

end CapSlots

variable [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

theorem cap_permM (H : Matrix I I E) (e : (U ⊕ Bool) ≃ A) (t : Perm A) :
    (plug H e).transpose * permM E I t = (plug H (e.trans t.symm)).transpose := by
  ext u v
  rw [mul_permM, Matrix.transpose_apply, Matrix.transpose_apply]
  rfl

theorem permM_cap (H : Matrix I I E) (e : (U ⊕ Bool) ≃ A) (s : Perm U) :
    permM E I s * (plug H e).transpose =
      (plug H e).transpose * permM E I (CapSlots.liftPerm e s) := by
  ext u v
  have h : (fun x : U => v (e (.inl x))) = u ∘ s ↔
      (fun x : U => v (e (.inl (s.symm x)))) = u := by
    constructor
    · intro hs
      funext x
      simpa only [Function.comp_apply, s.apply_symm_apply] using congrFun hs (s.symm x)
    · intro hs
      funext x
      simpa only [Function.comp_apply, s.symm_apply_apply] using congrFun hs (s x)
  rw [permM_mul, mul_permM, Matrix.transpose_apply, Matrix.transpose_apply]
  simp only [plug, Matrix.of_apply, Function.comp_apply, CapSlots.old_inv, CapSlots.new_inv, h]

theorem cap_rows (H : Matrix I I E) (e : (U ⊕ Bool) ≃ A) (a : A → J) :
    rows E I (fun x : U => a (e (.inl x))) * (plug H e).transpose * rows E I a =
      (blocks (fun x : U => a (e (.inl x)))).card • ((plug H e).transpose * rows E I a) := by
  let c := fun x : U => a (e (.inl x))
  change (∑ s ∈ blocks c, permM E I s) * (plug H e).transpose * rows E I a = _
  rw [Matrix.sum_mul, Matrix.sum_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [permM_cap, Matrix.mul_assoc, permM_rows (CapSlots.lift_blocks e a hs)]

theorem cap_cols (H : Matrix I I E) (e : (U ⊕ Bool) ≃ A) (a : A → J) :
    cols E I (fun x : U => a (e (.inl x))) * (plug H e).transpose * cols E I a =
      (blocks (fun x : U => a (e (.inl x)))).card • ((plug H e).transpose * cols E I a) := by
  let c := fun x : U => a (e (.inl x))
  change (∑ s ∈ blocks c, sgn E s • permM E I s) * (plug H e).transpose * cols E I a = _
  rw [Matrix.sum_mul, Matrix.sum_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Matrix.smul_mul, Matrix.smul_mul, permM_cap, Matrix.mul_assoc,
    permM_cols (CapSlots.lift_blocks e a hs), CapSlots.lift_sgn, Matrix.mul_smul,
    smul_smul, sgn_sq, one_smul]

end OW
end

-- 用较小的行列分块控制旧格收缩。
section
namespace OW

theorem cap_reduce {r M : ℕ} {E I A U W : Type} [Field E] [CharZero E] [Fintype I]
    [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U]
    [AddCommGroup W] [Module E W] (H : Matrix I I E) (e : U ⊕ Bool ≃ A)
    (a : A → Fin r) (b : A → ℕ) (hb : ∀ x, b x < M)
    (L : Mat E I U A →ₗ[E] W)
    (h : ∀ (a' : U → Fin r) (b' : U → ℕ), (∀ x, b' x < M) → ∀ (f : U ⊕ Bool ≃ A),
      L (rows E I a' * cols E I b' * ((plug H f).transpose * cols E I b)) = 0) :
    L ((plug H e).transpose * (rows E I a * cols E I b)) = 0 := by
  have cancel (n : ℕ) (hn : 0 < n) (X : Mat E I U A)
      (hz : L (n • X) = 0) : L X = 0 := by
    have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [← Nat.cast_smul_eq_nsmul E, map_smul] at hz
    rw [← inv_smul_smul₀ hn' (L X), hz, smul_zero]
  let a' := fun x : U => a (e (.inl x))
  have step (f : U ⊕ Bool ≃ A) :
      L (rows E I a' * ((plug H f).transpose * cols E I b)) = 0 := by
    let b' := fun x : U => b (f (.inl x))
    have hz := h a' b' (fun x => hb (f (.inl x))) f
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (cols E I b'), cap_cols, Matrix.mul_smul] at hz
    exact cancel (blocks b').card (Finset.card_pos.mpr ⟨1, blocks_one b'⟩) _ hz
  apply cancel (blocks a').card (Finset.card_pos.mpr ⟨1, blocks_one a'⟩)
  rw [← Matrix.mul_assoc, ← Matrix.smul_mul, ← cap_rows]
  change L (rows E I a' * (plug H e).transpose *
    (∑ s ∈ blocks a, permM E I s) * cols E I b) = 0
  rw [Matrix.mul_sum, Matrix.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Matrix.mul_assoc (rows E I a') (plug H e).transpose (permM E I s),
    cap_permM, Matrix.mul_assoc]
  exact step (e.trans s.symm)

end OW
end

-- 在所有等变前后复合中选极小分块。
section
open Equiv Finset
open scoped Classical
noncomputable section
namespace OW

variable {G E I S W A B : Type} [Field E] [CharZero E] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [AddCommGroup W] [Module E W] {r M : ℕ}

def Detect (ρ : G → Matrix I I E) (t : Mat E I S S →ₗ[E] W) (M : ℕ)
    {r : ℕ} {A : Type} [Fintype A] [DecidableEq A] (a : A → Fin r) : Prop :=
  ∃ (b : A → ℕ) (U : Mat E I S A) (V : Mat E I A S), (∀ x, b x < M) ∧
    Maps ρ U ∧ Maps ρ V ∧ t (U * (rows E I a * cols E I b) * V) ≠ 0

variable {ρ : G → Matrix I I E} {t : Mat E I S S →ₗ[E] W}

def Occurs (ρ : G → Matrix I I E) (t : Mat E I S S →ₗ[E] W) (r M n k : ℕ) : Prop :=
  ∃ (A : Type) (fa : Fintype A) (da : DecidableEq A),
    letI := fa
    letI := da
    ∃ a : A → Fin r, Fintype.card A = n ∧ rowCost a = k ∧ Detect ρ t M a

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [CharZero E] in
theorem Detect.occurs {a : A → Fin r} (h : Detect ρ t M a) :
    Occurs ρ t r M (Fintype.card A) (rowCost a) :=
  ⟨A, inferInstance, inferInstance, a, rfl, rfl, h⟩

omit [CharZero E] in
theorem Detect.relabel {a : A → Fin r} (h : Detect ρ t M a) (p : Perm (Fin r)) :
    Detect ρ t M (p ∘ a) := by
  obtain ⟨b,U,V,hb,hu,hv,hn⟩ := h
  refine ⟨b,U,V,hb,hu,hv,?_⟩
  rw [rows_relabel E I (p ∘ a) a (fun x y => p.injective.eq_iff)]
  exact hn

omit [CharZero E] in
theorem Detect.transport {a : A → Fin r} {a' : B → Fin r} (h : Detect ρ t M a)
    (e : A ≃ B) (he : ∀ x, a' (e x) = a x) : Detect ρ t M a' := by
  obtain ⟨b,U,V,hb,hu,hv,hn⟩ := h
  let b' := b ∘ e.symm
  refine ⟨b', U * permM E I e.symm, permM E I e * V, fun x => hb _,
    hu.mul (Maps.perm _), (Maps.perm _).mul hv, ?_⟩
  have ha : ∀ x y, a x = a y ↔ a' (e x) = a' (e y) := fun x y => by rw [he, he]
  have hc : ∀ x y, b x = b y ↔ b' (e x) = b' (e y) := by simp [b']
  have heq : (rows E I a' * cols E I b') * permM E I e =
      permM E I e * (rows E I a * cols E I b) := by
    rw [Matrix.mul_assoc, ← cols_transport E I e b b' hc, ← Matrix.mul_assoc,
      ← rows_transport E I e a a' ha, Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ _ (permM E I e * V), ← Matrix.mul_assoc (rows E I a' * _),
    heq, Matrix.mul_assoc (permM E I e), ← Matrix.mul_assoc, Matrix.mul_assoc U,
    permM_comp, Equiv.self_trans_symm, permM_refl, Matrix.mul_one, ← Matrix.mul_assoc U]
  exact hn

theorem Detect.shape {a : A → Fin r} (h : Detect ρ t M a)
    (hm : ∀ p : Perm (Fin r), rowCost a ≤ rowCost (p ∘ a)) :
    ∃ l : Fin r → ℕ, Antitone l ∧ (∀ i, l i ≤ M) ∧
      Fintype.card (Box l) = Fintype.card A ∧ rowCost (fun x : Box l => x.1) = rowCost a ∧
      Detect ρ t M (fun x : Box l => x.1) := by
  obtain ⟨b,U,V,hb,hu,hv,hn⟩ := h
  have hc : ∀ x y, a x = a y → b x = b y → x = y := by
    intro x y hx hy
    by_contra hne
    apply hn
    rw [row_clash E I a b hne hx hy, Matrix.mul_zero, Matrix.zero_mul, map_zero]
  obtain ⟨l,hl,hm',e,he⟩ := row_shape a b hb hc hm
  have ht : Detect ρ t M a := ⟨b,U,V,hb,hu,hv,hn⟩
  refine ⟨l,hl,hm', (Fintype.card_congr e).symm, ?_,ht.transport e he⟩
  unfold rowCost
  rw [← e.sum_comp (fun x : Box l => x.1.val)]
  simp only [he]

def Smallest (ρ : G → Matrix I I E) (t : Mat E I S S →ₗ[E] W) (M : ℕ)
    {r : ℕ} (l : Fin r → ℕ) : Prop :=
  ∀ n k, Occurs ρ t r M n k →
    Fintype.card (Box l) ≤ n ∧ (Fintype.card (Box l) = n → rowCost (fun x : Box l => x.1) ≤ k)

theorem find_shape {a : A → Fin r} (h : Detect ρ t M a) :
    ∃ l : Fin r → ℕ, Antitone l ∧ (∀ i, l i ≤ M) ∧
      Detect ρ t M (fun x : Box l => x.1) ∧ Smallest ρ t M l := by
  have hex : ∃ n, ∃ k, Occurs ρ t r M n k := ⟨_,_,h.occurs⟩
  have hk := Nat.find_spec hex
  let n := Nat.find hex
  let k := Nat.find hk
  have h0 : Occurs ρ t r M n k := Nat.find_spec hk
  obtain ⟨B',fb,db,h0⟩ := h0
  let _ := fb
  let _ := db
  obtain ⟨a',hn,hk',ha⟩ := h0
  have hm : ∀ p : Perm (Fin r), rowCost a' ≤ rowCost (p ∘ a') := by
    intro p
    rw [hk']
    apply Nat.find_min' hk
    have hocc := (ha.relabel p).occurs
    rw [hn] at hocc
    exact hocc
  obtain ⟨l,hl,hb,hc,hd,he⟩ := ha.shape hm
  refine ⟨l,hl,hb,he,?_⟩
  intro n' k' he'
  rw [hc,hn,hd,hk']
  refine ⟨Nat.find_min' hex ⟨k',he'⟩,?_⟩
  intro heq
  apply Nat.find_min' hk
  rw [← heq] at he'
  exact he'

theorem Smallest.short {l : Fin r → ℕ} (hs : Smallest ρ t M l)
    (hsize : Fintype.card A < Fintype.card (Box l))
    (a : A → Fin r) (b : A → ℕ) (hb : ∀ x, b x < M)
    {U : Mat E I S A} {V : Mat E I A S} (hu : Maps ρ U) (hv : Maps ρ V) :
    t (U * (rows E I a * cols E I b) * V) = 0 := by
  by_contra hn
  have h : Detect ρ t M a := ⟨b,U,V,hb,hu,hv,hn⟩
  exact (not_le.mpr hsize) (hs _ _ h.occurs).1

theorem Smallest.earlier {l : Fin r → ℕ} (hs : Smallest ρ t M l)
    (z : Box l) (i : Fin r) (hi : i < z.1) (b : Box l → ℕ) (hb : ∀ x, b x < M)
    {U : Mat E I S (Box l)} {V : Mat E I (Box l) S} (hu : Maps ρ U) (hv : Maps ρ V) :
    t (U * (rows E I (Function.update (fun x : Box l => x.1) z i) * cols E I b) * V) = 0 := by
  by_contra hn
  have h : Detect ρ t M (Function.update (fun x : Box l => x.1) z i) := ⟨b,U,V,hb,hu,hv,hn⟩
  exact (not_le.mpr (rowCost_update (fun x : Box l => x.1) z i hi)) ((hs _ _ h.occurs).2 rfl)

theorem Smallest.garnir {l : Fin r → ℕ} (hs : Smallest ρ t M l)
    (z : Box l) (i : Fin r) (hi : i < z.1) (b : Box l → ℕ) (hb : ∀ x, b x < M)
    {U : Mat E I S (Box l)} {V : Mat E I (Box l) S} (hu : Maps ρ U) (hv : Maps ρ V) :
    t (U * (rows E I (Function.update (fun x : Box l => x.1) z i) *
        (rows E I (fun x : Box l => x.1) * cols E I b)) * V) = 0 := by
  change t (U * (rows E I (Function.update (fun x : Box l => x.1) z i) *
    ((∑ s ∈ blocks (fun x : Box l => x.1), permM E I s) * cols E I b)) * V) = 0
  rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_sum,
    Matrix.sum_mul, map_sum]
  apply sum_eq_zero
  intro s _
  let b' := b ∘ s.symm
  have he : ∀ x y, b x = b y ↔ b' (s x) = b' (s y) := by simp [b']
  rw [cols_transport E I s b b' he, ← Matrix.mul_assoc _ (cols E I b'), ← Matrix.mul_assoc U,
    Matrix.mul_assoc _ (permM E I s)]
  exact hs.earlier z i hi b' (fun x => hb _) hu ((Maps.perm s).mul hv)

end OW
end
end

-- 极小分块的线性测试满足交换关系。
section
open Equiv Finset
open scoped Classical
noncomputable section
namespace OW

variable {G E I S W A B C : Type} [Field E] [CharZero E] [Fintype I] [DecidableEq I]
  [Fintype S] [DecidableEq S] [AddCommGroup W] [Module E W] {r M : ℕ}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  {ρ : G → Matrix I I E} {t : Mat E I S S →ₗ[E] W}

def test (t : Mat E I S S →ₗ[E] W) (U : Mat E I S A) (V : Mat E I B S) :
    Mat E I A B →ₗ[E] W where
  toFun X := t (U * X * V)
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' a X := by rw [Matrix.mul_smul, Matrix.smul_mul, map_smul]; rfl

theorem Smallest.cap {l : Fin r → ℕ} (hs : Smallest ρ t M l)
    {D : Matrix I I E} (hd : ∀ g, (ρ g).transpose * D * ρ g = D)
    (e : A ⊕ Bool ≃ Box l) (b : Box l → ℕ) (hb : ∀ x, b x < M)
    {U : Mat E I S A} {V : Mat E I (Box l) S} (hu : Maps ρ U) (hv : Maps ρ V) :
    t (U * ((plug D e).transpose * (rows E I (fun x : Box l => x.1) * cols E I b)) * V) = 0 := by
  have hsize : Fintype.card A < Fintype.card (Box l) := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_bool]
    omega
  apply cap_reduce D e (fun x : Box l => x.1) b hb (test t U V)
  intro a' b' hb' f
  change t (U * (rows E I a' * cols E I b' * ((plug D f).transpose * cols E I b)) * V) = 0
  rw [← Matrix.mul_assoc U, Matrix.mul_assoc _ ((plug D f).transpose * _)]
  exact hs.short hsize a' b' hb' hu (((Maps.cap hd f).mul (Maps.cols b)).mul hv)

def High (a : A → Fin r) (F : Mat E I A A →ₗ[E] W) : Prop :=
  (∀ (s : Perm A), s ∈ blocks a → ∀ X : Mat E I A A, F (X * permM E I s) = F X) ∧
  (∀ (p : Perm A) (b : A) (i : Fin r), i < a b →
    F (rows E I a * permM E I p * rows E I (Function.update a b i)) = 0)

theorem Smallest.high {l : Fin r → ℕ} (hs : Smallest ρ t M l)
    (b : Box l → ℕ) (hb : ∀ x, b x < M)
    {U : Mat E I S (Box l)} {V : Mat E I (Box l) S} (hu : Maps ρ U) (hv : Maps ρ V) :
    High (fun x : Box l => x.1) (test t U (rows E I (fun x : Box l => x.1) * cols E I b * V)) := by
  constructor
  · intro s h X
    simp only [test, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (permM E I s), permM_rows h]
  · intro p z i hi
    have h := hs.garnir z i hi b hb (hu.mul ((Maps.rows (fun x : Box l => x.1)).mul
      (Maps.perm p))) hv
    simpa only [test, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc] using h

def traceRow (a : A → Fin r) (F : Mat E I A A →ₗ[E] W) (p : Perm A) : W :=
  F (rows E I a * permM E I p)

theorem High.relations {a : A → Fin r} {F : Mat E I A A →ₗ[E] W}
    (h : High a F) (p : Perm A) (b : A) (i : Fin r) (hi : i < a b) :
    traceRow a F p + ∑ z ∈ univ.filter (fun z => a z = i), traceRow a F (p * swap z b) = 0 := by
  obtain ⟨k,hk,havg⟩ := row_average a b i hi.ne
  let f := fun s : Perm A => traceRow a F (p * s)
  have hh := havg W f (by
    intro s t ht
    rw [show f (s * t) = F (rows E I a * permM E I (p * (s * t))) from rfl,
      ← mul_assoc, ← permM_prod, ← Matrix.mul_assoc, h.1 _ (mem_blocks _ _ |>.mpr ht)]
    rfl)
  have hz := h.2 p b i hi
  change F (_ * (∑ s ∈ blocks (Function.update a b i), permM E I s)) = 0 at hz
  rw [Matrix.mul_sum, map_sum] at hz
  simp only [Matrix.mul_assoc, permM_prod] at hz
  have hs : k • (f 1 + ∑ z ∈ univ.filter (fun z => a z = i), f (swap z b)) = 0 := by
    rw [← hh]
    have he : univ.filter (fun s : Perm A => ∀ x, Function.update a b i (s x) =
        Function.update a b i x) = blocks (Function.update a b i) := by
      ext s
      rw [mem_filter, mem_blocks, and_iff_right (mem_univ s)]
    rw [he]
    exact hz
  rw [← Nat.cast_smul_eq_nsmul E] at hs
  have hk' : (k : E) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have he := congrArg (fun x : W => (k : E)⁻¹ • x) hs
  simpa only [inv_smul_smul₀ hk', smul_zero, f, mul_one] using he

theorem High.coeff [Module ℚ W] {a : A → Fin r} {F : Mat E I A A →ₗ[E] W}
    (h : High a F) (p : Perm A) (c : ℚ)
    (hc : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (f : Perm A → V),
      (∀ (s t : Perm A), (∀ x, a (s x) = a x) → f (s * t) = f t) →
      (∀ (t : Perm A) (b : A) (i : Fin r), i < a b →
        f t + (∑ z ∈ univ.filter (fun z => a z = i), f (t * swap z b)) = 0) →
      f p = c • f 1) :
    F (rows E I a * permM E I p) = c • F (rows E I a) := by
  have hi (s t : Perm A) (hs : ∀ x, a (s x) = a x) : traceRow a F (s * t) = traceRow a F t := by
    unfold traceRow
    rw [← permM_prod, ← Matrix.mul_assoc, rows_permM ((mem_blocks _ _).mpr hs)]
  simpa only [traceRow, permM_one, Matrix.mul_one] using hc W (traceRow a F) hi h.relations

theorem High.nonzero {a : A → Fin r} {F : Mat E I A A →ₗ[E] W}
    (h : High a F) (hf : F 1 ≠ 0) : F (rows E I a) ≠ 0 := by
  have he : F (rows E I a) = (blocks a).card • F 1 := by
    rw [rows, map_sum]
    conv_rhs => rw [← Finset.sum_const]
    exact sum_congr rfl fun s hs => by simpa only [Matrix.one_mul] using h.1 s hs 1
  rw [he, ← Nat.cast_smul_eq_nsmul E]
  have hn : ((blocks a).card : E) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_pos.mpr ⟨1,blocks_one a⟩).ne'
  intro hz
  exact hf (by rw [← inv_smul_smul₀ hn (F 1), hz, smul_zero])

end OW
end
end
