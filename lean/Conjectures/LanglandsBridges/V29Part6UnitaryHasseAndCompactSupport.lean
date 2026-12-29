import Mathlib

namespace Herm155

variable {E : Type} [Field E] {n : ℕ}

def h (bar : E ≃+* E) (c x y : Fin n → E) : E :=
  ∑ i, bar (x i) * c i * y i

def q (bar : E ≃+* E) (c x : Fin n → E) : E := h bar c x x

def B (bar : E ≃+* E) (c x y : Fin n → E) : E := h bar c x y + h bar c y x

def fixedLin (bar : E ≃+* E) (T : (Fin n → E) ≃+ (Fin n → E)) : Prop :=
  ∀ z, bar z = z → ∀ x, T (z • x) = z • T x

def basisVec (E : Type) [Field E] {n : ℕ} (i : Fin n) : Fin n → E :=
  Pi.single i 1

def line (T : (Fin n → E) ≃+ (Fin n → E)) (i : Fin n) : Prop :=
  ∀ t : E, T (t • basisVec E i) = t • T (basisVec E i)

end Herm155

namespace Step155

open Herm155

variable {E : Type} [Field E] (bar : E ≃+* E) {n : ℕ} (c : Fin n → E)

theorem hleft (t : E) (x y : Fin n → E) :
    h bar c (t • x) y = bar t * h bar c x y := by
  simp only [h, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem hright (t : E) (x y : Fin n → E) :
    h bar c x (t • y) = t * h bar c x y := by
  simp only [h, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem qsmul (t : E) (x : Fin n → E) :
    q bar c (t • x) = bar t * t * q bar c x := by
  rw [q, hleft, hright, q, mul_assoc]

theorem qsub (x y : Fin n → E) :
    q bar c (x-y) = q bar c x + q bar c y - B bar c x y := by
  simp only [q, B, h, Pi.sub_apply, map_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem bpres {a : Fin n → E} (T : (Fin n → E) ≃+ (Fin n → E))
    (hT : ∀ v, q bar c (T v) = q bar a v) (x y : Fin n → E) :
    B bar c (T x) (T y) = B bar a x y := by
  have hp := hT (x-y)
  rw [map_sub, qsub, qsub, hT, hT] at hp
  exact sub_right_injective hp

theorem bsame (t : E) (x : Fin n → E) :
    B bar c (t • x) x = (bar t + t) * q bar c x := by
  rw [B, hleft, hright, q, add_mul]

theorem qvec (i : Fin n) : q bar c (basisVec E i) = c i := by
  classical
  simp [q, h, basisVec, Pi.single_apply]

theorem bhop (hi : ∀ z, bar (bar z) = z) (t : E) (x y : Fin n → E) :
    B bar c (t • x) y = B bar c x (bar t • y) := by
  rw [B, B, hleft, hright, hleft, hright, hi]

theorem bzero {i j : Fin n} (hij : i ≠ j) (s t : E) :
    B bar c (s • basisVec E i) (t • basisVec E j) = 0 := by
  have hz (l k : Fin n) (hl : l ≠ k) : h bar c (basisVec E l) (basisVec E k) = 0 := by
    classical
    simp [h, basisVec, Pi.single_apply, Ne.symm hl]
  rw [B, hleft, hright, hleft, hright, hz _ _ hij, hz _ _ hij.symm]
  ring

theorem twoTargets (hi : ∀ z, bar (bar z) = z) (z : E) (hz : bar z ≠ z)
    (w x : Fin n → E) (hw : q bar c w ≠ 0)
    (hx : q bar c x = bar z * z * q bar c w)
    (hb : B bar c x w = (bar z + z) * q bar c w) :
    q bar c (x - z • w) ≠ 0 ∨
      (q bar c (x - bar z • w) ≠ 0 ∧ q bar c (bar z • w - z • w) ≠ 0) := by
  have hd : q bar c (bar z • w - z • w) ≠ 0 := by
    rw [← sub_smul, qsmul, map_sub, hi]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz.symm) (sub_ne_zero.mpr hz)) hw
  have he : q bar c (x - z • w) + q bar c (x - bar z • w) =
      q bar c (bar z • w - z • w) := by
    rw [qsub, qsub, ← sub_smul, qsmul, qsmul, qsmul, map_sub, hi, hx]
    simp only [B, hleft, hright, hi] at hb ⊢
    linear_combination -(z + bar z) * hb
  by_cases h₀ : q bar c (x - z • w) = 0
  · right
    rw [h₀, zero_add] at he
    exact ⟨he.symm ▸ hd, hd⟩
  · exact Or.inl h₀

end Step155

namespace Refl155

open Herm155

theorem reflect (E : Type) [Field E] (bar : E ≃+* E) (n : ℕ) (c : Fin n → E)
    (hinv : ∀ z, bar (bar z) = z) (hc : ∀ i, bar (c i) = c i) (x y : Fin n → E)
    (he : q bar c x = q bar c y) (hne : q bar c (x-y) ≠ 0) :
    ∃ R : (Fin n → E) ≃+ (Fin n → E), fixedLin bar R ∧
      (∀ v, q bar c (R v) = q bar c v) ∧ R x = y ∧
      ∀ v, B bar c x v = B bar c y v → R v = v := by
  have hsym (v w : Fin n → E) : bar (h bar c v w) = h bar c w v := by
    simp only [h, map_sum, map_mul, hinv, hc]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsa (v w u : Fin n → E) : h bar c (v - w) u = h bar c v u - h bar c w u := by
    simp [h, sub_mul, Finset.sum_sub_distrib]
  have hsb (v w u : Fin n → E) : h bar c v (w - u) = h bar c v w - h bar c v u := by
    simp [h, mul_sub, Finset.sum_sub_distrib]
  have hma (z : E) (v w : Fin n → E) : h bar c (z • v) w = bar z * h bar c v w := by
    simp [h, Finset.mul_sum, mul_assoc]
  have hmb (z : E) (v w : Fin n → E) : h bar c v (z • w) = z * h bar c v w := by
    simp only [h, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  let d := x - y
  let t := fun v => B bar c d v / h bar c d d
  let r := fun v => v - t v • d
  have hd : h bar c d d ≠ 0 := hne
  have ht (v : Fin n → E) : bar (t v) = t v := by
    simp only [t, B, map_div₀, map_add, hsym, add_comm]
  have hmul (v : Fin n → E) : t v * h bar c d d = h bar c d v + h bar c v d :=
    div_mul_cancel₀ _ hd
  have hneg (v : Fin n → E) : t (r v) = -t v := by
    apply mul_right_cancel₀ hd
    rw [hmul, neg_mul, hmul]
    unfold r
    rw [hsb d v (t v • d), hsa v (t v • d) d, hmb, hma, ht, hmul]
    ring
  have hr : Function.Involutive r := by
    intro v
    change (v - t v • d) - t (r v) • d = v
    rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hradd (v w : Fin n → E) : r (v + w) = r v + r w := by
    have htadd : t (v + w) = t v + t w := by
      apply mul_right_cancel₀ hd
      rw [add_mul, hmul, hmul, hmul]
      simp only [h, Pi.add_apply, map_add, mul_add, add_mul, Finset.sum_add_distrib]
      ring
    unfold r
    rw [htadd, add_smul]
    abel
  let R : (Fin n → E) ≃+ (Fin n → E) :=
    { toFun := r
      invFun := r
      left_inv := hr
      right_inv := hr
      map_add' := hradd }
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro z hz v
    have htlin : t (z • v) = z * t v := by
      apply mul_right_cancel₀ hd
      rw [hmul, mul_assoc, hmul, hma, hmb, hz, mul_add]
    change r (z • v) = z • r v
    unfold r
    rw [htlin, mul_smul, smul_sub z v (t v • d)]
  · intro v
    change h bar c (v - t v • d) (v - t v • d) = h bar c v v
    rw [hsa, hsb, hsb, hmb, hma, hma, hmb, ht]
    linear_combination t v * hmul v
  · have htx : t x = 1 := by
      apply mul_right_cancel₀ hd
      rw [hmul, one_mul]
      unfold d
      rw [hsa, hsb, hsa, hsb, hsb]
      unfold q at he
      rw [he]
      ring
    change x - t x • (x - y) = y
    rw [htx, one_smul, sub_sub_cancel]
  · intro v hv
    have htv : t v = 0 := by
      apply mul_right_cancel₀ hd
      rw [hmul, zero_mul]
      unfold d
      rw [hsa, hsb]
      unfold B at hv
      linear_combination hv
    change v - t v • d = v
    rw [htv, zero_smul, sub_zero]

end Refl155

namespace Finish155

open Herm155

theorem extendLine (E : Type) [Field E] (bar : E ≃+* E) (n : ℕ)
    (hinv : ∀ z, bar (bar z) = z) (z : E) (hz : bar z ≠ z)
    (T : (Fin n → E) ≃+ (Fin n → E)) (ht : fixedLin bar T)
    (i : Fin n) (he : T (z • basisVec E i) = z • T (basisVec E i)) : line T i := by
  intro t
  let d := (bar t - t) / (bar z - z)
  let c := t - d * z
  have hd : bar d = d := by
    unfold d
    rw [map_div₀, map_sub, map_sub, hinv, hinv, ← neg_sub (bar t) t,
      ← neg_sub (bar z) z, neg_div_neg_eq]
  have hc : bar c = c := by
    have h : d * (bar z - z) = bar t - t := div_mul_cancel₀ _ (sub_ne_zero.mpr hz)
    unfold c
    rw [map_sub, map_mul, hd]
    linear_combination -h
  have hsum : t = c + d*z := (sub_add_cancel _ _).symm
  rw [hsum, add_smul, mul_smul, map_add, ht _ hc, ht _ hd, he, add_smul, mul_smul]

theorem finish (E : Type) [Field E] (bar : E ≃+* E) (n : ℕ)
    (_hinv : ∀ z, bar (bar z) = z) (z : E) (hz : bar z ≠ z)
    (T : (Fin n → E) ≃+ (Fin n → E)) (_ht : fixedLin bar T)
    (a b : Fin n → E) (_ha : ∀ i, bar (a i) = a i) (_hb : ∀ i, bar (b i) = b i)
    (hq : ∀ x, q bar b (T x) = q bar a x) (hl : ∀ i, line T i) :
    ∃ U : (Fin n → E) ≃ₗ[E] (Fin n → E), ∀ x y, h bar b (U x) (U y) = h bar a x y := by
  have hsum (x : Fin n → E) : (∑ i, x i • basisVec E i) = x := by
    funext j
    simp [basisVec, Finset.sum_apply, Pi.single_apply]
  have hlin (t : E) (x : Fin n → E) : T (t • x) = t • T x := by
    rw [← hsum x, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_smul, hl i, hl i, mul_smul]
  let U : (Fin n → E) ≃ₗ[E] (Fin n → E) := { T with map_smul' := hlin }
  have hpol (c x y : Fin n → E) : B bar c x y = q bar c (x+y) - q bar c x - q bar c y := by
    simp only [B, q, h, Pi.add_apply, map_add, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hp (x y : Fin n → E) : B bar b (T x) (T y) = B bar a x y := by
    rw [hpol, ← map_add, hq, hq, hq, hpol]
  have hzB (c x y : Fin n → E) :
      B bar c (z • x) y = bar z * h bar c x y + z * h bar c y x := by
    simp only [B, h, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨U, ?_⟩
  intro x y
  change h bar b (T x) (T y) = h bar a x y
  have h1 := hp x y
  have h2 := hp (z • x) y
  rw [hlin, hzB, hzB] at h2
  unfold B at h1
  apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
  linear_combination h2 - z * h1

end Finish155

namespace Join155

open Herm155 Step155

theorem align (E : Type) [Field E] (bar : E ≃+* E) (n : ℕ) (c : Fin n → E)
    (hi : ∀ z, bar (bar z) = z) (hc : ∀ i, bar (c i) = c i)
    (z : E) (hz : bar z ≠ z) (w x : Fin n → E)
    (hw : q bar c w ≠ 0)
    (hx : q bar c x = bar z * z * q bar c w)
    (hb : B bar c x w = (bar z + z) * q bar c w) :
    ∃ R : (Fin n → E) ≃+ (Fin n → E), fixedLin bar R ∧
      (∀ v, q bar c (R v) = q bar c v) ∧ R x = z • w ∧
      ∀ v, B bar c x v = B bar c (z • w) v → B bar c x v = B bar c (bar z • w) v → R v = v := by
  have h1 : q bar c x = q bar c (z • w) := by rw [qsmul, hx]
  have h2 : q bar c x = q bar c (bar z • w) := by rw [qsmul, hi, hx, mul_comm z]
  rcases twoTargets bar c hi z hz w x hw hx hb with h | ⟨h, h'⟩
  · obtain ⟨R, hr, hq, hxy, hf⟩ := Refl155.reflect E bar n c hi hc _ _ h1 h
    exact ⟨R, hr, hq, hxy, fun v hv _ => hf v hv⟩
  obtain ⟨R, hr, hq, hxy, hf⟩ := Refl155.reflect E bar n c hi hc _ _ h2 h
  obtain ⟨S, hs, hk, hyz, hg⟩ := Refl155.reflect E bar n c hi hc _ _ (h2.symm.trans h1) h'
  refine ⟨R.trans S, ?_, ?_, ?_, ?_⟩
  · intro t ht v
    change S (R (t • v)) = t • S (R v)
    rw [hr t ht, hs t ht]
  · exact fun v => (hk (R v)).trans (hq v)
  · exact (congrArg S hxy).trans hyz
  · intro v hv hu
    exact (congrArg S (hf v hu)).trans (hg v (hu.symm.trans hv))

theorem extend (E : Type) [Field E] (bar : E ≃+* E) (n : ℕ) (a b : Fin n → E)
    (hi : ∀ z, bar (bar z) = z) (hb : ∀ i, bar (b i) = b i) (ha : ∀ i, a i ≠ 0)
    (z : E) (hz : bar z ≠ z)
    (T : (Fin n → E) ≃+ (Fin n → E)) (ht : fixedLin bar T)
    (hq : ∀ v, q bar b (T v) = q bar a v)
    (s : Finset (Fin n)) (i : Fin n) (hi' : i ∉ s) (hl : ∀ j ∈ s, line T j) :
    ∃ U : (Fin n → E) ≃+ (Fin n → E), fixedLin bar U ∧
      (∀ v, q bar b (U v) = q bar a v) ∧ ∀ j ∈ insert i s, line U j := by
  let v := basisVec E i
  let w := T v
  let x := T (z • v)
  have hw : q bar b w ≠ 0 := by rw [show w = T v from rfl, hq, qvec]; exact ha i
  have hx : q bar b x = bar z * z * q bar b w := by
    change q bar b (T (z • v)) = bar z * z * q bar b (T v)
    rw [hq, hq, qsmul]
  have hb' : B bar b x w = (bar z + z) * q bar b w := by
    change B bar b (T (z • v)) (T v) = (bar z + z) * q bar b (T v)
    rw [bpres bar b T hq, hq, bsame]
  obtain ⟨R, hr, hk, hxy, hf⟩ := align E bar n b hi hb z hz w x hw hx hb'
  have hw' : R w = w := by
    apply hf
    · rw [hb', bsame]
    · rw [hb', bsame, hi, add_comm]
  have fix (j : Fin n) (hj : j ∈ s) (t : E) : R (T (t • basisVec E j)) = T (t • basisVec E j) := by
    have hij : i ≠ j := fun h => hi' (h.symm ▸ hj)
    have hx0 : B bar b x (T (t • basisVec E j)) = 0 :=
      (bpres bar b T hq _ _).trans (bzero bar a hij z t)
    have hb0 (u : E) : B bar b (u • w) (T (t • basisVec E j)) = 0 := by
      rw [bhop bar b hi, hl j hj t, smul_smul, ← hl j hj (bar u * t)]
      change B bar b (T v) (T ((bar u * t) • basisVec E j)) = 0
      rw [bpres bar b T hq]
      simpa only [one_smul] using bzero bar a hij 1 (bar u * t)
    exact hf _ (hx0.trans (hb0 z).symm) (hx0.trans (hb0 (bar z)).symm)
  have ht' : fixedLin bar (T.trans R) := by
    intro t ht₀ y
    change R (T (t • y)) = t • R (T y)
    rw [ht t ht₀, hr t ht₀]
  refine ⟨T.trans R, ht', fun v => (hk (T v)).trans (hq v), ?_⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | h
  · apply Finish155.extendLine E bar n hi z hz _ ht'
    change R x = z • R w
    rw [hxy, hw']
  · intro t
    have hf' : R (T (basisVec E j)) = T (basisVec E j) := by simpa using fix j h 1
    change R (T (t • basisVec E j)) = t • R (T (basisVec E j))
    rw [fix j h t, hf', hl j h t]

end Join155

namespace Compact155

theorem compact :
    (∀ (A B : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
        [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
        (N : A →* B) (D : Subgroup A) (K : Set A),
      Continuous N → IsCompact K →
      (∀ x : A, ∃ d ∈ D, d*x ∈ K) →
      ((N '' K) ∩ (N '' (D : Set A))).Finite →
      let Z := N.ker
      let rational := fun z : ↥Z => z.val ∈ D
      ∃ L : Set ↥Z, IsCompact L ∧
        (∀ z : ↥Z, ∃ d : ↥Z, rational d ∧ d*z ∈ L) ∧
        ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
          (act : ↥Z → Y → Y) (f : Y → ℂ),
          Continuous (fun p : ↥Z × Y => act p.1 p.2) →
          (∀ z d : ↥Z, (rational d → ∀ y, act (d*z) y = act z y)) →
          (∃ C : Set Y, IsCompact C ∧
            ∀ y, (f y ≠ 0 → ∃ (z : ↥Z) (x : Y), x ∈ C ∧ y = act z x)) →
          HasCompactSupport f) := by
  intro A B _ _ _ _ _ _ _ N D K hN hK hD hfin Z rational
  let S := (N '' K) ∩ (N '' (D : Set A))
  have : Finite S := hfin.to_subtype
  have hr : ∀ s : S, ∃ r : A, r ∈ D ∧ N r = s.val := fun s => s.property.2
  choose r hrD hrN using hr
  let U := ⋃ s : S, (fun a : A => (r s)⁻¹ * a) '' K
  have hU : IsCompact U := isCompact_iUnion fun s =>
    hK.image (continuous_const.mul continuous_id)
  have hZ : IsClosed (Z : Set A) := isClosed_eq hN (continuous_const (y := 1))
  let L := (fun z : ↥Z => z.val) ⁻¹' U
  have hL : IsCompact L := hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hU
  have hcover : ∀ z : ↥Z, ∃ d : ↥Z, rational d ∧ d*z ∈ L := by
    intro z
    obtain ⟨d, hd, hdz⟩ := hD z.val
    have hnz : N z.val = 1 := z.property
    let s : S := ⟨N d, ⟨d * z.val, hdz, by rw [map_mul, hnz, mul_one]⟩, d, hd, rfl⟩
    have hns : N (r s) = N d := hrN s
    have hker : (r s)⁻¹ * d ∈ Z := by
      change N ((r s)⁻¹ * d) = 1
      rw [map_mul, map_inv, hns, inv_mul_cancel]
    refine ⟨⟨(r s)⁻¹ * d, hker⟩, D.mul_mem (D.inv_mem (hrD s)) hd, ?_⟩
    change (r s)⁻¹ * d * z.val ∈ U
    exact Set.mem_iUnion.mpr ⟨s, d * z.val, hdz, (mul_assoc _ _ _).symm⟩
  refine ⟨L, hL, hcover, ?_⟩
  intro Y _ _ act f hact hinv hsupp
  obtain ⟨C, hC, hCsub⟩ := hsupp
  apply HasCompactSupport.of_support_subset_isCompact ((hL.prod hC).image hact)
  intro y hy
  obtain ⟨z, x, hx, hyx⟩ := hCsub y hy
  obtain ⟨d, hd, hdz⟩ := hcover z
  exact ⟨(d*z, x), ⟨hdz, hx⟩, (hinv z d hd x).trans hyx.symm⟩

end Compact155

theorem Conjectures.LanglandsBridges.V29Part6UnitaryHasseAndCompactSupport : (by
  classical
  exact
    (∀ (E : Type) [Field E] (bar : E ≃+* E) (n : ℕ)
        (a b : Fin n → E),
      (∀ z, bar (bar z) = z) → (∃ z, bar z ≠ z) →
      (∀ i, bar (a i) = a i ∧ a i ≠ 0 ∧ bar (b i) = b i ∧ b i ≠ 0) →
      let V := Fin n → E
      let h := fun (c : V) (x y : V) => ∑ i, bar (x i) * c i * y i
      let q := fun (c x : V) => h c x x
      (∃ T : V ≃+ V,
        (∀ z, (bar z = z → ∀ x, T (z • x) = z • T x)) ∧
        ∀ x, q b (T x) = q a x) →
      ∃ U : V ≃ₗ[E] V, ∀ x y, h b (U x) (U y) = h a x y) ∧
    (∀ (A B : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
        [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
        (N : A →* B) (D : Subgroup A) (K : Set A),
      Continuous N → IsCompact K →
      (∀ x : A, ∃ d ∈ D, d*x ∈ K) →
      ((N '' K) ∩ (N '' (D : Set A))).Finite →
      let Z := N.ker
      let rational := fun z : ↥Z => z.val ∈ D
      ∃ L : Set ↥Z, IsCompact L ∧
        (∀ z : ↥Z, ∃ d : ↥Z, rational d ∧ d*z ∈ L) ∧
        ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
          (act : ↥Z → Y → Y) (f : Y → ℂ),
          Continuous (fun p : ↥Z × Y => act p.1 p.2) →
          (∀ z d : ↥Z, (rational d → ∀ y, act (d*z) y = act z y)) →
          (∃ C : Set Y, IsCompact C ∧
            ∀ y, (f y ≠ 0 → ∃ (z : ↥Z) (x : Y), x ∈ C ∧ y = act z x)) →
          HasCompactSupport f)) := by
  classical
  refine ⟨?_, Compact155.compact⟩
  intro E _ bar n a b hi hz hc
  obtain ⟨z,hz⟩ := hz
  dsimp only
  rintro ⟨T,ht,hq⟩
  have hall (s : Finset (Fin n)) :
      ∃ U : (Fin n → E) ≃+ (Fin n → E), Herm155.fixedLin bar U ∧
        (∀ v, Herm155.q bar b (U v) = Herm155.q bar a v) ∧ ∀ j ∈ s, Herm155.line U j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨T, ht, hq, by simp⟩
    | @insert i s h ih =>
      obtain ⟨U, hu, hk, hl⟩ := ih
      exact Join155.extend E bar n a b hi (fun j => (hc j).2.2.1) (fun j => (hc j).2.1)
        z hz U hu hk s i h hl
  obtain ⟨U, hu, hk, hl⟩ := hall Finset.univ
  exact Finish155.finish E bar n hi z hz U hu a b (fun i => (hc i).1)
    (fun i => (hc i).2.2.1) hk (fun i => hl i (Finset.mem_univ i))
