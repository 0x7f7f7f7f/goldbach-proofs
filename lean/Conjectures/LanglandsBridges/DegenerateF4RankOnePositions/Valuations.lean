import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Coordinates

noncomputable section
namespace RankOne
open PowerSeries

variable {k : Type} [Field k]

instance charO [CharP k 2] : CharP (O k) 2 :=
  charP_of_injective_ringHom (PowerSeries.C (R := k)).injective 2

instance charF [CharP k 2] : CharP (F k) 2 :=
  charP_of_injective_ringHom (c k).injective 2

theorem val_inj : Function.Injective (ι k) :=
  IsFractionRing.injective (O k) (F k)

theorem val_t_ne : t k ≠ 0 :=
  (map_ne_zero_iff _ val_inj).mpr X_ne_zero

theorem pole0_ι (p : O k) : pole k 0 (ι k p) := ⟨p,by rw [pow_zero,one_mul]⟩

theorem pole0_c (a : k) : pole k 0 (c k a) := pole0_ι (C a)

theorem pole0_inv (a : k) : pole k 0 (c k a)⁻¹ := by
  rw [← map_inv₀]
  exact pole0_c _

theorem pole0_zero : pole k 0 0 := ⟨0,by simp⟩

theorem pole0_one : pole k 0 1 := ⟨1,by simp⟩

theorem pole0_add {x y : F k} (hx : pole k 0 x) (hy : pole k 0 y) : pole k 0 (x+y) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  exact ⟨p+q,by rw [mul_add, hp, hq, map_add]⟩

theorem pole0_mul {x y : F k} (hx : pole k 0 x) (hy : pole k 0 y) : pole k 0 (x*y) := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  rw [pow_zero,one_mul] at hp hq
  exact ⟨p*q,by rw [pow_zero,one_mul,hp,hq,map_mul]⟩

theorem pole_order (m : ℕ) (x : F k) (hx : pole k m x)
    (hm : ∀ n, pole k n x → m ≤ n) (h0 : x ≠ 0) (hu : m = 0 → pole k 0 x⁻¹) :
    pole k 0 ((t k)^m*x) ∧ pole k 0 (((t k)^m*x)⁻¹) := by
  obtain ⟨p,hp⟩ := hx
  refine ⟨⟨p, by rw [pow_zero,one_mul,hp]⟩, ?_⟩
  cases m with
  | zero => simpa only [pow_zero,one_mul] using hu rfl
  | succ n =>
    have hp0 : constantCoeff p ≠ 0 := by
      intro h
      obtain ⟨q,hq⟩ := X_dvd_iff.mpr h
      have he : (t k)^n * x = ι k q := by
        apply mul_left_cancel₀ val_t_ne
        rw [← mul_assoc, ← pow_succ', hp,hq,map_mul]; rfl
      exact (Nat.not_succ_le_self n) (hm n ⟨q,he⟩)
    obtain ⟨q,hq⟩ := (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hp0)).exists_right_inv
    refine ⟨q, ?_⟩
    rw [pow_zero,one_mul]
    have hn := mul_ne_zero (pow_ne_zero (n+1) (val_t_ne (k := k))) h0
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn,hp, ← map_mul, hq, map_one]

variable [CharP k 2]

theorem pole_one (r₀ : O k) (hr : PowerSeries.coeff 1 r₀ ≠ 0) :
    rr k r₀ ≠ 0 ∧ pole k 0 (rr k r₀ / t k) ∧ pole k 0 (t k / rr k r₀) := by
  obtain ⟨p,hp⟩ := X_dvd_iff.mpr
    (show constantCoeff (r₀ + C (constantCoeff r₀)) = 0 by
      rw [map_add,constantCoeff_C, CharTwo.add_self_eq_zero])
  have hpc : constantCoeff p ≠ 0 := by
    have h := congrArg (coeff 1) hp
    rw [map_add, coeff_C, coeff_succ_X_mul, coeff_zero_eq_constantCoeff] at h
    simpa [← h] using hr
  have he : rr k r₀ = t k * ι k p := by
    change ι k r₀ + ι k (C (constantCoeff r₀)) = _
    rw [← map_add,hp,map_mul]; rfl
  have hu := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hpc)
  have hn := mul_ne_zero (val_t_ne (k := k)) (hu.map (ι k)).ne_zero
  obtain ⟨q,hq⟩ := hu.exists_right_inv
  rw [he]
  refine ⟨hn,⟨p, ?_⟩,⟨q, ?_⟩⟩
  · rw [pow_zero,one_mul,div_eq_iff val_t_ne,mul_comm]
  · rw [pow_zero,one_mul,div_eq_iff hn,mul_comm (ι k q),mul_assoc,← map_mul,hq,map_one,mul_one]

end RankOne
end

noncomputable section
namespace RankOne

variable {k : Type} [Field k]

def intMat (A : Mat (F k)) : Prop :=
  ∀ P : Mat (F k) → Prop, P 1 → (∀ x, pole k 0 x → P (up x)) →
    P (ref (F k)) → (∀ A B, P A → P B → P (A*B)) → P A

lemma intMat.one : intMat (1 : Mat (F k)) := fun _ h _ _ _ => h

lemma intMat.ref : intMat (RankOne.ref (F k)) := fun _ _ _ h _ => h

lemma intMat.up {x : F k} (hx : pole k 0 x) : intMat (RankOne.up x) :=
  fun _ _ h _ _ => h _ hx

lemma intMat.mul {A B : Mat (F k)} (ha : intMat A) (hb : intMat B) : intMat (A*B) :=
  fun P h1 hu hr hm => hm _ _ (ha P h1 hu hr hm) (hb P h1 hu hr hm)

lemma intMat.down {x : F k} (hx : pole k 0 x) : intMat (RankOne.down x) := by
  rw [down_eq]
  exact (intMat.ref.mul (intMat.up hx)).mul intMat.ref

lemma pole0_pow {x : F k} (hx : pole k 0 x) (m : ℕ) : pole k 0 (x^m) := by
  induction m with
  | zero => rw [pow_zero]; exact pole0_one
  | succ n ih => rw [pow_succ]; exact pole0_mul ih hx

lemma pole_scale {x : F k} {m : ℕ} (hx : pole k m x) : pole k 0 (t k ^ m * x) := by
  obtain ⟨p,hp⟩ := hx
  exact ⟨p,by rw [pow_zero,one_mul,hp]⟩

private lemma pivot_unit (A : Mat (F k)) (m : ℕ) (ha : A.det = 1) (hd : dist A m) :
    ∃ i j, t k ^ m * A i j ≠ 0 ∧ pole k 0 (t k ^ m * A i j) ∧ pole k 0 (t k ^ m * A i j)⁻¹ := by
  choose f hf using hd.1
  have hu : ∃ i j, IsUnit (f i j) := by
    by_contra! hn
    have hz (i j) : PowerSeries.constantCoeff (f i j) = 0 := by
      by_contra h
      exact hn i j (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h))
    cases m with
    | zero =>
      rw [Matrix.det_fin_two] at ha
      simp only [pow_zero,one_mul] at hf
      have he : f 0 0 * f 1 1 - f 0 1 * f 1 0 = 1 := by
        apply val_inj
        rw [map_sub,map_mul,map_mul,map_one,← hf,← hf,← hf,← hf,ha]
      have hh := congrArg PowerSeries.constantCoeff he
      simp [hz] at hh
    | succ n =>
      apply Nat.not_succ_le_self n
      apply hd.2 n
      intro i j
      obtain ⟨p,hp⟩ := PowerSeries.X_dvd_iff.mpr (hz i j)
      refine ⟨p, mul_left_cancel₀ val_t_ne ?_⟩
      rw [← mul_assoc,← pow_succ', hf,hp,map_mul]; rfl
  obtain ⟨i,j,hu⟩ := hu
  obtain ⟨g,hg⟩ := hu.exists_right_inv
  refine ⟨i,j,by rw [hf];exact (hu.map (ι k)).ne_zero,⟨f i j,by rw [pow_zero,one_mul,hf]⟩,g,?_⟩
  rw [pow_zero,one_mul,hf]
  apply mul_left_cancel₀ (hu.map (ι k)).ne_zero
  rw [mul_inv_cancel₀ (hu.map (ι k)).ne_zero,← map_mul,hg,map_one]


private def pivotPerm (k : Type) [Field k] (i : Fin 2) : Mat (F k) :=
  if i = 0 then ref (F k) else 1

private lemma pivotPerm_sq (i : Fin 2) : pivotPerm k i * pivotPerm k i = 1 := by
  unfold pivotPerm
  split
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ref,Matrix.mul_apply,Fin.sum_univ_two]
  · rw [one_mul]

private lemma pivotPerm_apply (A : Mat (F k)) (i j : Fin 2) :
    ((pivotPerm k i * A) * pivotPerm k j) 1 1 = A i j := by
  fin_cases i <;> fin_cases j <;>
    simp [pivotPerm,ref,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

private lemma pivotPerm_atMost {m : ℕ} {A : Mat (F k)} (h : atMost m A) (i j : Fin 2) :
    atMost m ((pivotPerm k i * A) * pivotPerm k j) := by
  intro p q
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    simp [pivotPerm,ref,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> exact h _ _

private lemma down_prod (A : Mat (F k)) (ha : A.det = 1) (hd : A 1 1 ≠ 0) :
    A = up (A 0 1 / A 1 1) * diag (A 1 1)⁻¹ * down (A 1 0 / A 1 1) := by
  rw [Matrix.det_fin_two] at ha
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [up,diag,down,Matrix.mul_apply,Fin.sum_univ_two,hd]
  all_goals field_simp
  linear_combination ha

variable [CharP k 2]

private lemma diag_rewrite {x : F k} (hx : x ≠ 0) :
    diag x = up x * down x⁻¹ * up x * ref (F k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [up,diag,down,ref,Matrix.mul_apply,Fin.sum_univ_two,hx,CharTwo.add_self_eq_zero]

omit [CharP k 2] in
private lemma diag_mul (x y : F k) : diag (x*y) = diag x * diag y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

lemma intMat.diag {x : F k} (hx : x ≠ 0) (h : pole k 0 x) (hi : pole k 0 x⁻¹) :
    intMat (RankOne.diag x) := by
  rw [diag_rewrite hx]
  exact (((intMat.up h).mul (intMat.down hi)).mul (intMat.up h)).mul intMat.ref

lemma smith (p : F k) (hp : p ≠ 0) (hp1 : pole k 0 (p / t k)) (hp2 : pole k 0 (t k / p))
    (A : Mat (F k)) (m : ℕ) (ha : A.det = 1) (hd : dist A m) :
    ∃ U V, intMat U ∧ intMat V ∧ A = U * diag (p^m) * V := by
  obtain ⟨i,j,hd0,hd1,hd2⟩ := pivot_unit A m ha hd
  let B := pivotPerm k i * A * pivotPerm k j
  have hB : B 1 1 = A i j := pivotPerm_apply _ _ _
  rw [← hB] at hd0 hd1 hd2
  have h0 : B 1 1 ≠ 0 := right_ne_zero_of_mul hd0
  have hdet : B.det = 1 := by
    simp only [B,Matrix.det_mul,ha,pivotPerm]
    split_ifs <;> simp [det_ref]
  have hall := pivotPerm_atMost hd.1 i j
  have hdvd (r s) : pole k 0 (B r s / B 1 1) := by
    rw [← mul_div_mul_left (B r s) (B 1 1) (pow_ne_zero m (val_t_ne (k := k))),div_eq_mul_inv]
    exact pole0_mul (pole_scale (hall r s)) hd2
  let u := p^m * B 1 1
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero m hp) h0
  have hu : pole k 0 u := by
    have he : u = (p / t k)^m * (t k^m * B 1 1) := by
      rw [div_pow]; unfold u; field_simp [val_t_ne]
    rw [he]
    exact pole0_mul (pole0_pow hp1 m) hd1
  have hui : pole k 0 u⁻¹ := by
    have he : u⁻¹ = (t k / p)^m * (t k^m * B 1 1)⁻¹ := by
      rw [div_pow]; unfold u; field_simp [val_t_ne]
    rw [he]
    exact pole0_mul (pole0_pow hp2 m) hd2
  have hperm (l : Fin 2) : intMat (pivotPerm k l) := by
    unfold pivotPerm
    split
    · exact intMat.ref
    · exact intMat.one
  refine ⟨pivotPerm k i * up (B 0 1 / B 1 1) * diag u⁻¹,
    down (B 1 0 / B 1 1) * pivotPerm k j,
    ((hperm i).mul (intMat.up (hdvd 0 1))).mul
      (intMat.diag (inv_ne_zero hu0) hui (by rw [inv_inv]; exact hu)),
    (intMat.down (hdvd 1 0)).mul (hperm j), ?_⟩
  calc
    A = pivotPerm k i * B * pivotPerm k j := by
      unfold B
      rw [mul_assoc _ _ (pivotPerm k j), mul_assoc _ _ (pivotPerm k j), pivotPerm_sq,
        mul_one,← mul_assoc,pivotPerm_sq,one_mul]
    _ = _ := by
      have he : (B 1 1)⁻¹ = u⁻¹ * p^m := by unfold u; field_simp
      have hb := down_prod B hdet h0
      rw [he,diag_mul] at hb
      conv_lhs => rw [hb]
      simp only [mul_assoc]

end RankOne
end

noncomputable section
namespace RankOne
open PowerSeries

variable {k : Type} [Field k] [CharP k 2]

private theorem even_sq (f : O k) (n : ℕ) :
    coeff (2*n) (f^2) = (coeff n f)^2 := by
  rw [← map_frobenius_expand 2 (by decide), coeff_map, coeff_expand_mul]
  rfl

private theorem odd_sq (f : O k) (n : ℕ) :
    coeff (2*n+1) (f^2) = 0 := by
  rw [← map_frobenius_expand 2 (by decide), coeff_map,
    coeff_expand_of_not_dvd 2 (by decide) f (by omega), map_zero]

private theorem even_X_sq (f : O k) (n : ℕ) :
    coeff (2*n) (X*f^2) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, coeff_succ_X_mul, odd_sq]

private theorem odd_X_sq (f : O k) (n : ℕ) :
    coeff (2*n+1) (X*f^2) = (coeff n f)^2 := by
  rw [coeff_succ_X_mul, even_sq]

private theorem red_sep {x y : O k} (h : x^2 + X*y^2 = 0) : x = 0 ∧ y = 0 := by
  constructor
  · ext n
    have he := congrArg (coeff (2*n)) h
    rw [map_add, even_sq, even_X_sq, add_zero,map_zero] at he
    rw [map_zero,sq_eq_zero_iff.mp he]
  · ext n
    have he := congrArg (coeff (2*n+1)) h
    rw [map_add, odd_sq, odd_X_sq, zero_add,map_zero] at he
    rw [map_zero,sq_eq_zero_iff.mp he]

variable [IsAlgClosed k]

private theorem red_split (v : O k) : ∃ x y : O k, v = x^2 + X*y^2 := by
  choose f hf using fun i => IsAlgClosed.exists_pow_nat_eq (coeff i v) zero_lt_two
  refine ⟨mk (fun n => f (2*n)),mk (fun n => f (2*n+1)),?_⟩
  ext n
  by_cases he : n % 2 = 0
  · obtain ⟨i,rfl⟩ : ∃ i, n = 2*i := ⟨n/2,by omega⟩
    rw [map_add,even_sq,even_X_sq,add_zero,coeff_mk,hf]
  · obtain ⟨i,rfl⟩ : ∃ i, n = 2*i+1 := ⟨n/2,by omega⟩
    rw [map_add,odd_sq,odd_X_sq,zero_add,coeff_mk,hf]

private theorem split_integral (r : O k) (hr : coeff 1 r ≠ 0) :
    (∀ v : O k, ∃ x y : O k, v = x^2 + r*y^2) ∧
    (∀ x y : O k, x^2 + r*y^2 = 0 → x = 0 ∧ y = 0) := by
  obtain ⟨a,b,he⟩ := red_split r
  have hb : IsUnit b := by
    have hc := congrArg (coeff (2*0+1)) he
    rw [map_add,odd_sq,odd_X_sq,zero_add,coeff_zero_eq_constantCoeff] at hc
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro hz
    exact hr (hc.trans (sq_eq_zero_iff.mpr hz))
  have hchange (x y : O k) :
      x^2 + r*y^2 = (x+a*y)^2 + X*(b*y)^2 := by
    rw [he,CharTwo.add_sq]
    ring
  constructor
  · intro v
    obtain ⟨p,q,hpq⟩ := red_split v
    obtain ⟨d,hd⟩ := hb.exists_right_inv
    refine ⟨p - a*(d*q),d*q,?_⟩
    rw [hchange, sub_add_cancel,← mul_assoc b,hd,one_mul]
    exact hpq
  · intro x y h
    rw [hchange] at h
    obtain ⟨h1,h2⟩ := red_sep h
    have hy := (mul_eq_zero.mp h2).resolve_left hb.ne_zero
    rw [hy, mul_zero, add_zero] at h1
    exact ⟨h1,hy⟩

omit [CharP k 2] [IsAlgClosed k] in
private theorem split_field {r : O k} (hs : ∀ v : O k, ∃ x y : O k, v = x^2 + r*y^2)
    (v : F k) : ∃ x y : F k, v = x^2 + ι k r*y^2 := by
  obtain ⟨p,q,hq,rfl⟩ := IsFractionRing.div_surjective (O k) v
  have hq' : ι k q ≠ 0 := (map_ne_zero_iff _ val_inj).mpr (nonZeroDivisors.ne_zero hq)
  obtain ⟨x,y,hxy⟩ := hs (p*q)
  refine ⟨ι k x / ι k q, ι k y / ι k q, ?_⟩
  calc
    _ = ι k (p*q)/(ι k q)^2 := by rw [map_mul, sq]; field_simp
    _ = _ := by rw [hxy,map_add,map_pow,map_mul,map_pow,div_pow,div_pow,add_div,mul_div_assoc]

omit [CharP k 2] [IsAlgClosed k] in
private theorem sep_field {r : O k} (hs : ∀ x y : O k, x^2 + r*y^2 = 0 → x = 0 ∧ y = 0)
    (x y : F k) (h : x^2 + ι k r*y^2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · rw [hy,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
    exact ⟨sq_eq_zero_iff.mp h,hy⟩
  obtain ⟨p,q,hq,hdiv⟩ := IsFractionRing.div_surjective (O k) (x/y)
  have hq' : ι k q ≠ 0 := (map_ne_zero_iff _ val_inj).mpr (nonZeroDivisors.ne_zero hq)
  have he : (ι k p / ι k q)^2 + ι k r = 0 := by
    rw [hdiv,div_pow,add_eq_zero_iff_eq_neg,div_eq_iff (pow_ne_zero 2 hy),neg_mul,
      ← add_eq_zero_iff_eq_neg]
    exact h
  rw [div_pow,add_eq_zero_iff_eq_neg,div_eq_iff (pow_ne_zero 2 hq'),neg_mul,
    ← add_eq_zero_iff_eq_neg] at he
  have hp : p^2+r*q^2 = 0 := by
    apply val_inj
    simpa only [map_add,map_pow,map_mul,map_zero] using he
  exact (nonZeroDivisors.ne_zero hq (hs p q hp).2).elim

theorem splitting (r₀ : O k) (hr : PowerSeries.coeff 1 r₀ ≠ 0) :
    ∃ s : Split (ι k r₀), ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v) := by
  obtain ⟨hex,hsep⟩ := split_integral r₀ hr
  choose z h he using split_field hex
  let s : Split (ι k r₀) := ⟨z,h,he,sep_field hsep⟩
  refine ⟨s,?_⟩
  intro v
  constructor
  · rintro ⟨p,hp⟩
    rw [pow_zero,one_mul] at hp
    obtain ⟨x,y,hxy⟩ := hex p
    have huv : (z v - ι k x)^2 + ι k r₀ * (h v - ι k y)^2 = 0 := by
      rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,CharTwo.add_sq,CharTwo.add_sq,
        mul_add, add_add_add_comm, ← he, ← map_pow, ← map_pow, ← map_mul,
        ← map_add, ← hxy, ← hp, CharTwo.add_self_eq_zero]
    obtain ⟨hz,hh⟩ := s.sep _ _ huv
    exact ⟨⟨x, by rw [pow_zero,one_mul]; exact sub_eq_zero.mp hz⟩,
      ⟨y,by rw [pow_zero,one_mul]; exact sub_eq_zero.mp hh⟩⟩
  · rintro ⟨hz,hh⟩
    rw [s.expand v,sq,sq]
    exact pole0_add (pole0_mul hz hz) (pole0_mul (pole0_ι _) (pole0_mul hh hh))

end RankOne
end

noncomputable section
namespace RankOne

open QME

section
variable {K : Type} [Field K] [CharP K 2]

private lemma op_inv {r : D} (hr : root r) (z : K) (X : M K) :
    T r z (T r z X) = X :=
  orbit_inv br_sq br_kill [(r,z)] (by simpa using hr) X

private lemma folded_inv {r : D} (hr : root r) (z : K) (X : M K) :
    folded r z (folded r z X) = X := by
  unfold folded
  split
  · exact op_inv hr _ _
  · rw [pFoldComm r hr, op_inv hr, op_inv ((pFlipRoot _).mpr hr)]

lemma act_inv {w : W K} (hw : valid w) (X : M K) :
    act w.reverse (act w X) = X := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := List.forall_mem_cons.mp hw
    rw [List.reverse_cons,act_append,act_cons,act_nil,act_cons,folded_inv hp,ih hw]

lemma act_mirror {w : W K} (hw : valid w) {X : M K} (h : Mirror X X) :
    Mirror (act w X) (act w X) := by
  induction w with
  | nil => exact h
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := List.forall_mem_cons.mp hw
    have hm := pMirrorStep _ _ _ hp p.2 (ih hw)
    rw [act_cons]
    by_cases he : flip p.1 = p.1
    · rw [he] at hm
      simpa only [folded,ite_eq_left he] using hm
    · have hf := pMirrorStep _ _ _ ((pFlipRoot _).mpr hp) p.2 hm
      rw [pFlipInv,pFoldComm _ hp] at hf
      simpa only [folded,ite_eq_right he] using hf

end

variable {k : Type} [Field k] {u v : W (F k)}

lemma integral.valid (h : integral u) : valid u := fun p hp => (h p hp).1

lemma integral_append (hu : integral u) (hv : integral v) : integral (u++v) :=
  fun p hp => (List.mem_append.mp hp).elim (hu p) (hv p)

lemma integral_reverse (hu : integral u) : integral u.reverse :=
  fun p hp => hu p (List.mem_reverse.mp hp)

lemma integral_nil : integral ([] : W (F k)) := by simp [integral]

lemma integral_lin {x : F k} (hx : pole k 0 x) : integral (lin x) := by
  simp only [integral,lin,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,hx]
  decide +kernel

lemma integral_low {x : F k} (hx : pole k 0 x) : integral (low x) := by
  simp only [integral,low,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,hx]
  decide +kernel

lemma integral_rev (k : Type) [Field k] : integral (rev (F k)) :=
  integral_append (integral_append (integral_lin pole0_one) (integral_low pole0_one))
    (integral_lin pole0_one)

lemma integral_sr (k : Type) [Field k] : integral (sr (F k)) := by
  simp [integral,sr,root_e,root_neg_iff,pole0_one]

lemma integral_sw (k : Type) [Field k] : integral (sw (F k)) := by
  simp [integral,sw,root_theta,root_neg_iff,pole0_one]

lemma pole0_int (n : ℤ) : pole k 0 (n : F k) := ⟨(n : O k),by simp⟩

lemma pole0_sum {α : Type} [Fintype α] {f : α → F k}
    (h : ∀ i, pole k 0 (f i)) : pole k 0 (∑ i, f i) := by
  choose g hg using h
  exact ⟨∑ i, g i, by rw [map_sum,Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hg i⟩

def regular (X : M (F k)) : Prop :=
  (∀ i, pole k 0 (X.1 i)) ∧ ∀ s, pole k 0 (cf s X)

lemma regular_pair {X : M (F k)} (h : regular X) (r : D) : pole k 0 (pair r X) := by
  rw [pair_apply]
  exact pole0_sum fun i => pole0_mul (pole0_int _) (h.1 i)

lemma regular_T {X : M (F k)} (h : regular X) {r : D} (hr : root r)
    {z : F k} (hz : pole k 0 z) : regular (T r z X) := by
  constructor
  · intro i
    simp only [T_apply,Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,fst_br_E _ hr]
    simp only [
      smul_eq_mul,H,E,Pi.zero_apply,mul_zero,add_zero]
    exact pole0_add (h.1 i) (pole0_mul hz (pole0_mul (h.2 _) (pole0_int _)))
  · intro s
    by_cases hs : root s
    · rw [T_apply,map_add,map_add,map_smul,map_smul,cf_br_E _ _ hs hr,cf_E _ _ hs]
      simp only [smul_eq_mul]
      refine pole0_add (pole0_add (h.2 s)
        (pole0_mul hz (pole0_add (h.2 _) ?_)))
        (pole0_mul (pole0_mul (by rw [sq]; exact pole0_mul hz hz) (h.2 _)) ?_)
      · split
        · exact regular_pair h _
        · exact pole0_zero
      · split
        · exact pole0_one
        · exact pole0_zero
    · rw [cf_nonroot _ hs]
      exact pole0_zero

lemma act_regular (hu : integral u) {X : M (F k)} (h : regular X) : regular (act u X) := by
  induction u with
  | nil => exact h
  | cons p u ih =>
    obtain ⟨⟨hp,hz⟩,hu⟩ := List.forall_mem_cons.mp hu
    rw [act_cons,folded]
    split
    · exact regular_T (ih hu) hp hz
    · exact regular_T (regular_T (ih hu) hp hz) ((pFlipRoot _).mpr hp) hz

variable [CharP k 2]

lemma act_mem_base (hu : integral u) {X : M (F k)} (h : X ∈ base k) : act u X ∈ base k :=
  ⟨act_mirror hu.valid h.1,act_regular hu h.2⟩

lemma act_base {w : W (F k)} (hw : integral w) : act w '' base k = base k := by
  ext X
  constructor
  · rintro ⟨Y,hY,rfl⟩
    exact act_mem_base hw hY
  · intro hX
    refine ⟨act w.reverse X,act_mem_base (integral_reverse hw) hX,?_⟩
    simpa only [List.reverse_reverse] using act_inv (integral_reverse hw).valid X

end RankOne
end

noncomputable section
namespace RankOne

variable {k : Type} [Field k] {x y : F k} {m : ℕ}

lemma pole_scale_iff : pole k m x ↔ pole k 0 (t k ^ m * x) := by
  simp [pole]

private lemma pole_add_eq (hx : pole k m x) (hy : pole k m y) : pole k m (x+y) := by
  rw [pole_scale_iff,mul_add]
  exact pole0_add (pole_scale hx) (pole_scale hy)

private lemma pole_mul_left (hx : pole k 0 x) (hy : pole k m y) : pole k m (x*y) := by
  rw [pole_scale_iff,mul_left_comm]
  exact pole0_mul hx (pole_scale hy)

private lemma pole_mul_right (hx : pole k m x) (hy : pole k 0 y) : pole k m (x*y) := by
  rw [mul_comm]
  exact pole_mul_left hy hx

lemma atMost_left {A B : Mat (F k)} (ha : atMost 0 A) (hb : atMost m B) :
    atMost m (A*B) := by
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact pole_add_eq (pole_mul_left (ha _ _) (hb _ _)) (pole_mul_left (ha _ _) (hb _ _))

lemma atMost_right {A B : Mat (F k)} (ha : atMost m A) (hb : atMost 0 B) :
    atMost m (A*B) := by
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact pole_add_eq (pole_mul_right (ha _ _) (hb _ _)) (pole_mul_right (ha _ _) (hb _ _))

lemma intMat.inverse_pair [CharP k 2] {A : Mat (F k)} (ha : intMat A) :
    atMost 0 A ∧ ∃ B, atMost 0 B ∧ B*A = 1 ∧ A*B = 1 := by
  apply ha (fun A => atMost 0 A ∧ ∃ B, atMost 0 B ∧ B*A = 1 ∧ A*B = 1)
  · have h1 : atMost 0 (1 : Mat (F k)) := by
      intro i j
      rw [Matrix.one_apply]
      split
      · exact pole0_one
      · exact pole0_zero
    exact ⟨h1,1,h1,one_mul _,one_mul _⟩
  · intro z hz
    have h : atMost 0 (RankOne.up z) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [RankOne.up] <;>
        first | exact pole0_one | exact pole0_zero | exact hz
    have he : RankOne.up z * RankOne.up z = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [RankOne.up,Matrix.mul_apply,Fin.sum_univ_two,CharTwo.add_self_eq_zero]
    exact ⟨h,RankOne.up z,h,he,he⟩
  · have h : atMost 0 (RankOne.ref (F k)) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [RankOne.ref] <;> first | exact pole0_one | exact pole0_zero
    have he : RankOne.ref (F k) * RankOne.ref (F k) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [RankOne.ref,Matrix.mul_apply,Fin.sum_univ_two]
    exact ⟨h,RankOne.ref (F k),h,he,he⟩
  · rintro X Y ⟨hx,U,hu,hux,hxu⟩ ⟨hy,V,hv,hvy,hyv⟩
    refine ⟨atMost_left hx hy,V*U,atMost_left hv hu,?_,?_⟩
    · rw [mul_assoc,← mul_assoc U,hux,one_mul,hvy]
    · rw [mul_assoc,← mul_assoc Y,hyv,one_mul,hxu]

lemma pole_mono_inv (n : ℕ) (h : pole k n (t k ^ m)⁻¹) : m ≤ n := by
  by_contra! hlt
  obtain ⟨q,hq⟩ := h
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  rw [← div_eq_mul_inv,div_eq_iff (pow_ne_zero m val_t_ne), hd, pow_add,pow_succ] at hq
  have he : 1 = ι k q * (t k * t k^d) := by
    apply mul_left_cancel₀ (pow_ne_zero n val_t_ne)
    rw [mul_one]
    apply hq.trans
    ring
  have hf : (1 : O k) = q * (PowerSeries.X * PowerSeries.X^d) := by
    apply val_inj
    rw [map_one,map_mul,map_mul,map_pow]
    exact he
  have hf' := congrArg PowerSeries.constantCoeff hf
  simp at hf'

lemma dist_diag (p : F k) (hp : p ≠ 0) (hp1 : pole k 0 (p / t k)) (hp2 : pole k 0 (t k / p))
    (m : ℕ) : dist (diag (p^m)) m := by
  have ht : pole k 0 (t k) := pole0_ι _
  have hreg : pole k 0 p := by
    simpa only [div_mul_cancel₀ p (val_t_ne (k := k))] using pole0_mul hp1 ht
  have hl : pole k m (p^m) := pole_scale_iff.mpr
    (pole0_mul (pole0_pow ht m) (pole0_pow hreg m))
  have hr : pole k m (p^m)⁻¹ := by
    rw [pole_scale_iff,← div_eq_mul_inv,← div_pow]
    exact pole0_pow hp2 m
  constructor
  · intro i j
    have hz : pole k m 0 := ⟨0,by simp⟩
    fin_cases i <;> fin_cases j <;> simp [diag] <;> first | exact hl | exact hr | exact hz
  · intro n hn
    have h : pole k n (p^m)⁻¹ := hn 1 1
    apply pole_mono_inv n (k := k)
    have he : (t k ^ m)⁻¹ = (p / t k)^m * (p^m)⁻¹ := by
      rw [div_pow]
      field_simp
    rw [he]
    exact pole_mul_left (pole0_pow hp1 m) h

lemma smith_dist [CharP k 2] (p : F k) (hp : p ≠ 0)
    (hp1 : pole k 0 (p / t k)) (hp2 : pole k 0 (t k / p))
    (m : ℕ) (U V : Mat (F k)) (hU : intMat U) (hV : intMat V) :
    dist (U * diag (p^m) * V) m := by
  obtain ⟨hu,Y,hy,hyu,_⟩ := hU.inverse_pair
  obtain ⟨hv,Z,hz,_,hvz⟩ := hV.inverse_pair
  have hd := dist_diag p hp hp1 hp2 m
  refine ⟨atMost_right (atMost_left hu hd.1) hv, fun n hn => hd.2 n ?_⟩
  have h := atMost_left hy (atMost_right hn hz)
  rwa [mul_assoc _ V,hvz,mul_one,← mul_assoc,hyu,one_mul] at h

end RankOne
end
