import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Actions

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
open QME

variable {k : Type} [Field k]
  {f g h : M (F k) → M (F k)}

lemma same.refl (f : M (F k) → M (F k)) : same f f := rfl

lemma same.symm (h : same f g) : same g f := Eq.symm h

lemma same.trans (hfg : same f g) (hgh : same g h) : same f h := Eq.trans hfg hgh

lemma same.left (hfg : same f g) (p : M (F k) → M (F k)) : same (p ∘ f) (p ∘ g) := by
  unfold same at *
  rw [Set.image_comp,Set.image_comp,hfg]

lemma same.right (hfg : same f g) (hh : same h id) : same (f ∘ h) (g ∘ h) := by
  unfold same at *
  rw [Set.image_comp,Set.image_comp,hh,Set.image_id]
  exact hfg

lemma same.act_right [CharP k 2] (f : M (F k) → M (F k)) {u} (hu : integral (k := k) u) :
    same (f ∘ act u) f := by
  rw [same,Set.image_comp,act_base hu]

lemma same.act_id [CharP k 2] {u} (hu : integral (k := k) u) : same (act u) id := by
  rw [same,act_base hu,Set.image_id]

lemma pole0_zpow {p : F k} (hp : pole k 0 p) (hi : pole k 0 p⁻¹) (d : ℤ) :
    pole k 0 (p^d) := by
  cases d with
  | ofNat n => simpa using pole0_pow hp n
  | negSucc n => rw [zpow_negSucc,← inv_pow]; exact pole0_pow hi _

section
variable {K : Type} [Field K]

lemma cf_tor (p : K) (m : ℕ) (X : M K) (r : D) :
    cf r (tor p m X) = p^(shift m r)*cf r X := by
  by_cases hr : root r
  · rw [cf_apply _ hr, cf_apply _ hr]; rfl
  · rw [cf_nonroot _ hr,cf_nonroot _ hr,mul_zero]

lemma tor_mirror (p : K) (m : ℕ) {X : M K} (h : Mirror X X) :
    Mirror (tor p m X) (tor p m X) := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,fun s => ?_⟩
  rw [cf_tor,cf_tor,h.2.2.2.2.2.2 s]
  rfl

lemma tor_mul (p q : K) (m : ℕ) (X : M K) :
    tor p m (tor q m X) = tor (p*q) m X := by
  refine M_ext rfl (fun r _ => ?_)
  rw [cf_tor,cf_tor,cf_tor,mul_zpow,mul_assoc]

lemma tor_zero (p : K) (X : M K) : tor p 0 X = X := by
  refine M_ext rfl (fun r _ => ?_)
  simp [cf_tor,shift]

end

lemma tor_mem_base {p : F k} (hp : pole k 0 p) (hi : pole k 0 p⁻¹)
    (m : ℕ) {X : M (F k)} (hX : X ∈ base k) : tor p m X ∈ base k := by
  refine ⟨tor_mirror _ _ hX.1, hX.2.1, fun r => ?_⟩
  rw [cf_tor]
  exact pole0_mul (pole0_zpow hp hi _) (hX.2.2 _)

private lemma tor_subset {p q : F k} (h : pole k 0 (p/q)) (hi : pole k 0 (q/p))
    (hq : q ≠ 0) (m : ℕ) : tor p m '' base k ⊆ tor q m '' base k := by
  rintro _ ⟨X,hX,rfl⟩
  refine ⟨tor (p/q) m X, tor_mem_base h (by rw [inv_div]; exact hi) m hX, ?_⟩
  rw [tor_mul,mul_div_cancel₀ _ hq]

lemma same_tor (p : F k) (hp1 : pole k 0 (p/t k)) (hp2 : pole k 0 (t k/p))
    (hp : p ≠ 0) (m : ℕ) : same (tor p m) (tor (t k) m) :=
  Set.Subset.antisymm (tor_subset hp1 hp2 val_t_ne m) (tor_subset hp2 hp1 hp m)

end RankOne
end

noncomputable section
namespace RankOne.RawBridge
open QME

def unit (i j : Fin 6) := if i = j then (1 : ℤ) else 0
def Dform (a b : D) : ℤ :=
  (∑ i, a i * b i) - a 0 * b 1 - a 0 * b 2 - a 2 * b 3 - a 0 * b 4 - a 4 * b 5
def vRoot (r : D) := Dform r r = 1
instance (r : D) : Decidable (vRoot r) := inferInstanceAs (Decidable (Dform r r = 1))

lemma unit_eq : unit = e := by
  funext i j
  simp only [unit,e,eq_comm]

lemma pair_eq (r s : D) : Dform r s + Dform s r = b r s := by
  norm_num [Dform,b,C,Fin.sum_univ_six]; ring

lemma vRoot_eq (r : D) : vRoot r ↔ root r := by
  rw [vRoot,root,← pair_eq]
  omega

lemma Dform_pair (r : D) (i : Fin 6) :
    Dform r (unit i) + Dform (unit i) r = C r i := by
  rw [pair_eq,unit_eq,b_e_right]

variable {K : Type} [Field K]

def vStep (v : Raw K) (r : D) (z : K) : Raw K :=
  let h := ∑ j, ((Dform r (unit j) + Dform (unit j) r : ℤ) : K) * v.1 j
  ((fun j : Fin 6 => v.1 j - z * v.2 (-r) * (r j : K)),
   (fun s : D => if vRoot s then v.2 s +
     (if s = r then z ^ 2 * v.2 (-r) - z * h else 0) +
     (if vRoot (s - r) then z * v.2 (s - r) else 0) else 0))

def vMove (v : Raw K) (p : D × K) : Raw K :=
  if flip p.1 = p.1 then vStep v p.1 p.2 else vStep (vStep v p.1 p.2) (flip p.1) p.2

def vAct (w : W K) (v : Raw K) : Raw K := w.reverse.foldl vMove v

def vTor (p : K) (m : ℕ) (v : Raw K) : Raw K :=
  (v.1, fun s => p ^ shift m s * v.2 s)

def vPsi (r : K) (v : Raw K) := v.2 (unit 0) + v.2 (unit 2) + v.2 (unit 3) + r * v.2 (-ρ)

def vInv (v : Raw K) : Prop :=
  v.1 2 = v.1 4 ∧ v.1 3 = v.1 5 ∧
  ∀ s, v.2 (flip s) = v.2 s ∧ (¬ vRoot s → v.2 s = 0)

lemma vInv_emb (v : M K) : vInv (emb v) ↔ Mirror v v := by
  change (v.1 2 = v.1 4 ∧ v.1 3 = v.1 5 ∧
    ∀ s, cf (flip s) v = cf s v ∧ (¬ vRoot s → cf s v = 0)) ↔ _
  constructor
  · rintro ⟨h2,h3,hc⟩
    exact ⟨rfl,rfl,h2,h3,h2.symm,h3.symm,fun s => (hc s).1⟩
  · rintro ⟨_,_,h2,h3,_,_,hc⟩
    exact ⟨h2,h3,fun s => ⟨hc s,fun h => cf_nonroot _ (mt (vRoot_eq s).mpr h) v⟩⟩

def takeM (v : Raw K) : M K := (v.1,fun s => v.2 s.1)

lemma emb_takeM {v : Raw K} (hv : vInv v) : emb (takeM v) = v := by
  refine Prod.ext rfl ?_
  funext s
  change cf s (takeM v) = v.2 s
  by_cases hs : root s
  · exact cf_apply s hs _
  · rw [cf_nonroot _ hs,(hv.2.2 s).2 (mt (vRoot_eq _).mp hs)]

lemma vTor_emb (p : K) (m : ℕ) (x : M K) :
    vTor p m (emb x) = emb (tor p m x) := by
  refine Prod.ext rfl ?_
  funext s
  change p ^ shift m s * cf s x = cf s (tor p m x)
  by_cases hs : root s
  · rw [cf_apply _ hs,cf_apply _ hs]; rfl
  · rw [cf_nonroot _ hs,cf_nonroot _ hs,mul_zero]

lemma vPsi_emb (r : K) (x : M K) : vPsi r (emb x) = ψ r x := by
  unfold vPsi
  rw [unit_eq]
  rfl

variable [CharP K 2]

lemma vStep_eq (v : Raw K) (r : D) (z : K) : vStep v r z = rawAct v (r,z) := by
  apply Prod.ext
  · funext i
    simp only [vStep,rawAct,sub_eq_add_neg,CharTwo.neg_eq]
    ring
  · funext s
    simp only [vStep,rawAct,Dform_pair,vRoot_eq,sub_eq_add_neg,CharTwo.neg_eq]
    split_ifs <;> ring

lemma vMove_emb (v : M K) (p : D × K) (hp : root p.1) :
    vMove (emb v) p = emb (folded p.1 p.2 v) := by
  simp only [vMove,folded,vStep_eq]
  split
  · rw [emb_T _ _ hp]
  · rw [emb_T _ _ ((pFlipRoot _).mpr hp),emb_T _ _ hp]

lemma vAct_emb {w : W K} (hw : valid w) (v : M K) : vAct w (emb v) = emb (act w v) := by
  induction w with
  | nil => rw [act_nil]; rfl
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := List.forall_mem_cons.mp hw
    rw [vAct,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,act_cons,
      ← vAct,ih hw,vMove_emb _ _ hp]

end RankOne.RawBridge
end

noncomputable section
namespace RankOne.RawBridge
open QME

variable {k : Type} [Field k]

def vBase (k : Type) [Field k] : Set (Raw (F k)) := {x |
  vInv x ∧ (∀ i, pole k 0 (x.1 i)) ∧ (∀ s, pole k 0 (x.2 s))}

def vConst (v : Raw (F k)) : Prop :=
  vInv v ∧ v ≠ 0 ∧ (∀ i, v.1 i ∈ Set.range (c k)) ∧ (∀ s, v.2 s ∈ Set.range (c k))

def vInt (w : W (F k)) : Prop := ∀ p ∈ w, vRoot p.1 ∧ pole k 0 p.2
def vLev (w : W (F k)) : Prop :=
  ∀ p ∈ w, vRoot p.1 ∧ p.1 1 = 0 ∧ (∀ i, 0 ≤ p.1 i) ∧ p.2 ∈ Set.range (c k)
def vSame (g h : Raw (F k) → Raw (F k)) : Prop := g '' vBase k = h '' vBase k
def vPos (g : Raw (F k) → Raw (F k)) (m : ℕ) : Prop :=
  ∃ w : W (F k), vInt w ∧ vSame g (vAct w ∘ vTor (t k) m)
def vG (r : F k) (w : List (Cell (F k))) := vAct (w.flatMap (cell r))
def vFlag (r : F k) (m : ℕ) (v : Raw (F k)) : Prop :=
  ∃ (w : List (Cell (F k))) (u : W (F k)) (z : k), dist (proj r w) m ∧ vInt u ∧
    vSame (vG r w) (vAct u ∘ vTor (t k) 2) ∧ z ≠ 0 ∧
    ∃ h ∈ vBase k, vAct u (rawE (-θ)) = c k z • v + t k • h

lemma vInt_iff (u : W (F k)) : vInt u ↔ integral u := by simp only [vInt,integral,vRoot_eq]
lemma vLev_iff (u : W (F k)) : vLev u ↔ lev u := by simp only [vLev,lev,vRoot_eq]

lemma vConst_emb (x : M (F k)) : vConst (emb x) ↔ constant x := by
  have he : emb x ≠ 0 ↔ x ≠ 0 := (map_ne_zero_iff _ emb_inj)
  rw [vConst,constant,vInv_emb,he]
  rfl

lemma vConst_ex {v : Raw (F k)} (hv : vConst v) : ∃ x, constant x ∧ emb x = v := by
  have he := emb_takeM hv.1
  exact ⟨_, (vConst_emb _).mp (he.symm ▸ hv),he⟩

lemma vBase_emb (x : M (F k)) : emb x ∈ vBase k ↔ x ∈ base k := by
  change (vInv (emb x) ∧ _ ∧ _) ↔ _
  rw [vInv_emb]
  rfl

lemma vBase_ex {v : Raw (F k)} (hv : v ∈ vBase k) : ∃ x ∈ base k, emb x = v := by
  have he := emb_takeM hv.1
  exact ⟨_, (vBase_emb _).mp (he.symm ▸ hv),he⟩

def transports (h : Raw (F k) → Raw (F k)) (g : M (F k) → M (F k)) : Prop :=
  ∀ x, h (emb x) = emb (g x)

lemma trans_image {h : Raw (F k) → Raw (F k)} {g : M (F k) → M (F k)}
    (hh : transports h g) : h '' vBase k = emb '' (g '' base k) := by
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨x,hx,rfl⟩ := vBase_ex hv
    exact ⟨_,⟨x,hx,rfl⟩,(hh x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_, (vBase_emb _).mpr hx,hh x⟩

lemma vSame_iff {h₁ h₂ : Raw (F k) → Raw (F k)} {g₁ g₂ : M (F k) → M (F k)}
    (h1 : transports h₁ g₁) (h2 : transports h₂ g₂) : vSame h₁ h₂ ↔ same g₁ g₂ := by
  rw [vSame, same, trans_image h1, trans_image h2]
  exact (Set.image_injective.mpr emb_inj).eq_iff

variable [CharP k 2]

lemma trans_G (r : F k) (w : List (Cell (F k))) : transports (vG r w) (G r w) :=
  vAct_emb (valid_g r w)

lemma trans_act {u : W (F k)} (hu : integral u) (m : ℕ) :
    transports (vAct u ∘ vTor (t k) m) (act u ∘ tor (t k) m) := by
  intro x
  rw [Function.comp_apply,Function.comp_apply,vTor_emb,vAct_emb hu.valid]

lemma vPos_iff {h : Raw (F k) → Raw (F k)} {g : M (F k) → M (F k)}
    (hh : transports h g) (m : ℕ) : vPos h m ↔ pos g m := by
  constructor
  · rintro ⟨w,hw,he⟩
    have h := (vInt_iff _).mp hw
    exact ⟨w,h,(vSame_iff hh (trans_act h m)).mp he⟩
  · rintro ⟨w,hw,he⟩
    exact ⟨w,(vInt_iff _).mpr hw,(vSame_iff hh (trans_act hw m)).mpr he⟩

lemma vFlag_iff (r : F k) (m : ℕ) (x : M (F k)) : vFlag r m (emb x) ↔ flag r m x := by
  constructor
  · rintro ⟨w,u,z,hd,hu,hs,hz,h,hh,he⟩
    have hi := (vInt_iff _).mp hu
    obtain ⟨y,hy,rfl⟩ := vBase_ex hh
    refine ⟨w,u,z,hd,hi,(vSame_iff (trans_G _ _) (trans_act hi 2)).mp hs,hz,y,hy,?_⟩
    rw [← emb_E _ ((root_neg_iff _).mpr root_theta),vAct_emb hi.valid,← map_smul,
      ← map_smul,← map_add] at he
    exact emb_inj he
  · rintro ⟨w,u,z,hd,hu,hs,hz,h,hh,he⟩
    refine ⟨w,u,z,hd,(vInt_iff _).mpr hu,(vSame_iff (trans_G _ _) (trans_act hu 2)).mpr hs,
      hz,emb h,(vBase_emb _).mpr hh,?_⟩
    rw [← emb_E _ ((root_neg_iff _).mpr root_theta),vAct_emb hu.valid,he,map_add,map_smul,map_smul]

end RankOne.RawBridge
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

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

lemma raw_tor (p : K) (m : ℕ) (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    tor p m (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
      raw i (u0*p^(shift m (block i 0))) (u1*p^(shift m (block i 1)))
        (u2*p^(shift m (block i 2))) (u3*p^(shift m (block i 3)))
        (u4*p^(shift m (block i 4))) (u5*p^(shift m (block i 5)))
        (u6*p^(shift m (block i 6))) (u7*p^(shift m (block i 7))) := by
  simp only [raw,map_add,map_smul,tor_E,smul_smul]

lemma block_coords (i : Fin 4) :
    block i 0 0 = -2 ∧ block i 0 1 = -1 ∧ block i 1 0 = -1 ∧ block i 1 1 = -1 ∧
    block i 2 0 = -1 ∧ block i 2 1 = 0 ∧ block i 3 0 = 0 ∧ block i 3 1 = 0 ∧
    block i 4 0 = 0 ∧ block i 4 1 = 0 ∧ block i 5 0 = 1 ∧ block i 5 1 = 0 ∧
    block i 6 0 = 1 ∧ block i 6 1 = 1 ∧ block i 7 0 = 2 ∧ block i 7 1 = 1 := by
  revert i
  decide +kernel

lemma raw_even (p : K) (n : ℕ) (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    tor p (2*n) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
      raw i (u0*(p^n)⁻¹) (u1*(p^n)⁻¹) u2 u3 u4 u5 (u6*p^n) (u7*p^n) := by
  obtain ⟨_,a,_,b,_,c,_,d,_,e,_,f,_,g,_,h⟩ := block_coords i
  rw [raw_tor]
  simp [shift,a,b,c,d,e,f,g,h]

lemma raw_odd {p : K} (hp : p ≠ 0) (n : ℕ) (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    tor p (2*n+1) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
      raw i (u0*((p^n)⁻¹*p⁻¹)) (u1*(p^n)⁻¹) (u2*p⁻¹)
        u3 u4 (u5*p) (u6*p^n) (u7*(p^n*p)) := by
  obtain ⟨a,b,c,d,e,f,g,h,j,k,l,o,t,u,v,w⟩ := block_coords i
  rw [raw_tor]
  simp only [shift,show (2*n+1)/2 = n by omega,show (2*n+1) % 2 = 1 by omega,
    a,b,c,d,e,f,g,h,j,k,l,o,t,u,v,w]
  norm_num [zpow_add₀ hp]

variable [CharP K 2] {r : K}

namespace Split
variable (s : Split r)

omit [CharP K 2] in
include s in
lemma nz : r ≠ 0 := by
  intro h
  exact one_ne_zero (s.sep 0 1 (by simp [h])).2

lemma lift_diag (p : K) (q : Quad K) :
    s.lift (diag p) q =
      ⟨s.m p q.x, s.m p⁻¹ q.y, q.s + s.m (p⁻¹ * s.h p ^ 2) q.v, q.v⟩ := by
  simp [lift,diag,twist,s.zero.2,s.m_zero]

lemma even_diag (n : ℕ) (i : Fin 4) (q : Quad K) :
    vec i r (s.lift (diag (r^(2*n))) q) = tor r (2*n) (vec i r q) := by
  rw [s.lift_diag,vec,vec,raw_even,show r^(2*n) = (r^n)^2 by rw [← pow_mul,Nat.mul_comm],
    ← inv_pow]
  simp only [m,LinearMap.coe_mk,AddHom.coe_mk,(s.sq _).1,(s.sq _).2,mul_zero,
    zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,add_zero,s.zero.1,s.zero.2,
    Prod.fst_add,Prod.snd_add]
  congr 1 <;> ring

lemma odd_diag (n : ℕ) (i : Fin 4) (q : Quad K) :
    vec i r (s.lift (diag (r^(2*n+1))) q) =
      tor r (2*n+1) (act (rev K) (vec i r q)) := by
  have hp := s.nz
  let u := r^n
  let p := r^(2*n+1)
  have he : p = u^2*r := by
    rw [show p = _ from pow_succ r (2*n),← pow_mul,Nat.mul_comm]
  have hz := s.unique p 0 u (by rw [he]; ring)
  have hm := s.unique p⁻¹ 0 (u⁻¹*r⁻¹) (by rw [he]; dsimp [u]; field_simp;ring)
  have ht : p⁻¹ * u^2 = r⁻¹ := by rw [he]; dsimp [u]; field_simp
  have hj := s.unique r⁻¹ 0 r⁻¹ (by field_simp;ring)
  rw [s.lift_diag,hz.2,ht,vec,vec,raw_rev,raw_odd hp]
  dsimp only [p,u] at hz hm
  simp only [m,LinearMap.coe_mk,AddHom.coe_mk,hz.1,hz.2,hm.1,hm.2,hj.1,hj.2,
    zero_mul,zero_add,add_zero,Prod.fst_add,Prod.snd_add]
  congr 1 <;> field_simp
  all_goals first | linear_combination q.v.1 * (CharTwo.two_eq_zero (R := K)) |
    linear_combination q.v.2 * (CharTwo.two_eq_zero (R := K))

lemma diag_vec (m : ℕ) (i : Fin 4) (q : Quad K) :
    vec i r (s.lift (diag (r^m)) q) =
      tor r m (act (if m % 2=0 then [] else rev K) (vec i r q)) := by
  by_cases h : m % 2=0
  · rw [ite_eq_left h,act_nil]
    simpa only [show 2*(m/2) = m by omega] using s.even_diag (m/2) i q
  · rw [ite_eq_right h]
    simpa only [show 2*(m/2)+1 = m by omega] using s.odd_diag (m/2) i q
end Split

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

def shear (α : K) : Pair K →ₗ[K] Pair K where
  toFun p := (p.1,p.2+α*p.1)
  map_add' := by
    intro x y
    ext <;> simp only [Prod.fst_add,Prod.snd_add]
    ring
  map_smul' := by
    intro c x
    ext <;> simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_mul]
    ring

def skew (α : K) (q : Quad K) : Quad K :=
  ⟨shear α q.x,shear α q.y,shear α q.s,shear α q.v⟩

variable [CharP K 2] {r : K}
lemma shear_twice (α : K) (p : Pair K) : shear α (shear α p) = p := by
  simp [shear,add_assoc,CharTwo.add_self_eq_zero]

lemma skew_twice (α : K) (q : Quad K) : skew α (skew α q) = q := by
  simp [skew,shear_twice]

lemma lin_vec (α r : K) (i : Fin 4) (q : Quad K) :
    act (lin α) (vec i r q) = vec i (r+α^2) (skew α q) := by
  rw [vec,raw_lin,vec]
  simp only [skew,shear,LinearMap.coe_mk,AddHom.coe_mk]
  congr 1
  all_goals first | ring1 | linear_combination α*q.s.2*(CharTwo.two_eq_zero (R := K))

lemma lin_vec_rev (α r : K) (i : Fin 4) (q : Quad K) :
    act (lin α) (vec i (r+α^2) q) = vec i r (skew α q) := by
  rw [lin_vec,add_assoc,CharTwo.add_self_eq_zero,add_zero]

namespace Split
variable (s : Split r)

def adjust (α : K) : Split (r+α^2) where
  z x := s.z x + α*s.h x
  h := s.h
  expand x := by
    linear_combination s.expand x -
      (α*s.z x*s.h x + α^2*s.h x^2) * (CharTwo.two_eq_zero (R := K))
  sep x y h := by
    have hx : (x+α*y)^2 + r*y^2 = 0 := by
      linear_combination h + x*α*y*(CharTwo.two_eq_zero (R := K))
    obtain ⟨hx',hy⟩ := s.sep _ _ hx
    exact ⟨by simpa only [hy,mul_zero,add_zero] using hx',hy⟩

lemma m_adjust (α x : K) (p : Pair K) :
    (s.adjust α).m x (shear α p) = shear α (s.m x p) := by
  ext <;> simp only [m,adjust,shear,LinearMap.coe_mk,AddHom.coe_mk]
  · linear_combination α*s.h x*p.1*(CharTwo.two_eq_zero (R := K))
  · linear_combination α^2*s.h x*p.1*(CharTwo.two_eq_zero (R := K))

lemma lift_adjust (α : K) (A : Mat K) (q : Quad K) :
    (s.adjust α).lift A (skew α q) = skew α (s.lift A q) := by
  simp only [lift,skew,s.m_adjust,map_add]
  rfl

end Split

theorem g_conj (s : Split r) (α : K) (v w : List (Cell K))
    (h : proj r v = proj (r+α^2) w) (X : M K) :
    G r v (act (lin α) X) = act (lin α) (G (r+α^2) w X) := by
  have hf := (g_preserves r v).comp (act_preserves (lin α) (valid_lin α))
  have hg := (act_preserves (lin α) (valid_lin α)).comp (g_preserves (r+α^2) w)
  suffices (G r v).comp (act (lin α)) = (act (lin α)).comp (G (r+α^2) w) from
    LinearMap.congr_fun this X
  apply agree hf hg (r+α^2)
  intro i q
  rw [LinearMap.comp_apply,LinearMap.comp_apply,lin_vec_rev,g_vec s,
    g_vec (s.adjust α),lin_vec_rev,h]
  have hh := s.lift_adjust α (proj (r+α^2) w) (skew α q)
  rw [skew_twice] at hh
  rw [hh,skew_twice]

theorem g_diag (s : Split r) (α : K) (m : ℕ) (w : List (Cell K))
    (h : proj r w = diag ((r+α^2)^m)) (X : M K) :
    G r w X = act (lin α) (tor (r+α^2) m (act (if m % 2=0 then [] else rev K) (act (lin α) X))) := by
  have hl := act_preserves (lin α) (valid_lin α)
  have hv : valid (if m % 2=0 then [] else rev K) := by
    split
    · simp [valid]
    · exact valid_rev
  have ht := tor_preserves (s.adjust α).nz m
  have hg := hl.comp (ht.comp ((act_preserves _ hv).comp hl))
  suffices G r w = (act (lin α)).comp ((tor (r+α^2) m).comp
    ((act (if m % 2=0 then [] else rev K)).comp (act (lin α)))) by
    rw [this,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  apply agree (g_preserves _ _) hg r
  intro i q
  rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,lin_vec,
    ← (s.adjust α).diag_vec, s.lift_adjust,lin_vec_rev,skew_twice,g_vec s,h]

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {K : Type} [Field K]

lemma valid_sr : valid (sr K) := by simp [valid,sr,root_e,root_neg_iff]

lemma sr_exp (X : M K) :
    act (sr K) X = T (e 1) 1 (T (-e 1) 1 (T (e 1) 1 X)) := by
  simp only [sr,act_cons,act_nil,folded,
    ite_eq_left (show flip (e 1) = e 1 by decide +kernel),
    ite_eq_left (show flip (-e 1) = -e 1 by decide +kernel)]

lemma raw_sr_middle (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    T (-e 1) 1 (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 (u1+u2) u2 u3 u4 (u5+u6) u6 u7 := by
  have h : ∀ i : Fin 4,
      0 ≤ b (-e 1) (block i 0) ∧
      0 ≤ b (-e 1) (block i 1) ∧
      -e 1 + block i 2 = block i 1 ∧
      0 ≤ b (-e 1) (block i 3) ∧
      0 ≤ b (-e 1) (block i 4) ∧
      0 ≤ b (-e 1) (block i 5) ∧
      -e 1 + block i 6 = block i 5 ∧
      0 ≤ b (-e 1) (block i 7) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h i
  have hr := (root_neg_iff _).mpr (root_e 1)
  simp only [raw,map_add,map_smul,
    turn_stay (K := K) hr (block_root i 0) h0 1,turn_stay (K := K) hr (block_root i 1) h1 1,
    turn_shift (K := K) hr (block_root i 2) h2 (block_root i 1) 1,
    turn_stay (K := K) hr (block_root i 3) h3 1,turn_stay (K := K) hr (block_root i 4) h4 1,
    turn_stay (K := K) hr (block_root i 5) h5 1,
    turn_shift (K := K) hr (block_root i 6) h6 (block_root i 5) 1,
    turn_stay (K := K) hr (block_root i 7) h7 1,add_smul,smul_add,one_smul]
  abel

lemma lin_root (α : K) : act (lin α) (E (-θ)) = E (-θ) := by
  have ht := (root_neg_iff _).mpr root_theta
  rw [lin_exp,
    turn_stay (s := rc) (by decide +kernel) ht (by decide +kernel),
    turn_stay (s := rd) (by decide +kernel) ht (by decide +kernel),
    turn_stay (s := rb) (by decide +kernel) ht (by decide +kernel)]

variable [CharP K 2]

lemma raw_sr (i : Fin 4) (u0 u1 u2 u3 u4 u5 u6 u7 : K) :
    act (sr K) (raw i u0 u1 u2 u3 u4 u5 u6 u7) =
    raw i u0 u2 u1 u3 u4 u6 u5 u7 := by
  have he : ∀ i : Fin 4, e 1 = turn i 0 := by decide +kernel
  rw [sr_exp,show T (e 1) (1:K) = T (turn i 0) 1 by rw [he i],raw0,raw_sr_middle,raw0]
  have h3 : (3:K) = 1 := by linear_combination CharTwo.two_eq_zero (R := K)
  congr 1 <;> ring_nf <;> simp [CharTwo.two_eq_zero (R := K),h3]

lemma sr_root (K : Type) [Field K] [CharP K 2] :
    act (sr K) (E (-θ)) = E (-(a 13)) := by
  have he := root_e 1
  have hn := (root_neg_iff _).mpr he
  have ht := (root_neg_iff _).mpr root_theta
  have ha : root (-(a 13)) := by decide +kernel
  rw [sr_exp,turn_shift he ht (by decide +kernel) ha,map_add,one_smul,
    turn_stay hn ht (by decide +kernel),turn_shift hn ha (by decide +kernel) ht,
    one_smul,add_comm (E (-(a 13)) : M K),← add_assoc,double0,zero_add,
    turn_stay he ha (by decide +kernel)]

lemma sr_tor {p : K} (hp : p ≠ 0) (X : M K) :
    tor p 1 X = act (sr K) (tor p 2 (act (sr K) X)) := by
  have hs := act_preserves (sr K) valid_sr
  have he : tor p 1 = (act (sr K)).comp ((tor p 2).comp (act (sr K))) := by
    apply agree (tor_preserves hp _) (hs.comp ((tor_preserves hp _).comp hs)) p
    intro i q
    rw [LinearMap.comp_apply,LinearMap.comp_apply,vec,raw_sr,raw_even p 1,raw_sr,
      raw_odd hp 0]
    simp
  rw [he,LinearMap.comp_apply,LinearMap.comp_apply]

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k]

lemma regular_scale {X : M (F k)} {x : F k} (hx : pole k 0 x) (hX : regular X) :
    regular (x • X) := by
  constructor
  · intro i
    exact pole0_mul hx (hX.1 i)
  · intro s
    rw [map_smul,smul_eq_mul]
    exact pole0_mul hx (hX.2 s)

lemma shift_theta (m : ℕ) : shift m θ = m := by
  have h0 : θ 0 = 3 := rfl
  have h1 : θ 1 = 2 := rfl
  rw [shift,h0,h1]
  split <;> omega

lemma shift_two (s : D) : shift 2 s = s 1 := by simp [shift]

lemma regular_two_tor {X : M (F k)} (hX : regular X) :
    regular ((t k)^2 • tor (t k) 2 X) := by
  have ht : pole k 0 (t k) := pole0_ι _
  constructor
  · intro i
    exact pole0_mul (pole0_pow ht _) (hX.1 i)
  · intro s
    by_cases hs : root s
    · have hl : -2 ≤ s 1 := (root_bound hs 1).1
      obtain ⟨d,hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (↑(2:ℕ) : ℤ) + s 1 by omega)
      rw [map_smul,smul_eq_mul,cf_tor, shift_two,← mul_assoc,← zpow_natCast,
        ← zpow_add₀ val_t_ne,hd,zpow_natCast]
      exact pole0_mul (pole0_pow ht _) (hX.2 s)
    · rw [cf_nonroot _ hs]
      exact pole0_zero

lemma negTheta_mem_base (k : Type) [Field k] : (E (-θ) : M (F k)) ∈ base k := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,fun s => ?_⟩,fun i => pole0_zero,fun r => ?_⟩
  · by_cases hs : root s
    · rw [cf_E _ _ hs, cf_E _ _ ((pFlipRoot _).mpr hs)]
      have he : flip s = -θ ↔ s = -θ := by
        have hf : flip (-θ) = -θ := by rw [pFlipNeg]; rfl
        exact (congrArg (fun t => flip s = t) hf).symm.to_iff.trans
          (Function.LeftInverse.injective pFlipInv).eq_iff
      simp only [he]
    · rw [cf_nonroot _ hs, cf_nonroot _ (mt (pFlipRoot s).mp hs)]
  · by_cases hr : root r
    · rw [cf_E _ _ hr]
      split
      · exact pole0_one
      · exact pole0_zero
    · rw [cf_nonroot _ hr]
      exact pole0_zero

lemma regular_image_two {g : M (F k) → M (F k)} (h : same g id ∨ pos g 2)
    {Y : M (F k)} (hY : Y ∈ g '' base k) : regular (t k ^ 2 • Y) := by
  rcases h with h | ⟨w,hw,h⟩
  · rw [show g '' base k = id '' base k from h,Set.image_id] at hY
    exact regular_scale (pole0_pow (pole0_ι _) _) hY.2
  · rw [show g '' base k = (act w ∘ tor (t k) 2) '' base k from h] at hY
    obtain ⟨X,hX,rfl⟩ := hY
    rw [Function.comp_apply,← map_smul]
    exact act_regular hw (regular_two_tor hX.2)

variable [CharP k 2]

lemma pos_bound {g : M (F k) → M (F k)} {m : ℕ} (h : pos g m) :
    (same g id ∨ pos g 2) ↔ m ≤ 2 := by
  obtain ⟨w,hw,he⟩ := h
  constructor
  · intro h
    have hy : act w (tor (t k) m (E (-θ))) ∈ g '' base k := by
      rw [show g '' base k = (act w ∘ tor (t k) m) '' base k from he]
      exact ⟨E (-θ),negTheta_mem_base k,rfl⟩
    have hreg := act_regular (integral_reverse hw) (regular_image_two h hy)
    rw [map_smul,act_inv hw.valid] at hreg
    have hc := hreg.2 (-θ)
    rw [map_smul,smul_eq_mul,cf_tor,cf_E _ _ root_nTheta,ite_eq_left rfl,mul_one,
      shift_neg,shift_theta,zpow_neg,zpow_natCast] at hc
    exact pole_mono_inv _ (pole_scale_iff.mpr hc)
  · intro hm
    interval_cases m
    · left
      have h0 : act w ∘ tor (t k) 0 = act w := by
        funext X
        rw [Function.comp_apply,tor_zero]
      rw [h0] at he
      exact he.trans (same.act_id hw)
    · right
      refine ⟨w ++ sr (F k), integral_append hw (integral_sr k), ?_⟩
      have h1 : act w ∘ tor (t k) 1 =
          (act (w ++ sr (F k)) ∘ tor (t k) 2) ∘ act (sr (F k)) := by
        funext X
        simp only [Function.comp_apply,sr_tor (val_t_ne (k := k)),act_append]
      rw [h1] at he
      exact he.trans (same.act_right _ (integral_sr k))
    · exact Or.inr ⟨w,hw,he⟩

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k]

lemma base_zero (k : Type) [Field k] : (0 : M (F k)) ∈ base k := by
  refine ⟨?_,fun _ => pole0_zero,fun _ => ?_⟩
  · simp [Mirror]
  · rw [map_zero]
    exact pole0_zero

lemma base_smul {a : F k} {X : M (F k)} (ha : pole k 0 a) (hx : X ∈ base k) :
    a • X ∈ base k := by
  refine ⟨?_,regular_scale ha hx.2⟩
  obtain ⟨_,_,h2,h3,h4,h5,h⟩ := hx.1
  simp only [Mirror,Prod.smul_fst, Pi.smul_apply,map_smul]
  exact ⟨trivial,trivial,congrArg _ h2,congrArg _ h3,congrArg _ h4,congrArg _ h5,
    fun r => congrArg _ (h r)⟩

lemma base_add {X Y : M (F k)} (hx : X ∈ base k) (hy : Y ∈ base k) :
    X + Y ∈ base k := by
  refine ⟨?_,fun i => pole0_add (hx.2.1 i) (hy.2.1 i),fun r => ?_⟩
  · obtain ⟨_,_,x2,x3,x4,x5,h⟩ := hx.1
    obtain ⟨_,_,y2,y3,y4,y5,g⟩ := hy.1
    simp only [Mirror,Prod.fst_add,Pi.add_apply,map_add]
    exact ⟨trivial,trivial,congrArg₂ (· + ·) x2 y2,congrArg₂ (· + ·) x3 y3,
      congrArg₂ (· + ·) x4 y4,congrArg₂ (· + ·) x5 y5,
      fun r => congrArg₂ (· + ·) (h r) (g r)⟩
  · rw [map_add]
    exact pole0_add (hx.2.2 r) (hy.2.2 r)

lemma base_sub {X Y : M (F k)} (hx : X ∈ base k) (hy : Y ∈ base k) :
    X - Y ∈ base k := by
  have hm : pole k 0 (-1) := ⟨-1,by simp⟩
  simpa only [neg_one_smul,sub_eq_add_neg] using base_add hx (base_smul hm hy)

lemma pole0_reduce {x : F k} (hx : pole k 0 x) :
    ∃ z : k, ∃ y : F k, pole k 0 y ∧ x = c k z + t k * y := by
  obtain ⟨p,hp⟩ := hx
  rw [pow_zero,one_mul] at hp
  obtain ⟨q,hq⟩ := PowerSeries.X_dvd_iff.mpr
    (show PowerSeries.constantCoeff (p - PowerSeries.C (PowerSeries.constantCoeff p)) = 0 by
      rw [map_sub,PowerSeries.constantCoeff_C,sub_self])
  refine ⟨PowerSeries.constantCoeff p, ι k q,pole0_ι _,?_⟩
  rw [hp]
  change ι k p = ι k (PowerSeries.C (PowerSeries.constantCoeff p)) + ι k PowerSeries.X * ι k q
  rw [← map_mul,← map_add,← hq,add_sub_cancel]

lemma const_divisible {z : k} {y : F k} (hy : pole k 0 y) (he : c k z = t k*y) : z = 0 := by
  obtain ⟨p,hp⟩ := hy
  rw [pow_zero,one_mul] at hp
  rw [hp] at he
  change ι k (PowerSeries.C z) = ι k PowerSeries.X * ι k p at he
  rw [← map_mul] at he
  simpa using congrArg PowerSeries.constantCoeff (val_inj he)

end RankOne
end
