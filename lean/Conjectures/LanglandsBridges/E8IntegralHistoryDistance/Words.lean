import Conjectures.LanglandsBridges.E8IntegralHistoryDistance.Roots

noncomputable section
namespace AffO
open MX8

variable {k : Type} [Field k]

inductive Pos (small : Bool) : EndM (LaurentSeries k) → Prop where
  | one : Pos small 1
  | mul {A B} (ha : Pos small A) (hb : Pos small B) : Pos small (A*B)
  | gen {r : D} {z : LaurentSeries k} (hr : rt small r) (hz : z ≠ 0)
      (h : 0 < period small * z.order - ht r) : Pos small (T r z)
  | diag {r : D} {z y : LaurentSeries k} (hr : rt small r) (hz : z ≠ 0) (hy : y ≠ 0)
      (h : z.order = y.order) : Pos small (N r z * N r y)

inductive BNW (small : Bool) : EndM (LaurentSeries k) → Prop where
  | one : BNW small 1
  | mul {A B} (ha : BNW small A) (hb : BNW small B) : BNW small (A*B)
  | gen {r : D} {z : LaurentSeries k} (hr : rt small r) (hz : z ≠ 0) : BNW small (N r z)

structure Ids (K : Type) [Field K] : Prop where
  zero : ∀ r, T r (0 : K) = 1
  add : ∀ {r : D}, root r → ∀ x y : K, T r x * T r y = T r (x+y)
  comm : ∀ {r s : D}, root r → root s → s ≠ -r → ¬root (r+s) →
    ∀ x y : K, T r x * T s y = T s y * T r x
  braid : ∀ {r s : D}, root r → root s → root (r+s) → ∀ x y : K, ∃ z : K,
    (z = 1 ∨ z = -1) ∧ T r x * T s y = T s y * T (r+s) (z*x*y) * T r x
  opp : ∀ {r : D}, root r → ∀ {x y : K}, 1-x*y ≠ 0 →
    T (-r) y * T r x = T r (x/(1-x*y)) * (N r (1-x*y)⁻¹ * N r (-1)) * T (-r) (y/(1-x*y))
  conj : ∀ {r s : D}, root r → root s → ∀ {x : K}, x ≠ 0 → ∃ z : K,
    (z = 1 ∨ z = -1) ∧
    (∀ y, N r x * T s y = T (σ r s) (z*x^(-b r s)*y) * N r x) ∧
    (∀ y, N r x * T (-s) y = T (σ r (-s)) (z*x^(-b r (-s))*y) * N r x)

end AffO
end

noncomputable section
namespace AffO
open MX8

variable {k : Type} [Field k]

variable {x y : LaurentSeries k}

lemma bn_ord_inv (hx : x ≠ 0) : (x⁻¹).order = -x.order := by
  have h := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx,HahnSeries.order_one] at h
  omega

lemma bn_ord_zpow (hx : x ≠ 0) (n : ℤ) : (x^n).order = n*x.order := by
  cases n with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc,bn_ord_inv (pow_ne_zero _ hx),HahnSeries.order_pow]
    rw [show Int.negSucc n = -(↑n+1) by omega]
    simp
    ring

lemma bn_ord_div (hx : x ≠ 0) (hy : y ≠ 0) : (x/y).order = x.order-y.order := by
  rw [div_eq_mul_inv,HahnSeries.order_mul hx (inv_ne_zero hy),bn_ord_inv hy,sub_eq_add_neg]

lemma bn_unit_of_pos (h : 0 < x.order) : 1-x ≠ 0 ∧ (1-x).order = 0 := by
  have hc : (1-x).coeff 0 ≠ 0 := by
    rw [HahnSeries.coeff_sub,HahnSeries.coeff_eq_zero_of_lt_order h]
    simp
  have hn : 1-x ≠ 0 := by
    intro e
    simp [e] at hc
  refine ⟨hn,le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_⟩
  rw [sub_eq_add_neg] at hn ⊢
  have ha := HahnSeries.min_order_le_order_add hn
  rw [HahnSeries.order_one,HahnSeries.order_neg,min_eq_left h.le] at ha
  exact ha

lemma bn_sign {z : LaurentSeries k} (hz : z = 1 ∨ z = -1) :
    z ≠ 0 ∧ z.order = 0 ∧ z⁻¹ = z := by
  rcases hz with rfl|rfl <;> simp

lemma bn_N_inv {K : Type} [Field K] (h : Ids K) {r : D} (hr : root r) (z : K) :
    N r z * N r (-z) = 1 := by
  have ha := (root_neg_iff _).mpr hr
  rw [N,N,inv_neg]
  simp only [mul_assoc]
  rw [← mul_assoc (T r z) (T r (-z)),h.add hr,add_neg_cancel,h.zero,one_mul,
    ← mul_assoc (T (-r) z⁻¹),h.add ha,add_neg_cancel,h.zero,one_mul,
    h.add hr,add_neg_cancel,h.zero]

end AffO
end

noncomputable section
namespace AffO
open MX8

variable {k : Type} [Field k]

variable {small : Bool} {u v : D} {x y z : LaurentSeries k}

def bdeg (small : Bool) (u : D) (x : LaurentSeries k) : ℤ := period small * x.order - ht u

lemma bn_flip (small : Bool) (u : D) (hx : x ≠ 0) :
    bdeg small (-u) x⁻¹ = -bdeg small u x := by
  rw [bdeg,bdeg,bn_ord_inv hx,ht_neg]
  ring

lemma bn_neg (small : Bool) (u : D) (x : LaurentSeries k) :
    bdeg small u (-x) = bdeg small u x := by rw [bdeg,bdeg,HahnSeries.order_neg]

lemma bn_shift (small : Bool) (u v : D) (hz : z ≠ 0) (hy : y ≠ 0)
    (ho : z.order = -b u v * x.order) :
    bdeg small (σ u v) (z*y) = bdeg small v y - b u v * bdeg small u x := by
  have ha (n : ℤ) : ht (n • u) = n * ht u := by
    simp only [ht,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Finset.mul_sum]
  rw [bdeg,bdeg,bdeg,HahnSeries.order_mul hz hy,ho,σ,ht_sub,ha]
  ring

lemma bn_shift_pair (h : Ids (LaurentSeries k)) (hu : root u) (hv : root v) (hx : x ≠ 0) :
    ∃ z : LaurentSeries k, z ≠ 0 ∧ z.order = -b u v * x.order ∧
      (∀ y, N u x * T v y = T (σ u v) (z*y) * N u x) ∧
      (∀ y, N u x * T (-v) y = T (-σ u v) (z⁻¹*y) * N u x) ∧
      (∀ y, N u x * N v y = N (σ u v) (z*y) * N u x) := by
  obtain ⟨c,hc,h0,h1⟩ := h.conj hu hv hx
  obtain ⟨he,he0,hei⟩ := bn_sign hc
  let a := c*x^(-b u v)
  have hp : ∀ y, N u x * T (-v) y = T (-σ u v) (a⁻¹*y) * N u x := by
    intro y
    rw [h1,σ_neg,b_neg_right,neg_neg,show a = c*x^(-b u v) from rfl,mul_inv,hei,← zpow_neg,neg_neg]
  refine ⟨a,mul_ne_zero he (zpow_ne_zero _ hx),?_,h0,hp,?_⟩
  · rw [show a = c*x^(-b u v) from rfl,HahnSeries.order_mul he (zpow_ne_zero _ hx),he0,zero_add,bn_ord_zpow hx]
  · intro y
    change N u x * (T v y * T (-v) y⁻¹ * T v y) =
      (T (σ u v) (a*y) * T (-σ u v) (a*y)⁻¹ * T (σ u v) (a*y)) * N u x
    rw [mul_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (N u x),h0,mul_assoc _ (N u x),← mul_assoc (N u x),hp,
      mul_assoc _ (N u x),h0]

lemma bn_Nright (h : Ids (LaurentSeries k)) (hu : root u) (hv : root v) (hx : x ≠ 0) :
    ∃ z : LaurentSeries k, z ≠ 0 ∧ z.order = -b u v * x.order ∧
      (∀ y, T v y * N u x = N u x * T (σ u v) (z*y)) ∧
      (∀ y, N v y * N u x = N u x * N (σ u v) (z*y)) := by
  obtain ⟨z,hz,ho,ht,_,hn⟩ := bn_shift_pair h hu hv (neg_ne_zero.mpr hx)
  rw [HahnSeries.order_neg] at ho
  have move {A B : EndM (LaurentSeries k)} (he : N u (-x) * A = B * N u (-x)) :
      A * N u x = N u x * B := by
    have hs := congrArg (fun C => N u x * C * N u x) he
    have hi : N u (-x)*N u x = 1 := by simpa only [neg_neg] using bn_N_inv h hu (-x)
    change N u x * (N u (-x) * A) * N u x = N u x * (B * N u (-x)) * N u x at hs
    rwa [← mul_assoc,bn_N_inv h hu,one_mul,mul_assoc, mul_assoc B,hi,mul_one] at hs
  exact ⟨z,hz,ho,fun y => move (ht y),fun y => move (hn y)⟩

end AffO
end

noncomputable section
namespace AffO
open MX8

variable {k : Type} [Field k]

variable {small : Bool} {u v : D} {x y z : LaurentSeries k}

lemma bn_deg_ne (hu : rt small u) (x : LaurentSeries k) : bdeg small u x ≠ 0 := by
  have hh := rt_ht hu
  have hn : ht u ≠ 0 := by
    intro h
    have h₀ : ht 0 = 0 := by simp [ht]
    apply root_ne_zero hu.1
    rcases rt_sign hu with h'|h'
    · exact height_rigid h' (h.trans h₀.symm)
    · exact (height_rigid h' (h₀.trans h.symm)).symm
  unfold bdeg
  cases small <;> norm_num [period] at * <;> omega

lemma bn_shift_pos (hu : rt small u) (hv : rt small v) (ha : bdeg small u x = 1)
    (hy : y ≠ 0) (hp : 0 < bdeg small v y) (hz : z ≠ 0) (ho : z.order = -b u v * x.order)
    (h : v ≠ u ∨ 1 < bdeg small v y) :
    0 < bdeg small (σ u v) (z*y) := by
  have hn := bn_deg_ne (σ_rt hu hv) (z*y)
  have he := bn_shift small u v hz hy ho
  rw [ha,mul_one] at he
  by_cases heq : v = u
  · subst v
    have hh := h.resolve_left (not_not.mpr rfl)
    rw [show b u u = 2 from hu.1] at he
    omega
  · have hb := b_le_one hu.1 hv.1 (Ne.symm heq)
    omega

lemma bn_choose (hv : rt small v) :
    ∃ (u : D) (x : LaurentSeries k), rt small u ∧ x ≠ 0 ∧ bdeg small u x = 1 ∧ b u v < 0 := by
  by_cases hs : ∃ i, active small i ∧ 0 < C v i
  · obtain ⟨i,hi,hc⟩ := hs
    refine ⟨-e i,1,rt_neg (rt_e hi),one_ne_zero,?_,?_⟩
    · rw [bdeg,HahnSeries.order_one,ht_neg,ht_e]; ring
    · rw [b_neg_left,b_e_left]; omega
  let X : LaurentSeries k := HahnSeries.single 1 1
  refine ⟨high small,X,rt_high _,?_,?_,?_⟩
  · simp [X]
  · rw [bdeg,ht_high,show X.order = 1 from HahnSeries.order_single one_ne_zero]
    ring
  have hm : ∃ i, active small i ∧ C v i ≠ 0 := by
    by_contra! hn
    have hh : b v v = 0 := by
      unfold b
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : active small i
      · rw [hn i hi,mul_zero]
      · rw [hv.2 i hi,zero_mul]
    rw [show b v v = 2 from hv.1] at hh
    omega
  obtain ⟨i,hi,hc⟩ := hm
  have hah : ∀ i, active small i → 0 < high small i := by cases small <;> decide +kernel
  have hle (i : Fin 8) (ha : active small i) : C v i ≤ 0 := le_of_not_gt fun h => hs ⟨i,ha,h⟩
  apply Finset.sum_neg'
  · intro j _
    by_cases hj : active small j
    · exact mul_nonpos_of_nonneg_of_nonpos (hah j hj).le (hle j hj)
    · rw [(rt_high small).2 j hj,zero_mul]
  · exact ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg (hah i hi) (lt_of_le_of_ne (hle i hi) hc)⟩

end AffO
end

noncomputable section
namespace AffO
open MX8

variable {k : Type} [Field k]

variable {small : Bool} {u v : D} {x y z : LaurentSeries k}

variable {A B : EndM (LaurentSeries k)}

def Through (small : Bool) (u : D) (x : LaurentSeries k) (A : EndM (LaurentSeries k)) : Prop :=
  ∃ C, Pos small C ∧ A * N u x = N u x * C

def Short (small : Bool) (u : D) (y : LaurentSeries k) : Prop := y = 0 ∨ y ≠ 0 ∧ bdeg small u y = 1

def Peel (small : Bool) (u : D) (x : LaurentSeries k) (A : EndM (LaurentSeries k)) : Prop :=
  ∀ y, Short small u y → ∃ z B, Short small u z ∧ Through small u x B ∧ A * T u y = T u z * B

lemma Through.one : Through small u x 1 := ⟨1,.one,by rw [one_mul,mul_one]⟩

lemma Through.mul (ha : Through small u x A) (hb : Through small u x B) :
    Through small u x (A*B) := by
  obtain ⟨C,hc,ha⟩ := ha
  obtain ⟨D,hd,hb⟩ := hb
  exact ⟨C*D,.mul hc hd,by rw [mul_assoc,hb,←mul_assoc,ha,mul_assoc]⟩

lemma Through.gen (h : Ids (LaurentSeries k)) (hu : rt small u) (hx : x ≠ 0)
    (ha : bdeg small u x = 1) (hv : rt small v) (hz : z ≠ 0)
    (hg : 0 < bdeg small v z) (hne : v ≠ u ∨ 1 < bdeg small v z) :
    Through small u x (T v z) := by
  obtain ⟨c,hc,ho,ht,_⟩ := bn_Nright h hu.1 hv.1 hx
  exact ⟨_,.gen (σ_rt hu hv) (mul_ne_zero hc hz) (bn_shift_pos hu hv ha hz hg hc ho hne),ht z⟩

lemma Through.diag (h : Ids (LaurentSeries k)) (hu : rt small u) (hx : x ≠ 0)
    (hv : rt small v) (hy : y ≠ 0) (hz : z ≠ 0) (ho : y.order = z.order) :
    Through small u x (N v y * N v z) := by
  obtain ⟨c,hc,_,_,hn⟩ := bn_Nright h hu.1 hv.1 hx
  refine ⟨_,.diag (σ_rt hu hv) (mul_ne_zero hc hy) (mul_ne_zero hc hz) ?_,?_⟩
  · rw [HahnSeries.order_mul hc hy,HahnSeries.order_mul hc hz,ho]
  · rw [mul_assoc,hn,←mul_assoc,hn,mul_assoc]

lemma Peel.one : Peel small u x 1 := by
  intro y hy
  exact ⟨y,1,hy,.one,by rw [one_mul,mul_one]⟩

lemma Peel.mul (ha : Peel small u x A) (hb : Peel small u x B) :
    Peel small u x (A*B) := by
  intro y hy
  obtain ⟨z,C,hz,hc,h₁⟩ := hb y hy
  obtain ⟨w,D,hw,hd,h₂⟩ := ha z hz
  exact ⟨w,D*C,hw,hd.mul hc,by rw [mul_assoc,h₁,←mul_assoc,h₂,mul_assoc]⟩

lemma Peel.diag (h : Ids (LaurentSeries k)) (hu : rt small u) (hx : x ≠ 0)
    (hv : rt small v) (hy : y ≠ 0) (hz : z ≠ 0) (ho : y.order = z.order) :
    Peel small u x (N v y * N v z) := by
  intro t ht
  obtain ⟨a,ha,ho₁,ht₁,_⟩ := bn_shift_pair h hv.1 hu.1 hz
  obtain ⟨b',hb,ho₂,ht₂,_⟩ := bn_shift_pair h hv.1 (σ_root hv.1 hu.1) hy
  refine ⟨b'*(a*t),_,?_,Through.diag h hu hx hv hy hz ho,?_⟩
  · rcases ht with rfl|⟨h0,h1⟩
    · exact Or.inl (by rw [mul_zero,mul_zero])
    · right
      refine ⟨mul_ne_zero hb (mul_ne_zero ha h0),?_⟩
      rw [bdeg,HahnSeries.order_mul hb (mul_ne_zero ha h0),HahnSeries.order_mul ha h0,
        ho₂,ho₁,σ_pair hv.1,ho,neg_neg,←add_assoc,neg_mul,add_neg_cancel,zero_add]
      exact h1
  · rw [mul_assoc,ht₁,←mul_assoc,ht₂,σ_inv hv.1,mul_assoc]

lemma bn_ord_sum (hy : 0 < bdeg small u y) (hz : 0 < bdeg small u z) (hs : y+z ≠ 0) :
    0 < bdeg small u (y+z) := by
  have hl := HahnSeries.min_order_le_order_add hs
  have hh : 0 < period small := by cases small <;> decide
  unfold bdeg at *
  rcases le_total y.order z.order with h|h
  · rw [min_eq_left h] at hl
    have := mul_le_mul_of_nonneg_left hl hh.le
    omega
  · rw [min_eq_right h] at hl
    have := mul_le_mul_of_nonneg_left hl hh.le
    omega

lemma Peel.equal (h : Ids (LaurentSeries k)) (hu : rt small u) (hx : x ≠ 0)
    (ha : bdeg small u x = 1) (hz : 0 < bdeg small u z) :
    Peel small u x (T u z) := by
  intro y hy
  rw [h.add hu.1]
  by_cases hs : Short small u (z+y)
  · exact ⟨z+y,1,hs,.one,(mul_one _).symm⟩
  have hn : z+y ≠ 0 := fun h' => hs (Or.inl h')
  have hp : 0 < bdeg small u (z+y) := by
    rcases hy with rfl|⟨_,hy⟩
    · rwa [add_zero]
    exact bn_ord_sum hz (by omega) hn
  have hh : bdeg small u (z+y) ≠ 1 := fun h' => hs (.inr ⟨hn,h'⟩)
  exact ⟨0,_,.inl rfl,Through.gen h hu hx ha hu hn hp (.inr (by omega)),by rw [h.zero,one_mul]⟩

end AffO
end

noncomputable section
namespace AffO
open MX8

variable {k : Type} [Field k]

variable {small : Bool} {u v : D} {x y z : LaurentSeries k}

lemma Peel.opposite (h : Ids (LaurentSeries k)) (hu : rt small u) (hx : x ≠ 0)
    (ha : bdeg small u x = 1) (hz : z ≠ 0) (hg : 0 < bdeg small (-u) z) :
    Peel small u x (T (-u) z) := by
  intro y hy
  have hn := opp_ne hu.1
  rcases hy with rfl|⟨hy,hj⟩
  · exact ⟨0,_,.inl rfl,Through.gen h hu hx ha (rt_neg hu) hz hg (.inl hn),
      by rw [h.zero,mul_one,one_mul]⟩
  have hv : 0 < (y*z).order := by
    rw [HahnSeries.order_mul hy hz]
    unfold bdeg at hg hj
    rw [ht_neg] at hg
    cases small <;> norm_num [period] at hg hj <;> omega
  obtain ⟨hd,hd0⟩ := bn_unit_of_pos hv
  have hp : 0 < bdeg small (-u) (z/(1-y*z)) := by
    rwa [bdeg,bn_ord_div hz hd,hd0,sub_zero]
  have hp' : bdeg small u (y/(1-y*z)) = 1 := by
    rwa [bdeg,bn_ord_div hy hd,hd0,sub_zero]
  have hi := Through.diag h hu hx hu (inv_ne_zero hd) (neg_ne_zero.mpr one_ne_zero)
    (by rw [bn_ord_inv hd,HahnSeries.order_neg,HahnSeries.order_one,hd0,neg_zero])
  have hd' := Through.gen h hu hx ha (rt_neg hu) (div_ne_zero hz hd) hp (.inl hn)
  exact ⟨_,_,.inr ⟨div_ne_zero hy hd,hp'⟩,hi.mul hd',by rw [h.opp hu.1 hd,mul_assoc]⟩

lemma Peel.gen (h : Ids (LaurentSeries k)) (hu : rt small u) (hx : x ≠ 0)
    (ha : bdeg small u x = 1) (hv : rt small v) (hz : z ≠ 0)
    (hg : 0 < bdeg small v z) : Peel small u x (T v z) := by
  by_cases he : v=u
  · subst v; exact Peel.equal h hu hx ha hg
  by_cases ho : v = -u
  · subst v; exact Peel.opposite h hu hx ha hz hg
  have hi := Through.gen h hu hx ha hv hz hg (.inl he)
  intro y hy
  by_cases hj : root (v+u)
  · rcases hy with rfl|⟨hy,hy'⟩
    · exact ⟨0,_,.inl rfl,hi,by rw [h.zero,mul_one,one_mul]⟩
    obtain ⟨c,hc,heq⟩ := h.braid hv.1 hu.1 hj z y
    obtain ⟨hn,h0,_⟩ := bn_sign hc
    have hg' : 1 < bdeg small (v+u) (c*z*y) := by
      rw [bdeg,HahnSeries.order_mul (mul_ne_zero hn hz) hy,HahnSeries.order_mul hn hz,h0,zero_add,
        ht_add,mul_add]
      unfold bdeg at hy' hg
      omega
    have ht : rt small (v+u) :=
      ⟨hj,fun i hh => by rw [Pi.add_apply,hv.2 i hh,hu.2 i hh,add_zero]⟩
    have hm := Through.gen h hu hx ha ht (mul_ne_zero (mul_ne_zero hn hz) hy)
      (by omega) (.inr hg')
    exact ⟨y,_,.inr ⟨hy,hy'⟩,hm.mul hi,by rw [heq,mul_assoc]⟩
  · exact ⟨y,_,hy,hi,h.comm hv.1 hu.1 (fun hh => ho (by rw [hh,neg_neg])) hj z y⟩

lemma peel (h : Ids (LaurentSeries k)) (hu : rt small u) (hx : x ≠ 0)
    (ha : bdeg small u x = 1) {A : EndM (LaurentSeries k)} (hA : Pos small A) :
    ∃ y C, Short small u y ∧ Pos small C ∧ A * N u x = T u y * N u x * C := by
  have hp : Peel small u x A := by
    induction hA with
    | one => exact Peel.one
    | mul _ _ i j => exact i.mul j
    | gen hv hz hg => exact Peel.gen h hu hx ha hv hz hg
    | diag hv hz hy ho => exact Peel.diag h hu hx hv hz hy ho
  obtain ⟨y,B,hy,⟨C,hC,hc⟩,he⟩ := hp 0 (.inl rfl)
  rw [h.zero,mul_one] at he
  exact ⟨y,C,hy,hC,by rw [he,mul_assoc,hc,mul_assoc]⟩

end AffO
end

noncomputable section
namespace AffO
open MX8

variable {k : Type} [Field k]

variable {small : Bool}

private lemma bn_cancel {G : Type} [Monoid G] {a b c d : G} (h : b*c = 1) (h' : a*d = 1) :
    (a*b)*(c*d) = 1 := by rw [mul_assoc,← mul_assoc b c d,h,one_mul,h']

lemma Pos.inv (h : Ids (LaurentSeries k)) {A : EndM (LaurentSeries k)} (ha : Pos small A) :
    ∃ B, Pos small B ∧ A*B=1 ∧ B*A=1 := by
  induction ha with
  | one => exact ⟨1,.one,one_mul _,one_mul _⟩
  | mul _ _ i j =>
    obtain ⟨C,hc,he,he'⟩ := i
    obtain ⟨D,hd,hf,hf'⟩ := j
    exact ⟨D*C,.mul hd hc,bn_cancel hf he,bn_cancel he' hf'⟩
  | @gen r x hr hx hg =>
    refine ⟨T r (-x),.gen hr (neg_ne_zero.mpr hx) (by rwa [HahnSeries.order_neg]),?_,?_⟩
    · rw [h.add hr.1,add_neg_cancel,h.zero]
    · rw [h.add hr.1,neg_add_cancel,h.zero]
  | @diag r x y hr hx hy ho =>
    refine ⟨N r (-y) * N r (-x),.diag hr (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx)
      (by rw [HahnSeries.order_neg,HahnSeries.order_neg,ho]),?_,?_⟩
    · exact bn_cancel (bn_N_inv h hr.1 y) (bn_N_inv h hr.1 x)
    · apply bn_cancel
      · simpa only [neg_neg] using bn_N_inv h hr.1 (-x)
      · simpa only [neg_neg] using bn_N_inv h hr.1 (-y)

lemma BNW.inv (h : Ids (LaurentSeries k)) {A : EndM (LaurentSeries k)} (ha : BNW small A) :
    ∃ B, BNW small B ∧ A*B=1 ∧ B*A=1 := by
  induction ha with
  | one => exact ⟨1,.one,one_mul _,one_mul _⟩
  | mul _ _ i j =>
    obtain ⟨C,hc,he,he'⟩ := i
    obtain ⟨D,hd,hf,hf'⟩ := j
    exact ⟨D*C,.mul hd hc,bn_cancel hf he,bn_cancel he' hf'⟩
  | @gen r x hr hx =>
    refine ⟨N r (-x),.gen hr (neg_ne_zero.mpr hx),bn_N_inv h hr.1 _,?_⟩
    simpa only [neg_neg] using bn_N_inv h hr.1 (-x)

end AffO
end

noncomputable section
namespace AffO
open MX8

variable {k : Type} [Field k]

variable {small : Bool} {u v : D} {x y z : LaurentSeries k}

variable {A W : EndM (LaurentSeries k)}

lemma bn_weyl_pair (h : Ids (LaurentSeries k)) (hW : BNW small W) (hu : rt small u)
    (hy : y ≠ 0) :
    ∃ v z, rt small v ∧ z ≠ 0 ∧ W * T u y = T v z * W ∧
      W * T (-u) (-y⁻¹) = T (-v) (-z⁻¹) * W := by
  induction hW generalizing u y with
  | one => exact ⟨u,y,hu,hy,by rw [one_mul,mul_one],by rw [one_mul,mul_one]⟩
  | @gen v x hv hx =>
    obtain ⟨c,hc,_,ht,hj,_⟩ := bn_shift_pair h hv.1 hu.1 hx
    exact ⟨σ v u,c*y,σ_rt hv hu,mul_ne_zero hc hy,ht y,by rw [hj,mul_neg,mul_inv]⟩
  | mul _ _ i j =>
    obtain ⟨v,z,hv,hz,h₁,h₂⟩ := j hu hy
    obtain ⟨w,t,hw,ht,h₃,h₄⟩ := i hv hz
    exact ⟨w,t,hw,ht,by rw [mul_assoc,h₁,←mul_assoc,h₃,mul_assoc],
      by rw [mul_assoc,h₂,←mul_assoc,h₄,mul_assoc]⟩

lemma bn_exchange (h : Ids (LaurentSeries k)) (hu : rt small u) (y : LaurentSeries k) :
    T u y = T (-u) (-y⁻¹) * N (-u) y⁻¹ * T (-u) (-y⁻¹) := by
  have hn := (rt_neg hu).1
  rw [N,neg_neg,inv_inv,←mul_assoc (T (-u) (-y⁻¹)),←mul_assoc,h.add hn,
    neg_add_cancel,h.zero,one_mul,mul_assoc,h.add hn,add_neg_cancel,h.zero,mul_one]

def Bru (small : Bool) (A : EndM (LaurentSeries k)) : Prop :=
  ∃ B W C, Pos small B ∧ BNW small W ∧ Pos small C ∧ A = B*W*C

lemma Bru.one : Bru small (1 : EndM (LaurentSeries k)) :=
  ⟨1,1,1,.one,.one,.one,by rw [one_mul,one_mul]⟩

lemma Bru.pos {B : EndM (LaurentSeries k)} (ha : Bru small A) (hb : Pos small B) :
    Bru small (A*B) := by
  obtain ⟨P,W,Q,hp,hw,hq,rfl⟩ := ha
  exact ⟨P,W,Q*B,hp,hw,hq.mul hb,mul_assoc _ _ _⟩

lemma bn_short (h : Ids (LaurentSeries k)) (hu : rt small u) (hx : x ≠ 0)
    (ha : bdeg small u x = 1) (hW : BNW small W) (hs : Short small u y) :
    ∃ B V C, Pos small B ∧ BNW small V ∧ Pos small C ∧ W * T u y * N u x = B*V*C := by
  have hn := BNW.gen hu hx
  rcases hs with rfl|⟨hy,hg⟩
  · exact ⟨1,W*N u x,1,.one,hW.mul hn,.one,by rw [h.zero,mul_one,one_mul,mul_one]⟩
  obtain ⟨v,z,hv,hz,he,hf⟩ := bn_weyl_pair h hW hu hy
  rcases lt_or_gt_of_ne (bn_deg_ne hv z) with hl|hl
  · have ht : bdeg small (-u) (-y⁻¹) = -1 := by rw [bn_neg,bn_flip _ _ hy,hg]
    obtain ⟨c,hc',ho',ht',_⟩ := bn_Nright h hu.1 (rt_neg hu).1 hx
    have hyi := neg_ne_zero.mpr (inv_ne_zero hy)
    have hp : 0 < bdeg small (σ u (-u)) (c * -y⁻¹) := by
      rw [bn_shift _ _ _ hc' hyi ho',ht,b_neg_right,show b u u = 2 from hu.1,ha]
      decide
    have hp' : Through small u x (T (-u) (-y⁻¹)) :=
      ⟨_,.gen (σ_rt hu (rt_neg hu)) (mul_ne_zero hc' hyi) hp,ht' _⟩
    obtain ⟨C,hc,hf'⟩ := hp'
    have hj : 0 < bdeg small (-v) (-z⁻¹) := by rw [bn_neg,bn_flip _ _ hz]; omega
    refine ⟨T (-v) (-z⁻¹),W*N (-u) y⁻¹*N u x,C,
      .gen (rt_neg hv) (neg_ne_zero.mpr (inv_ne_zero hz)) hj,
      (hW.mul (.gen (rt_neg hu) (inv_ne_zero hy))).mul hn,hc,?_⟩
    rw [bn_exchange h hu y]
    simp only [mul_assoc]
    rw [←mul_assoc W,hf,mul_assoc (T (-v) _),hf']
  · exact ⟨T v z,W*N u x,1,.gen hv hz hl,hW.mul hn,.one,by rw [he,mul_assoc,mul_one]⟩

lemma Bru.step (h : Ids (LaurentSeries k)) (hA : Bru small A) (hu : rt small u)
    (hx : x ≠ 0) (ha : bdeg small u x = 1) : Bru small (A*N u x) := by
  obtain ⟨P,W,Q,hp,hw,hq,rfl⟩ := hA
  obtain ⟨y,D',hy,hd,he⟩ := peel h hu hx ha hq
  obtain ⟨B,V,C,hb,hv,hc,hf⟩ := bn_short h hu hx ha hw hy
  refine ⟨P*B,V,C*D',hp.mul hb,hv,hc.mul hd,?_⟩
  rw [mul_assoc,he,mul_assoc P W,← mul_assoc W,← mul_assoc W,hf]
  simp only [mul_assoc]

end AffO
end

noncomputable section
namespace AffO
open MX8

variable {k : Type} [Field k]

variable {small : Bool} {u v : D} {x y z : LaurentSeries k}

variable {A : EndM (LaurentSeries k)}

lemma bn_simple (h : Ids (LaurentSeries k)) (ha : Bru small A) (hv : rt small v)
    (hz : z ≠ 0) (hg : bdeg small v z = -1) :
    Bru small (A*T v z) := by
  have he : bdeg small (-v) z⁻¹ = 1 := by rw [bn_flip _ _ hz,hg,neg_neg]
  have hp : Pos small (T (-v) (-z⁻¹)) :=
    Pos.gen (rt_neg hv) (neg_ne_zero.mpr (inv_ne_zero hz))
      (show 0 < bdeg small (-v) (-z⁻¹) by rw [bn_neg,he]; decide)
  rw [bn_exchange h hv z,← mul_assoc,← mul_assoc]
  exact (Bru.step h (ha.pos hp) (rt_neg hv) (inv_ne_zero hz) he).pos hp

lemma bn_height (h : Ids (LaurentSeries k)) (n : ℕ) (ha : Bru small A) (hv : rt small v)
    (hz : z ≠ 0) (hg : -(n : ℤ) ≤ bdeg small v z) :
    Bru small (A*T v z) := by
  induction n generalizing A v z with
  | zero =>
    have hp : 0 < bdeg small v z := by have := bn_deg_ne hv z; omega
    exact ha.pos (.gen hv hz hp)
  | succ n ih =>
    by_cases hl : 0 < bdeg small v z
    · exact ha.pos (.gen hv hz hl)
    by_cases hm : bdeg small v z = -1
    · exact bn_simple h ha hv hz hm
    obtain ⟨u,x,hu,hx,h1,hb⟩ := bn_choose (k := k) hv
    obtain ⟨c,hc,ho,ht,_⟩ := bn_shift_pair h hu.1 hv.1 hx
    have hg' : -(n : ℤ) ≤ bdeg small (σ u v) (c*z) := by
      rw [bn_shift _ _ _ hc hz ho,h1,mul_one]
      omega
    have hx' := neg_ne_zero.mpr hx
    have ha' := Bru.step h ha hu hx' (by rw [bn_neg,h1])
    have hi := ih ha' (σ_rt hu hv) (mul_ne_zero hc hz) hg'
    have hj := Bru.step h hi hu hx h1
    rwa [mul_assoc _ (T (σ u v) _),← ht,mul_assoc A (N u (-x)),← mul_assoc (N u (-x)),
      show N u (-x)*N u x = 1 by simpa only [neg_neg] using bn_N_inv h hu.1 (-x),one_mul] at hj

lemma Bru.root (h : Ids (LaurentSeries k)) (ha : Bru small A) (hv : rt small v)
    (z : LaurentSeries k) : Bru small (A*T v z) := by
  by_cases hz : z = 0
  · rw [hz,h.zero,mul_one]; exact ha
  exact bn_height h (-bdeg small v z).toNat ha hv hz (by omega)

theorem bnb (h : Ids (LaurentSeries k)) (w : List (D × LaurentSeries k))
    (hw : ∀ p ∈ w, rt small p.1) :
    ∃ A W B, Pos small A ∧ BNW small W ∧ Pos small B ∧
      (w.map (fun p => T p.1 p.2)).prod = A*W*B := by
  change Bru small _
  induction w using List.reverseRecOn with
  | nil => exact Bru.one
  | append_singleton w p ih =>
    have hh : ∀ q ∈ w, rt small q.1 := fun q hq => hw q (List.mem_append.mpr (.inl hq))
    rw [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton]
    exact Bru.root h (ih hh) (hw p (by simp)) _

end AffO
end
