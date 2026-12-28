import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitStageScale
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitRackEnergy
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchFrontSingle

/-! The case where a frequency window forces one coordinate to be zero.
The origin has already been removed by the definition of rowsAt in this case.
All rows lie on the same axis. The map (i,j) ↦ (i+j)/d₀ then gives a direct
count without the additive constant in the length of an integer interval. -/
namespace AdjacentPair.Projective.Stage

open Finset Filter Long
open scoped Classical
noncomputable section

variable {t : Stage} {X A Z₀ B ρ Z ε σ : ℝ} {k : ℕ} {g : Rule} {b : TripleKey} {q : Duo}

def frontAxisFee (a : ℝ) := (10:ℝ)^50 * a^10

theorem fee_frontAxis : Fee frontAxisFee :=
  (fee_const (show (1:ℝ) ≤ 10^50 by norm_num)).mul (fee_id.pow 10)

private lemma axis_zero {J e : ℝ} (hj : 0 < J) (he : 0 < e) (h : 2*J < e)
    {z : ℤ} (hz : z ∈ band (2*(J/e))) : z = 0 := by
  have ha := (Long.mem_band (by positivity)).mp hz
  have hb : |(z:ℝ)| < 1 := ha.trans_lt (by rw [← mul_div_assoc]; exact (div_lt_one he).mpr h)
  rw [abs_lt] at hb
  have hx : -1 < z := by exact_mod_cast hb.1
  have hy : z < 1 := by exact_mod_cast hb.2
  omega

lemma Valid.axis_forced (ht : Valid t X A ρ Z₀ k) (hw : ¬ t.wide) (q : Duo) :
    (∀ p ∈ t.rowsAt q, p.1 = 0) ∨ (∀ p ∈ t.rowsAt q, p.2 = 0) := by
  by_cases hl : (t.E₁:ℝ) ≤ 2*t.J
  · have hr : 2*t.J < (t.E₂:ℝ) := lt_of_not_ge (fun h => hw ⟨hl,h⟩)
    exact Or.inr fun _ hp => axis_zero ht.jp ht.right_pos hr (rowsAt_spec.mp hp).2.1
  exact Or.inl fun _ hp => axis_zero ht.jp ht.left_pos (lt_of_not_ge hl) (rowsAt_spec.mp hp).1

lemma Valid.axis_large (ht : Valid t X A ρ Z₀ k) (hw : ¬ t.wide) : 2*t.J < t.E := by
  rw [Stage.E,Nat.cast_mul]
  by_cases hl : (t.E₁:ℝ) ≤ 2*t.J
  · have hr : 2*t.J < (t.E₂:ℝ) := lt_of_not_ge (fun h => hw ⟨hl,h⟩)
    exact hr.trans_le (le_mul_of_one_le_left (by positivity) ht.ve.1)
  exact (lt_of_not_ge hl).trans_le (le_mul_of_one_le_right (by positivity) ht.ve.2)

lemma Valid.axis_coord (ht : Valid t X A ρ Z₀ k) (hw : ¬ t.wide) (hq : q ∈ t.pairs)
    {p : ℤ × ℤ} (hp : p ∈ t.rowsAt q) :
    (t.d₀:ℤ) ∣ p.1 + p.2 ∧ p.1 + p.2 ≠ 0 ∧ |((p.1+p.2:ℤ):ℝ)| ≤ 2*t.J := by
  obtain ⟨hi,hj,hne,hd⟩ := rowsAt_spec.mp hp
  have hn := hne.resolve_left hw
  have h := ht.pair _ hq
  have ht₁ : 0 < t.T₁ := div_pos ht.jp ht.left_pos
  have ht₂ : 0 < t.T₂ := div_pos ht.jp ht.right_pos
  rcases ht.axis_forced hw q with hz | hz
  · have he := hz p hp
    have hd' : (t.d₀:ℤ) ∣ p.2 * (q.1:ℤ) := by simpa [det,he] using hd
    have hd'' := Int.natCast_dvd.mp hd'
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hd''
    rw [he,zero_add]
    refine ⟨Int.natCast_dvd.mpr (h.unit₁.dvd_of_dvd_mul_right hd''),?_,?_⟩
    · intro hp₀
      exact hn (by simp [det,he,hp₀])
    · exact ((Long.mem_band (by positivity)).mp hj).trans
        (mul_le_mul_of_nonneg_left (div_le_self ht.jp.le ht.ve.2) (by norm_num))
  · have he := hz p hp
    have hd' : (t.d₀:ℤ) ∣ p.1 * (q.2:ℤ) := by simpa [det,he] using hd
    have hd'' := Int.natCast_dvd.mp hd'
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hd''
    rw [he,add_zero]
    refine ⟨Int.natCast_dvd.mpr (h.unit₂.dvd_of_dvd_mul_right hd''),?_,?_⟩
    · intro hp₀
      exact hn (by simp [det,he,hp₀])
    · exact ((Long.mem_band (by positivity)).mp hi).trans
        (mul_le_mul_of_nonneg_left (div_le_self ht.jp.le ht.ve.1) (by norm_num))

lemma Valid.axis_rows (ht : Valid t X A ρ Z₀ k) (hw : ¬ t.wide) (hq : q ∈ t.pairs) :
    ((t.rowsAt q).card:ℝ) ≤ 4*t.J/t.d₀ := by
  let a (p : ℤ × ℤ) := (p.1+p.2)/(t.d₀:ℤ)
  let R := 2*t.J/t.d₀
  have hd : 0 < (t.d₀:ℝ) := by exact_mod_cast ht.d₀pos
  have hj := ht.jp
  have hR : 0 ≤ R := by unfold R; positivity
  have ha (p : ℤ × ℤ) (hp : p ∈ t.rowsAt q) : a p * t.d₀ = p.1+p.2 :=
    Int.ediv_mul_cancel (ht.axis_coord hw hq hp).1
  have hc : (t.rowsAt q).card ≤ ((band R).erase 0).card := by
    apply card_le_card_of_injOn a
    · intro p hp
      obtain ⟨_,hn,hb⟩ := ht.axis_coord hw hq hp
      refine mem_erase.mpr ⟨fun h => hn (by rw [← ha p hp,h,zero_mul]),?_⟩
      have he : (a p:ℝ)*t.d₀ = ((p.1+p.2:ℤ):ℝ) := by exact_mod_cast ha p hp
      apply (Long.mem_band hR).mpr
      rw [show R = 2*t.J/t.d₀ from rfl,le_div_iff₀ hd,← Nat.abs_cast (R := ℝ) t.d₀,
        ← abs_mul,he]
      exact hb
    · intro p hp p' hp' he
      have hs : p.1+p.2 = p'.1+p'.2 := by rw [← ha p hp,← ha p' hp',he]
      rcases ht.axis_forced hw q with hz | hz
      · rw [hz p hp,hz p' hp',zero_add,zero_add] at hs
        exact Prod.ext ((hz p hp).trans (hz p' hp').symm) hs
      · rw [hz p hp,hz p' hp',add_zero,add_zero] at hs
        exact Prod.ext hs ((hz p hp).trans (hz p' hp').symm)
  have h₀ : (0:ℤ) ∈ band R := (Long.mem_band hR).mpr (by simpa using hR)
  have hc' : (((band R).erase 0).card:ℝ)+1 = (band R).card := by
    exact_mod_cast card_erase_add_one h₀
  apply (Nat.cast_le.mpr hc).trans
  rw [show 4*t.J/t.d₀ = 2*R by unfold R; ring]
  linarith [Long.card_band hR]

lemma Valid.axis_cells (ht : Valid t X A ρ Z₀ k) (hw : ¬ t.wide) (hq : q ∈ t.pairs) :
    ((t.I ×ˢ t.rowsAt q).card:ℝ) ≤ 8*t.N*((t.E:ℝ)/t.J) := by
  have hi : (t.I.card:ℝ) ≤ 2*t.U := by
    have hs : t.I ⊆ Icc 1 ⌊2*t.U⌋₊ := by
      intro m hm
      have h := ht.row m hm
      have hp : 0 < m := by exact_mod_cast ht.up.trans_le h.1
      exact mem_Icc.mpr ⟨hp,Nat.le_floor h.2.1⟩
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (mul_nonneg (by norm_num) ht.up.le)
  rw [card_product,Nat.cast_mul]
  apply (mul_le_mul hi (ht.axis_rows hw hq) (by positivity)
    (mul_nonneg (by norm_num) ht.up.le)).trans
  have hd : 0 < (t.d₀:ℝ) := by exact_mod_cast ht.d₀pos
  have hj := ht.jp
  have hv := ht.vp
  have he : 0 < (t.E:ℝ) := by exact_mod_cast ht.Ep
  have hf : (t.d:ℝ)*t.e = t.d₀*(t.E:ℝ) := by
    rw [Stage.E,Nat.cast_mul,← mul_assoc,ht.factor]
  unfold N H Stage.B
  rw [hf]
  exact le_of_eq (by field_simp <;> ring)

abbrev AxisPoint := ℕ × ℤ × ℤ

def axisTone (t : Stage) (q : Duo) (a : AxisPoint) : ℤ :=
  -((a.1:ℤ)*t.index q a.2.1 a.2.2)

def axisSet (t : Stage) (q : Duo) := (t.I ×ˢ t.rowsAt q).image (t.axisTone q)

def axisFiber (t : Stage) (q : Duo) (n : ℤ) :=
  (t.I ×ˢ t.rowsAt q).filter fun a => t.axisTone q a = n

def axisCoeff (t : Stage) (q : Duo) (n : ℤ) : ℂ :=
  ∑ a ∈ t.axisFiber q n, t.a a.1 * t.atWeight q a.2.1 a.2.2

def axisWave (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (n : ℤ) : Signal :=
  t.axisCoeff q n • t.rearSignal g b q n

lemma axis_index_eq {p : ℤ × ℤ} (hp : p ∈ t.rowsAt q) :
    t.index q p.1 p.2 * (t.d₀:ℤ) = det q.1 q.2 p.1 p.2 :=
  Int.ediv_mul_cancel (rowsAt_spec.mp hp).2.2.2

lemma Valid.axis_unique (ht : Valid t X A ρ Z₀ k) (hw : ¬ t.wide) (hq : q ∈ t.pairs)
    {p p' : ℤ × ℤ} (hp : p ∈ t.rowsAt q) (hp' : p' ∈ t.rowsAt q)
    (he : t.index q p.1 p.2 = t.index q p'.1 p'.2) : p = p' := by
  have hd : det q.1 q.2 p.1 p.2 = det q.1 q.2 p'.1 p'.2 := by
    rw [← axis_index_eq hp,← axis_index_eq hp',he]
  have h := ht.pair q hq
  rcases ht.axis_forced hw q with hz | hz
  · have hq₁ : (q.1:ℤ) ≠ 0 := by exact_mod_cast (h.left_pos ht.vp).ne'
    refine Prod.ext ((hz p hp).trans (hz p' hp').symm) (mul_right_cancel₀ hq₁ ?_)
    simpa only [det,hz p hp,hz p' hp',zero_mul,zero_sub,neg_inj] using hd
  · have hq₂ : (q.2:ℤ) ≠ 0 := by exact_mod_cast (h.right_pos ht.vp).ne'
    refine Prod.ext (mul_right_cancel₀ hq₂ ?_) ((hz p hp).trans (hz p' hp').symm)
    simpa only [det,hz p hp,hz p' hp',zero_mul,sub_zero] using hd

lemma Valid.axis_freq (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X)
    (hw : ¬ t.wide) (hq : q ∈ t.pairs) {n : ℤ} (hn : n ∈ t.axisSet q) :
    n ≠ 0 ∧ (n.natAbs:ℝ) ≤ X^100 := by
  obtain ⟨⟨m,p⟩,hmp,rfl⟩ := mem_image.mp hn
  obtain ⟨hm,hp⟩ := mem_product.mp hmp
  have hr := ht.row m hm
  have hm₀ : 0 < (m:ℤ) := by exact_mod_cast ht.up.trans_le hr.1
  have hdn := (rowsAt_spec.mp hp).2.2.1.resolve_left hw
  have hi : t.index q p.1 p.2 ≠ 0 := by
    intro he
    exact hdn (by rw [← axis_index_eq hp,he,zero_mul])
  change -((m:ℤ)*t.index q p.1 p.2) ≠ 0 ∧ _
  refine ⟨neg_ne_zero.mpr (mul_ne_zero hm₀.ne' hi),?_⟩
  have hv : 0 < X := by linarith
  have hb := (ht.axis_coord hw hq hp).2.2.trans (mul_le_mul_of_nonneg_left ht.je (by norm_num))
  have he : |((det q.1 q.2 p.1 p.2):ℝ)| ≤ (2*X)*(2*X) := by
    have hq' := (ht.pair q hq).qmax ht
    rcases ht.axis_forced hw q with hz | hz
    · rw [hz p hp,zero_add] at hb
      rw [det,hz p hp,zero_mul,zero_sub,Int.cast_neg,abs_neg,Int.cast_mul,Int.cast_natCast,
        abs_mul,Nat.abs_cast]
      exact mul_le_mul hb hq'.1 (by positivity) (by positivity)
    · rw [hz p hp,add_zero] at hb
      rw [det,hz p hp,zero_mul,sub_zero,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
      exact mul_le_mul hb hq'.2 (by positivity) (by positivity)
  have hi' : |(t.index q p.1 p.2:ℝ)| ≤ (2*X)*(2*X) := by
    rw [← axis_index_eq hp,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast] at he
    exact (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast ht.d₀pos)).trans he
  have hm' := hr.2.1.trans (mul_le_mul_of_nonneg_left ht.ue (by norm_num))
  rw [abs_cast_natAbs]
  change |((-((m:ℤ)*t.index q p.1 p.2):ℤ):ℝ)| ≤ _
  rw [Int.cast_neg,abs_neg,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
  apply (mul_le_mul hm' hi' (abs_nonneg _) (by positivity)).trans
  calc
    _ = 8*X^3 := by ring
    _ ≤ X*X^3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = X^4 := by ring
    _ ≤ X^100 := pow_le_pow_right₀ (by linarith : 1 ≤ X) (by decide)

lemma Valid.axis_fiber (ht : Valid t X A ρ Z₀ k) (hw : ¬ t.wide) (hq : q ∈ t.pairs)
    {n : ℤ} (hn : n ≠ 0) : (t.axisFiber q n).card ≤ n.natAbs.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    have he : t.axisTone q a = n := (mem_filter.mp ha).2
    apply Nat.mem_divisors.mpr
    refine ⟨?_,(Int.natAbs_pos.mpr hn).ne'⟩
    rw [← he,axisTone,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right _ _
  · intro a ha a' ha' he
    obtain ⟨ha,hn⟩ := mem_filter.mp ha
    obtain ⟨ha',hn'⟩ := mem_filter.mp ha'
    obtain ⟨hm,hp⟩ := mem_product.mp ha
    have hp' := (mem_product.mp ha').2
    have hm₀ : (a.1:ℤ) ≠ 0 := by
      exact_mod_cast (ht.up.trans_le (ht.row _ hm).1).ne'
    apply Prod.ext he
    apply ht.axis_unique hw hq hp hp'
    have hh := hn.trans hn'.symm
    unfold axisTone at hh
    rw [← he] at hh
    exact mul_left_cancel₀ hm₀ (neg_inj.mp hh)

lemma Valid.axis_coeff (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X) (hA : 1 ≤ A)
    (hw : ¬ t.wide) (hq : q ∈ t.pairs)
    (hτ : ∀ d : ℕ, (d:ℝ) ≤ X^100 → (d.divisors.card:ℝ) ≤ Z)
    {n : ℤ} (hn : n ∈ t.axisSet q) : ‖t.axisCoeff q n‖ ≤ Z*A^2 := by
  have hh := ht.axis_freq hx hw hq hn
  have hf : ((t.axisFiber q n).card:ℝ) ≤ Z :=
    (Nat.cast_le.mpr (ht.axis_fiber hw hq hh.1)).trans (hτ _ hh.2)
  have hw₁ := (ht.smooth q hq).1
  have hw₂ := (ht.smooth q hq).2.1
  have ha₀ : 0 ≤ A := by linarith
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ t.axisFiber q n, A^2 := by
      apply sum_le_sum
      intro a ha
      have hm := (mem_product.mp (mem_filter.mp ha).1).1
      rw [atWeight,norm_mul,norm_mul,sq]
      apply (mul_le_of_le_one_left (by positivity) (ht.row _ hm).2.2).trans
      exact mul_le_mul (hw₁.jet _).value (hw₂.jet _).value (norm_nonneg _) ha₀
    _ = ((t.axisFiber q n).card:ℝ)*A^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (sq_nonneg _)

lemma axis_note (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) (n : ℤ) :
    note n (t.axisWave g b q n) =
      t.axisCoeff q n • note n (t.rearSignal g b q n) := by
  funext x
  by_cases hx : Strip x <;> simp [axisWave,note,trim,tune,hx,Set.indicator] <;> ring

lemma axis_packet_eq (t : Stage) (g : Rule) (b : TripleKey) (q : Duo) :
    t.rear g b q = packet (t.axisSet q) (t.axisWave g b q) := by
  have h (a : AxisPoint) (ha : a ∈ t.I ×ˢ t.rowsAt q) : t.axisTone q a ∈ t.axisSet q :=
    mem_image.mpr ⟨a,ha,rfl⟩
  calc
    _ = ∑ a ∈ t.I ×ˢ t.rowsAt q, (t.a a.1 * t.atWeight q a.2.1 a.2.2) •
        note (t.axisTone q a) (t.rearSignal g b q (t.axisTone q a)) := by
      rw [sum_product] <;> rfl
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (g := t.axisTone q) h,packet]
      refine sum_congr rfl fun n _ => ?_
      rw [axis_note,axisCoeff,axisFiber,sum_smul]
      refine sum_congr rfl fun a ha => ?_
      rw [(mem_filter.mp ha).2]

lemma axis_packet (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X) (hA : 1 ≤ A) (hZ : 1 ≤ Z)
    (hw : ¬ t.wide) (hq : q ∈ t.pairs)
    (hτ : ∀ d : ℕ, (d:ℝ) ≤ X^100 → (d.divisors.card:ℝ) ≤ Z)
    (h : KernelRule g A B ε k) (hi : b ∈ g.triples) :
    Packet (t.axisSet q) (t.axisWave g b q) t.s 200 (fun _ => Z*A^2*(B/t.s)) := by
  refine ⟨ht.sp,by norm_num,?_,?_⟩
  · intro n hn
    have hs := rear_support ht ht.sp h hi hq n
    have hz : 0 ≤ Z := by linarith
    refine ⟨ht.sp,by norm_num,mul_nonneg (by positivity) hs.amp,?_,?_⟩
    · change Measurable (fun x => t.axisCoeff q n * t.rearSignal g b q n x)
      exact measurable_const.mul hs.meas
    · intro x hx'
      have hn' : t.rearSignal g b q n x ≠ 0 := fun hz => hx' (by simp [axisWave,hz])
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hs.bound x hn'
      refine ⟨h₁,h₂,h₃,h₄,h₅,?_⟩
      rw [axisWave,Pi.smul_apply,norm_smul]
      exact mul_le_mul (ht.axis_coeff hx hA hw hq hτ hn) h₆ (norm_nonneg _) (by positivity)
  · intro n _ y x
    simp only [axisWave,Pi.smul_apply,rear_vertical t g b q n y x]

lemma axis_raw (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X) (hA : 1 ≤ A) (hZ : 1 ≤ Z)
    (hw : ¬ t.wide) (hq : q ∈ t.pairs)
    (hτ : ∀ d : ℕ, (d:ℝ) ≤ X^100 → (d.divisors.card:ℝ) ≤ Z)
    (h : KernelRule g A B ε k) (hi : b ∈ g.triples) :
    raw (t.rear g b q) ≤ 128*200^5*(Z*A^2*B)^2 * t.N * ((t.E:ℝ)/t.J) := by
  have hr := (axis_packet ht hx hA hZ hw hq hτ h hi).raw_le
  have hs := ht.sp
  have hc : ((t.axisSet q).card:ℝ) ≤ 8*t.N*((t.E:ℝ)/t.J) :=
    (Nat.cast_le.mpr card_image_le).trans (ht.axis_cells hw hq)
  rw [axis_packet_eq]
  apply hr.trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (by positivity)).trans
  exact le_of_eq (by field_simp <;> ring)

lemma Valid.axis_ratio (ht : Valid t X A ρ Z₀ k) (hA : 1 ≤ A) (hw : ¬ t.wide) :
    t.s^2 ≤ A*t.Q := by
  have hv := ht.vp
  have hd := ht.dp
  have he := ht.ep
  have hE : 0 < (t.E:ℝ) := by exact_mod_cast ht.Ep
  have hA' : 0 < A := by linarith
  have hE' : (t.E:ℝ) ≤ t.e := by exact_mod_cast Nat.le_of_dvd ht.e.1 ht.E
  have hj : t.J ≤ (t.e:ℝ) := by linarith [ht.axis_large hw,ht.jp]
  have hd' : 1 ≤ (t.d:ℝ) := by exact_mod_cast ht.d.1
  have h₁ := mul_le_mul ht.M.2.2 hj ht.jp.le (mul_nonneg hA'.le hv.le)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_right h₁ hv.le) hE' hE.le (by positivity)
  have h₃ := h₂.trans (le_mul_of_one_le_right (by positivity) hd')
  rw [ht.scale,U,Stage.B,Q]
  let L := (t.d:ℝ)*(t.e:ℝ)^2*t.E
  have hl : 0 < L := by unfold L; positivity
  calc
    _ = t.M*t.J*t.V*t.E/L := by unfold L; field_simp <;> ring
    _ ≤ A*t.V*t.e*t.V*t.e*t.d/L := div_le_div_of_nonneg_right h₃ hl.le
    _ = _ := by unfold L; field_simp <;> ring

lemma Valid.axis_budget (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X) :
    2*200^4*t.s^2 ≤ (⌊X^100⌋₊:ℝ) := by
  have hx' : 1 ≤ X := by linarith
  have hc : (2:ℝ)*200^4 ≤ X^4 :=
    le_trans (by norm_num : (2:ℝ)*200^4 ≤ 1000^4) (pow_le_pow_left₀ (by norm_num) hx 4)
  have hs : t.s^2 ≤ X^4 := (pow_le_pow_left₀ ht.sp.le ht.se.2 2).trans_eq (by ring)
  calc
    _ ≤ X^4*X^4 := mul_le_mul hc hs (sq_nonneg _) (by positivity)
    _ = X^8 := by ring
    _ ≤ X^10 := pow_le_pow_right₀ hx' (by decide)
    _ ≤ _ := front_floor hx

lemma frontAxisFee_bound (hA : 1 ≤ A) (hB : 1 ≤ B) (hZ : 1 ≤ Z) :
    broadCost 200 * (Z * ((1+2*200^4)*A)) * (128*200^5*(Z*A^2*B)^2) ≤
      frontAxisFee (A+B+Z) := by
  have ha : 0 < A := by linarith
  have hb : 0 < B := by linarith
  have hz : 0 < Z := by linarith
  let C : ℝ := broadCost 200 * (1+2*200^4) * (128*200^5)
  have hc : C ≤ (10:ℝ)^50 := by unfold C broadCost; norm_num
  have ha' := pow_le_pow_left₀ ha.le (by linarith : A ≤ A+B+Z) 5
  have hb' := pow_le_pow_left₀ hb.le (by linarith : B ≤ A+B+Z) 2
  have hz' := pow_le_pow_left₀ hz.le (by linarith : Z ≤ A+B+Z) 3
  have h₁ := mul_le_mul (mul_le_mul ha' hb' (by positivity) (by positivity)) hz'
    (by positivity) (by positivity)
  calc
    _ = C * (A^5 * B^2 * Z^3) := by unfold C; ring
    _ ≤ (10:ℝ)^50 * ((A+B+Z)^5*(A+B+Z)^2*(A+B+Z)^3) :=
      mul_le_mul hc h₁ (by positivity) (by positivity)
    _ = _ := by rw [frontAxisFee,← pow_add,← pow_add]

theorem rear_axis_full (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X) (hA : 1 ≤ A) (hZ : 1 ≤ Z)
    (hτ : ∀ d : ℕ, (d:ℝ) ≤ X^100 → (d.divisors.card:ℝ) ≤ Z)
    (hu : Uniform ⌊X^100⌋₊ σ) (hz : (⌊X^100⌋₊:ℝ)^σ ≤ Z)
    (h : KernelRule g A B ε k) (hi : b ∈ g.triples) (hw : ¬ t.wide) (hq : q ∈ t.pairs) :
    form (tag (q.1*q.2)) (t.rear g b q) (t.rear g b q) ≤
      frontAxisFee (A+B+Z) * t.N * ((t.E:ℝ)/t.J) := by
  have hp := axis_packet ht hx hA hZ hw hq hτ h hi
  have hq' := ht.pair q hq
  have hf := hu.broad_full hp.broad hp.seed hq'.square.ne_zero (ht.axis_budget hx)
  rw [← axis_packet_eq] at hf
  have hs : t.s^2 ≤ A*((q.1*q.2:ℕ):ℝ) := (ht.axis_ratio hA hw).trans
    (mul_le_mul_of_nonneg_left (ht.front_q hq).1 (by linarith))
  have hq₀ : 0 < ((q.1*q.2:ℕ):ℝ) := ht.qp.trans_le (ht.front_q hq).1
  have hc : 1 + (2*200^4*t.s^2)/((q.1*q.2:ℕ):ℝ) ≤ (1+2*200^4)*A := by
    rw [add_mul,one_mul]
    refine add_le_add hA ((div_le_iff₀ hq₀).mpr ?_)
    rw [mul_assoc (2*200^4:ℝ) A]
    exact mul_le_mul_of_nonneg_left hs (by norm_num)
  have hz' : 0 ≤ Z := by linarith
  have ha := ht.np
  have hj := ht.jp
  have hcost : 0 ≤ broadCost 200 := sq_nonneg _
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul hz hc (by positivity) hz') hcost
  have h₂ := axis_raw ht hx hA hZ hw hq hτ h hi
  have ha' : 0 < A := by linarith
  have h₃ := mul_le_mul h₁ h₂ (raw_nn _) (by positivity)
  apply hf.trans
  apply h₃.trans
  rw [← mul_assoc _ _ ((t.E:ℝ)/t.J),← mul_assoc _ _ t.N]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (frontAxisFee_bound hA h.cost hZ) ha.le) (by positivity)

/-! Complex pairing and summation. Multiplying the second signal by the
pairing itself eliminates the phase in the real Cauchy inequality. -/

lemma tag_cauchy_sq {S : ℕ} (hs : S ≠ 0) {f g : Signal} (hf : Seed f) (hg : Seed g) :
    ‖pairing S f g‖^2 ≤ form (tag S) f f * form (tag S) g g := by
  let z := pairing S f g
  have hp := form_cauchy hf (hg.smul z) (tag S) (fun _ ha => form_class_nn ha hs)
  have h₁ : pairing S f (z • g) = z * star z := by
    have hh := pairing_scale S (1:ℂ) z f g
    rw [one_smul,one_mul,mul_comm (star z)] at hh
    exact hh
  have h₂ : form (tag S) f (z • g) = ‖z‖^2 := by
    rw [form_eq_re S hf (hg.smul z),h₁,Complex.star_def,Complex.mul_conj,
      Complex.ofReal_re,Complex.sq_norm]
  have h₃ : form (tag S) (z • g) (z • g) = ‖z‖^2 * form (tag S) g g := by
    rw [form_eq_re S (hg.smul z) (hg.smul z),pairing_scale,form_eq_re S hg hg,
      Complex.star_def,Complex.mul_conj,Complex.sq_norm]
    simp
  rw [h₂,h₃] at hp
  by_contra! h
  have hz : 0 < ‖z‖^2 :=
    (mul_nonneg (form_class_nn hf hs) (form_class_nn hg hs)).trans_lt h
  apply (not_lt_of_ge hp)
  calc
    _ = ‖z‖^2 * (form (tag S) f f * form (tag S) g g) := by ring
    _ < ‖z‖^2 * ‖z‖^2 := mul_lt_mul_of_pos_left h hz
    _ = _ := (sq _).symm

def axisPairFee (a : ℝ) := 4*(frontFee a+frontAxisFee a)

theorem fee_axisPair : Fee axisPairFee :=
  (fee_const (show (1:ℝ) ≤ 4 by norm_num)).mul (fee_front.add fee_frontAxis)

lemma Valid.axis_cost (ht : Valid t X A ρ Z₀ k) (hρ : 1 ≤ ρ) (hq : q ∈ t.pairs) :
    (t.energy + t.mass^2 * Real.sqrt t.Y / ((q.1*q.2:ℕ):ℝ)) * ((t.E:ℝ)/t.J) ≤
      (Real.sqrt (t.energy*t.mainWeight)+t.mass*Real.sqrt (t.crossWeight ρ))^2 := by
  have he := t.energy_nn
  have hm := t.mass_nn
  have hv := ht.vp
  have hj := ht.jp
  have hM := ht.mp
  have hQ := ht.qp
  have hY := ht.yp
  have hρ' : 0 < ρ := by linarith
  have ho : 0 ≤ t.overhang := by unfold overhang; positivity
  have ha : 0 ≤ (t.E:ℝ)/t.J := by positivity
  have hb : (t.E:ℝ)/t.J ≤ t.mainWeight := by
    unfold mainWeight
    exact le_trans (by linarith : (t.E:ℝ)/t.J ≤ 1+(t.E:ℝ)/t.J+t.overhang)
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
  have hc : Real.sqrt t.Y/t.Q * ((t.E:ℝ)/t.J) ≤ t.crossWeight ρ := by
    unfold crossWeight
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_trans (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 1/ρ))
      (le_add_of_nonneg_right (by positivity : 0 ≤ t.overhang*Real.sqrt t.V))
  have hd : 0 ≤ t.crossWeight ρ := le_trans (by positivity) hc
  calc
    _ ≤ (t.energy + t.mass^2*Real.sqrt t.Y/t.Q) * ((t.E:ℝ)/t.J) :=
      mul_le_mul_of_nonneg_right
        (add_le_add (le_refl _) (div_le_div_of_nonneg_left (by positivity) hQ (ht.front_q hq).1)) ha
    _ = t.energy * ((t.E:ℝ)/t.J) + t.mass^2 * (Real.sqrt t.Y/t.Q * ((t.E:ℝ)/t.J)) := by ring
    _ ≤ t.energy*t.mainWeight + t.mass^2*t.crossWeight ρ := add_le_add
      (mul_le_mul_of_nonneg_left hb he) (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
    _ ≤ _ := by
      rw [add_sq,mul_pow,Real.sq_sqrt (mul_nonneg he (ha.trans hb)),Real.sq_sqrt hd]
      exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_refl _)

theorem axis_pair_bound (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X) (hA : 1 ≤ A)
    (hZ : 1 ≤ Z) (hρ : 1 ≤ ρ)
    (hτ : ∀ d : ℕ, (d:ℝ) ≤ X^100 → (d.divisors.card:ℝ) ≤ Z)
    (hu : Uniform ⌊X^100⌋₊ σ) (hz : (⌊X^100⌋₊:ℝ)^σ ≤ Z)
    (h : KernelRule g A B ε k) (hi : b ∈ g.triples) (hw : ¬ t.wide) (hq : q ∈ t.pairs) :
    ‖pairing (q.1*q.2) (t.head g b q) (t.rear g b q)‖ ≤
      (frontFee (A+B+Z)+frontAxisFee (A+B+Z))*Real.sqrt t.N *
        (Real.sqrt (t.energy*t.mainWeight) + t.mass*Real.sqrt (t.crossWeight ρ)) := by
  let K := frontFee (A+B+Z)+frontAxisFee (A+B+Z)
  let D := Real.sqrt (t.energy*t.mainWeight) + t.mass*Real.sqrt (t.crossWeight ρ)
  let V := t.energy + t.mass^2 * Real.sqrt t.Y / ((q.1*q.2:ℕ):ℝ)
  have ha : 1 ≤ A+B+Z := by linarith [h.cost]
  have h₁ := zero_le_one.trans (fee_front.one ha)
  have h₂ := zero_le_one.trans (fee_frontAxis.one ha)
  have hK : 0 ≤ K := add_nonneg h₁ h₂
  have hN := ht.np
  have hj := ht.jp
  have hm := t.mass_nn
  have hV : 0 ≤ V := add_nonneg t.energy_nn (by positivity)
  have hD : 0 ≤ D := by unfold D; positivity
  have hg := (head_packet ht h hi q).seed
  have hr := rear_seed ht ht.sp h hi hq
  have hq₀ := (ht.pair q hq).square.ne_zero
  have hu₁ : form (tag (q.1*q.2)) (t.head g b q) (t.head g b q) ≤ K*V :=
    (head_full ht hx hA hZ hτ h hi hq (dvd_refl _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h₂) hV)
  have hu₂ : form (tag (q.1*q.2)) (t.rear g b q) (t.rear g b q) ≤ K*t.N*((t.E:ℝ)/t.J) :=
    (rear_axis_full ht hx hA hZ hτ hu hz h hi hw hq).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h₁) hN.le) (by positivity))
  change _ ≤ K*Real.sqrt t.N*D
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ form (tag (q.1*q.2)) (t.head g b q) (t.head g b q) *
        form (tag (q.1*q.2)) (t.rear g b q) (t.rear g b q) := tag_cauchy_sq hq₀ hg hr
    _ ≤ K*V*(K*t.N*((t.E:ℝ)/t.J)) :=
      mul_le_mul hu₁ hu₂ (form_class_nn hr hq₀) (by positivity)
    _ = K^2*t.N*(V*((t.E:ℝ)/t.J)) := by ring
    _ ≤ K^2*t.N*D^2 := mul_le_mul_of_nonneg_left (ht.axis_cost hρ hq) (by positivity)
    _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt hN.le]

theorem axis_pair_sum (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X) (hA : 1 ≤ A)
    (hZ : 1 ≤ Z) (hρ : 1 ≤ ρ)
    (hτ : ∀ d : ℕ, (d:ℝ) ≤ X^100 → (d.divisors.card:ℝ) ≤ Z)
    (hu : Uniform ⌊X^100⌋₊ σ) (hz : (⌊X^100⌋₊:ℝ)^σ ≤ Z)
    (h : KernelRule g A B ε k) (hi : b ∈ g.triples) (hw : ¬ t.wide) :
    (∑ q ∈ t.pairs, ‖pairing (q.1*q.2) (t.head g b q) (t.rear g b q)‖) ≤
      axisPairFee (A+B+Z) * t.budget ρ := by
  let K := frontFee (A+B+Z)+frontAxisFee (A+B+Z)
  let D := Real.sqrt (t.energy*t.mainWeight) + t.mass*Real.sqrt (t.crossWeight ρ)
  have ha : 1 ≤ A+B+Z := by linarith [h.cost]
  have hK : 0 ≤ K := zero_le_one.trans ((fee_front.add fee_frontAxis).one ha)
  have hm := t.mass_nn
  have hD : 0 ≤ D := by unfold D; positivity
  have hu' := ht.up
  have hb := ht.bp
  calc
    _ ≤ ∑ _q ∈ t.pairs, K*Real.sqrt t.N*D :=
      sum_le_sum fun _ hq => axis_pair_bound ht hx hA hZ hρ hτ hu hz h hi hw hq
    _ = (t.pairs.card:ℝ)*(K*Real.sqrt t.N*D) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 4*t.Q*(K*Real.sqrt t.N*D) :=
      mul_le_mul_of_nonneg_right ht.pair_count (by positivity)
    _ = 4*K*(t.Q*Real.sqrt t.N*D) := by ring
    _ ≤ _ := by
      change _ ≤ 4*K*(t.mass*(t.U+t.U*t.B)+t.Q*Real.sqrt t.N*D)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

end
end AdjacentPair.Projective.Stage
