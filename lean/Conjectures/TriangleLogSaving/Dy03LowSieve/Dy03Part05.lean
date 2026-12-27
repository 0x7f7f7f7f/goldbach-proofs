import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part04

-- Dy03Raw
/-! 未筛样本只要求既约类的绝对误差。利用先前的收缩判据，用原函数的一阶绝对矩控制所有小读数误差。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def rawShape := model 0 (1/2)
def sample (S : Finset ℕ) (w : ℝ) (f : Mass) := w * ∑ n ∈ S, f n

structure Raw (D Q : ℕ) (S : Finset ℕ) (w E : ℝ) : Prop where
  weight : 0 ≤ w
  error : 0 ≤ E
  unit : ∀ n ∈ S, UnitAt D n
  square : D^2 ≤ Q
  small : (D:ℝ)^4 * E ≤ 1/2
  read : ∀ d : ℕ, 0 < d → d ≤ Q → SmoothAt D d → ∀ a : ℕ, a.Coprime d →
    |w * (cell S d a).card - rawShape d| ≤ E

variable {D Q X d e a b m n : ℕ} {S T L R : Finset ℕ} {w u v E δ : ℝ} {f : Mass}

theorem raw_formula (d : ℕ) : rawShape d = 1 / (d.totient:ℝ) := by
  have h : loss 0 = fun _ => 0 := by
    funext p
    exact ite_eq_right (by omega : ¬ (2 < p ∧ p ≤ 0))
  simp only [rawShape,model,width_totient,h,factor,sub_zero,prod_const_one,mul_one]
  norm_num

theorem raw_pos (hd : 0 < d) : 0 < rawShape d := model_pos _ (by norm_num) hd

theorem raw_div (hd : d ∈ Icc 1 D) (_hδ : 0 ≤ δ) {x : ℝ} (hx : |x| ≤ δ) :
    |x / rawShape d| ≤ D * δ := by
  have ht := (Nat.totient_le d).trans (mem_Icc.mp hd).2
  rw [raw_formula,one_div,div_inv_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d.totient),mul_comm]
  exact mul_le_mul (Nat.cast_le.mpr ht) hx (abs_nonneg _) (by positivity)

theorem Raw.pairs (h : Raw D Q S w E) (he : e ∈ Icc 1 D) (hm : UnitAt D m)
    (hd : d ∈ Icc 1 D) (hn : UnitAt D n)
    (hc : n % Nat.gcd e d = m % Nat.gcd e d) :
    |w * (joint S e m d n).card - rawShape d / rawShape (Nat.gcd e d) * rawShape e| ≤ E := by
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder' (show m ≡ n [MOD Nat.gcd e d] from hc.symm)
  obtain ⟨he0,he'⟩ := mem_Icc.mp he
  obtain ⟨hd0,hd'⟩ := mem_Icc.mp hd
  have hle : Nat.lcm e d ≤ Q := (Nat.lcm_le_mul he0 hd0).trans
    ((Nat.mul_le_mul he' hd').trans (by rw [← sq]; exact h.square))
  have hs := (smooth_of_le he0 he').lcm (smooth_of_le hd0 hd')
  have h1 : a.Coprime e := Nat.coprime_iff_gcd_eq_one.mpr
    (ha.gcd_eq.trans (hm.coprime (smooth_of_le he0 he')))
  have h2 : a.Coprime d := Nat.coprime_iff_gcd_eq_one.mpr
    (hb.gcd_eq.trans (hn.coprime (smooth_of_le hd0 hd')))
  have h3 := (Nat.coprime_mul_iff_right.mpr ⟨h1,h2⟩).of_dvd_right (Nat.lcm_dvd_mul e d)
  rw [joint_lcm ha hb,rawShape,model_joint 0 (by norm_num) he0 hd0]
  exact h.read _ (Nat.lcm_pos he0 hd0) hle hs _ h3

theorem Raw.stable (h : Raw D Q S w E) (hs : S ⊆ T) (hu : ∀ n ∈ T, UnitAt D n) :
    Stable D T rawShape (targetMass S w) := by
  have hh : Mixing D T rawShape (targetMass S w) ((D:ℝ)*E) := by
    intro e he m hm d hd n hn
    rw [gap,target_joint hs]
    split
    · next hc =>
      rw [div_sub' (raw_pos (mem_Icc.mp he).1).ne',mul_comm (rawShape e)]
      exact raw_div he h.error (h.pairs he (hu _ hm) hd (hu _ hn) hc)
    · next hc =>
      rw [joint_empty hc,card_empty,Nat.cast_zero,mul_zero,zero_div,sub_zero,abs_zero]
      exact mul_nonneg (by positivity) h.error
  apply hh.stable (fun _ hd => (raw_pos (mem_Icc.mp hd).1).ne') _
    (mul_nonneg (by positivity) h.error)
  · linarith only [h.small]
  · intro n _
    unfold targetMass
    split
    · exact h.weight
    · exact le_rfl

theorem Raw.transfer (h : Raw D Q S w E) (hf : Test D f)
    (hf0 : ∀ n ∈ S, 0 ≤ f n) (hl : ∀ n ∈ L, UnitAt D n) (hr : ∀ n ∈ R, UnitAt D n)
    (hδ : 0 ≤ δ)
    (hdiff : ∀ d ∈ Icc 1 D, ∀ n : ℕ, UnitAt D n →
      |u*(cell L d n).card - v*(cell R d n).card| ≤ δ) :
    |sample L u f - sample R v f| ≤ 2 * (D:ℝ)^3 * δ * sample S w f := by
  let T := S ∪ (L ∪ R)
  have hs : S ⊆ T := subset_union_left
  have hL : L ⊆ T := subset_union_left.trans subset_union_right
  have hR : R ⊆ T := subset_union_right.trans subset_union_right
  have hu : ∀ n ∈ T, UnitAt D n := by
    intro n hn
    rcases mem_union.mp hn with h1 | h1
    · exact h.unit n h1
    · exact (mem_union.mp h1).elim (hl n) (hr n)
  have ha : Small D T rawShape (fun n => targetMass L u n - targetMass R v n) (D*δ) := by
    intro d hd n hn
    rw [reading,sum_sub_distrib,target_cell hL,target_cell hR]
    exact raw_div hd hδ (hdiff d hd n (hu n hn))
  obtain ⟨z,hz⟩ := hf
  have hh := (h.stable hs hu).bound (by positivity) ha z
  simp only [← hz,sub_mul,sum_sub_distrib,targetMass_test hL,targetMass_test hR,
    targetMass_test hs] at hh
  rw [sum_congr (rfl : S = S) (fun n hn => abs_of_nonneg (hf0 n hn))] at hh
  rw [sample,sample,sample]
  apply hh.trans
  exact le_of_eq (by ring)

theorem Raw.compare (h : Raw D Q S w E) (h' : Raw D Q T u E)
    (hf : Test D f) (hf0 : ∀ n ∈ S, 0 ≤ f n) :
    |sample S w f - sample T u f| ≤ 4 * (D:ℝ)^3 * E * sample S w f := by
  have hd (d : ℕ) (hd' : d ∈ Icc 1 D) (n : ℕ) (hn : UnitAt D n) :
      |w*(cell S d n).card - u*(cell T d n).card| ≤ 2*E := by
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd'
    have hs := smooth_of_le hd1 hd2
    have he := hd2.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h.square)
    refine (abs_sub_le _ (rawShape d) _).trans ?_
    rw [abs_sub_comm (rawShape d),two_mul]
    exact add_le_add (h.read _ hd1 he hs _ (hn.coprime hs)) (h'.read _ hd1 he hs _ (hn.coprime hs))
  apply (h.transfer hf hf0 h.unit h'.unit (mul_nonneg (by norm_num) h.error) hd).trans
  exact le_of_eq (by ring)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Translation
/-! 对未筛样本固定若干坏类后，再把一个坏类平移到指定许可类。误差仍只用原始等差数列估计。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def translateSet (S : Finset ℕ) (v : ℕ) := S.image (fun n => n+v)

variable {X y D Q b d p n a i m v : ℕ} {S T : Finset ℕ} {w E : ℝ} {f : Mass}

theorem translated_card (S : Finset ℕ) (v : ℕ) : (translateSet S v).card = S.card :=
  card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)

theorem translate_sum (S : Finset ℕ) (v : ℕ) (f : Mass) :
    ∑ n ∈ translateSet S v, f n = ∑ n ∈ S, f (n+v) :=
  sum_image (fun _ _ _ _ he => Nat.add_right_cancel he)

theorem translated_residue (h : n ∈ translateSet (cell S b X) v) :
    n ≡ X+v [MOD b] := by
  obtain ⟨m,hm,rfl⟩ := mem_image.mp h
  exact (show m ≡ X [MOD b] from (mem_cell.mp hm).2).add_right v

theorem mod_substitute (a v d : ℕ) (hd : 0 < d) :
    ∃ m : ℕ, m+v ≡ a [MOD d] := by
  have h := Nat.mod_lt v hd
  refine ⟨a+(d-v % d),?_⟩
  change (a+(d-v % d)+v) % d = a % d
  rw [← Nat.add_mod_mod,add_assoc,Nat.sub_add_cancel h.le,Nat.add_mod_right]

theorem translate_cell (S : Finset ℕ) (hm : m ≡ X [MOD b]) (hn : m+v ≡ n [MOD d]) :
    cell (translateSet (cell S b X) v) d n =
      translateSet (cell S (Nat.lcm b d) m) v := by
  ext q
  rw [mem_cell,translateSet,translateSet,mem_image,mem_image]
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,he⟩
    obtain ⟨h1,h2⟩ := mem_cell.mp hz
    have h3 : z+v ≡ m+v [MOD d] := Nat.ModEq.trans he hn.symm
    exact ⟨z,mem_cell.mpr ⟨h1,Nat.modEq_and_modEq_iff_modEq_lcm.mp
      ⟨Nat.ModEq.trans h2 hm.symm,Nat.ModEq.add_right_cancel' v h3⟩⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨h1,h2⟩ := mem_cell.mp hz
    have h3 := Nat.modEq_and_modEq_iff_modEq_lcm.mpr
      (show z ≡ m [MOD Nat.lcm b d] from h2)
    exact ⟨⟨z,mem_cell.mpr ⟨h1,h3.1.trans hm⟩,rfl⟩,(h3.2.add_right v).trans hn⟩

theorem shift_back_unit (h : UnitAt D a) (hq : D ≤ Q) (hp : p ∈ odds y)
    (hx : pure X) (hs : SmoothAt D b) (_hd : p ∣ b) (hm : m ≡ X [MOD p])
    (he : m+jump X Q p i ≡ a [MOD b]) : m.Coprime b := by
  apply Nat.coprime_of_dvd'
  intro r hr hrm hrb
  exfalso
  by_cases hpr : r = p
  · subst r
    exact hx.2 p (mem_odds.mp hp).1 (mem_odds.mp hp).2.2
      (Nat.dvd_of_mod_eq_zero ((show X % p = m % p from hm.symm).trans (Nat.mod_eq_zero_of_dvd hrm)))
  · have hle := hs _ hr hrb
    have ht : a ≡ m [MOD r] := (he.symm.of_dvd hrb).trans
      (jump_fixed (mem_odds.mp hp).1 hr hpr (hle.trans hq) X m i)
    exact h _ (mem_primes.mpr ⟨hr,hle⟩) (Nat.dvd_of_mod_eq_zero
      ((show a % r = m % r from ht).trans (Nat.mod_eq_zero_of_dvd hrm)))

theorem Raw.move_cell (h : Raw D Q S w E) (hx : pure X) (hp : p ∈ odds y)
    (hi : i ∈ exits X p) (hb : 0 < b) (hs : SmoothAt D b) (hp' : p ∣ b)
    (hle : b * D ≤ Q) (hd : d ∈ Icc 1 D) (n : ℕ) :
    let v := jump X Q p i
    |w * (cell (translateSet (cell S b X) v) d n).card -
      w * (cell (cell S b (X+v)) d n).card| ≤ 2*E := by
  intro v
  have hq := (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans h.square
  have hh (a : ℕ) (ha : a ∈ translateSet (cell S b X) v) : UnitAt D a := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨hz,he⟩ := mem_cell.mp hz
    exact (h.unit z hz).shifted hq (mem_odds.mp hp).1 (Nat.ModEq.of_dvd hp' he) hi
  by_cases h0 : ∃ a : ℕ, a ≡ X+v [MOD b] ∧ a ≡ n [MOD d] ∧ UnitAt D a
  · obtain ⟨a,ha,han,hua⟩ := h0
    obtain ⟨hd0,hd'⟩ := mem_Icc.mp hd
    have hl := Nat.lcm_pos hb hd0
    obtain ⟨m,hm⟩ := mod_substitute a v _ hl
    have he := hm.of_dvd (Nat.dvd_lcm_left b d)
    have he' := hm.of_dvd (Nat.dvd_lcm_right b d)
    have hmb : m ≡ X [MOD b] := Nat.ModEq.add_right_cancel' v (he.trans ha)
    have hmd : m+v ≡ n [MOD d] := he'.trans han
    have hsm := hs.lcm (smooth_of_le hd0 hd')
    have hc := shift_back_unit hua hq hp hx hsm (hp'.trans (Nat.dvd_lcm_left b d))
      (hmb.of_dvd hp') (show m+jump X Q p i ≡ a [MOD Nat.lcm b d] from hm)
    have hle' := (Nat.lcm_le_mul hb hd0).trans ((Nat.mul_le_mul_left _ hd').trans hle)
    have hz : cell (cell S b (X+v)) d n = cell S (Nat.lcm b d) a := joint_lcm ha han
    rw [translate_cell S hmb hmd,translated_card,hz]
    refine (abs_sub_le _ (rawShape (Nat.lcm b d)) _).trans ?_
    rw [abs_sub_comm (rawShape _),two_mul]
    exact add_le_add (h.read _ hl hle' hsm _ hc) (h.read _ hl hle' hsm _ (hua.coprime hsm))
  · have hz1 : cell (translateSet (cell S b X) v) d n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ht,he⟩ := mem_cell.mp ha
      exact h0 ⟨a,translated_residue ht,he,hh a ht⟩
    have hz2 : cell (cell S b (X+v)) d n = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ht,he⟩ := mem_cell.mp ha
      obtain ⟨ht',he'⟩ := mem_cell.mp ht
      exact h0 ⟨a,he',he,h.unit a ht'⟩
    rw [hz1,hz2,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) h.error

theorem Raw.move (h : Raw D Q S w E) (hx : pure X) (hp : p ∈ odds y)
    (hi : i ∈ exits X p) (hb : 0 < b) (hs : SmoothAt D b) (hp' : p ∣ b)
    (hle : b * D ≤ Q) (hf : Test D f) (hf0 : ∀ n ∈ S, 0 ≤ f n) :
    let v := jump X Q p i
    |sample (cell S b X) w (fun n => f (n+v)) -
      sample (cell S b (X+v)) w f| ≤ 4*(D:ℝ)^3*E*sample S w f := by
  intro v
  have hq := (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans h.square
  have ht (a : ℕ) (ha : a ∈ translateSet (cell S b X) v) : UnitAt D a := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨hz,he⟩ := mem_cell.mp hz
    exact (h.unit z hz).shifted hq (mem_odds.mp hp).1 (Nat.ModEq.of_dvd hp' he) hi
  have hu (a : ℕ) (ha : a ∈ cell S b (X+v)) := h.unit a (mem_cell.mp ha).1
  have hh := h.transfer hf hf0 ht hu (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.error)
    (fun d hd n _ => h.move_cell hx hp hi hb hs hp' hle hd n)
  unfold sample at *
  rw [translate_sum] at hh
  apply hh.trans
  exact le_of_eq (by ring)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03BadStep
/-! 把一个指定素数的坏类质量与其余非零类的总质量比较。局部平均保证件数 p−2 在两端严格相等。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

variable {X y D Q b p n i k : ℕ} {S T P : Finset ℕ} {w E : ℝ} {f : Mass}

theorem sample_nonneg (hw : 0 ≤ w) (hf : ∀ n ∈ S, 0 ≤ f n) : 0 ≤ sample S w f :=
  mul_nonneg hw (sum_nonneg hf)

theorem sample_empty (w : ℝ) (f : Mass) : sample ∅ w f = 0 := by simp [sample]

theorem exit_cell (hp : Nat.Prime p) (hi : i ∈ exits X p)
    (hb : 0 < b) (hbq : b ≤ Q) (hc : b.Coprime p) (S : Finset ℕ) :
    cell S (b*p) (X+jump X Q p i) = (cell S b X).filter (fun n => n % p = i) := by
  have hn := hp.coprime_iff_not_dvd.mp hc.symm
  have hpos := hp.pos
  have h1 : X+jump X Q p i ≡ X [MOD b] := by
    rw [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_jump hp hb hbq hn X i),add_zero,Nat.mod_mod]
  have h2 : X+jump X Q p i ≡ i [MOD p] := by
    rw [Nat.ModEq,jump_to hp (rfl : X % p = X % p) hi,
      Nat.mod_eq_of_lt (by have := (mem_exits.mp hi).2.2; omega : i < p)]
  rw [← hc.lcm_eq_mul,← joint_lcm h1 h2,joint,Nat.mod_eq_of_lt
    (by have := (mem_exits.mp hi).2.2; omega : i < p)]

theorem bad_cell (b p X : ℕ) (hc : b.Coprime p) (S : Finset ℕ) :
    cell S (b*p) X = (cell S b X).filter (fun n => n % p = X % p) := by
  rw [← hc.lcm_eq_mul,← joint_lcm (Nat.ModEq.refl X) (Nat.ModEq.refl X)]
  rfl

theorem exit_sum (h : Raw D Q S w E) (hx : pure X) (hy : y ≤ D) (hp : p ∈ odds y)
    (hb : 0 < b) (hbq : b ≤ Q) (hc : b.Coprime p) (f : Mass) :
    (∑ i ∈ exits X p, sample (cell S (b*p) (X+jump X Q p i)) w f) =
      sample (cell S b X) w f - sample (cell S (b*p) X) w f := by
  obtain ⟨hpr,hpl,hp2⟩ := mem_odds.mp hp
  have hr : ∀ n ∈ cell S b X, n % p ∈ Icc 1 (p-1) :=
    fun n hn => mod_in_range hpr
      (h.unit n (mem_cell.mp hn).1 p (mem_primes.mpr ⟨hpr,hpl.trans hy⟩))
  have hh := sum_erase_add (Icc 1 (p-1))
    (fun i => sample ((cell S b X).filter (fun n => n % p = i)) w f)
    (mod_in_range hpr (hx.2 p hpr hp2))
  rw [eq_sub_iff_add_eq,bad_cell b p X hc]
  refine Eq.trans (b := ∑ i ∈ Icc 1 (p-1), sample ((cell S b X).filter (fun n => n % p = i)) w f) ?_ ?_
  · rw [← hh]
    congr 1
    refine sum_congr (rfl : exits X p = (Icc 1 (p-1)).erase (X % p)) ?_
    intro i hi
    rw [exit_cell hpr hi hb hbq hc]
  · simp only [sample,← mul_sum,sum_fiberwise_of_maps_to hr]

theorem average_sum (ha : Averaged X Q p f) (S : Finset ℕ) (b : ℕ) (w : ℝ) :
    (∑ i ∈ exits X p, sample (cell S (b*p) X) w (fun n => f (n+jump X Q p i))) =
      (exits X p).card * sample (cell S (b*p) X) w f := by
  simp only [sample,← mul_sum]
  rw [sum_comm,mul_left_comm ((exits X p).card:ℝ)]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun n hn => (ha n (Nat.ModEq.of_dvd (dvd_mul_left p b)
    (mem_cell.mp hn).2)).symm

theorem raw_loss (hp : p ∈ odds y) : loss y p = 1/((p:ℝ)-1) :=
  ite_eq_left ⟨(mem_odds.mp hp).2.2,(mem_odds.mp hp).2.1⟩

theorem raw_loss_small (hp : p ∈ odds y) : loss y p ≤ 1/2 := by
  have ht : (3:ℝ) ≤ p := by exact_mod_cast (mem_odds.mp hp).2.2
  rw [raw_loss hp,div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem fraction_error {x s e : ℝ} (hp : p ∈ odds y) (he : 0 ≤ e)
    (h : |((p:ℝ)-2)*x-(s-x)| ≤ ((p:ℝ)-2)*e) :
    |x - loss y p * s| ≤ e := by
  have ht : (3:ℝ) ≤ p := by exact_mod_cast (mem_odds.mp hp).2.2
  rw [raw_loss hp,one_div,inv_mul_eq_div,sub_div' (by linarith : (p:ℝ)-1 ≠ 0),
    abs_div,abs_of_pos (by linarith : 0 < (p:ℝ)-1),div_le_iff₀ (by linarith)]
  rw [show x*((p:ℝ)-1)-s = ((p:ℝ)-2)*x-(s-x) by ring]
  exact h.trans (by linarith)

theorem Raw.bad_step (h : Raw D Q S w E) (hx : pure X) (hy : y ≤ D) (hp : p ∈ odds y)
    (hb : 0 < b) (hs : SmoothAt D b) (hc : b.Coprime p)
    (hle : b*p*D ≤ Q) (hf : Test D f) (hf0 : ∀ n ∈ S, 0 ≤ f n) (ha : Averaged X Q p f) :
    |sample (cell S (b*p) X) w f - loss y p * sample (cell S b X) w f| ≤
      4*(D:ℝ)^3*E*sample S w f := by
  obtain ⟨hpr,hpl,hp2⟩ := mem_odds.mp hp
  have hd := hpr.pos.trans_le (hpl.trans hy)
  have hbq := (Nat.le_mul_of_pos_right b hpr.pos).trans
    ((Nat.le_mul_of_pos_right (b*p) hd).trans hle)
  have hE := h.error
  have hn := sample_nonneg h.weight hf0
  have he : ((exits X p).card:ℝ) = (p:ℝ)-2 := by
    rw [exit_count hx hp,Nat.cast_sub hpr.two_le,Nat.cast_ofNat]
  apply fraction_error hp (by positivity)
  rw [← he,← average_sum ha,← exit_sum h hx hy hp hb hbq hc,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  exact h.move hx hp hi (Nat.mul_pos hb hpr.pos)
    (hs.prod (smooth_of_le hpr.pos (hpl.trans hy))) (dvd_mul_left p b) hle hf hf0

end
end GoldbachResearch.Dy03LowSieve

-- Dy03MomentSieve
/-! 对整体非负检验作截断筛。每个递归节点的误差都以原始总读数为单位。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def cap (S : Finset ℕ) (w : ℝ) (D : ℕ) (E : ℝ) (f : Mass) :=
  8*(D:ℝ)^3*E*sample S w f

variable {X y D Q b p n i k : ℕ} {S P : Finset ℕ} {w E T M : ℝ} {f : Mass}

theorem cap_nonneg (h : Raw D Q S w E) (hf : ∀ n ∈ S, 0 ≤ f n) :
    0 ≤ cap S w D E f := by
  have hm := sample_nonneg h.weight hf
  have he := h.error
  unfold cap
  positivity

theorem sample_sieve_insert (hp : p ∈ odds y) (hc : b.Coprime p)
    (S P : Finset ℕ) (w : ℝ) (f : Mass) (X : ℕ) :
    sample (cell (keep S (primeBad X y) (insert p P)) b X) w f =
      sample (cell (keep S (primeBad X y) P) b X) w f -
      sample (cell (keep S (primeBad X y) P) (b*p) X) w f := by
  let L := cell (keep S (primeBad X y) P) b X
  have hh : cell (keep S (primeBad X y) (insert p P)) b X =
      L.filter (fun n => n % p ≠ X % p) := by
    ext n
    have hx := (mem_odds.mp hp).2
    simp only [L,mem_filter,mem_cell,mem_keep,forall_mem_insert,primeBad_spec,hx.1,hx.2,
      true_and,ne_eq]
    tauto
  rw [hh,bad_cell b p X hc]
  unfold sample
  rw [eq_sub_iff_add_eq,← mul_add,add_comm,sum_filter_add_sum_filter_not]

theorem weight_budget (hp : p ∉ P) (he : 0 ≤ E) (ht : 0 < T) (M : ℝ)
    (k y : ℕ) :
    budget P (loss y) E T M (k+1) + budget P (loss y) E T (M * loss y p) k ≤
      budget (insert p P) (loss y) E T M (k+1) := by
  have hh : localLoss (fun _ => {0}) (loss y) = loss y := by
    funext i
    simp only [localLoss,card_singleton,Nat.cast_one,one_mul]
  simpa only [hh,card_singleton,Nat.cast_one,one_mul] using
    budget_step (b := fun _ => {0}) hp (by simp) he ht M k (loss y)

theorem Raw.advance (h : Raw D Q S w E) (hx : pure X) (hy : y ≤ D) (hp : p ∈ odds y)
    (hb : 0 < b) (hs : SmoothAt D b) (hc : b.Coprime p) (hle : b*p*D ≤ Q)
    (hf : Test D f) (hf0 : ∀ n ∈ S, 0 ≤ f n) (ha : Averaged X Q p f)
    (hm : |sample (cell S b X) w f - M| ≤ cap S w D E f) :
    |sample (cell S (b*p) X) w f - M * loss y p| ≤ cap S w D E f := by
  have he := h.bad_step hx hy hp hb hs hc hle hf hf0 ha
  have he0 := (loss_bounds y (mem_odds.mp hp).1).1
  have h1 := mul_le_mul (raw_loss_small hp) hm (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg he0,← abs_mul,mul_sub] at h1
  apply (abs_sub_le _ (loss y p * sample (cell S b X) w f) _).trans
  rw [mul_comm M]
  unfold cap at *
  linarith only [he,h1]

theorem Raw.moment_sieve (h : Raw D Q S w E) (hx : pure X) (hy : y ≤ D) (hy0 : 1 ≤ y)
    (hf : Test D f) (hf0 : ∀ n ∈ S, 0 ≤ f n) (ha : ∀ p ∈ odds y, Averaged X Q p f)
    (ht : 0 < T) (hP : P ⊆ odds y) (hb : 0 < b) (hs : SmoothAt D b)
    (hc : ∀ p ∈ P, b.Coprime p) (hq : b * y^k * D ≤ Q) (hm0 : 0 ≤ M)
    (hm : |sample (cell S b X) w f - M| ≤ cap S w D E f) :
    |sample (cell (keep S (primeBad X y) P) b X) w f - M * factor P (loss y)| ≤
      budget P (loss y) (cap S w D E f) T M k := by
  have he := cap_nonneg h hf0
  induction P using Finset.induction_on generalizing b M k with
  | empty =>
    have h1 : keep S (primeBad X y) ∅ = S := by simp [keep]
    rw [h1,factor,prod_empty,mul_one]
    simp only [budget,card_empty,Nat.cast_zero,mul_zero,add_zero,one_pow,one_mul,tilt,prod_empty]
    exact hm.trans (le_add_of_nonneg_right (by positivity))
  | @insert p P hp ih =>
    cases k with
    | zero =>
      let R := insert p P
      have hl (q : ℕ) (hh : q ∈ R) := loss_bounds y (mem_odds.mp (hP hh)).1
      have hl0 : 0 ≤ factor R (loss y) :=
        prod_nonneg fun _ hh => sub_nonneg.mpr (hl _ hh).2.1.le
      have hl1 : factor R (loss y) ≤ 1 :=
        prod_le_one₀ (fun _ hh => sub_nonneg.mpr (hl _ hh).2.1.le)
          (fun _ hh => sub_le_self _ (hl _ hh).1)
      have hl2 : 1 ≤ Dy03LowSieve.tilt R (loss y) T :=
        one_le_prod₀ fun _ hh => le_add_of_nonneg_right (mul_nonneg ht.le (hl _ hh).1)
      have hsub : cell (keep S (primeBad X y) R) b X ⊆ cell S b X :=
        filter_subset_filter _ (filter_subset _ _)
      have hpos (n : ℕ) (hn : n ∈ cell S b X) := hf0 n (mem_cell.mp hn).1
      have h0 := sample_nonneg h.weight (fun n hn => hpos n (hsub hn))
      have h1 : sample (cell (keep S (primeBad X y) R) b X) w f ≤
          sample (cell S b X) w f :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
          (fun n hn _ => hpos n hn)) h.weight
      simp only [budget,pow_zero,one_mul]
      apply abs_sub_le_iff.mpr
      constructor
      · linarith only [(abs_sub_le_iff.mp hm).1,h1,mul_nonneg hm0 hl0,
          mul_le_mul_of_nonneg_right hl2 hm0]
      · linarith only [h0,he,mul_le_mul_of_nonneg_left hl1 hm0,
          mul_le_mul_of_nonneg_right hl2 hm0]
    | succ k =>
      have hp' := hP (mem_insert_self _ _)
      obtain ⟨hpr,hpl,_⟩ := mem_odds.mp hp'
      have hP' := (subset_insert p P).trans hP
      have hc' := hc _ (mem_insert_self _ _)
      have h1 := ih hP' hb hs (fun _ hh => hc _ (mem_insert_of_mem hh)) hq hm0 hm
      have hc2 (q : ℕ) (hh : q ∈ P) : (b*p).Coprime q := by
        have h2 := (mem_odds.mp (hP' hh)).1
        exact Nat.coprime_mul_iff_left.mpr ⟨hc _ (mem_insert_of_mem hh),
          (Nat.coprime_primes hpr h2).mpr (fun eq => hp (eq.symm ▸ hh))⟩
      have hq' : b*p*y^k*D ≤ Q := by
        rw [pow_succ',← mul_assoc] at hq
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpl))).trans hq
      have hle := (Nat.mul_le_mul_right D (Nat.le_mul_of_pos_right (b*p)
        (pow_pos hy0 k))).trans hq'
      have h2 := ih hP' (Nat.mul_pos hb hpr.pos) (hs.prod (smooth_of_le hpr.pos (hpl.trans hy)))
        hc2 hq' (mul_nonneg hm0 (loss_bounds y hpr).1)
        (h.advance hx hy hp' hb hs hc' hle hf hf0 (ha _ hp') hm)
      rw [sample_sieve_insert hp' hc',factor,prod_insert hp]
      have hz : M * ((1-loss y p) * factor P (loss y)) =
          M * factor P (loss y) - (M * loss y p) * factor P (loss y) := by ring
      change |(_-_) - M * ((1-loss y p) * factor P (loss y))| ≤ _
      rw [hz,sub_sub_sub_comm]
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans (weight_budget hp he ht M k y))

end
end GoldbachResearch.Dy03LowSieve

-- Dy03MomentCost
/-! 以未筛主项归一化后，同一模数界足以处理源和任一对素数标记的未筛样本。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

def scope (X : ℕ) [SieveScale X] (R : ℕ) := R * (cutoff X)^depth (sieveHeight X)
def rawError (X R : ℕ) (A : ℝ) := ((R:ℝ)^5 / (X:ℝ)) * (A * scale X)
def momentError (X : ℕ) [SieveScale X] := ((sieveHeight X:ℝ)^6)⁻¹

variable {X y D Q R b d k r : ℕ} {S : Finset ℕ} {w A E : ℝ} {f : Mass}

theorem odds_two (y : ℕ) : odds y = freePrimes y 2 := by
  ext p
  rw [mem_odds,free_spec]
  constructor
  · rintro ⟨hp,hl,hh⟩
    exact ⟨⟨hp,hl⟩,fun h => hh.not_ge (Nat.le_of_dvd (by decide) h)⟩
  · rintro ⟨⟨hp,hl⟩,hn⟩
    exact ⟨hp,hl,lt_of_le_of_ne hp.two_le (fun he => hn (he ▸ dvd_refl _))⟩

theorem odds_saving (y : ℕ) : factor (odds y) (loss y) = saving y := by
  apply prod_subset (show odds y ⊆ primes y from filter_subset _ _)
  intro p hp hn
  have h2 : ¬(2 < p ∧ p ≤ y) := fun h => hn (mem_filter.mpr ⟨hp,h.1⟩)
  rw [loss,ite_eq_right h2,sub_zero]

theorem keep_odds (X y : ℕ) (S : Finset ℕ) :
    keep S (primeBad X y) (odds y) = shiftCut S X y := by
  ext n
  rw [shiftCut,fromPrimes,mem_keep,mem_keep,← clear_iff]
  refine and_congr_right fun _ => ⟨fun h p hp he => h p hp
    (primeBad_spec.mpr ⟨(mem_odds.mp hp).2.2,(mem_odds.mp hp).2.1,he⟩),?_⟩
  exact fun h p hp hh => h p hp (primeBad_spec.mp hh).2.2

theorem Horizon.scope_lower [SieveScale X] (h : Horizon X R A) : R ≤ scope X R :=
  Nat.le_mul_of_pos_right _ (pow_pos (by have := h.sieve; omega) _)

theorem Horizon.scope_upper [SieveScale X] (h : Horizon X R A) (hr : 0 < r) (hr' : r ≤ R) :
    scope X R * R^2 ≤ X/r := by
  rw [scope,mul_right_comm,← pow_succ']
  exact h.sieve_size le_rfl hr hr'

theorem Horizon.low_error [SieveScale X] (h : Horizon X R A) : 0 ≤ rawError X R A := by
  have ha := zero_lt_one.trans_le h.coef
  unfold rawError scale
  positivity

theorem Horizon.small_error [SieveScale X] (h : Horizon X R A) :
    (1 + 2*((odds (cutoff X)).card:ℝ))^depth (sieveHeight X) * rawError X R A ≤
      ((R:ℝ)^12)⁻¹ := by
  have hr : (0:ℝ) < R := by exact_mod_cast h.rpos
  have hx : (0:ℝ) < X := hr.trans_le (Nat.cast_le.mpr h.xlarge)
  rw [odds_two,rawError,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (h.initial 2) (show 0 ≤ (R:ℝ)^5 / X by positivity)).trans
  exact le_of_eq (by field_simp)

theorem Horizon.raw_le [SieveScale X] (h : Horizon X R A) : rawError X R A ≤ ((R:ℝ)^12)⁻¹ :=
  le_trans (le_mul_of_one_le_left h.low_error (one_le_pow₀
    (le_add_of_nonneg_right (by positivity)))) h.small_error

theorem Horizon.four_error [SieveScale X] (h : Horizon X R A) (hd : D ≤ R) :
    (D:ℝ)^4 * rawError X R A ≤ 1/2 := by
  have hr : (16:ℝ) ≤ R := by exact_mod_cast h.large
  have hr0 : (0:ℝ) < R := by linarith
  have h4 := pow_le_pow_right₀ (show (1:ℝ) ≤ R by linarith) (by decide : 4 ≤ 11)
  apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd) 4)
    h.raw_le h.low_error (by positivity)).trans
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),
    pow_succ (R:ℝ) 11]
  linarith only [h4,pow_nonneg hr0.le 11,mul_le_mul_of_nonneg_left hr (pow_nonneg hr0.le 11)]

theorem Horizon.triple_cost [SieveScale X] (h : Horizon X R A) (hd : D ≤ R) :
    8*(D:ℝ)^3 * ((R:ℝ)^12)⁻¹ + ((sieveHeight X:ℝ)^11)⁻¹ ≤
      momentError X * saving (cutoff X) := by
  have hn : (4:ℝ) ≤ sieveHeight X := by exact_mod_cast h.growth
  have hn0 : (0:ℝ) < sieveHeight X := by linarith
  have hr : (0:ℝ) < R := hn0.trans_le (Nat.cast_le.mpr h.small)
  have h1 : 8*(D:ℝ)^3 * ((R:ℝ)^12)⁻¹ ≤ 8 * ((sieveHeight X:ℝ)^9)⁻¹ := by
    calc
      _ ≤ 8*(R:ℝ)^3 * ((R:ℝ)^12)⁻¹ := by
        gcongr
      _ = 8 * ((R:ℝ)^9)⁻¹ := by field_simp
      _ ≤ _ := by have := h.small; gcongr
  have h2 : 1/(sieveHeight X:ℝ) ≤ saving (cutoff X) := (div_le_iff₀' hn0).mpr h.density
  have h3 := pow_le_pow_left₀ (by norm_num) hn 2
  have h4 := pow_le_pow_left₀ (by norm_num) hn 4
  apply (add_le_add_left h1 _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 (by unfold momentError; positivity))
  unfold momentError
  field_simp
  nlinarith only [h3,mul_le_mul_of_nonneg_right h3 (sq_nonneg (sieveHeight X:ℝ)),h4]

theorem Horizon.compare_error [SieveScale X] (h : Horizon X R A) (hd : D ≤ R) :
    4*(D:ℝ)^3 * rawError X R A ≤ momentError X := by
  have h1 : saving (cutoff X) ≤ 1 :=
    prod_le_one₀ (fun p hp => sub_nonneg.mpr (loss_bounds (cutoff X)
      (mem_primes.mp hp).1).2.1.le)
      (fun p hp => sub_le_self _ (loss_bounds (cutoff X) (mem_primes.mp hp).1).1)
  have h2 := (h.triple_cost hd).trans (mul_le_of_le_one_right
    (by unfold momentError; positivity) h1)
  apply (mul_le_mul_of_nonneg_left h.raw_le (show 0 ≤ 4*(D:ℝ)^3 by positivity)).trans
  linarith only [h2,show 0 ≤ ((sieveHeight X:ℝ)^11)⁻¹ by positivity,
    show 0 ≤ (D:ℝ)^3 * ((R:ℝ)^12)⁻¹ by positivity]

end
end GoldbachResearch.Dy03LowSieve

-- Dy03MomentTransfer
/-! 对整个许可区域上非负的检验作相对比较。先延拓再筛选，所有误差都与检验原值的表示无关。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

variable {X D R : ℕ} {S T : Finset ℕ} {w v A δ x x₀ z z₀ : ℝ} {f : Mass}

theorem moment_nonneg (X : ℕ) [SieveScale X] : 0 ≤ momentError X := by unfold momentError; positivity

theorem Horizon.moment_small [SieveScale X] (h : Horizon X R A) : momentError X ≤ 1/512 := by
  have hh : (4:ℝ) ≤ sieveHeight X := by exact_mod_cast h.growth
  have ht := pow_le_pow_left₀ (by norm_num) hh 6
  rw [momentError,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem Near.link (h : Near δ x x₀) (hz : Near δ z z₀) (he : Near δ z₀ x₀)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hx : 0 ≤ x₀) :
    Near (8*δ) z x := by
  have h1 : x₀ ≤ 2*x := by linarith only [h.lo,mul_le_mul_of_nonneg_right hd' hx]
  have h2 : z₀ ≤ 2*x₀ := by linarith only [he.hi,mul_le_mul_of_nonneg_right hd' hx,hx]
  have ht := (abs_sub_le z z₀ x).trans (add_le_add_right (abs_sub_le z₀ x₀ x) _)
  rw [abs_sub_comm x₀ x] at ht
  unfold Near at *
  linarith only [ht,h,hz,he,mul_le_mul_of_nonneg_left h1 hd,mul_le_mul_of_nonneg_left h2 hd]

theorem Horizon.moment_budget [SieveScale X] (h : Horizon X R A) (hd : D ≤ R)
    (hf0 : 0 ≤ sample S w f) :
    budget (odds (cutoff X)) (loss (cutoff X)) (cap S w D (rawError X R A) f)
      (tiltParam (sieveHeight X)) (sample S w f) (depth (sieveHeight X)) ≤
      momentError X * (sample S w f * saving (cutoff X)) := by
  have h1 := mul_le_mul_of_nonneg_left h.small_error (show 0 ≤ 8*(D:ℝ)^3 by positivity)
  have h2 := h.tail 2
  rw [← odds_two] at h2
  have h3 := mul_le_mul_of_nonneg_right
    ((add_le_add h1 h2).trans (h.triple_cost hd)) hf0
  unfold budget cap
  linarith only [h3]

theorem cell_one (S : Finset ℕ) (X : ℕ) : cell S 1 X = S := by
  ext n
  simp [mem_cell,Nat.mod_one]

theorem Raw.cleared [SieveScale X] (h : Raw D (scope X R) S w (rawError X R A))
    (hr : Horizon X R A) (hx : pure X) (hy : cutoff X ≤ D) (hd : D ≤ R)
    (hf : Test D f) (hf0 : ∀ n ∈ S, 0 ≤ f n)
    (ha : ∀ p ∈ odds (cutoff X), Averaged X (scope X R) p f) :
    Near (momentError X) (sample (shiftCut S X (cutoff X)) w f)
      (sample S w f * saving (cutoff X)) := by
  have h1 := sample_nonneg h.weight hf0
  have hk : 1 * (cutoff X)^depth (sieveHeight X)*D ≤ scope X R := by
    rw [one_mul,mul_comm,scope]
    exact Nat.mul_le_mul_right _ hd
  have hb : |sample (cell S 1 X) w f - sample S w f| ≤ cap S w D (rawError X R A) f := by
    rw [cell_one,sub_self,abs_zero]
    exact cap_nonneg h hf0
  have h2 := h.moment_sieve hx hy (le_trans (by decide) hr.sieve) hf hf0 ha
    (show 0 < tiltParam (sieveHeight X) from sqrt_pos.mpr (zero_lt_one.trans hr.log_growth))
    (Subset.refl _) (by decide : 0 < 1) (smooth_of_le (by decide)
      (le_trans (by decide) (hr.sieve.trans hy))) (fun _ _ => Nat.coprime_one_left _)
    hk h1 hb
  rw [cell_one,keep_odds,odds_saving] at h2
  exact h2.trans (hr.moment_budget hd h1)

theorem Raw.positive [SieveScale X] (h : Raw D (scope X R) S w (rawError X R A))
    (h' : Raw D (scope X R) T v (rawError X R A)) (hr : Horizon X R A)
    (hx : pure X) (hy : cutoff X ≤ D) (hd : D ≤ R)
    (hf : Test D f) (hf0 : ∀ n : ℕ, Safe X (cutoff X) D n → 0 ≤ f n) :
    Near (8*momentError X) (sample (shiftCut T X (cutoff X)) v f)
      (sample (shiftCut S X (cutoff X)) w f) := by
  obtain ⟨g,hg,he,ha,hg0⟩ := hf.extend_clean hy (hd.trans hr.scope_lower) hx hf0
  have hs := fun n hn => hg0 n (h.unit n hn)
  have ht := fun n hn => hg0 n (h'.unit n hn)
  have h1 := h.cleared hr hx hy hd hg hs ha
  have h2 := h'.cleared hr hx hy hd hg ht ha
  have hn := sample_nonneg h.weight hs
  have h3 : Near (momentError X) (sample T v g) (sample S w g) := by
    rw [Near,abs_sub_comm]
    exact (h.compare h' hg hs).trans (mul_le_mul_of_nonneg_right (hr.compare_error hd) hn)
  have he' : Near (momentError X) (sample T v g * saving (cutoff X))
      (sample S w g * saving (cutoff X)) := by
    rw [mul_comm (sample T _ _),mul_comm (sample S _ _)]
    exact h3.scale (saving_pos _).le
  have hh := h1.link h2 he' (moment_nonneg _) (hr.moment_small.trans (by norm_num))
    (mul_nonneg hn (saving_pos _).le)
  have eq (L : Finset ℕ) (a : ℝ) :
      sample (shiftCut L X (cutoff X)) a g = sample (shiftCut L X (cutoff X)) a f := by
    unfold sample
    exact congrArg (a*·) (sum_congr rfl fun n hn =>
      he n (clear_iff.mpr (mem_keep.mp hn).2))
  rwa [eq,eq] at hh

end
end GoldbachResearch.Dy03LowSieve

-- Dy03RawFamily
/-! 两个原始样本的统一等差数列估计。素数标记 t 所在的合同条件先加上，平移端的小素数筛最后进行。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

def rawTicket (X r t : ℕ) := cell (stretched X r) t X
def ticketBase (X r t : ℕ) := logMass (X/r) / ((t:ℝ)-1)

variable {X D R r t a d q : ℕ} {S : Finset ℕ} {A L : ℝ}

theorem raw_ticket_joint (hc : d.Coprime t) (X r a : ℕ) :
    cell (rawTicket X r t) d a = cell (stretched X r) (d*t) (joinClass d t a X) := by
  rw [← hc.lcm_eq_mul,← joint_lcm (join_left hc a X) (join_right hc a X)]
  ext n
  simp only [rawTicket,mem_cell,mem_joint]
  tauto

theorem cut_raw_ticket (X : ℕ) [SieveScale X] (r t : ℕ) :
    shiftCut (rawTicket X r t) X (cutoff X) = ticket X r t := by
  ext n
  simp only [shiftCut,fromPrimes,mem_keep,rawTicket,ticket,mem_cell,sifted]
  tauto

theorem Horizon.prepare_raw [SieveScale X] (h : Horizon X R A) (hd : D^2 ≤ R)
    (hl : 0 < L) (hm : (X:ℝ) / (R:ℝ)^5 ≤ L)
    (hu : ∀ n ∈ S, UnitAt D n)
    (hc : ∀ d : ℕ, 0 < d → d ≤ scope X R → SmoothAt D d → ∀ a : ℕ, a.Coprime d →
      |((cell S d a).card:ℝ) - L / d.totient| ≤ A * scale X) :
    Raw D (scope X R) S L⁻¹ (rawError X R A) := by
  have hr : (0:ℝ) < R := by exact_mod_cast h.rpos
  have hx : (0:ℝ) < X := hr.trans_le (Nat.cast_le.mpr h.xlarge)
  refine ⟨(inv_pos.mpr hl).le,h.low_error,hu,hd.trans h.scope_lower,
    h.four_error ((Nat.le_self_pow (by decide) _).trans hd),?_⟩
  intro d hd' hQ hs a ha
  have ht : rawShape d = L⁻¹ * (L / d.totient) := by
    rw [raw_formula,← mul_div_assoc,inv_mul_cancel₀ hl.ne']
  rw [ht,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hl)]
  have hlu : L⁻¹ ≤ (R:ℝ)^5 / X := by
    rw [← one_div,div_le_div_iff₀ hl hx,one_mul,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hm
  exact mul_le_mul hlu (hc d hd' hQ hs a ha) (abs_nonneg _) (by positivity)

theorem Horizon.prime_raw [SieveScale X] (h : Horizon X R A) (hp : FamilyAP A) (hd : D^2 ≤ R) :
    Raw D (scope X R) (primePoints X) (logMass X)⁻¹ (rawError X R A) := by
  have hm := h.mass_base (r := 1) (by decide) h.rpos
  have hr : (1:ℝ) ≤ R := by exact_mod_cast h.rpos
  have h1 : (X:ℝ) / (R:ℝ)^5 ≤ logMass X := by
    rw [Nat.div_one] at hm
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hr (by decide))).trans hm
  have hc := hp X 1 (by decide) (by rw [Nat.div_one]; exact h.large.trans h.xlarge)
    (by
      rw [Nat.div_one]
      exact h.log_large.trans (log_le_log (Nat.cast_pos.mpr h.rpos) (Nat.cast_le.mpr h.xlarge)))
  rw [trimmed_one,Nat.div_one] at hc
  refine h.prepare_raw hd (mass_pos (h.large.trans h.xlarge)) h1 ?_ ?_
  · intro n hn p hpr hpn
    obtain ⟨hn,hpn'⟩ := mem_filter.mp hn
    obtain ⟨hpr,hle⟩ := mem_primes.mp hpr
    have he := (Nat.prime_dvd_prime_iff_eq hpr hpn').mp hpn
    have hh := (Nat.le_self_pow (by decide : 2 ≠ 0) D).trans hd
    exact (not_lt.mpr (((interval_spec hn).2.2.trans (he ▸ hle)).trans
      (hh.trans (Nat.le_self_pow (by decide) _)))) h.interior
  · intro d hd' hq _ a ha
    have hu := h.scope_upper (r := 1) (by decide) h.rpos
    rw [Nat.div_one] at hu
    exact hc _ hd' (hq.trans ((Nat.le_mul_of_pos_right _ (pow_pos h.rpos _)).trans hu)) _ ha

theorem Horizon.ticket_unit [SieveScale X] (h : Horizon X R A) (hr : r ∈ segment D R)
    (hq : q ∈ rawTicket X r t) : UnitAt D q := by
  obtain ⟨hi,s,hp,hs⟩ := mem_stretched (mem_cell.mp hq).1
  obtain ⟨hpr,hgt,hle⟩ := mem_segment.mp hr
  have hsr : R < s := by
    by_contra! hn
    have h1 := Nat.mul_le_mul hle hn
    rw [← sq,hs] at h1
    exact h.interior.not_ge ((interval_spec hi).2.2.trans h1)
  intro p hp' hpd
  obtain ⟨hpp,hpd'⟩ := mem_primes.mp hp'
  rw [← hs] at hpd
  rcases hpp.dvd_mul.mp hpd with h1|h1
  · exact (ne_of_lt (hpd'.trans_lt hgt)) ((Nat.prime_dvd_prime_iff_eq hpp hpr).mp h1)
  · exact (ne_of_lt ((hpd'.trans (hgt.le.trans hle)).trans_lt hsr))
      ((Nat.prime_dvd_prime_iff_eq hpp (mem_filter.mp hp).2).mp h1)

theorem Horizon.ticket_base [SieveScale X] (h : Horizon X R A)
    (hr : r ∈ segment D R) (ht : t ∈ segment R (R^2)) :
    0 < ticketBase X r t ∧ (X:ℝ) / (R:ℝ)^5 ≤ ticketBase X r t := by
  obtain ⟨hrp,_,hle⟩ := mem_segment.mp hr
  obtain ⟨htp,_,htl⟩ := mem_segment.mp ht
  have ht' : (1:ℝ) < t := by exact_mod_cast htp.one_lt
  have hh := h.mass_base hrp.pos hle
  have hm := mass_pos (h.large.trans (h.div_large hrp.pos hle))
  have ht2 : (t:ℝ)-1 ≤ (R:ℝ)^2 := by
    have hu : (t:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast htl
    linarith
  refine ⟨div_pos hm (by linarith),?_⟩
  rw [show (R:ℝ)^5 = (R:ℝ)^3 * (R:ℝ)^2 by ring,← div_div]
  exact div_le_div₀ hm.le hh (by linarith : (0:ℝ) < t-1) ht2

theorem Horizon.ticket_raw [SieveScale X] (h : Horizon X R A) (hp : FamilyAP A) (hx : pure X)
    (hd : D^2 ≤ R) (hr : r ∈ segment D R) (ht : t ∈ segment R (R^2)) :
    Raw D (scope X R) (rawTicket X r t) (ticketBase X r t)⁻¹ (rawError X R A) := by
  have hm := h.ticket_base hr ht
  refine h.prepare_raw hd hm.1 hm.2 (fun _ hh => h.ticket_unit hr hh) ?_
  intro d hd' hq hs a ha
  obtain ⟨hpr,hgt,hle⟩ := mem_segment.mp hr
  obtain ⟨hpt,htg,htl⟩ := mem_segment.mp ht
  have hdt := coprime_far hs ht (hgt.le.trans hle)
  have hdr := coprime_far hs hr le_rfl
  have htr := (Nat.coprime_primes hpt hpr).mpr (ne_of_gt (hle.trans_lt htg))
  have hfx := h.div_large hpr.pos hle
  have he := hp X r hpr.pos (h.large.trans hfx) (h.log_large.trans
    (log_le_log (Nat.cast_pos.mpr h.rpos) (Nat.cast_le.mpr hfx)))
  have ha' : (joinClass d t a X).Coprime (d*t) := by
    have h2 : 2 < t := lt_trans (lt_of_lt_of_le (by decide) h.large) htg
    rw [Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
      (join_left hdt a X).gcd_eq,(join_right hdt a X).gcd_eq]
    exact ⟨ha,(hpt.coprime_iff_not_dvd.mpr (hx.2 t hpt h2)).symm⟩
  obtain ⟨b,hb,hz⟩ := dilate_class (Nat.coprime_mul_iff_left.mpr ⟨hdr,htr⟩) ha' (trimmed X r)
  rw [raw_ticket_joint hdt,stretched,hz,dilate_card hpr.pos]
  have hf := he (d*t) (Nat.mul_pos hd' hpt.pos)
    ((Nat.mul_le_mul hq htl).trans (h.scope_upper hpr.pos hle)) _ hb
  rw [Nat.totient_mul hdt,Nat.totient_prime hpt,Nat.cast_mul,Nat.cast_sub hpt.one_le,
    Nat.cast_one,mul_comm (d.totient:ℝ),← div_div] at hf
  exact hf

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Positive
/-! 将每一对标记样本的检验求和，得到一组固定非负权重对全部许可区域非负函数的比较。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

def positiveLoss (X : ℕ) [SieveScale X] := 8 * momentError X
def weighted (S : Finset ℕ) (w f : Mass) := ∑ n ∈ S, w n * f n

variable {X D R r t j m : ℕ} {S : Finset ℕ} {A : ℝ} {f g : Mass}

theorem ticket_sum (X : ℕ) [SieveScale X] (D R : ℕ) (f : Mass) :
    weighted (basket X D R) (tickets X D R) f =
    ∑ r ∈ segment D R, ∑ t ∈ segment R (R^2), ∑ q ∈ ticket X r t, f q := by
  simp only [weighted,tickets,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [show (∑ q ∈ basket X D R, (if q ∈ ticket X r t then (1:ℝ) else 0) * f q) =
    ∑ q ∈ basket X D R, targetMass (ticket X r t) 1 q * f q from rfl,
    targetMass_test (ticket_subset hr ht),one_mul]

theorem Regime.ticket_positive [SieveScale X] (h : Regime X D R (j+1) A) (hp : FamilyAP A) (hx : pure X)
    (hr : r ∈ segment D R) (ht : t ∈ segment R (R^2))
    (hf : Test D f) (hf0 : ∀ n, Safe X (cutoff X) D n → 0 ≤ f n) :
    Near (positiveLoss X) (∑ q ∈ ticket X r t, f q)
      (ticketBase X r t * sample (marked X D) (logMass X)⁻¹ f) := by
  have hD : D^2 ≤ R := (Nat.pow_le_pow_right (le_trans (by decide) (h.sieve.trans h.cut))
    (by omega : 2 ≤ j+1+1)).trans h.available
  have hh := (h.prime_raw hp hD).positive (h.ticket_raw hp hx hD hr ht)
    h.toHorizon hx h.cut h.range hf hf0
  have h1 : shiftCut (primePoints X) X (cutoff X) = marked X D := by
    simpa only [sifted,stretched_one] using sifted_one X D h.cut
  rw [cut_raw_ticket,h1] at hh
  have h2 := (h.ticket_base hr ht).1
  simpa only [sample,← mul_assoc,mul_inv_cancel₀ h2.ne',one_mul,positiveLoss] using hh.scale h2.le

theorem Regime.basket_positive [SieveScale X] (h : Regime X D R (j+1) A) (hp : FamilyAP A) (hx : pure X)
    (hf : Test D f) (hf0 : ∀ n, Safe X (cutoff X) D n → 0 ≤ f n) :
    Near (positiveLoss X) (weighted (basket X D R) (candidateWeight X D R) f)
      (2 * ∑ q ∈ marked X D, f q) := by
  have ht : Near (positiveLoss X)
      (∑ r ∈ segment D R, ∑ t ∈ segment R (R^2), ∑ q ∈ ticket X r t, f q)
      (∑ r ∈ segment D R, ∑ t ∈ segment R (R^2),
        ticketBase X r t * sample (marked X D) (logMass X)⁻¹ f) :=
    near_sum fun r hr => near_sum fun t ht => h.ticket_positive hp hx hr ht hf hf0
  rw [← ticket_sum] at ht
  simp only [← sum_mul] at ht
  have hz := ht.scale (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.source_pos.le)
    h.supply_pos.le)
  have he : (∑ r ∈ segment D R, ∑ t ∈ segment R (R^2), ticketBase X r t) = principal X D R :=
    rfl
  rw [he,sample,← mul_assoc (2 * logMass X / _),div_mul_cancel₀ _ h.supply_pos.ne',
    ← mul_assoc, mul_inv_cancel_right₀ h.source_pos.ne'] at hz
  simpa only [weighted,candidateWeight,mul_assoc,mul_sum] using hz

theorem Regime.sum_mirror [SieveScale X] (h : Regime X D R j A) (hp : FamilyAP A) (hx : pure X)
    (he : ∀ q ∈ interval X, g (X-q) = f q) :
    weighted (pool X D) (trueWeight X D R) g = weighted (basket X D R) (candidateWeight X D R) f := by
  have h1 : weighted (mirror X (basket X D R)) (trueWeight X D R) g =
      weighted (pool X D) (trueWeight X D R) g := by
    refine sum_subset (h.basket_pool hp hx) ?_
    intro m hm hn
    have hw := ((h.pool_iff hp hx).mp hm).1
    have hh : X-m ∉ basket X D R := fun hi =>
      hn (mem_image.mpr ⟨_,hi,Nat.sub_sub_self (window_spec hw).1⟩)
    rw [trueWeight,candidateWeight,tickets_zero hh,mul_zero,zero_mul]
  rw [← h1,weighted,mirror_sum (basket_interval X D R)]
  refine sum_congr rfl ?_
  intro q hq
  have hi := basket_interval X D R hq
  rw [trueWeight,Nat.sub_sub_self (interval_spec hi).1,he q hi]

theorem Regime.positive [SieveScale X] (h : Regime X D R (j+1) A) (hp : FamilyAP A) (hx : pure X)
    (hf : Test D f) (hf0 : ∀ n, Safe X (cutoff X) D n → 0 ≤ f n)
    (he : ∀ q ∈ interval X, g (X-q) = f q) :
    Near (positiveLoss X) (weighted (pool X D) (trueWeight X D R) g)
      (2 * ∑ m ∈ source X, g m) := by
  rw [h.sum_mirror hp hx he,← h.source_eq hx,mirror_sum (marked_subset _ _),
    sum_congr rfl (fun q hq => he _ (marked_subset _ _ hq))]
  exact h.basket_positive hp hx hf hf0

theorem Horizon.loss_bound [SieveScale X] (h : Horizon X R A) : positiveLoss X ≤ 1/64 := by
  rw [positiveLoss]
  linarith only [h.moment_small]

theorem loss_nonneg (X : ℕ) [SieveScale X] : 0 ≤ positiveLoss X := mul_nonneg (by norm_num) (moment_nonneg _)

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

theorem positive_vanishes : Filter.Tendsto (fun X => positiveLoss X) Filter.atTop (nhds 0) := by
  have ht : Filter.Tendsto (fun X : ℕ => (sieveHeight X:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp height_top
  have hp := ht.inv_tendsto_atTop.pow 6
  change Filter.Tendsto (fun X : ℕ => 8 * ((sieveHeight X:ℝ)^6)⁻¹) Filter.atTop (nhds 0)
  simpa only [Pi.inv_apply,inv_pow,zero_pow (by decide : 6 ≠ 0),mul_zero] using
    hp.const_mul (8:ℝ)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Admissible
/-! 在完整的许可余类上检验总分的符号。用共同周期处理超出原区间的反射点，不作截断减法。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def Admissible (X y D m : ℕ) :=
  ∀ p ∈ primes D, m % p ≠ X % p ∧ (p ≤ y → ¬p ∣ m)

def reflected (X D q : ℕ) := X + (D.factorial - q % D.factorial)

def Dominates (D : ℕ) (U W : Finset ℕ) (w : Mass) (δ : ℝ) (good : ℕ → Prop) : Prop :=
  ∀ f : Mass, Test D f → (∀ n : ℕ, good n → 0 ≤ f n) →
    Near δ (weighted W w f) (2 * ∑ m ∈ U, f m)

variable {X y D d b R j m q : ℕ} {A : ℝ} {f : Mass}

theorem reflected_sum (X q : ℕ) (hd : d ∈ Icc 1 D) : reflected X D q + q ≡ X [MOD d] := by
  have hf := Nat.factorial_pos D
  have hh := Nat.mod_lt q hf
  obtain ⟨hd,hde⟩ := mem_Icc.mp hd
  apply Nat.ModEq.of_dvd (Nat.dvd_factorial hd hde)
  rw [reflected,Nat.ModEq,← Nat.add_mod_mod,add_assoc,Nat.sub_add_cancel hh.le,Nat.add_mod_right]

theorem reflected_mod (hd : d ∈ Icc 1 D) (he : m+q ≡ X [MOD d]) :
    reflected X D q ≡ m [MOD d] :=
  Nat.ModEq.add_right_cancel' q ((reflected_sum X q hd).trans he.symm)

theorem reflected_interval (hi : q ∈ interval X) (hd : d ∈ Icc 1 D) :
    reflected X D q ≡ X-q [MOD d] := by
  apply reflected_mod hd
  rw [Nat.sub_add_cancel (interval_spec hi).1]

theorem reflected_ok (hx : pure X) (hs : Safe X y D q) :
    Admissible X y D (reflected X D q) := by
  intro p hp
  obtain ⟨hpr,hle⟩ := mem_primes.mp hp
  have he := reflected_sum X q (mem_Icc.mpr ⟨hpr.pos,hle⟩)
  have hn : reflected X D q % p ≠ X % p := by
    intro h
    have hq : reflected X D q + q ≡ reflected X D q + 0 [MOD p] := by
      rw [add_zero]
      exact he.trans (Nat.ModEq.symm h)
    have hz : q ≡ 0 [MOD p] := Nat.ModEq.add_left_cancel' _ hq
    exact safe_unit hs _ hp (Nat.dvd_of_mod_eq_zero
      ((show q % p = 0 % p from hz).trans (Nat.zero_mod _)))
  refine ⟨hn,?_⟩
  intro hpy hpd
  by_cases h2 : p = 2
  · subst p
    exact hn ((Nat.mod_eq_zero_of_dvd hpd).trans (Nat.mod_eq_zero_of_dvd hx.1).symm)
  · have hm : q % p = X % p := by
      rw [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd hpd,zero_add,Nat.mod_mod] at he
      exact he
    have hh := hs _ hp
    rw [plainBad,ite_eq_left hle] at hh
    have ht := hpr.two_le
    exact hh (mem_insert_of_mem (primeBad_spec.mpr ⟨by omega,hpy,hm⟩))

theorem Test.modeq (h : Test D f) (he : ∀ d ∈ Icc 1 D, m ≡ q [MOD d]) : f m = f q := by
  obtain ⟨u,hu⟩ := h
  rw [hu,hu]
  exact sum_congr rfl fun d hd => congrArg (u d) (he d hd)

theorem Test.reflect (h : Test D f) (X : ℕ) : Test D (fun q => f (reflected X D q)) := by
  obtain ⟨u,hu⟩ := h
  simp only [hu,score]
  refine test_sum _ (fun d n => u d (reflected X D n % d)) fun d hd => Test.period hd ?_
  intro n
  exact congrArg (u d) (reflected_mod hd
    (((Nat.mod_modEq n d).symm.add_left (reflected X D (n % d))).trans (reflected_sum X (n % d) hd)))

theorem Regime.dominates [SieveScale X] (h : Regime X D R (j+1) A) (hp : FamilyAP A) (hx : pure X) :
    Dominates D (source X) (pool X D) (trueWeight X D R) (positiveLoss X)
      (Admissible X (cutoff X) D) := by
  intro f hf hf0
  exact h.positive hp hx (hf.reflect X)
    (fun n hs => hf0 _ (reflected_ok hx hs)) (fun q hq =>
      hf.modeq (fun _ hd => (reflected_interval hq hd).symm))

theorem Regime.bounded [SieveScale X] (h : Regime X D R j A) (m : ℕ) :
    0 ≤ trueWeight X D R m ∧ 2 * trueWeight X D R m ≤ 1 := by
  exact ⟨h.weight_nonneg _,(h.weight_limit _).trans (by split <;> norm_num)⟩

theorem Regime.nonnegative_test [SieveScale X] (h : Regime X D R (j+1) A) (hp : FamilyAP A) (hx : pure X)
    (hf : Test D f) (hf0 : ∀ n : ℕ, Admissible X (cutoff X) D n → 0 ≤ f n) :
    3 * (∑ m ∈ source X, f m) ≤ ∑ m ∈ pool X D, max (f m) 0 := by
  have h1 := (h.dominates hp hx f hf hf0).lo
  have h2 : 2 * weighted (pool X D) (trueWeight X D R) f ≤
      ∑ m ∈ pool X D, max (f m) 0 := by
    rw [weighted,mul_sum]
    refine sum_le_sum fun m _ => ?_
    rw [← mul_assoc]
    exact mul_le_posPart (mul_nonneg (by norm_num) (h.bounded m).1) (h.bounded m).2
  by_cases hh : 0 ≤ ∑ m ∈ source X, f m
  · linarith only [hh,h1,h2,mul_le_mul_of_nonneg_right h.loss_bound hh]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (not_le.mp hh).le).trans
      (sum_nonneg fun _ _ => le_max_right _ _)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Quadratic
/-! 对总分的平方应用非负比较，再极化取得相对于两个源二次矩的误差。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def energy (U : Finset ℕ) (f : Mass) := ∑ n ∈ U, (f n)^2
def bias (U W : Finset ℕ) (w f : Mass) := weighted W w f - 2 * ∑ n ∈ U, f n
def Gram (D : ℕ) (U W : Finset ℕ) (w : Mass) (δ : ℝ) :=
  ∀ f : Mass, Test D f → Near δ (weighted W w (fun n => f n ^ 2)) (2 * energy U f)

variable {D E : ℕ} {U W : Finset ℕ} {f g w : Mass} {δ a b x : ℝ} {good : ℕ → Prop}

theorem energy_nonneg (U : Finset ℕ) (f : Mass) : 0 ≤ energy U f :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem Dominates.gram (h : Dominates E U W w δ good) (hd : D^2 ≤ E) : Gram D U W w δ :=
  fun _ hf => h _ (hf.sq.mono hd) (fun _ _ => sq_nonneg _)

theorem bias_squares (U W : Finset ℕ) (w f g : Mass) (t : ℝ) :
    bias U W w (fun n => (f n + t*g n)^2) - bias U W w (fun n => (f n + -t*g n)^2) =
      4*t * bias U W w (fun n => f n * g n) := by
  have hv (S : Finset ℕ) (v : Mass) :
      weighted S v (fun n => (f n+t*g n)^2) - weighted S v (fun n => (f n + -t*g n)^2) =
        4*t * weighted S v (fun n => f n * g n) := by
    rw [weighted,weighted,weighted,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun n _ => by ring
  have h1 := hv W w
  have h2 := hv U (fun _ => 1)
  simp only [weighted,one_mul] at h2
  unfold bias
  linarith only [h1,h2]

theorem energy_squares (U : Finset ℕ) (f g : Mass) (t : ℝ) :
    energy U (fun n => f n + t*g n) + energy U (fun n => f n + -t*g n) =
    2 * (energy U f + t^2 * energy U g) := by
  unfold energy
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun n _ => by ring

theorem Gram.polar_aux (h : Gram D U W w δ) (hf : Test D f) (hg : Test D g) (t : ℝ) :
    t * bias U W w (fun n => f n*g n) ≤ δ * energy U f + t^2 * (δ * energy U g) := by
  have hh (s : ℝ) : |bias U W w (fun n => (f n + s*g n)^2)| ≤
      δ * (2 * energy U (fun n => f n + s*g n)) :=
    h _ (hf.add (hg.smul s))
  have h1 := abs_sub_le_iff.mp (hh t)
  have h2 := abs_sub_le_iff.mp (hh (-t))
  have h3 := congrArg (δ*·) (energy_squares U f g t)
  have h4 := bias_squares U W w f g t
  unfold bias at h4 ⊢
  linarith only [h1.1,h2.2,h3,h4]

theorem quadratic_all (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ t : ℝ, t*x ≤ a+t^2*b) :
    x^2 ≤ 4*a*b := by
  rcases hb.eq_or_lt with h0|h0
  · subst b
    by_cases he : x = 0
    · simp [he]
    · have h1 := h ((a+1)/x)
      rw [div_mul_cancel₀ _ he] at h1
      linarith
  · have h1 := h (x/(2*b))
    field_simp at h1
    linarith

theorem Gram.polar (h : Gram D U W w δ) (hd : 0 ≤ δ) (hf : Test D f) (hg : Test D g) :
    (bias U W w (fun n => f n*g n))^2 ≤ 4*δ^2 * energy U f * energy U g := by
  refine (quadratic_all (mul_nonneg hd (energy_nonneg U f)) (mul_nonneg hd
    (energy_nonneg U g)) (h.polar_aux hf hg)).trans ?_
  exact le_of_eq (by ring)

theorem Gram.first (h : Gram D U W w δ) (hd : 0 ≤ δ) (hd1 : 1 ≤ D) (hf : Test D f) :
    (bias U W w f)^2 ≤ 4*δ^2 * U.card * energy U f := by
  have hh := h.polar hd (Test.const hd1 1) hf
  simpa only [energy,one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using hh

theorem Gram.control (h : Gram D U W w δ) (hd : δ ≤ 1/2) (hf : Test D f) :
    energy U f ≤ weighted W w (fun n => f n^2) := by
  have he := energy_nonneg U f
  linarith only [(h _ hf).lo,mul_le_mul_of_nonneg_right hd he]

theorem Gram.weighted_first (h : Gram D U W w δ) (hd : 0 ≤ δ)
    (he : δ ≤ 1/2) (hd1 : 1 ≤ D) (hf : Test D f) :
    (bias U W w f)^2 ≤ 4*δ^2 * U.card * weighted W w (fun n => f n^2) :=
  (h.first hd hd1 hf).trans (mul_le_mul_of_nonneg_left (h.control he hf) (by positivity))

end
end GoldbachResearch.Dy03LowSieve
