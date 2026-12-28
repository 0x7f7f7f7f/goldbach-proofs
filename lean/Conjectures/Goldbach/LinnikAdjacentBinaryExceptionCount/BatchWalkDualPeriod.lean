import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.WalkDualInput

section FileWalkDualPeriod

namespace AdjacentPair.Projective
open Finset
open scoped Classical
noncomputable section

namespace Dual


lemma residue_count {S : Finset ℤ} {q : ℕ} {A : ℝ} (hq : 0 < q) (ha : 0 ≤ A)
    (hs : ∀ i ∈ S, |(i:ℝ)| ≤ A) (hr : ∀ i ∈ S, ∀ j ∈ S, (i:ZMod q) = j) :
    (S.card:ℝ) ≤ 2*A/q+1 := by
  by_cases h : S.Nonempty
  · let a := S.min' h
    have h1 : a ∈ S := S.min'_mem h
    have hh (i : ℤ) (hi : i ∈ S) : i-a = (q:ℤ)*↑(((i-a)/q).toNat) := by
      have ha' := S.min'_le _ hi
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hr _ h1 _ hi)
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr ha') (by positivity)),
        Int.mul_ediv_cancel' hd]
    let T := Icc 0 ⌊2*A/q⌋₊
    have ht : S.card ≤ T.card := by
      apply card_le_card_of_injOn (fun i : ℤ => ((i-a)/q).toNat)
      · intro i hi
        apply mem_Icc.mpr
        refine ⟨by omega,Nat.le_floor ?_⟩
        rw [le_div_iff₀ (by positivity),mul_comm]
        have he : (i:ℝ)-a = (q:ℝ)*↑(((i-a)/q).toNat) := by exact_mod_cast hh _ hi
        linarith [(abs_le.mp (hs _ hi)).2,(abs_le.mp (hs _ h1)).1]
      intro i hi j hj he
      dsimp only at he
      apply sub_left_inj.mp
      rw [hh i hi,hh j hj,he]
    apply (Nat.cast_le.mpr ht).trans
    simp only [T,Nat.card_Icc,tsub_zero,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  positivity

lemma signed_count {S : Finset ℤ} {A : ℝ} (ha : 0 ≤ A)
    (hs : ∀ i ∈ S, i ≠ 0 ∧ |(i:ℝ)| ≤ A) : (S.card:ℝ) ≤ 2*A := by
  have h : S ⊆ (Icc (-(⌊A⌋₊:ℤ)) (⌊A⌋₊:ℤ)).erase 0 := by
    intro i hi
    refine mem_erase.mpr ⟨(hs i hi).1,?_⟩
    rw [mem_Icc,← abs_le,← Int.natCast_natAbs,Int.ofNat_le,Nat.le_floor_iff ha]
    simpa using (hs i hi).2
  apply (Nat.cast_le.mpr (card_le_card h)).trans
  have h0 : (0:ℤ) ∈ Icc (-(⌊A⌋₊:ℤ)) (⌊A⌋₊:ℤ) := mem_Icc.mpr ⟨by simp,by simp⟩
  rw [card_erase_of_mem h0,Int.card_Icc,
    show (↑⌊A⌋₊+1- -(⌊A⌋₊:ℤ)).toNat - 1 = 2*⌊A⌋₊ by omega]
  push_cast
  exact mul_le_mul_of_nonneg_left (Nat.floor_le ha) (by norm_num)

variable {ι : Type*} {q : ℕ} {S : Finset ι}

def collisions (S : Finset ι) (f : ι → ZMod q) :=
  (S ×ˢ S).filter fun t => f t.1 = f t.2

def period (S : Finset ι) (f : ι → ZMod q) (a : ι → ℂ) [NeZero q] (t : ZMod q) :=
  ∑ x ∈ S, a x * ZMod.stdAddChar (t*f x)


variable [NeZero q] {f : ι → ZMod q} {a : ι → ℂ}

lemma period_pair (t : ZMod q) :
    (↑(‖period S f a t‖^2 : ℝ) : ℂ) =
      ∑ p ∈ S ×ˢ S, (a p.1 * star (a p.2)) *
        ZMod.stdAddChar ((f p.1-f p.2)*t) := by
  rw [Complex.ofReal_pow,← Complex.mul_conj',period,map_sum,sum_mul,sum_product]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [Complex.star_def,map_mul,← AddChar.map_neg_eq_conj,sub_eq_add_neg,add_mul,neg_mul,
    AddChar.map_add_eq_mul,mul_comm t]
  ring

lemma period_full (f : ι → ZMod q) (ha : ∀ x ∈ S, ‖a x‖ ≤ 1) :
    ∑ t : ZMod q, ‖period S f a t‖^2 ≤ (q:ℝ)*(collisions S f).card := by
  have he : (↑(∑ t : ZMod q, ‖period S f a t‖^2 : ℝ):ℂ) =
      ∑ p ∈ collisions S f, a p.1 * star (a p.2) * q := by
    rw [Complex.ofReal_sum]
    simp_rw [period_pair]
    rw [sum_comm,collisions,sum_filter]
    apply sum_congr rfl
    intro p _
    simp only [← mul_sum,Kl.char_sum,sub_eq_zero,mul_ite,mul_zero]
  have hb := norm_sum_le_of_le (collisions S f)
    (f := fun p => a p.1 * star (a p.2) * (q:ℂ)) (n := fun _ => (q:ℝ)) (by
      intro p hp
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hp).1
      rw [norm_mul,norm_mul,norm_star,Complex.norm_natCast]
      exact mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_right (norm_nonneg _) (ha _ hy)).trans (ha _ hx)))
  rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    sum_const,nsmul_eq_mul,mul_comm] at hb
  exact hb


lemma period_bound {J : Finset ℤ} {A : ℝ} (f : ι → ZMod q)
    (ha : ∀ x ∈ S, ‖a x‖ ≤ 1) (hA : 0 ≤ A) (hj : ∀ j ∈ J, |(j:ℝ)| ≤ A) :
    ∑ j ∈ J, ‖period S f a j‖^2 ≤ (2*A+q)*(collisions S f).card := by
  have hq := NeZero.pos q
  have hr (t : ZMod q) :
      ∑ j ∈ J with ((j : ℤ):ZMod q) = t, ‖period S f a j‖^2 ≤
        (2*A/q+1)*‖period S f a t‖^2 := by
    let E := J.filter (fun j => ((j : ℤ):ZMod q) = t)
    have he : (E.card:ℝ) ≤ 2*A/q+1 := residue_count hq hA
      (fun j h => hj j (mem_filter.mp h).1) (fun _ h _ h' =>
        (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
    apply le_trans _ (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    rw [← nsmul_eq_mul,← sum_const]
    exact le_of_eq (sum_congr rfl (fun _ h => by rw [(mem_filter.mp h).2]))
  rw [← sum_fiberwise_of_maps_to (g := fun j : ℤ => (j:ZMod q)) (s := J) (t := univ)
    (fun _ _ => mem_univ _)]
  apply (sum_le_sum fun t _ => hr t).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (period_full f ha) (by positivity : 0 ≤ 2*A/q+1)).trans
  apply le_of_eq
  field_simp

lemma period_crude {J : Finset ℤ} {A : ℝ} (f : ι → ZMod q)
    (ha : ∀ x ∈ S, ‖a x‖ ≤ 1) (hA : 0 ≤ A) (hj : ∀ j ∈ J, j ≠ 0 ∧ |(j:ℝ)| ≤ A) :
    ∑ j ∈ J, ‖period S f a j‖^2 ≤ 2*A*(S.card:ℝ)^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (signed_count hA hj) (sq_nonneg _))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  unfold period
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s := S) (f := fun x => ‖a x * ZMod.stdAddChar ((j:ZMod q)*f x)‖)
      (g := fun _ => (1:ℝ)) fun x hx => by simpa [norm_mul,AddChar.norm_apply] using ha x hx)

end Dual
end
end AdjacentPair.Projective

end FileWalkDualPeriod

section FileWalkDualHit

namespace AdjacentPair.Projective
open Finset
open scoped Classical
noncomputable section

namespace Dual

variable {q d Z c : ℕ} {B H U P W Y : ℝ} {R L : Finset ℕ} {K I : Finset ℤ}
  {α : ℕ → ℕ → ℤ → ℂ}

abbrev Point := ℕ × ℤ
def num (t : Point) := (t.1:ℤ)*t.2
def key (q a d Z : ℕ) (t : Point) := color q a (t.2*d) (t.1*Z)

lemma key_mul (h : DualBox q d Z c B H U P W Y R L K I α) {a : ℕ} (ha : a.Coprime q)
    {t : Point} (ht : t ∈ R ×ˢ K) :
    ((t.2:ZMod q) * (d*a:ZMod q)) * key q a d Z t = (t.1:ZMod q) * Z := by
  have hu := ((cast_unit q _).mpr (h.k _ (mem_product.mp ht).2).1).mul
    (((ZMod.isUnit_iff_coprime _ _).mpr h.dunit).mul ((ZMod.isUnit_iff_coprime _ _).mpr ha))
  simp only [key,color,Int.cast_mul,Int.cast_natCast,mul_assoc (t.2:ZMod q) (d:ZMod q) (a:ZMod q)]
  rw [← mul_assoc,ZMod.mul_inv_of_unit _ hu,one_mul]

lemma swap (h : DualBox q d Z c B H U P W Y R L K I α) {a : ℕ} (ha : a.Coprime q)
    {s t : Point} (hs : s ∈ R ×ˢ K) (ht : t ∈ R ×ˢ K)
    (he : key q a d Z s = key q a d Z t) :
    (num (s.1,t.2) : ZMod q) = num (t.1,s.2) := by
  have hz := (ZMod.isUnit_iff_coprime _ _).mpr h.zunit
  simp only [num,Int.cast_mul,Int.cast_natCast]
  apply hz.mul_left_inj.mp
  calc
    _ = (t.2:ZMod q) * ((s.1:ZMod q) * Z) := by ring
    _ = (s.2:ZMod q) * ((t.1:ZMod q) * Z) := by
      rw [← key_mul h ha hs,← key_mul h ha ht,he]
      ring
    _ = _ := by ring

lemma ncount {T : Finset ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ b ∈ T, 0 < b ∧ (b:ℝ) ≤ A) : (T.card:ℝ) ≤ A := by
  have ht : T ⊆ Icc 1 ⌊A⌋₊ :=
    fun b hb => mem_Icc.mpr ⟨(hs b hb).1,Nat.le_floor (hs b hb).2⟩
  apply (Nat.cast_le.mpr (card_le_card ht)).trans
  simp only [Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.floor_le hA

lemma bpos (h : DualBox q d Z c B H U P W Y R L K I α) {b : ℕ} (hb : b ∈ R) : 0 < b := by
  exact_mod_cast lt_of_lt_of_le zero_lt_one (h.bscale.trans (h.b _ hb).1)

lemma nprod (h : DualBox q d Z c B H U P W Y R L K I α) (hk : (K.card:ℝ) ≤ 3*H*W) :
    ((R ×ˢ K).card:ℝ) ≤ 6*B*H*W := by
  have hB := h.bscale
  have hb := ncount (T := R) (by linarith : 0 ≤ 2*B)
    (fun b h' => ⟨bpos h h',(h.b b h').2.1⟩)
  rw [card_product,Nat.cast_mul]
  apply (mul_le_mul hb hk (by positivity) (by linarith)).trans
  exact le_of_eq (by ring)

lemma numabs (h : DualBox q d Z c B H U P W Y R L K I α) {t : Point} (ht : t ∈ R ×ˢ K) :
    |(num t:ℝ)| ≤ 2*B*H*W := by
  obtain ⟨hb,hk⟩ := mem_product.mp ht
  simp only [num,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
  rw [mul_assoc (2*B)]
  exact mul_le_mul (h.b _ hb).2.1 (h.k _ hk).2 (abs_nonneg _)
    ((Nat.cast_nonneg _).trans (h.b _ hb).2.1)

lemma num_fibre {S : Finset Point} {m : ℤ} (hm : m ≠ 0) :
    (S.filter (fun t => num t = m)).card ≤ m.natAbs.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro t ht
    refine Nat.mem_divisors.mpr ⟨⟨t.2.natAbs,?_⟩,Int.natAbs_ne_zero.mpr hm⟩
    rw [← (mem_filter.mp ht).2,num,Int.natAbs_mul,Int.natAbs_natCast]
  intro s hs t ht hst
  have h₁ : (s.1:ℤ) * s.2 = m := (mem_filter.mp hs).2
  have h₂ : (t.1:ℤ) * t.2 = m := (mem_filter.mp ht).2
  have h₀ : (s.1:ℤ) ≠ 0 := left_ne_zero_of_mul (h₁ ▸ hm : (s.1:ℤ)*s.2 ≠ 0)
  exact Prod.ext hst (mul_left_cancel₀ h₀ (by rw [h₁,hst,h₂]))


lemma num_count (h : DualBox q d Z c B H U P W Y R L K I α) (hn : ∀ k ∈ K, k ≠ 0)
    (ht : ∀ b ∈ R, ∀ k ∈ K, ((b*k.natAbs).divisors.card:ℝ) ≤ Y)
    (v : ZMod q) : (((R ×ˢ K).filter fun t => (num t : ZMod q) = v).card:ℝ) ≤
      (4*B*H*W/q+1)*Y := by
  let S := (R ×ˢ K).filter fun t => (num t : ZMod q) = v
  have hS : S ⊆ R ×ˢ K := filter_subset _ _
  have hY := h.cost
  have hB := h.bscale
  have hH := h.height
  have hW := h.width
  have hcard : ((S.image num).card:ℝ) ≤ 4*B*H*W/q+1 := by
    rw [show 4*B*H*W = 2*(2*B*H*W) by ring]
    apply residue_count h.qpos (by positivity)
    · intro m hm
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
      exact numabs h (hS hs)
    intro m hm n hn
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    exact (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm
  apply le_trans _ (mul_le_mul_of_nonneg_right hcard (by positivity))
  rw [← nsmul_eq_mul,← sum_const,show (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) by simp,
    ← sum_fiberwise_of_maps_to (s := S) (t := S.image num) (g := num)
      (fun _ h => mem_image_of_mem _ h)]
  apply sum_le_sum
  intro m hm
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
  obtain ⟨hb,hk⟩ := mem_product.mp (hS hs)
  have hm : num s ≠ 0 := mul_ne_zero (by exact_mod_cast (bpos h hb).ne') (hn _ hk)
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply (Nat.cast_le.mpr (num_fibre hm)).trans
  simpa [num,Int.natAbs_mul] using ht _ hb _ hk

lemma nkey (h : DualBox q d Z c B H U P W Y R L K I α) (hn : ∀ k ∈ K, k ≠ 0)
    (ht : ∀ b ∈ R, ∀ k ∈ K, ((b*k.natAbs).divisors.card:ℝ) ≤ Y)
    {a : ℕ} (ha : a.Coprime q) (hk : (K.card:ℝ) ≤ 3*H*W) :
    ((collisions (R ×ˢ K) (key q a d Z)).card:ℝ) ≤ 6*B*H*W*((4*B*H*W/q+1)*Y) := by
  let S := R ×ˢ K
  let V := collisions S (fun t => (num t:ZMod q))
  have hv : (collisions S (key q a d Z)).card ≤ V.card := by
    apply card_le_card_of_injOn (fun p : Point × Point => ((p.1.1,p.2.2),(p.2.1,p.1.2)))
    · intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hs,ht⟩ := mem_product.mp hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp hs
      obtain ⟨h₃,h₄⟩ := mem_product.mp ht
      apply mem_filter.mpr
      exact ⟨mem_product.mpr ⟨mem_product.mpr ⟨h₁,h₄⟩,mem_product.mpr ⟨h₃,h₂⟩⟩,swap h ha hs ht he⟩
    intro p _ r _ he
    exact congrArg (fun s : Point × Point => ((s.1.1,s.2.2),(s.2.1,s.1.2))) he
  have hB := h.bscale
  have hH := h.height
  have hW := h.width
  have hY := h.cost
  apply (Nat.cast_le.mpr hv).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (nprod h hk) (by positivity))
  rw [show (V.card:ℝ) = ∑ _ ∈ V, (1:ℝ) by simp,← nsmul_eq_mul,← sum_const]
  unfold V collisions
  rw [sum_filter,sum_product]
  apply sum_le_sum
  intro x _
  have hh := num_count h hn ht (num x : ZMod q)
  convert hh using 1
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext t
  simp only [S,mem_filter,and_congr_right_iff]
  exact fun _ => eq_comm

end Dual
end
end AdjacentPair.Projective

end FileWalkDualHit

section FileWalkDualLayer

namespace AdjacentPair.Projective
open Finset
open scoped Classical
noncomputable section

namespace Dual

variable {q d Z c : ℕ} {B H U P W Y : ℝ} {R L : Finset ℕ} {K I : Finset ℤ}
  {α : ℕ → ℕ → ℤ → ℂ}

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

abbrev Slice := Σ _ : ℕ, ℕ
def width (t : Slice) := t.1/t.2
def grid (q : ℕ) (L : Finset ℕ) (i : ℤ) : Finset Slice := L.sigma fun l => layers q l i

lemma lpos (h : DualBox q d Z c B H U P W Y R L K I α) {l : ℕ} (hl : l ∈ L) : 0 < l := by
  have hU := h.length
  have hB := h.bscale
  have hh : (0:ℝ) < l := lt_of_lt_of_le (by positivity) (h.l l hl).1
  exact_mod_cast hh

lemma width_pos {l a : ℕ} (ha : a ∈ l.divisors) : 0 < l/a :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp ha).2)
    (Nat.dvd_of_mem_divisors ha)) (Nat.pos_of_mem_divisors ha)

lemma width_mul {l a : ℕ} (ha : a ∈ l.divisors) :
    (a:ℝ) * ↑(l/a:ℕ) = (l:ℝ) := by
  exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)

lemma grid_eq {t : Slice} {i : ℤ} (ht : t ∈ grid q L i) :
    t.2 * width t = t.1 :=
  Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp ht).2).1)

lemma layer_count (h : DualBox q d Z c B H U P W Y R L K I α) (i : ℤ) {w : ℕ} (hw : 0 < w) :
    ∑ t ∈ grid q L i with width t = w, (width t:ℝ) ≤ 2*U/B := by
  have hB := h.bscale
  have hU := h.length
  let S := (grid q L i).filter fun t => width t = w
  have he (t : Slice) (ht : t ∈ S) : t.2*w = t.1 := by
    rw [← (mem_filter.mp ht).2]
    exact grid_eq (mem_filter.mp ht).1
  have hcard : S.card ≤ (Icc 1 ⌊2*U/B/w⌋₊).card := by
    apply card_le_card_of_injOn (fun t : Slice => t.2)
    · intro t ht
      have hm := mem_sigma.mp (mem_filter.mp ht).1
      refine mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hm.2).1,Nat.le_floor ?_⟩
      rw [le_div_iff₀ (by positivity),← Nat.cast_mul,he t ht]
      exact (h.l _ hm.1).2.1
    intro s hs t ht hst
    change s.2 = t.2 at hst
    exact Sigma.ext (by rw [← he s hs,← he t ht,hst]) (heq_of_eq hst)
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hcard
  have hc := (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity : 0 ≤ 2*U/B/w))
  rw [sum_congr rfl (g := fun _ => (w:ℝ)) (fun t ht => by rw [(mem_filter.mp ht).2]),
    sum_const,nsmul_eq_mul]
  exact (le_div_iff₀ (by positivity : (0:ℝ) < w)).mp hc

lemma weight (h : DualBox q d Z c B H U P W Y R L K I α) {i : ℤ} (hi : i ∈ I) :
    ∑ t ∈ grid q L i, (width t : ℝ) ≤ Y*(2*U/B) := by
  have hB := h.bscale
  have hU := h.length
  have he (t : Slice) (ht : t ∈ grid q L i) : width t ∈ i.natAbs.divisors := by
    apply Nat.mem_divisors.mpr
    have hd : (width t : ℤ) ∣ i := (mem_filter.mp (mem_sigma.mp ht).2).2.2
    refine ⟨?_,Int.natAbs_ne_zero.mpr (h.i _ hi).1⟩
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.itau i hi) (by positivity))
  rw [← nsmul_eq_mul,← sum_const,← sum_fiberwise_of_maps_to he]
  exact sum_le_sum fun w hw => layer_count h i (Nat.pos_of_mem_divisors hw)

def mode (q d Z : ℕ) [NeZero q] (R : Finset ℕ) (K : Finset ℤ)
    (α : ℕ → ℕ → ℤ → ℂ) (l a : ℕ) (j : ℤ) :=
  period (R ×ˢ K) (key q a d Z) (fun t => α t.1 l t.2) j

lemma decomposition [NeZero q] (h : DualBox q d Z c B H U P W Y R L K I α) (i : ℤ) :
    dualVector q d Z R L K α i =
      ∑ t ∈ grid q L i, (μ t.2:ℂ) * (width t:ℂ) *
        mode q d Z R K α t.1 t.2 (i/width t) := by
  rw [dualVector,sum_comm,grid,sum_sigma]
  apply sum_congr rfl
  intro l hl
  have hn : NeZero l := ⟨(lpos h hl).ne'⟩
  simp only [mode,period,sum_product,width]
  simp_rw [mul_sum]
  rw [sum_comm (s := layers q l i)]
  apply sum_congr rfl
  intro b hb
  rw [sum_comm (s := layers q l i)]
  apply sum_congr rfl
  intro k hk
  have hu : IsUnit (↑(k*d:ℤ):ZMod q) := by
    rw [Int.cast_mul,Int.cast_natCast]
    exact ((cast_unit q k).mpr (h.k _ hk).1).mul ((ZMod.isUnit_iff_coprime _ _).mpr h.dunit)
  have hv : IsUnit (↑((b:ℤ)*Z:ℤ):ZMod q) := by
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    exact ((ZMod.isUnit_iff_coprime _ _).mpr (h.b _ hb).2.2).mul
      ((ZMod.isUnit_iff_coprime _ _).mpr h.zunit)
  rw [expansion hu hv,mul_sum]
  exact sum_congr rfl fun a _ => by simp only [key];ring


lemma cs (T : Finset Slice) (g : Slice → ℂ) :
    ‖∑ t ∈ T, (μ t.2:ℂ) * (width t:ℂ) * g t‖^2 ≤
      (∑ t ∈ T, (width t:ℝ)) * ∑ t ∈ T, (width t:ℝ) * ‖g t‖^2 := by
  have hh : ‖∑ t ∈ T, (μ t.2:ℂ) * (width t:ℂ) * g t‖ ≤
      ∑ t ∈ T, Real.sqrt (width t) * (Real.sqrt (width t)*‖g t‖) := by
    apply norm_sum_le_of_le
    intro t _
    have hμ : ‖(μ t.2:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast abs_moebius_le_one
    rw [norm_mul,norm_mul,Complex.norm_natCast,← mul_assoc,← sq,Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hμ) (norm_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),le_refl]

lemma cs_mode [NeZero q] (h : DualBox q d Z c B H U P W Y R L K I α) {i : ℤ} (hi : i ∈ I) :
    ‖dualVector q d Z R L K α i‖^2 ≤
      Y*(2*U/B) * ∑ l ∈ L, ∑ a ∈ layers q l i,
        (↑(l/a:ℕ):ℝ) * ‖mode q d Z R K α l a (i/↑(l/a:ℕ))‖^2 := by
  rw [decomposition h i]
  apply (cs _ (fun t => mode q d Z R K α t.1 t.2 (i/width t))).trans
  rw [grid,sum_sigma (s := L) (t := fun l => layers q l i)
    (f := fun t : Slice => (width t:ℝ) * ‖mode q d Z R K α t.1 t.2 (i/width t)‖^2)]
  exact mul_le_mul_of_nonneg_right (weight h hi) (by positivity)

end Dual
end
end AdjacentPair.Projective

end FileWalkDualLayer

section FileWalkDualIndex

namespace AdjacentPair.Projective
open Finset
open scoped Classical
noncomputable section

namespace Dual

variable {q d Z c : ℕ} {B H U P W Y : ℝ} {R L : Finset ℕ} {K I : Finset ℤ}
  {α : ℕ → ℕ → ℤ → ℂ}

def reduced (I : Finset ℤ) (w : ℕ) := (I.filter (fun i => (w:ℤ) ∣ i)).image fun i => i/(w:ℤ)

lemma reduce_sum {w : ℕ} (g : ℤ → ℝ) :
    ∑ i ∈ I with (w:ℤ) ∣ i, g (i/(w:ℤ)) = ∑ j ∈ reduced I w, g j := by
  symm
  unfold reduced
  apply sum_image
  intro i hi j hj he
  exact (Int.ediv_mul_cancel (mem_filter.mp hi).2).symm.trans
    ((congrArg (fun z => z*(w:ℤ)) he).trans (Int.ediv_mul_cancel (mem_filter.mp hj).2))

lemma reduce_mem (h : DualBox q d Z c B H U P W Y R L K I α) {w : ℕ} (hw : 0 < w) {j : ℤ} (hj : j ∈ reduced I w) :
    j ≠ 0 ∧ |(j:ℝ)| ≤ U*P/B^2*W/w := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨hi,hd⟩ := mem_filter.mp hi
  have he := Int.ediv_mul_cancel hd
  have hx : (↑(i/(w:ℤ)):ℝ) * w = (i:ℝ) := by exact_mod_cast he
  refine ⟨fun h0 => (h.i _ hi).1 (by rw [← he,h0,zero_mul]),?_⟩
  rw [le_div_iff₀ (by positivity),← Nat.abs_cast (R := ℝ) w,← abs_mul,hx]
  exact (h.i _ hi).2

lemma swap_sum (q l : ℕ) (I : Finset ℤ) (g : ℕ → ℤ → ℝ) :
    ∑ i ∈ I, ∑ a ∈ layers q l i, (↑(l/a:ℕ):ℝ)*g a (i/↑(l/a:ℕ)) =
      ∑ a ∈ l.divisors with a.Coprime q, (↑(l/a:ℕ):ℝ) * ∑ j ∈ reduced I (l/a), g a j := by
  simp only [layers,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← reduce_sum,mul_sum,sum_filter]
  split
  · rename_i ha
    apply sum_congr rfl
    intro i _
    exact if_congr (and_iff_right ha) rfl rfl
  rename_i ha
  exact sum_eq_zero fun _ _ => ite_eq_right (not_and_of_not_left _ ha)

lemma lcount (h : DualBox q d Z c B H U P W Y R L K I α) : (L.card:ℝ) ≤ 2*U/B/c := by
  have hB := h.bscale
  have hU := h.length
  have hc := h.cpos
  have hcard : L.card ≤ (Icc 1 ⌊2*U/B/c⌋₊).card := by
    apply card_le_card_of_injOn (fun l : ℕ => l/c)
    · intro l hl
      have hd := (h.l l hl).2.2
      refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (lpos h hl) hd) hc,Nat.le_floor ?_⟩
      rw [le_div_iff₀ (by positivity),← Nat.cast_mul,Nat.div_mul_cancel hd]
      exact (h.l _ hl).2.1
    intro l hl r hr he
    exact (Nat.div_mul_cancel (h.l _ hl).2.2).symm.trans
      ((congrArg (fun x => x*c) he).trans (Nat.div_mul_cancel (h.l _ hr).2.2))
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))

variable [NeZero q]

lemma indexed (h : DualBox q d Z c B H U P W Y R L K I α) {D : ℝ} (hD : 0 ≤ D)
    (hr : ∀ l ∈ L, ∀ a ∈ l.divisors, a.Coprime q →
      (↑(l/a:ℕ):ℝ) * ∑ j ∈ reduced I (l/a), ‖mode q d Z R K α l a j‖^2 ≤ D) :
    ∑ i ∈ I, ‖dualVector q d Z R L K α i‖^2 ≤
      Y*(2*U/B) * (2*U/B/c * (Y*D)) := by
  have hB := h.bscale
  have hU := h.length
  have hY := h.cost
  apply (sum_le_sum fun _ hi => cs_mode h hi).trans
  rw [← mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right (lcount h) (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro l hl
  rw [swap_sum q l I (fun a j => ‖mode q d Z R K α l a j‖^2)]
  have hcard := (Nat.cast_le.mpr (card_filter_le l.divisors (fun a => a.Coprime q))).trans
    (h.ltau _ hl)
  apply le_trans _ (mul_le_mul_of_nonneg_right hcard hD)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun a ha => hr _ hl _ (mem_filter.mp ha).1 (mem_filter.mp ha).2


lemma crude (h : DualBox q d Z c B H U P W Y R L K I α) (hk : (K.card:ℝ) ≤ 3*H*W) :
    ∑ i ∈ I, ‖dualVector q d Z R L K α i‖^2 ≤
      Y*(2*U/B) * (2*U/B/c * (Y*(2*(U*P/B^2*W)*(6*B*H*W)^2))) := by
  have hB := h.bscale
  have hU := h.length
  have hH := h.height
  have hY := h.cost
  have hW := h.width
  have hP := h.scale
  apply indexed h (by positivity)
  intro l hl a ha _
  have hw := width_pos ha
  have hr := period_crude (key q a d Z)
    (a := fun t : Point => α t.1 l t.2) (S := R ×ˢ K)
    (fun _ ht => h.amp _ (mem_product.mp ht).1 _ hl _ (mem_product.mp ht).2)
    (by positivity) (fun _ hj => reduce_mem h hw hj)
  apply (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (l/a:ℕ))).trans
  rw [← mul_assoc,show (↑(l/a:ℕ):ℝ)*(2*(U*P/B^2*W/↑(l/a:ℕ))) = 2*(U*P/B^2*W)
    by field_simp]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (nprod h hk) 2) (by positivity)

lemma fine (h : DualBox q d Z c B H U P W Y R L K I α) (hn : ∀ k ∈ K, k ≠ 0)
    (ht : ∀ b ∈ R, ∀ k ∈ K, ((b*k.natAbs).divisors.card:ℝ) ≤ Y) (hk : (K.card:ℝ) ≤ 3*H*W) :
    ∑ i ∈ I, ‖dualVector q d Z R L K α i‖^2 ≤
      Y*(2*U/B) * (2*U/B/c *
        (Y*((2*(U*P/B^2*W)+2*U/B*q)*(6*B*H*W*((4*B*H*W/q+1)*Y))))) := by
  have hB := h.bscale
  have hU := h.length
  have hH := h.height
  have hY := h.cost
  have hW := h.width
  have hP := h.scale
  apply indexed h (by positivity)
  intro l hl a ha hc
  have hw := width_pos ha
  have hr := period_bound (key q a d Z)
    (a := fun t : Point => α t.1 l t.2) (S := R ×ˢ K)
    (fun _ ht => h.amp _ (mem_product.mp ht).1 _ hl _ (mem_product.mp ht).2)
    (by positivity) (fun _ hj => (reduce_mem h hw hj).2)
  apply (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (l/a:ℕ))).trans
  rw [← mul_assoc,mul_add,show (↑(l/a:ℕ):ℝ)*(2*(U*P/B^2*W/↑(l/a:ℕ))) = 2*(U*P/B^2*W)
    by field_simp]
  apply mul_le_mul _ (nkey h hn ht hc hk) (by positivity) (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
    (Nat.div_le_self l a)).trans (h.l _ hl).2.1) (by positivity))

end Dual
end
end AdjacentPair.Projective

end FileWalkDualIndex

section FileWalkDualEnergy

namespace AdjacentPair.Projective
open Finset
open scoped Classical
noncomputable section

open AdjacentPair.Projective.Dual

variable {q d Z c : ℕ} {B H U P W Y : ℝ} {R L : Finset ℕ} {K I : Finset ℤ}
  {α : ℕ → ℕ → ℤ → ℂ}

lemma dual_loss {Y W A C : ℝ} {j : ℕ}
    (hy : 1 ≤ Y) (hw : 1 ≤ W) (ha : A ≤ 512) (hj : j ≤ 5) (hc : 0 ≤ C) :
    A * Y^j * W^3 * C ≤ 512 * Y^5 * W^5 * C := by
  apply mul_le_mul_of_nonneg_right _ hc
  apply mul_le_mul _ (pow_le_pow_right₀ hw (by decide : 3 ≤ 5)) (by positivity) (by positivity)
  exact mul_le_mul ha (pow_le_pow_right₀ hy hj) (by positivity) (by norm_num)

theorem dual_energy_trivial (h : DualBox q d Z c B H U P W Y R L K I α)
    (hk : (K.card:ℝ) ≤ 3*H*W) :
    ∑ i ∈ I, ‖dualVector q d Z R L K α i‖^2 ≤
      512 * Y^5 * W^5 * (U^3 * P * H / (B^2 * c)) * H := by
  have hB := h.bscale
  have hU := h.length
  have hH := h.height
  have hY := h.cost
  have hW := h.width
  have hP := h.scale
  have hC := h.cpos
  have hn : NeZero q := ⟨h.qpos.ne'⟩
  apply (crude h hk).trans
  apply le_trans (b := 288 * Y^2 * W^3 * (U^3 * P * H / (B^2 * c)) * H)
  · exact le_of_eq (by field_simp; ring)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact dual_loss hY hW (by norm_num) (by decide) (by positivity)

theorem dual_energy (h : DualBox q d Z c B H U P W Y R L K I α)
    (hn : ∀ k ∈ K, k ≠ 0)
    (ht : ∀ b ∈ R, ∀ k ∈ K, ((b*k.natAbs).divisors.card:ℝ) ≤ Y) :
    ∑ i ∈ I, ‖dualVector q d Z R L K α i‖^2 ≤
      512 * Y^5 * W^5 * (U^3 * P * H / (B^2 * c)) *
        min H ((1/B+(q:ℝ)/P)*(1+B*H/q)) := by
  have hB := h.bscale
  have hU := h.length
  have hH := h.height
  have hY := h.cost
  have hW := h.width
  have hP := h.scale
  have hC := h.cpos
  have hq := h.qpos
  have hnq : NeZero q := ⟨hq.ne'⟩
  have hk : (K.card:ℝ) ≤ 3*H*W :=
    (signed_count (by positivity) (fun k h' => ⟨hn k h',(h.k k h').2⟩)).trans
      (by
        rw [← mul_assoc]
        gcongr <;> norm_num)
  rcases le_total H ((1/B+(q:ℝ)/P)*(1+B*H/q)) with hh|hh
  · rw [min_eq_left hh]
    exact dual_energy_trivial h hk
  rw [min_eq_right hh]
  apply (fine h hn ht hk).trans
  have hb : 2*(U*P/B^2*W)+2*U/B*q ≤ 2*U/B*P*W*(1/B+(q:ℝ)/P) := by
    rw [mul_add,show 2*U/B*P*W*(1/B) = 2*(U*P/B^2*W) by ring,
      show 2*U/B*P*W*((q:ℝ)/P) = 2*U/B*q*W by field_simp]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hW)
  have hc : 4*B*H*W/q+1 ≤ 4*W*(1+B*H/q) := by
    rw [mul_add,mul_one,add_comm (4*W),show 4*W*(B*H/q) = 4*B*H*W/q by ring]
    exact add_le_add le_rfl (by linarith)
  apply le_trans (b := Y*(2*U/B) * (2*U/B/c *
    (Y*((2*U/B*P*W*(1/B+(q:ℝ)/P))*(6*B*H*W*((4*W*(1+B*H/q))*Y))))))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul hb _ (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
  apply le_trans (b := 192 * Y^3 * W^3 * (U^3 * P * H / (B^2 * c)) * ((1/B+(q:ℝ)/P)*(1+B*H/q)))
  · exact le_of_eq (by field_simp; ring)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact dual_loss hY hW (by norm_num) (by decide) (by positivity)

end
end AdjacentPair.Projective

end FileWalkDualEnergy
