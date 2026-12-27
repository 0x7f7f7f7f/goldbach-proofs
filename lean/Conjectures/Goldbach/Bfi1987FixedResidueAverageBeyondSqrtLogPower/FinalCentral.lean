import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.FinalWeights
-- SPDX-License-Identifier: Apache-2.0

/- TupleFiber -/
/- Ordered cofactors with at most two coordinates. The product on
either singleton side determines the coordinate on that side. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

namespace Tuple
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def val (x : ι → ℕ) := ∏ j, x j
def all (I : ι → Finset ℕ) (w : ℕ → ℂ) := ∑ x ∈ Fintype.piFinset I, w (val x)

lemma extract (i : ι) (I : ι → Finset ℕ) (w : ℕ → ℂ) :
    all I w = all (fun j : {j // j ≠ i} => I j.1) (fun b => ∑ p ∈ I i, w (b*p)) := by
  let e := Equiv.funSplitAt i ℕ
  unfold all
  rw [sum_comm,← sum_product']
  refine sum_nbij e ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mp hx i,
      Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp hx j.1⟩
  · intro y hy
    obtain ⟨h₁,h₂⟩ := mem_product.mp hy
    refine ⟨e.symm y,Fintype.mem_piFinset.mpr fun j => ?_,e.apply_symm_apply y⟩
    by_cases hj : j = i
    · subst j
      simpa [e,Equiv.funSplitAt,Equiv.piSplitAt] using h₁
    · simpa [e,Equiv.funSplitAt,Equiv.piSplitAt,hj] using Fintype.mem_piFinset.mp h₂ ⟨j,hj⟩
  · intro x _
    rw [val,Fintype.prod_eq_mul_prod_subtype_ne x i,mul_comm]
    rfl

lemma tiny (hc : Fintype.card ι ≤ 2) :
    ∃ s : Finset ι, s.card ≤ 1 ∧ sᶜ.card ≤ 1 := by
  obtain ⟨s,_,he⟩ := exists_subset_card_eq (s:=(univ : Finset ι)) (n:=Fintype.card ι - 1)
    (by rw [card_univ];omega)
  refine ⟨s,by omega,?_⟩
  rw [card_compl]
  omega

lemma equal_on {s : Finset ι} (hs : s.card ≤ 1) {x y : ι → ℕ}
    (h : ∏ j ∈ s, x j = ∏ j ∈ s, y j) (j : ι) (hj : j ∈ s) : x j = y j := by
  have h' (f : ι → ℕ) : ∏ k ∈ s, f k = f j :=
    prod_eq_single_of_mem j hj fun k hk hne => False.elim (hne (card_le_one.mp hs k hk j hj))
  rwa [h',h'] at h

def co (I : ι → Finset ℕ) := (Fintype.piFinset I).image val

def fiber (I : ι → Finset ℕ) (b : ℕ) := (Fintype.piFinset I).filter (fun x => val x = b)

lemma fiber_le (I : ι → Finset ℕ) (hc : Fintype.card ι ≤ 2) {b : ℕ} (hb : 0 < b) :
    (fiber I b).card ≤ b.divisors.card := by
  obtain ⟨s,hs,hs'⟩ := tiny hc
  have hx (x : ι → ℕ) (h : x ∈ fiber I b) : (∏ j ∈ s, x j) * (∏ j ∈ sᶜ, x j) = b :=
    (prod_mul_prod_compl _ _).trans (mem_filter.mp h).2
  refine card_le_card_of_injOn (fun x : ι → ℕ => ∏ j ∈ s, x j) ?_ ?_
  · exact fun x h => Nat.mem_divisors.mpr ⟨⟨_,(hx x h).symm⟩,hb.ne'⟩
  intro x h y k he
  dsimp only at he
  have hp : 0 < ∏ j ∈ s, x j := Nat.pos_of_mul_pos_right ((hx x h).symm ▸ hb)
  have he' : (∏ j ∈ sᶜ, x j) = ∏ j ∈ sᶜ, y j :=
    Nat.eq_of_mul_eq_mul_left hp ((hx x h).trans (by rw [he,hx y k]))
  funext j
  by_cases hj : j ∈ s
  · exact equal_on hs he _ hj
  · exact equal_on hs' he' _ (mem_compl.mpr hj)

lemma gather (I : ι → Finset ℕ) (w : ℕ → ℂ) :
    all I w = ∑ b ∈ co I, ((fiber I b).card:ℂ) * w b := by
  have h (x : ι → ℕ) (hx : x ∈ Fintype.piFinset I) : val x ∈ co I := mem_image_of_mem _ hx
  rw [all,← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun b _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2

end Tuple
end Conjectures.Goldbach.Maynard11over21.Single
end

/- TupleFamily -/
/- Gather every ordered factorization of the cofactor and expose
one distinguished coordinate. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

namespace Tuple
variable {a : ℤ} {A : Frame a} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : ι → Finset ℕ} {M : ℝ}

def clean (A : Frame a) (I : ι → Finset ℕ) :=
  ∀ i, ∀ p ∈ I i, p.Prime ∧ start A.z ≤ p

lemma co_pos (h : clean A I) (b : ℕ) (hb : b ∈ co I) : 0 < b := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact prod_pos fun j _ => (h j _ (Fintype.mem_piFinset.mp hx j)).1.pos

lemma co_rough (h : clean A I) (b : ℕ) (hb : b ∈ co I) (q : ℕ) (hq : 0 < q)
    (h' : q ≤ cutoff A.z) : b.Coprime q := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  apply Nat.Coprime.prod_left
  intro i _
  obtain ⟨hp,hs⟩ := h i _ (Fintype.mem_piFinset.mp hx i)
  exact hp.coprime_iff_not_dvd.mpr fun he =>
    (lt_of_le_of_lt h' (A.dsmall.trans_le hs)).not_ge (Nat.le_of_dvd hq he)

lemma co_split (h : clean A I) :
    co I = {1} ∨ ∀ b ∈ co I, A.z^8000000000 ≤ b := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    left
    ext b
    rw [mem_singleton]
    constructor
    · intro hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      simp [val]
    · intro hb
      exact mem_image.mpr ⟨fun _ => 1,Fintype.mem_piFinset.mpr fun i => isEmptyElim i,
        by simp [val,hb]⟩
  | inr he =>
    right
    obtain ⟨i⟩ := he
    intro b hb
    have hp := co_pos h b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    have h1 : A.z^8000000000 ≤ start A.z := pow_le_pow_right₀ A.zp (by decide)
    have h2 := (h i _ (Fintype.mem_piFinset.mp hx i)).2
    exact (h1.trans h2).trans (Nat.le_of_dvd hp (dvd_prod_of_mem _ (mem_univ i)))

lemma of_co (hm : A.level M) (hc : Fintype.card ι ≤ 2) (h : clean A I)
    {L H : ℕ} (hl : start A.z ≤ L) (hu : L ≤ H) (hh : (H:ℝ) ≤ A.r^(rank+100))
    (hbox : ∀ b ∈ co I, ∀ p ∈ Icc L H, b*p ∈ broad M) :
    ∃ F : Family, A.Good F ∧ ∀ w : ℕ → ℂ,
      all I (fun b => ∑ p ∈ Icc L H with p.Prime, w (b*p)) =
      ∑ n ∈ broad M, F.plain n * w n := by
  let F : Family := ⟨co I,fun b => ((fiber I b).card:ℂ),L,H,A.spos.trans_le hl,co_pos h⟩
  have hp := (A.mid_pos (A.of_level hm)).le
  have hs (b : ℕ) (hb : b ∈ co I) : (b:ℝ)*H ≤ A.r^(rank+100) := by
    have ht := ((broad_mem hp).mp (hbox b hb H (mem_Icc.mpr ⟨hu,le_rfl⟩))).2
    rw [Nat.cast_mul] at ht
    exact ht.trans (A.widen hm (by norm_num : (1:ℝ) ≤ 8) (by norm_num)).2
  have hw (b : ℕ) (hb : b ∈ co I) : ‖F.β b‖ ≤ A.r := by
    have hh1 : (1:ℝ) ≤ H := by exact_mod_cast A.spos.trans_le (hl.trans hu)
    have ht := (le_mul_of_one_le_right (Nat.cast_nonneg b) hh1).trans (hs b hb)
    change ‖((fiber I b).card:ℂ)‖ ≤ A.r
    rw [Complex.norm_natCast]
    exact (Nat.cast_le.mpr (fiber_le I hc (co_pos h _ hb))).trans (A.divs ht (by decide))
  refine ⟨F,⟨hl,hu,hh,hs,hw,co_rough h,co_split h⟩,fun w => ?_⟩
  rw [gather,Family.plain,Family.piece_sum]
  change _ = ∑ b ∈ co I, ((fiber I b).card:ℂ) *
    ∑ k ∈ Icc L H with b*k ∈ broad M, onlyPrime k * w (b*k)
  refine sum_congr rfl fun b hb => ?_
  rw [filter_eq_self.mpr (hbox b hb),sum_filter]
  simp only [onlyPrime,ite_mul,one_mul,zero_mul]

end Tuple
end Conjectures.Goldbach.Maynard11over21.Single
end

/- TupleSide -/
/- Putting all prime tuples on one side of a balanced product into
the finite family representation, without ordering their coordinates. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

namespace Tuple
variable {a : ℤ} {A : Frame a} {ι : Type*} [Fintype ι] [DecidableEq ι]

def primes (l h : ℕ) := (Icc l h).filter Nat.Prime

structure Side (A : Frame a) (P : ι → ℝ) (l h : ι → ℕ) : Prop where
  start_le : ∀ i, (start A.z:ℝ) ≤ P i
  left : ∀ i, ⌊P i⌋₊ < l i
  right : ∀ i, h i ≤ ⌊2*P i⌋₊
  valid : ∀ i, l i ≤ h i

namespace Side
variable {P : ι → ℝ} {l h : ι → ℕ} (b : Side A P l h)
include b

lemma base (i : ι) : 1 ≤ P i :=
  (show (1:ℝ) ≤ start A.z by exact_mod_cast A.spos).trans (b.start_le i)
lemma pos (i : ι) : 0 < P i := zero_lt_one.trans_le (b.base i)
lemma left_gt (i : ι) : P i < l i := (Nat.floor_lt (b.pos i).le).mp (b.left i)
lemma low (i : ι) : start A.z ≤ l i :=
  Nat.cast_le (α:=ℝ) |>.mp ((b.start_le i).trans (b.left_gt i).le)
lemma high (i : ι) : (h i:ℝ) ≤ 2*P i :=
  (Nat.le_floor_iff (mul_nonneg (by norm_num) (b.pos i).le)).mp (b.right i)

lemma cut {κ : Type*} (e : κ → ι) : Side A (P ∘ e) (l ∘ e) (h ∘ e) :=
  ⟨fun _ => b.start_le _,fun _ => b.left _,fun _ => b.right _,fun _ => b.valid _⟩

lemma free : clean A (fun i => primes (l i) (h i)) := by
  intro i p hp
  exact ⟨(mem_filter.mp hp).2,(b.low i).trans (mem_Icc.mp (mem_filter.mp hp).1).1⟩

lemma co_span (hc : Fintype.card ι ≤ 2) {n : ℕ}
    (hn : n ∈ co (fun i => primes (l i) (h i))) :
    (∏ i, P i) ≤ n ∧ (n:ℝ) ≤ 4*(∏ i, P i) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  have hm (i : ι) := mem_Icc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  rw [val,Nat.cast_prod]
  refine ⟨prod_le_prod₀ (fun i _ => (b.pos i).le)
    (fun i _ => (b.left_gt i).le.trans (Nat.cast_le.mpr (hm i).1)),?_⟩
  calc
    _ ≤ ∏ i, 2*P i := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      fun i _ => (Nat.cast_le.mpr (hm i).2).trans (b.high i)
    _ = 2^Fintype.card ι * (∏ i, P i) := by rw [prod_mul_distrib,prod_const,card_univ]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc).trans (by norm_num))
      (prod_nonneg (fun i _ => (b.pos i).le))

lemma family (hc : Fintype.card ι ≤ 3) (i : ι) (hm : A.level (∏ i, P i)) :
    ∃ F : Family, A.Good F ∧ ∀ w : ℕ → ℂ,
      all (fun i => primes (l i) (h i)) w =
      ∑ n ∈ broad (∏ i, P i), F.plain n * w n := by
  let e : {j // j ≠ i} → ι := Subtype.val
  let B := ∏ j, P (e j)
  have hB : 1 ≤ B := one_le_prod₀ (fun _ _ => b.base _)
  have he : (∏ j, P j) = P i * B := Fintype.prod_eq_mul_prod_subtype_ne P i
  have h₂ : Fintype.card {j // j ≠ i} ≤ 2 := by
    have hh := Fintype.card_subtype_compl (fun j => j = i)
    rw [Fintype.card_subtype_eq] at hh
    exact hh.le.trans (by omega)
  have hhi : (h i:ℝ) ≤ A.r^(rank+100) := by
    refine (b.high i).trans (le_trans ?_ (A.widen hm (t:=2) (by norm_num) (by norm_num)).2)
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (b.pos _).le hB) (by norm_num)
  have hbox (n : ℕ) (hn : n ∈ co (fun j => primes ((l ∘ e) j) ((h ∘ e) j)))
      (p : ℕ) (hp : p ∈ Icc (l i) (h i)) : n*p ∈ broad (∏ i, P i) := by
    have ht : B ≤ n ∧ (n:ℝ) ≤ 4*B := (b.cut e).co_span h₂ hn
    have hv := mem_Icc.mp hp
    rw [broad_mem (A.mid_pos (A.of_level hm)).le,Nat.cast_mul,he,mul_comm (n:ℝ)]
    constructor
    · refine (mul_lt_mul_of_pos_right ((b.left_gt i).trans_le (Nat.cast_le.mpr hv.1))
        (zero_lt_one.trans_le hB)).trans_le (mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg _))
    · exact (mul_le_mul ((Nat.cast_le.mpr hv.2).trans (b.high i)) ht.2 (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) (b.pos _).le)).trans_eq (by ring)
  obtain ⟨F,hF,hw⟩ := of_co hm h₂ (b.cut e).free (b.low i) (b.valid i) hhi hbox
  exact ⟨F,hF,fun w => (extract i _ w).trans (hw w)⟩

end Side
end Tuple
end Conjectures.Goldbach.Maynard11over21.Single
end

/- TupleAverage -/
/- The subset split is taken from Maynard2025FixedResidue11over21ConvenientDivisors.TypeII,
by Goldbach Proofs contributors, Apache-2.0. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single.Tuple
open Finset
open scoped BigOperators Classical

lemma split_subset {J : ℕ} (S : Finset (Fin J)) (I : Fin J → Finset ℕ) (w : ℕ → ℂ) :
    (∑ n ∈ Fintype.piFinset I, w (∏ i : Fin J, n i)) =
    ∑ u ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ S} => I i.1),
      ∑ v ∈ Fintype.piFinset (fun i : {i : Fin J // i ∈ Sᶜ} => I i.1),
        w ((∏ i : {i : Fin J // i ∈ S}, u i) * (∏ i : {i : Fin J // i ∈ Sᶜ}, v i)) := by
  rw [← Finset.sum_product']
  let e : (Fin J → ℕ) ≃ ({i : Fin J // i ∈ S} → ℕ) × ({i : Fin J // i ∈ Sᶜ} → ℕ) :=
    { toFun := fun n => (fun i => n i.1, fun i => n i.1)
      invFun := fun uv i => if h : i ∈ S then uv.1 ⟨i, h⟩ else uv.2 ⟨i, Finset.mem_compl.mpr h⟩
      left_inv := fun n => by ext i; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨u, v⟩ => by
        ext i
        · simp [i.2]
        · have hnot : i.1 ∉ S := Finset.mem_compl.mp i.2
          simp [hnot] }
  refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
  · intro n hn
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hn i.1,
      Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hn i.1⟩
  · intro uv huv
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    refine ⟨e.symm uv, Fintype.mem_piFinset.mpr fun i => ?_, e.apply_symm_apply uv⟩
    dsimp [e]; split_ifs with h
    · exact Fintype.mem_piFinset.mp hu ⟨i, h⟩
    · exact Fintype.mem_piFinset.mp hv ⟨i, Finset.mem_compl.mpr h⟩
  · intro n _
    dsimp [e]
    rw [Finset.prod_attach S n, Finset.prod_attach Sᶜ n, Finset.prod_mul_prod_compl S n]

variable {a : ℤ} {A : Frame a} {J : ℕ} {P : Fin J → ℝ} {l h : Fin J → ℕ}

lemma subset_family (b : Side A P l h) {T : Finset (Fin J)} (h1 : 1 ≤ T.card) (h3 : T.card ≤ 3)
    (ht : A.level (∏ i ∈ T, P i)) :
    ∃ F : Family, A.Good F ∧ ∀ w : ℕ → ℂ,
    (∑ x ∈ Fintype.piFinset (fun i : {j // j ∈ T} => primes (l i.1) (h i.1)),
      w (∏ i, x i)) = ∑ n ∈ broad (∏ i ∈ T, P i), F.plain n * w n := by
  obtain ⟨i,hi⟩ := card_pos.mp h1
  let e : {j // j ∈ T} → Fin J := Subtype.val
  have hc : Fintype.card {j // j ∈ T} ≤ 3 := by rwa [Fintype.card_coe]
  have he : (∏ j, (P ∘ e) j) = ∏ i ∈ T, P i := prod_attach T P
  have hm : A.level (∏ j, (P ∘ e) j) := he.symm ▸ ht
  obtain ⟨F,hF,hf⟩ := (b.cut e).family hc ⟨i,hi⟩ hm
  rw [he] at hf
  exact ⟨F,hF,hf⟩

lemma average (hs : A.Signal) {S : Finset (Fin J)} {Q : ℝ} (hq : A.middle Q)
    (h1 : 1 ≤ S.card) (h3 : S.card ≤ 3) (k1 : 1 ≤ Sᶜ.card) (k3 : Sᶜ.card ≤ 3)
    (ht : A.level (∏ i ∈ S, P i)) (hu : A.level (∏ i ∈ Sᶜ, P i))
    (hp : ∀ i, (start A.z:ℝ) ≤ P i)
    (hl : ∀ i, ⌊P i⌋₊ < l i) (hh : ∀ i, h i ≤ ⌊2*P i⌋₊) :
    (∑ q ∈ modset a Q,
      ‖∑ n ∈ Fintype.piFinset (fun i => (Icc (l i) (h i)).filter Nat.Prime),
        apWeightC a q (∏ i, n i)‖) ≤ 252*A.limit := by
  let I := fun i => primes (l i) (h i)
  by_cases hle : ∀ i, l i ≤ h i
  · have b : Side A P l h := ⟨hp,hl,hh,hle⟩
    obtain ⟨F,hF,hf⟩ := subset_family b h1 h3 ht
    obtain ⟨G,hG,hg⟩ := subset_family b k1 k3 hu
    refine le_trans (le_of_eq ?_) (Frame.broad_product hs hF hG ht hu hq)
    refine sum_congr rfl fun q _ => congrArg norm ?_
    refine (split_subset S I (apWeightC a q)).trans ?_
    refine (hf (fun m => ∑ y ∈ Fintype.piFinset (fun i : {j // j ∈ Sᶜ} => I i.1),
      apWeightC a q (m*(∏ i, y i)))).trans ?_
    rw [form.left]
    refine sum_congr rfl fun m _ => congrArg (F.plain m * ·) ?_
    exact hg (fun n => apWeightC a q (m*n))
  push Not at hle
  obtain ⟨i,hi⟩ := hle
  have he : Fintype.piFinset I = ∅ := by
    ext n
    have hn (hm : n ∈ Fintype.piFinset I) := mem_Icc.mp (mem_filter.mp
      (Fintype.mem_piFinset.mp hm i)).1
    exact iff_of_false (fun h => hi.not_ge ((hn h).1.trans (hn h).2)) (notMem_empty _)
  have h0 : 0 ≤ A.limit := (A.pow _).lo
  change (∑ q ∈ modset a Q, ‖∑ n ∈ Fintype.piFinset I, apWeightC a q (∏ i, n i)‖) ≤ _
  rw [he]
  simp only [sum_empty,norm_zero,sum_const_zero]
  positivity

end Conjectures.Goldbach.Maynard11over21.Single.Tuple
end

/- TupleRegion -/
/- Relating the central range in the prime decomposition to the
balanced ranges of both products. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

def narrow : ℝ := 1/1000000000000000000000000

def workingBand : Band := ⟨narrow,by norm_num [narrow],by norm_num [narrow]⟩

namespace Frame
variable {a : ℤ} (A : Frame a)

lemma lower_x {i : ℕ} {b : ℝ} (h : (i:ℝ) ≤ (rank:ℝ)*(2*b)) :
    A.r^i ≤ (A.Y^2)^b := by
  rw [A.x_power,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le A.one h

lemma upper_x {i : ℕ} {b : ℝ} (h : (rank:ℝ)*(2*b) ≤ (i:ℝ)) :
    (A.Y^2)^b ≤ A.r^i := by
  rw [A.x_power,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le A.one h

lemma start_x {ε : ℝ} (hε : 0 < ε) :
    (start A.z:ℝ) ≤ z1Param (A.Y^2) ε := by
  refine A.start_le.trans (A.lower_x ?_)
  have h := (internalEps_props hε).1
  norm_num [rank]
  linarith only [h]

lemma central_mid {Q M : ℝ} {t : ℝ} (ht : t ≤ narrow)
    (hq : 1 ≤ Q) (hq' : Q ≤ (A.Y^2)^((1:ℝ)/2+narrow))
    (hl : (A.Y^2)^((1:ℝ)/2-t/2) ≤ Q)
    (hm : (A.Y^2)^(1-3*t)/Q ≤ M)
    (hu : M ≤ (A.Y^2)^((5:ℝ)/2*t)*Q) :
    A.middle Q ∧ A.r^(rank-2) ≤ M ∧ M ≤ A.r^(rank+2) := by
  have hq0 := zero_lt_one.trans_le hq
  have h₁ : A.r^(rank-1) ≤ Q := by
    refine le_trans (A.lower_x ?_) hl
    norm_num [rank]
    unfold narrow at ht
    linarith only [ht]
  have h₂ : Q ≤ A.r^(rank+1) := hq'.trans (A.upper_x (by norm_num [rank,narrow]))
  have h₃ : A.r^(2*rank-1) ≤ (A.Y^2)^(1-3*t) := by
    apply A.lower_x
    norm_num [rank]
    unfold narrow at ht
    linarith only [ht]
  have h₄ : (A.Y^2)^((5:ℝ)/2*t) ≤ A.r^1 := by
    apply A.upper_x
    norm_num [rank]
    unfold narrow at ht
    linarith only [ht]
  refine ⟨⟨(A.mono (by decide)).trans h₁,h₂.trans (A.mono (by decide))⟩,?_,?_⟩
  · refine le_trans ((le_div_iff₀ hq0).mpr ?_) hm
    refine (mul_le_mul_of_nonneg_left h₂ (A.pow _).lo).trans ?_
    rw [← pow_add]
    exact h₃
  · refine hu.trans ((mul_le_mul h₄ h₂ hq0.le (A.pow _).lo).trans ?_)
    rw [← pow_add]
    exact A.mono (by decide)

lemma central_other {M N c₁ c₂ : ℝ} (hc : 1 ≤ A.r*c₁) (hc' : c₂ ≤ A.r)
    (h1 : c₁ * A.Y^2 ≤ M*N) (h2 : M*N ≤ c₂ * A.Y^2)
    (h3 : A.r^(rank-2) ≤ M) (h4 : M ≤ A.r^(rank+2)) :
    A.level M ∧ A.level N := by
  have hp : 0 < M := zero_lt_one.trans_le ((one_le_pow₀ A.one).trans h3)
  have hr := A.pos
  have he : A.Y^2 = A.r^(rank*2) := by rw [pow_mul,A.power]
  refine ⟨⟨(A.mono (by decide)).trans h3,h4.trans (A.mono (by decide))⟩,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hp
    refine (mul_le_mul_of_nonneg_right h4 (A.pow _).lo).trans (le_trans ?_ h1)
    apply le_of_mul_le_mul_left _ hr
    rw [← mul_assoc A.r c₁]
    refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) hc)
    rw [← pow_add,← pow_succ',he]
    exact A.mono (by decide)
  · apply le_of_mul_le_mul_left _ hp
    refine h2.trans ((mul_le_mul_of_nonneg_right hc' (sq_nonneg _)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right h3 (A.pow _).lo)))
    rw [he,← pow_succ',← pow_add]
    exact A.mono (by decide)

end Frame
end Conjectures.Goldbach.Maynard11over21.Single
end

/- TupleLimit -/
/- Eventual simultaneous choice of all scales, for each fixed residue.
The small positive parameter is constant throughout the decomposition. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical

def AmpHyp : Prop := ∀ {a : ℤ}, a ≠ 0 → ∃ D : ℝ, ∀ A : Frame a, D ≤ A.r → A.Signal

def stepSize : ℝ := 1 / (2*(rank:ℝ))

lemma step_pos : 0 < stepSize := by norm_num [stepSize,rank]

lemma integer_choice {r : ℝ} (h : 2 ≤ r) : ∃ z : ℕ, r^30000000 ≤ z ∧ (z:ℝ) ≤ r^40000000 := by
  have hr : 1 ≤ r := by linarith
  refine ⟨⌊r^40000000⌋₊,?_,Nat.floor_le (by positivity)⟩
  have h₁ : r^30000000 + 1 ≤ r^40000000 := calc
    _ ≤ r^30000000 + r^30000000 := add_le_add_right (one_le_pow₀ hr) _
    _ = 2*r^30000000 := by rw [two_mul]
    _ ≤ r*r^30000000 := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hr (by decide)
  exact le_of_add_le_add_right (h₁.trans (Nat.lt_floor_add_one _).le)

lemma scale_choice :
    ∀ᶠ Y : ℝ in atTop, FreeNumerator.Scale Y (Y^(stepSize+stepSize)) := by
  obtain ⟨C,hC,h⟩ := FreeNumerator.Scale.exists_mul step_pos
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop step_pos).eventually (eventually_ge_atTop C)] with Y hy hc
  have hy' : 0 < Y := by linarith
  apply (h Y hy).increase
  rw [Real.rpow_add hy']
  exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma frames {a : ℤ} (ha : a ≠ 0) (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∃ A : Frame a, A.Y^2 = x ∧ D ≤ A.r := by
  obtain ⟨C,hc⟩ := lambda_ap
  have hs := step_pos
  have ht := (tendsto_rpow_atTop (add_pos hs hs)).comp Real.tendsto_sqrt_atTop
  filter_upwards [eventually_ge_atTop (0:ℝ),Real.tendsto_sqrt_atTop.eventually scale_choice,
    ht.eventually (eventually_ge_atTop D),ht.eventually (eventually_ge_atTop C),
    ht.eventually (eventually_ge_atTop |(a:ℝ)|)] with x hx hscale hd hC hA
  let Y := Real.sqrt x
  let r := Y^(stepSize+stepSize)
  have hr : 2 ≤ r := le_trans (by norm_num) hscale.large
  obtain ⟨z,hz,hz'⟩ := integer_choice hr
  have he : r^rank = Y := by
    unfold r
    rw [← Real.rpow_mul_natCast (Real.sqrt_nonneg _),
      show (stepSize+stepSize)*(rank:ℝ) = 1 by norm_num [rank,stepSize],Real.rpow_one]
  exact ⟨⟨Y,r,z,C,ha,hA,he,hscale,hz,hz',hc,hC⟩,Real.sq_sqrt hx,hd⟩

lemma Frame.limit_log {a : ℤ} (A : Frame a) {x α : ℝ} (hx : 16 ≤ x) (he : A.Y^2=x)
    (hl : (Real.log x)^α ≤ x^stepSize) :
    252*A.limit ≤ 252*x/(Real.log x)^α := by
  have hlog := Real.log_pos (by linarith : 1 < x)
  have hs : x^stepSize = A.r := by
    rw [← he,A.x_power,show (rank:ℝ)*(2*stepSize)=1 by norm_num [rank,stepSize],Real.rpow_one]
  rw [le_div_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h0 : 0 ≤ A.limit := (A.pow _).lo
  refine (mul_le_mul_of_nonneg_left (hl.trans_eq hs) h0).trans ?_
  rw [Frame.limit,← pow_succ,← he,← A.power,← pow_mul]
  exact A.mono (by decide)

lemma large_frames (h : AmpHyp) {a : ℤ} (ha : a ≠ 0) {c₁ c₂ : ℝ} (hc : 0 < c₁) (α : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∃ A : Frame a, A.Y^2=x ∧ 1 ≤ A.r*c₁ ∧ c₂ ≤ A.r ∧ A.Signal ∧
      252*A.limit ≤ 252*x/(Real.log x)^α := by
  obtain ⟨D,hd⟩ := h ha
  filter_upwards [frames ha (max D (max (1/c₁) c₂)),eventually_ge_atTop (16:ℝ),
    log_smaller α step_pos] with x hh hx hl
  obtain ⟨A,he,ht⟩ := hh
  obtain ⟨h1,h2⟩ := max_le_iff.mp ht
  obtain ⟨h3,h4⟩ := max_le_iff.mp h2
  exact ⟨A,he,(div_le_iff₀ hc).mp h3,h4,hd A h1,A.limit_log hx he hl⟩

end Conjectures.Goldbach.Maynard11over21.Single
end

/- TupleSmall -/
/- The bounded initial interval, with constants independent of all
prime endpoints and all auxiliary dyadic scales. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

namespace Tuple
variable {J : ℕ} {P : Fin J → ℝ} {l h : Fin J → ℕ}

lemma count (hp : ∀ i, 1 ≤ P i) (hh : ∀ i, h i ≤ ⌊2*P i⌋₊) :
    ((Fintype.piFinset (fun i => (Icc (l i) (h i)).filter Nat.Prime)).card:ℝ) ≤
      2^J*(∏ i, P i) := by
  rw [Fintype.card_piFinset,Nat.cast_prod]
  have hc (i : Fin J) :
      (((Icc (l i) (h i)).filter Nat.Prime).card:ℝ) ≤ 2*P i := by
    have hs : (Icc (l i) (h i)).filter Nat.Prime ⊆ Icc 1 (h i) := by
      intro p hp
      obtain ⟨hm,hp⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨hp.pos,(mem_Icc.mp hm).2⟩
    have hi : ((Icc (l i) (h i)).filter Nat.Prime).card ≤ h i :=
      (card_le_card hs).trans_eq (by simp)
    exact (Nat.cast_le.mpr (hi.trans (hh i))).trans (Nat.floor_le (by linarith [hp i]))
  exact (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hc i)).trans_eq
    (by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin])

lemma small (a : ℤ) {Q x X c : ℝ} (hx : 0 < x) (hx' : x ≤ X) (hc : 0 < c)
    (hq : 1 ≤ Q) (hu : Q ≤ x) (hp : ∀ i, 1 ≤ P i) (ht : (∏ i, P i) ≤ c*x)
    (hh : ∀ i, h i ≤ ⌊2*P i⌋₊) :
    (∑ q ∈ modset a Q,
      ‖∑ n ∈ Fintype.piFinset (fun i => (Icc (l i) (h i)).filter Nat.Prime),
        apWeightC a q (∏ i, n i)‖) ≤ 4*X*2^J*c*x := by
  have h0 := zero_le_one.trans hq
  have hd : ((modset a Q).card:ℝ) ≤ 2*X :=
    (Nat.cast_le.mpr ((card_filter_le _ _).trans (dyad_card Q))).trans
      ((topI_le h0).trans (mul_le_mul_of_nonneg_left (hu.trans hx') (by norm_num)))
  have hw : ∀ q ∈ modset a Q, ∀ n, ‖apWeightC a q n‖ ≤ 2 := by
    intro q he n
    have h1 := ((in_dyad h0).mp (mem_filter.mp he).1).1
    have h2 : (1:ℝ) ≤ q.totient := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.cast_pos (α:=ℝ) |>.mp
        (lt_of_le_of_lt h0 h1))
    refine (abs_ap a q n).trans ?_
    have := div_le_one_of_le₀ h2 (by positivity : (0:ℝ) ≤ q.totient)
    split <;> linarith
  have hg := (count (l:=l) hp hh).trans (mul_le_mul_of_nonneg_left ht (by positivity))
  refine le_trans (b:=∑ _ ∈ modset a Q, 2^J*(c*x)*2) ?_ ?_
  · refine sum_le_sum fun q hq => (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ 2 (fun n _ => hw q hq _)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hg (by norm_num)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq (by ring)

end Tuple
end Conjectures.Goldbach.Maynard11over21.Single
end

/- TupleCentral -/
/- The balanced raw congruence estimate implies the precise central
bound of the decomposition, including every bounded initial range. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical

theorem central_from_signal (h : AmpHyp) : @Central workingBand := by
  letI : Band := workingBand
  intro a ha J ε α c₁ c₂ hε hα hc hc'
  have hc2 := hc.trans_le hc'
  obtain ⟨X,hX⟩ := eventually_atTop.1 (large_frames h ha (c₂:=c₂) hc α)
  let Y := max X 16
  let B := 4*Y*2^J*c₂
  have hy : 16 ≤ Y := le_max_right ..
  have hy0 : 0 < Y := by linarith
  have hylog := Real.log_pos (show 1 < Y by linarith)
  have hb : 0 < B := by unfold B;positivity
  let C := 252 + B*(Real.log Y)^α
  refine ⟨C,by unfold C;positivity,?_⟩
  intro x Q₁ Q P l u S hx hw hQ h1 h3 k1 k3 hp hP hP' hl hu hlo hhi
  obtain ⟨_,hq,rfl',⟨hε',hq'⟩,_⟩ := hw
  subst Q₁
  change ε ≤ narrow at hε'
  change Q ≤ x^((1:ℝ)/2+narrow) at hq'
  simp only [one_mul] at hQ hl hu
  have hone : (firstDyad 1).filter (fun q => Nat.Coprime q a.natAbs) = {1} := by
    ext n
    rw [first_one,mem_filter,mem_singleton]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh,by rw [hh];simp⟩⟩
  rw [hone,sum_singleton]
  simp only [one_mul]
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hxlog := Real.log_pos (show 1 < x by linarith)
  rcases le_total X x with hx'|hx'
  · obtain ⟨A,he,hcA,hcB,hs,hlim⟩ := hX x hx'
    have ht := internalEps_props hε
    have ht' : internalEps ε ≤ narrow := by linarith only [ht.1,ht.2.2,hε']
    rw [← he] at hq' hQ hl hu hP hP' hp
    obtain ⟨hmid,hs1,hs2⟩ := A.central_mid ht' hq hq' hQ hl hu
    rw [← prod_mul_prod_compl S] at hP hP'
    obtain ⟨hm,hn⟩ := A.central_other hcA hcB hP hP' hs1 hs2
    have hmain := Tuple.average hs hmid h1 h3 k1 k3 hm hn
      (fun i => (A.start_x hε).trans (hp i)) hlo hhi
    refine (hmain.trans hlim).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity) : 252 ≤ C) hx0.le) (by positivity)
  have hxy := hx'.trans (le_max_left X (16:ℝ))
  have hq'' : Q ≤ x := by
    refine hq'.trans ((Real.rpow_le_rpow_of_exponent_le hx1
      (show (1:ℝ)/2+narrow ≤ 1 by norm_num [narrow])).trans_eq (Real.rpow_one _))
  have hz : 1 ≤ z1Param x ε := Real.one_le_rpow hx1
    (by have := (internalEps_props hε).1;positivity)
  refine (Tuple.small (l:=l) a hx0 hxy hc2 hq hq'' (fun i => hz.trans (hp i)) hP' hhi).trans ?_
  rw [le_div_iff₀ (by positivity)]
  change B*x*(Real.log x)^α ≤ C*x
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ hx0.le
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxlog.le
    (Real.log_le_log hx0 hxy) hα.le) hb.le).trans (le_add_of_nonneg_left (by norm_num))

theorem average_from_signal (h : AmpHyp) : Frozen :=
  @fixed_average workingBand (central_from_signal h)

end Conjectures.Goldbach.Maynard11over21.Single
end
