import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup035

-- SPDX-License-Identifier: Apache-2.0

section
-- Duty
open Real CMGold NumberField Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sieve
noncomputable section

variable {A B d e : Row} {D E F : ℕ} {L M : ℝ} {a c : Row → ℝ}

structure Band (A : Row) (D : ℕ) (M : ℝ) (c : Row → ℝ) : Prop where
  bound : ∀ d ∈ A.powerset, |c d| ≤ M * 16^d.card
  level : ∀ d ∈ A.powerset, c d ≠ 0 → normD d ≤ D

structure RangeInfo (A : Row) (L : ℝ) : Prop where
  prime : ∀ P ∈ A, Prime P
  size : ∀ P ∈ A, (Ideal.absNorm P:ℝ) ≤ exp L
  scale : SelScale L

lemma RangeInfo.two (hs : RangeInfo A L) : 2 ≤ L := hs.scale.1

lemma RangeInfo.reciprocal (hs : RangeInfo A L) :
    ∑ P ∈ A, prob P ≤ 2*log L := (hs.scale.2 A hs.prime hs.size).1

lemma normD_mono (ha : ∀ P ∈ A, Prime P) (hd : d ⊆ A) (he : e ⊆ d) :
    normD e ≤ normD d :=
  prod_le_prod_of_subset_of_one_le₀ he (fun _ _ => Nat.zero_le _) fun P hP _ =>
    absNorm_pos (ha P (hd hP)).ne_zero

lemma Band.restrict (h : Band A D M c) (hM : 0 ≤ M) (E : ℕ) :
    Band A E M (fun e => if normD e ≤ E then c e else 0) := by
  constructor
  · intro e he
    split
    · exact h.bound e he
    rw [abs_zero]
    positivity
  intro e _ he
  exact of_not_not fun hn => he (ite_eq_right hn)

lemma duty (hs : RangeInfo A L) :
    ∑ d ∈ A.powerset, ∏ P ∈ d, (16*prob P) ≤ L^32 := by
  have hl : 0 < L := by linarith only [hs.two]
  have ht : ∑ P ∈ A, 16*prob P ≤ (32:ℕ)*log L := by
    rw [← mul_sum]
    norm_num
    linarith only [hs.reciprocal]
  rw [← prod_add_one]
  refine le_trans ?_ ((exp_le_exp.mpr ht).trans_eq ?_)
  · rw [exp_sum]
    exact prod_le_prod₀ (fun i _ => by unfold prob; positivity)
      (fun i _ => Real.add_one_le_exp _)
  rw [exp_nat_mul,exp_log hl]

lemma prob_nn (P : Ideal O) : 0 ≤ prob P := by unfold prob; positivity

lemma Band.move_step {p : Ideal O → ℝ} (h : Band A D M a)
    (hp : ∀ P, |p P| ≤ prob P) (hd : d ∈ A.powerset) (he : e ⊆ d) :
    |a d * ∏ P ∈ d \ e, p P| ≤ M*16^e.card * ∏ P ∈ d \ e, (16*prob P) := by
  rw [abs_mul,abs_prod,prod_mul_distrib,prod_const,← mul_assoc,
    mul_assoc M,← pow_add,add_comm e.card,card_sdiff_add_card_eq_card he]
  exact mul_le_mul (h.bound _ hd) (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => hp P))
    (prod_nonneg fun _ _ => abs_nonneg _)
    ((abs_nonneg _).trans (h.bound _ hd))

end
end Sixteen.Front.Sieve

end

section
-- ShiftBand
open Real CMGold NumberField Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sieve
noncomputable section

variable {A B d e : Row} {D E F : ℕ} {L M : ℝ} {a c : Row → ℝ}

lemma Band.shift (h : Band A D M a) (hs : RangeInfo A L) {p : Ideal O → ℝ}
    (hp : ∀ P, |p P| ≤ prob P) : Band A D (M*L^32) (translate A a p) := by
  constructor
  · intro e he
    let T := A.powerset.filter fun d => e ⊆ d
    let u (d : Row) := d \ e
    have hi : Set.InjOn u (↑T) := by
      intro s h₁ t h₂ h
      rw [← sdiff_union_of_subset (mem_filter.mp h₁).2,
        ← sdiff_union_of_subset (mem_filter.mp h₂).2]
      exact congrArg (fun s => s ∪ e) h
    have hu : T.image u ⊆ A.powerset := by
      intro s hh
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hh
      exact mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp (mem_filter.mp hd).1))
    have ht : ∑ d ∈ T, ∏ P ∈ u d, (16*prob P) ≤ L^32 := by
      rw [← sum_image (f:=fun s => ∏ P ∈ s, 16*prob P) hi]
      exact (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ =>
        prod_nonneg fun _ _ => by unfold prob; positivity)).trans (duty hs)
    rw [translate,mul_right_comm M]
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum ?_).trans ((mul_sum T _ (M*16^e.card)).ge.trans
      (mul_le_mul_of_nonneg_left ht ((abs_nonneg _).trans (h.bound _ he))))
    intro d hd
    exact h.move_step hp (mem_filter.mp hd).1 (mem_filter.mp hd).2
  intro e _ hn
  by_contra! h'
  apply hn
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hd,he⟩ := mem_filter.mp hd
  have hh : a d = 0 := by
    by_contra hne
    exact h'.not_ge ((normD_mono hs.prime (mem_powerset.mp hd) he).trans (h.level _ hd hne))
  rw [hh,zero_mul]

lemma from_band (h : Band A D M a) (hs : RangeInfo A L) :
    Band A D (M*L^32) (translate A a prob) :=
  h.shift hs (fun P => (abs_of_nonneg (prob_nn P)).le)

lemma to_band (h : Band A D M a) (hs : RangeInfo A L) :
    Band A D (M*L^32) (translate A a (-prob)) :=
  h.shift hs (fun P => by simp [abs_of_nonneg (prob_nn P)])

end
end Sixteen.Front.Sieve

end

section
-- MainTerm
open Real CMGold NumberField Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sieve
noncomputable section

variable {A B d e : Row} {D E F : ℕ} {L M : ℝ} {a c : Row → ℝ}

lemma ram_mean (hd : d ⊆ A) (h : d ≠ ∅) : selMean A (ram d) = 0 := by
  let f (P : Ideal O) := if P ∈ d then 1-prob P else 1
  let g (P : Ideal O) := if P ∈ d then -prob P else 1
  have he : ram d = fun B => ∏ P ∈ A, if P ∈ B then f P else g P := by
    funext B
    rw [ram,← inter_eq_right.mpr hd,← prod_ite_mem]
    refine prod_congr rfl fun P _ => ?_
    by_cases h : P ∈ B <;> simp [point,h,f,g]
  rw [he,selMean_local]
  obtain ⟨P,hP⟩ := nonempty_iff_ne_empty.mpr h
  apply prod_eq_zero (hd hP)
  simp only [f,g,hP,ite_true,prob]
  ring

theorem main_term (A : Row) (c : Row → ℝ) : selMean A (blend A c ram) = c ∅ := by
  have he : selMean A (blend A c ram) = ∑ d ∈ A.powerset, c d * selMean A (ram d) := by
    simp only [selMean,blend,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun B _ => ?_
    ring
  rw [he,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · have h : ram ∅ = fun _ => 1 := by funext B; simp [ram]
    rw [h,selMean_one,mul_one]
  intro d hd hne
  rw [ram_mean (mem_powerset.mp hd) hne,mul_zero]

def cut (c : Row → ℝ) (F : ℕ) (d : Row) :=
  if normD d ≤ F then c d else 0

lemma cut_mean (hF : 1 ≤ F) : selMean A (blend A (cut c F) ram) = c ∅ := by
  rw [main_term]
  simp [cut,normD,hF]

lemma hit_iff {f : Row → ℝ} :
    HitPoly Ideal.absNorm (fun (P : Ideal O) (B : Row) => P ∈ B) A D 16 M f ↔
      ∃ a, Band A D M a ∧ f = blend A a hit := by
  constructor
  · rintro ⟨c,hb,hl,he⟩
    refine ⟨c,⟨hb,hl⟩,?_⟩
    funext B
    simpa only [blend,hit_eq] using he B
  rintro ⟨c,hb,rfl⟩
  exact ⟨c,hb.bound,hb.level,fun B => by simp only [blend,hit_eq]⟩

lemma product_expansion (hs : RangeInfo A L) (hd : 1 ≤ D) (he : 1 ≤ E) :
    ∃ c, Band A (D*E) (L^32) c ∧ c ∅ = 0 ∧
      selCentered A D E = blend A c ram := by
  have hh := (selWeight_poly hs.prime hd).mul (selWeight_poly hs.prime he)
    (fun P hP => absNorm_pos (hs.prime _ hP).ne_zero) (by norm_num) (by norm_num)
  norm_num at hh
  obtain ⟨a,ha,he⟩ := hit_iff.mp hh
  let c := translate A a prob
  have hc : Band A (D*E) (L^32) c := by simpa only [one_mul] using from_band ha hs
  have hh' : (fun B => selWeight A D B * selWeight A E B) = blend A c ram :=
    he.trans (from_hits A a)
  have hc₀ : c ∅ = selCov A D E := by
    rw [selCov,hh',main_term]
  let u (d : Row) := if d = ∅ then (0:ℝ) else c d
  refine ⟨u,⟨?_,?_⟩,by simp [u],?_⟩
  · intro d hd
    by_cases h : d = ∅
    · rw [show u d = 0 from ite_eq_left h,abs_zero]; positivity
    exact (congrArg abs (ite_eq_right h)).le.trans (hc.bound d hd)
  · intro d hd hh
    exact hc.level d hd (by intro hd; simp [u,hd] at hh)
  funext B
  change (fun y => selWeight A D y * selWeight A E y) B - selCov A D E = _
  rw [hh',← hc₀,blend,blend,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset A)),
    ← add_sum_erase A.powerset (fun d => u d * ram d B) (mem_powerset.mpr (empty_subset A))]
  have hb : ram ∅ B = 1 := by simp [ram]
  rw [hb,mul_one,show u ∅ = 0 from ite_eq_left rfl,mul_one,zero_add,add_sub_cancel_left]
  exact sum_congr rfl fun d hd => by simp [u,(mem_erase.mp hd).1]

end
end Sixteen.Front.Sieve

end

section
-- Projector
open Real CMGold NumberField Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sieve
noncomputable section

variable {A B d e : Row} {D E F : ℕ} {L M : ℝ} {a c : Row → ℝ}

def factor (d : Row) := ∏ P ∈ d, -(1-prob P)

lemma ram_basis (hp : ∀ P ∈ A, Prime P) (hd : d ⊆ A) (B : Row) :
    ram d B = factor d * selBasis d B := by
  rw [ram,factor,selBasis,← prod_mul_distrib]
  refine prod_congr rfl fun P hP => ?_
  unfold point selAtom prob
  by_cases h : P ∈ B
  · simp [h]
  simp only [h,ite_false,zero_sub,neg_mul,selCost_cancel (hp _ (hd hP))]

def variance (A : Row) (f : Row → ℝ) := selMean A (fun B => (f B)^2)

lemma variance_nn (hp : ∀ P ∈ A, Prime P) (f : Row → ℝ) : 0 ≤ variance A f :=
  sum_nonneg fun _ _ => mul_nonneg (selLaw_nonneg hp _) (sq_nonneg _)

theorem variance_eq (hp : ∀ P ∈ A, Prime P) (c : Row → ℝ) :
    variance A (blend A c ram) =
      ∑ d ∈ A.powerset, (c d * factor d)^2 * ∏ P ∈ d, selCost P := by
  have he : variance A (blend A c ram) =
      ∑ d ∈ A.powerset, ∑ e ∈ A.powerset, (c d * factor d) * (c e * factor e) *
        selMean A (fun B => selBasis d B * selBasis e B) := by
    simp only [variance,selMean,blend,sq,sum_mul,mul_sum]
    rw [sum_comm (s:=A.powerset) (t:=A.powerset)]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_comm (s:=A.powerset) (t:=A.powerset)]
    refine sum_congr rfl fun e he => sum_congr rfl fun B _ => ?_
    rw [ram_basis hp (mem_powerset.mp hd),ram_basis hp (mem_powerset.mp he)]
    ring
  rw [he]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_eq_single_of_mem d hd]
  · rw [selBasis_orthogonal hp (mem_powerset.mp hd) (mem_powerset.mp hd),ite_eq_left rfl,sq]
  intro e he hen
  rw [selBasis_orthogonal hp (mem_powerset.mp hd) (mem_powerset.mp he),
    ite_eq_right hen.symm,mul_zero]

theorem variance_cut (hp : ∀ P ∈ A, Prime P) (c : Row → ℝ) (F : ℕ) :
    variance A (blend A (cut c F) ram) ≤ variance A (blend A c ram) := by
  rw [variance_eq hp,variance_eq hp]
  refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_right ?_
    (prod_nonneg fun P hP => (selCost_pos (hp _ (mem_powerset.mp hd hP))).le)
  unfold cut
  split
  · exact le_rfl
  simpa only [zero_mul,zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (c d * factor d)

end
end Sixteen.Front.Sieve

end

section
-- TestPack
open Real CMGold NumberField Finset Filter
open scoped Classical BigOperators
namespace Sixteen.Front.Sieve
noncomputable section

variable {A B d e : Row} {D E F : ℕ} {L M : ℝ} {a c : Row → ℝ}

def TestPoly (A : Row) (F : ℕ) (L : ℝ) (f : Row → ℝ) :=
  HitPoly Ideal.absNorm (fun (P : Ideal O) (B : Row) => P ∈ B) A F 16 (L^64) f

structure Centered (A : Row) (F : ℕ) (L : ℝ) (f : Row → ℝ) : Prop where
  level : 1 ≤ F
  mean : selMean A f = 0
  price : variance A f ≤ L^67
  poly : TestPoly A F L f

structure Expansion (A : Row) (D E : ℕ) (L : ℝ) (c : Row → ℝ) : Prop where
  data : RangeInfo A L
  left : 1 ≤ D
  right : 1 ≤ E
  coeff : Band A (D*E) (L^32) c
  zero : c ∅ = 0
  eq : selCentered A D E = blend A c ram

lemma expansion_exists (hr : RangeInfo A L) (hd : 1 ≤ D) (he : 1 ≤ E) :
    ∃ c, Expansion A D E L c := by
  obtain ⟨c,hc,hz,heq⟩ := product_expansion hr hd he
  exact ⟨c,hr,hd,he,hc,hz,heq⟩

theorem Expansion.project (h : Expansion A D E L c) (hf : 1 ≤ F) :
    Centered A F L (blend A (cut c F) ram) := by
  refine ⟨hf,(cut_mean hf).trans h.zero,?_,?_⟩
  · refine (variance_cut h.data.prime c F).trans ?_
    rw [← h.eq]
    have hv := h.data.scale.variance h.data.prime h.data.size h.left h.right
    change selVariance A D E ≤ _
    linarith only [hv]
  rw [to_hits]
  have he := to_band (h.coeff.restrict (by positivity) F) h.data
  rw [← pow_add] at he
  exact hit_iff.mpr ⟨_,he,rfl⟩

variable {f : Row → ℝ}

lemma Centered.total (h : Centered A F L f) (hs : RangeInfo A L) :
    L^64 * L^64 + variance A f ≤ L^129 := by
  have hL : 1 ≤ L := by linarith only [hs.two]
  have hv : L^67 ≤ L^128 := pow_le_pow_right₀ hL (by decide)
  rw [← pow_add,show (64:ℕ)+64 = 128 by decide,show (129:ℕ) = 128+1 by decide,pow_succ L 128]
  linarith only [hv,h.price,mul_le_mul_of_nonneg_left hs.two
    (show 0 ≤ L^128 from pow_nonneg (zero_le_one.trans hL) _)]

lemma Centered.whole (h : Expansion A D E L c) :
    Centered A (D*E) L (selCentered A D E) := by
  rw [h.eq]
  have he : blend A c ram = blend A (cut c (D*E)) ram := by
    funext B
    refine sum_congr rfl fun d hd => ?_
    by_cases hc : c d = 0
    · simp [cut,hc]
    rw [cut,ite_eq_left (h.coeff.level _ hd hc)]
  rw [he]
  exact h.project (one_le_mul_of_one_le_of_one_le h.left h.right)

end
end Sixteen.Front.Sieve

end

section
-- WalkPoly
/- Adapted from the walk estimates in SelbergWalk, based on
   @zhengjieji, Seven, Part023 (108bb05fa). Supports projection to arbitrary
   conductor cutoffs before forming moments. -/
open Finset CMGold Real NumberField
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front.Sieve
open Sixteen.WedgeWalk
noncomputable section

variable {V : Type*} {A T' : Row} {T : Finset V} {D n : ℕ} {L : ℝ} {g : Row → ℝ}

lemma lift_test (ht : TestPoly A D L g) {v : V} (hv : v ∈ T) :
    HitPoly placeNorm placeHit (T ×ˢ A) D 16 (L^64) (fun x => g (x v)) := by
  obtain ⟨c,hc,hd,he⟩ := ht
  let i (P : Ideal O) := (v,P)
  let u (d : Finset (Ideal O)) := d.image i
  let t (d : Finset (V × Ideal O)) := d.image Prod.snd
  have hi : Function.Injective i := by
    intro P Q h
    exact congrArg Prod.snd h
  have ht (d : Finset (Ideal O)) : t (u d) = d := by
    unfold t u i
    simp [image_image]
  have hinj : Function.Injective u := Function.LeftInverse.injective (g := t) ht
  let S := A.powerset.image u
  have hs : S ⊆ (T ×ˢ A).powerset := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    refine mem_powerset.mpr fun j hj => ?_
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hj
    exact mem_product.mpr ⟨hv,mem_powerset.mp hd hP⟩
  refine ⟨fun e => if e ∈ S then c (t e) else 0,?_,?_,?_⟩
  · intro e _
    dsimp only
    split
    · rename_i he
      obtain ⟨d,hd,rfl⟩ := mem_image.mp he
      rw [ht,show (u d).card = d.card from card_image_of_injective d hi]
      exact hc d hd
    · rw [abs_zero]
      positivity
  · intro e _ h
    dsimp only at h
    split at h
    · rename_i he
      obtain ⟨d,h₁,rfl⟩ := mem_image.mp he
      rw [ht] at h
      unfold u
      rw [prod_image hi.injOn]
      exact hd d h₁ h
    · contradiction
  · intro x
    simp only [ite_mul,zero_mul,← sum_filter]
    have h : (T ×ˢ A).powerset.filter (fun e => e ∈ S) = S := by
      rw [filter_mem_eq_inter,inter_eq_right.mpr hs]
    rw [h,he]
    unfold S
    rw [sum_image hinj.injOn]
    refine sum_congr rfl fun d _ => ?_
    simp [ht,hitAll,u,t,placeHit,i]

variable [DecidableEq V]

def walk (A : Finset (Ideal O)) (g : Row → ℝ) (b : Bool) (l : Slot n → V)
    (x : V → Finset (Ideal O)) :=
  model b (fun v => g (x v)) (fun _ => variance A g) l

theorem walk_poly (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (hg : TestPoly A D L g)
    (b : Bool) (l : Slot n → V) :
    HitPoly placeNorm placeHit ((univ.image l) ×ˢ A) ((D^2)^n) (4096^n)
      ((L^64*L^64+variance A g)^n) (walk A g b l) := by
  let U := (univ.image l) ×ˢ A
  have hq (i) (hi : i ∈ U) : 1 ≤ placeNorm i :=
    absNorm_pos (hp i.2 (mem_product.mp hi).2).ne_zero
  let c (i : Fin n) :=
    if b = true ∧ l (false,i) = l (true,i) then variance A g else 0
  have hc (i) : |c i| ≤ variance A g := by
    have h := variance_nn hp g
    unfold c
    split <;> simp [abs_of_nonneg h,h]
  let f (i : Fin n) (x : V → Finset (Ideal O)) :=
    g (x (l (false,i))) * g (x (l (true,i))) - c i
  have h (e) := lift_test hg (mem_image_of_mem l (mem_univ e))
  have hi (i : Fin n) :
      HitPoly placeNorm placeHit U (D^2) 1024 (L^64*L^64+variance A g) (f i) := by
    have h₁ := (h (false,i)).mul (h (true,i)) hq (by norm_num) (by norm_num)
    have h₂ := h₁.sub_const (by exact Nat.one_le_iff_ne_zero.mpr (by positivity))
      (by norm_num) (hc i)
    rw [show (4:ℝ)*16*16=1024 by norm_num] at h₂
    rw [sq]
    exact h₂
  have hfinal := HitPoly.prod univ hq (by norm_num) hi
  rw [card_univ,Fintype.card_fin,show (4:ℝ)*1024=4096 by norm_num] at hfinal
  unfold walk model
  simpa only [U,f,c] using hfinal

end
end Sixteen.Front.Sieve

end

section
-- WalkVoid
/- Adapted from the walk estimates in SelbergWalk, based on
   @zhengjieji, Seven, Part023 (108bb05fa). Supports projection to arbitrary
   conductor cutoffs before forming moments. -/
open Finset CMGold Real NumberField
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front.Sieve
open Sixteen.WedgeWalk
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

private lemma selIndependent_update (A : Finset (Ideal O)) (v : V)
    (f : (V → Finset (Ideal O)) → ℝ) :
    selIndependent A f =
      selIndependent A (fun x => selMean A (fun B => f (Function.update x v B))) := by
  let X := ↥A.powerset
  let g (x : V → X) := ∏ j,selLaw A (x j).val
  let h (p : (V → X) × X) : ℝ :=
    g p.1 * selLaw A p.2.val * f (fun j => (p.1 j).val)
  let m (p : (V → X) × X) := (Function.update p.1 v p.2,p.1 v)
  have hm : Function.Involutive m := by
    rintro ⟨x,y⟩
    simp [m]
  have he : ∑ p, h p = ∑ p, h (m p) := (Equiv.sum_comp hm.toPerm h).symm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  have hx (x : V → X) (y : X) :
      g (Function.update x v y) * selLaw A (x v).val = g x * selLaw A y.val := by
    unfold g
    rw [← mul_prod_erase _ _ (mem_univ v),← mul_prod_erase _ (fun j => selLaw A (x j).val)
      (mem_univ v), Function.update_self]
    have hu : ∀ j ∈ univ.erase v, selLaw A ((Function.update x v y) j).val =
        selLaw A (x j).val := fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [prod_congr rfl hu]
    ring
  have he' (x : V → X) (y : X) :
      h (m (x,y)) = g x * (selLaw A y.val *
        f (Function.update (fun j => (x j).val) v y.val)) := by
    have he : (fun j => ((Function.update x v y) j).val) =
        Function.update (fun j => (x j).val) v y.val := by
      ext j
      by_cases hj : j = v <;> simp [hj]
    dsimp only [h,m]
    rw [hx,he,mul_assoc]
  have hh : ∑ y : X, selLaw A y.val = 1 := by
    rw [show (∑ y : X, selLaw A y.val) = ∑ y ∈ A.powerset,selLaw A y from
      sum_attach A.powerset (selLaw A)]
    simpa [selMean] using selMean_one A
  apply Eq.trans _ (he.trans _)
  · refine sum_congr rfl fun x _ => ?_
    dsimp only [h]
    rw [← sum_mul,← mul_sum,hh,mul_one]
  · refine sum_congr rfl fun x _ => ?_
    simp_rw [he']
    rw [← mul_sum]
    exact congrArg (fun z => g x * z) (sum_attach A.powerset
      (fun y => selLaw A y * f (Function.update (fun j => (x j).val) v y)))

omit [Fintype V] [DecidableEq V] in
private lemma walk_isolated {b : Bool} {l : Slot n → V} (h : ¬regular b l) :
    ∃ (i : Fin n) (v : V), (l (false,i) = v ∨ l (true,i) = v) ∧
      (l (false,i) = l (true,i) → b = true) ∧
      ∀ j : Fin n, j ≠ i → ∀ c : Bool, l (c,j) ≠ v := by
  unfold regular paired linked at h
  by_cases h₀ : paired l
  · have h' := not_imp.mp (fun h₁ => h ⟨h₀,h₁⟩)
    obtain ⟨hb,hb'⟩ := h'
    push Not at hb'
    obtain ⟨i,hi⟩ := hb'
    exact ⟨i,l (false,i),Or.inl rfl,fun _ => hb,fun j hj c =>
      (hi j hj.symm false c).symm⟩
  · unfold paired at h₀
    push Not at h₀
    obtain ⟨⟨c,i⟩,hi⟩ := h₀
    refine ⟨i,l (c,i),by cases c <;> simp,?_,?_⟩
    · intro he
      cases c
      · exact (hi (true,i) (by simp) he).elim
      · exact (hi (false,i) (by simp) he.symm).elim
    · intro j hj d
      exact (hi (d,j) (by simp [Ne.symm hj])).symm

omit [Fintype V] in
private lemma walk_one_place (A : Finset (Ideal O)) (g : Row → ℝ) (hg : selMean A g = 0) (b : Bool)
    (x : V → Finset (Ideal O)) {s t v : V} (h : s = v ∨ t = v)
    (hc : s = t → b = true) :
    (selMean A fun B => g (Function.update x v B s) *
      g (Function.update x v B t) -
      (if b = true ∧ s = t then variance A g else 0)) = 0 := by
  by_cases hs : s = t
  · have hb := hc hs
    subst t
    have h' := h.elim id id
    subst s
    have hone := selMean_one A
    simp only [selMean,mul_one] at hone
    simp only [hb,and_self,ite_true,Function.update_self,selMean,mul_sub,sum_sub_distrib,
      ← sum_mul,hone,one_mul,variance,sq,sub_self]
  · rcases h with rfl|rfl
    · simp only [hs,and_false,ite_false,sub_zero,Function.update_self,
        Function.update_of_ne (Ne.symm hs)]
      have he : (∑ B ∈ A.powerset, selLaw A B * g B) = 0 :=
        hg
      rw [selMean]
      simp only [← mul_assoc, ← sum_mul,he,zero_mul]
    · simp only [hs,and_false,ite_false,sub_zero,Function.update_self,Function.update_of_ne hs]
      have he : (∑ B ∈ A.powerset, selLaw A B * g B) = 0 :=
        hg
      rw [selMean]
      simp only [mul_comm (g (x s)), ← mul_assoc, ← sum_mul,he,zero_mul]

theorem walk_irregular (A : Finset (Ideal O)) (g : Row → ℝ) (hg : selMean A g = 0) {b : Bool} {l : Slot n → V}
    (h : ¬regular b l) : selIndependent A (walk A g b l) = 0 := by
  obtain ⟨i,v,hi,hc,hv⟩ := walk_isolated h
  rw [selIndependent_update A v]
  let f (x : V → Finset (Ideal O)) (j : Fin n) :=
    g (x (l (false,j))) * g (x (l (true,j))) -
      (if b = true ∧ l (false,j) = l (true,j) then variance A g else 0)
  have h₁ (x : V → Finset (Ideal O)) (B : Finset (Ideal O)) :
      walk A g b l (Function.update x v B) =
      f (Function.update x v B) i * ∏ j ∈ univ.erase i, f x j := by
    unfold walk model
    apply Eq.trans (b := ∏ j, f (Function.update x v B) j)
    · simp only [f]
    rw [← mul_prod_erase _ (f (Function.update x v B)) (mem_univ i)]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    have hne := hv j (mem_erase.mp hj).1
    simp [f,Function.update_of_ne (hne false),Function.update_of_ne (hne true)]
  have h₂ (x : V → Finset (Ideal O)) :
      (selMean A fun B => walk A g b l (Function.update x v B)) = 0 := by
    have he : (∑ B ∈ A.powerset, selLaw A B * f (Function.update x v B) i) = 0 :=
      walk_one_place A g hg b x hi hc
    simp only [selMean,h₁,← mul_assoc,← sum_mul,he,zero_mul]
  exact sum_eq_zero fun x _ => mul_eq_zero_of_right _ (h₂ (fun v => (x v).val))

end
end Sixteen.Front.Sieve

end

section
-- WalkPay
/- Adapted from the walk estimates in SelbergWalk, based on
   @zhengjieji, Seven, Part023 (108bb05fa). Supports projection to arbitrary
   conductor cutoffs before forming moments. -/
open Finset CMGold Real NumberField
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front.Sieve
open Sixteen.WedgeWalk
noncomputable section

variable {V Ω : Type*} {A : Finset (Ideal O)} {T : Finset V} {d : Finset (V × Ideal O)}
  {S : Finset Ω} {w : Ω → ℝ} {H : Ω → V → Finset (Ideal O)}
  {D : ℕ} {α ε m : ℝ}
variable {g : Row → ℝ} {L : ℝ} [Fintype V] [DecidableEq V]

def walkFee (A : Row) (g : Row → ℝ) (L : ℝ) (n : ℕ) :=
  (L^64*L^64 + variance A g)^n *
    Real.exp ((2 * (4096:ℝ)^n)^(2*n) * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ))

theorem walk_transfer {n : ℕ} (hp : ∀ P ∈ A, Prime P) (hg : Centered A D L g)
    (b : Bool) (l : Slot n → V)
    (ha : PlaceApprox S w H (univ.image l) A ((D^2)^n) α ε) (hα : |α| ≤ 1)
    (hε : 0 ≤ ε) (hm : ∀ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ m) (hm₀ : 0 ≤ m) :
    |(∑ x ∈ S, w x * walk A g b l (H x))| ≤
      walkFee A g L n * (if regular b l then ε + 1 + m else ε + m) := by
  have h₁ : (univ.image l).card ≤ 2*n :=
    card_image_le.trans (by simp [Slot])
  have h₂ : 1 ≤ (4096:ℝ)^n := one_le_pow₀ (by norm_num)
  have hc := variance_nn hp g
  have h₃ : Real.exp ((2*(4096:ℝ)^n)^(univ.image l).card * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) ≤
      Real.exp ((2*(4096:ℝ)^n)^(2*n) * ∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (by norm_num) h₂) h₁) (sum_nonneg fun _ _ => by positivity))
  unfold walkFee
  rw [mul_right_comm]
  split
  · have h := (walk_poly hp hg.level hg.poly b l).transfer h₂ (by positivity)
      (ha.forget hα) (by norm_num) (by positivity) hp hm hm₀
    rw [zero_mul,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  · rename_i hl
    have h := (walk_poly hp hg.level hg.poly b l).transfer h₂ (by positivity) ha hα hε hp hm hm₀
    rw [walk_irregular A g hg.mean hl,mul_zero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))

end
end Sixteen.Front.Sieve

end

section
-- WalkRepresent
/- Adapted from the walk estimates in SelbergWalk, based on
   @zhengjieji, Seven, Part023 (108bb05fa). Supports projection to arbitrary
   conductor cutoffs before forming moments. -/
open Finset CMGold Real NumberField
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front.Sieve
open Sixteen.WedgeWalk
noncomputable section

variable {Ω V : Type*} {S : Finset Ω} {w : Ω → ℝ} {F : Ideal O → Type*}
    [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
    {a : Ω → ∀ P, F P} {y : V → ∀ P,F P} {J A : Finset (Ideal O)}
    {T : Finset V} {D E k n : ℕ} {ε : ℝ}
def placeX (J A : Finset (Ideal O)) (g : Row → ℝ) (a : Ω → ∀ P,F P) (y : V → ∀ P,F P)
    (x : Ω) (v : V) :=
  unitAvoids J a y x v * g (largeHits A a y x v)

def placeY (J A : Finset (Ideal O)) (g : Row → ℝ) (a : Ω → ∀ P,F P) (y : V → ∀ P,F P)
    (x : Ω) (v : V) :=
  unitAvoids J a y x v * variance A g


variable [DecidableEq V]

omit [∀ P,Fintype (F P)] [∀ P,Nonempty (F P)] in
theorem walk_places (J A : Finset (Ideal O)) (g : Row → ℝ)
    (a : Ω → ∀ P,F P) (y : V → ∀ P,F P) (x : Ω) (b : Bool) (l : Slot n → V) :
    model b (placeX J A g a y x) (placeY J A g a y x) l =
      avoids J (unitTargets (univ.image l) y) a x * walk A g b l (largeHits A a y x) := by
  by_cases h : ∀ P ∈ J, a x P ∉ unitTargets (univ.image l) y P
  · have hu (e : Slot n) : unitAvoids J a y x (l e) = 1 := by
      refine prod_eq_one fun P hP => ?_
      have hn : a x P ≠ y (l e) P := fun he =>
        h P hP (mem_image.mpr ⟨l e,mem_image_of_mem _ (mem_univ _),he.symm⟩)
      simp [hn]
    have hv : avoids J (unitTargets (univ.image l) y) a x = 1 :=
      prod_eq_one fun P hP => by simp [h P hP]
    simp only [hv,one_mul,walk,model,placeX,placeY,hu]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : b = true ∧ l (false,i) = l (true,i)
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
  · push Not at h
    obtain ⟨P,hP,h⟩ := h
    have hv : avoids J (unitTargets (univ.image l) y) a x = 0 :=
      prod_eq_zero hP (by simp [h])
    obtain ⟨v,hv',he⟩ := mem_image.mp h
    obtain ⟨⟨c,j⟩,_,rfl⟩ := mem_image.mp hv'
    have hu : unitAvoids J a y x (l (c,j)) = 0 :=
      prod_eq_zero hP (by simp [he.symm])
    rw [hv,zero_mul]
    refine prod_eq_zero (mem_univ j) ?_
    cases c
    · simp [placeX,placeY,hu]
    · by_cases h : l (false,j) = l (true,j)
      · simp [placeX,placeY,hu,h]
      · simp [placeX,hu,h]

end
end Sixteen.Front.Sieve

end

section
-- WalkTruth
/- Adapted from the walk estimates in SelbergWalk, based on
   @zhengjieji, Seven, Part023 (108bb05fa). Supports projection to arbitrary
   conductor cutoffs before forming moments. -/
open Finset CMGold Real NumberField
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front.Sieve
open Sixteen.WedgeWalk
noncomputable section

open Seven
variable {Ω V : Type*} {S : Finset Ω} {w : Ω → ℝ} {F : Ideal O → Type*}
    [∀ P, Fintype (F P)] [∀ P, Nonempty (F P)]
    {a : Ω → ∀ P, F P} {y : V → ∀ P,F P} {J A : Finset (Ideal O)}
    {T : Finset V} {D E k n : ℕ} {ε : ℝ}
variable {g : Row → ℝ} {L m : ℝ}

def walkPower (n : ℕ) : ℕ := 129*n + 2*(2*4096^n)^(2*n)

omit [∀ P,Fintype (F P)] [∀ P,Nonempty (F P)] in
lemma y_bound (hp : ∀ P ∈ A, Prime P)
    (hg : Centered A D L g)
    (x : Ω) (v : V) : |placeY J A g a y x v| ≤ L^67 := by
  have h : |unitAvoids J a y x v| ≤ 1 := by
    unfold unitAvoids
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => by split <;> norm_num
  have hn := variance_nn hp g
  rw [placeY,abs_mul,abs_of_nonneg hn]
  exact (mul_le_of_le_one_left hn h).trans hg.price

lemma walk_cost (hs : SelScale L) (hA : ∀ P ∈ A, (Ideal.absNorm P:ℝ) ≤ Real.exp L) (hp : ∀ P ∈ A, Prime P)
    (hg : Centered A D L g)
    (n : ℕ) : walkFee A g L n ≤ L^walkPower n := by
  have h₁ := (hs.2 A hp hA).1
  have h₂ : 0 < L := by linarith [hs.1]
  have h₃ := variance_nn hp g
  rw [walkFee,walkPower,pow_add,pow_mul L 129 n]
  apply mul_le_mul (pow_le_pow_left₀ (by positivity) (hg.total ⟨hp,hA,hs⟩) n) _
    (Real.exp_pos _).le (by positivity)
  rw [← Real.exp_log h₂, ← Real.exp_nat_mul,Real.exp_le_exp]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity :
    0 ≤ (2*(4096:ℝ)^n)^(2*n))).trans_eq (by ring)
variable [DecidableEq V] [Fintype V]

/-- Moments of the true residue model. Only the level, the number of
small-prime intersections, and the two displayed relative errors enter. -/
theorem walk_models (hs : SelScale L)
    (hp : ∀ P ∈ A, Prime P) (hA : ∀ P ∈ A, (Ideal.absNorm P:ℝ) ≤ Real.exp L)
    (hp' : ∀ P ∈ J, Prime P) (hJ : ∀ P ∈ J, (Ideal.absNorm P:ℝ) ≤ Real.exp L)
    (hd : Disjoint A J) (hg : Centered A D L g)
    (hF : ∀ P ∈ A ∪ J, Fintype.card (F P) = Ideal.absNorm P)
    (hy : ∀ P ∈ A, Function.Injective (fun v => y v P))
    (hw : ∀ x ∈ S, 0 ≤ w x) (hε : 0 ≤ ε)
    (hm : ∀ P ∈ A, 1/(Ideal.absNorm P:ℝ) ≤ m) (hm₀ : 0 ≤ m)
    (h : ∀ t ⊆ A, (∏ P ∈ t,Ideal.absNorm P) ≤ (D^2)^n →
      ∀ d ⊆ J, d.card ≤ k → CRTApprox S w F a (t ∪ d) ε)
    (b : Bool) (l : Slot n → V) :
    models b S w (placeX J A g a y) (placeY J A g a y) l ≤
      L^walkPower n * (selWalkGap L n k ε m + if regular b l then 1 else 0) := by
  let T := univ.image l
  have hT : T.card ≤ 2*n := card_image_le.trans (by simp [Slot])
  have h₁ := placeApprox_of_CRT hp hd (fun P hP => hF P (mem_union_left _ hP))
    (T := T) (fun P hP => (hy P hP).injOn) hw hε h
  have ha := noHitMass_bounds (unitTargets T y) J
  have ha' := noHitCost_nonneg (unitTargets T y) J k hε
  have h₂ := walk_transfer hp hg b l h₁ (by rw [abs_of_nonneg ha.1]; exact ha.2)
    ha' hm hm₀
  rw [models]
  simp only [walk_places,← mul_assoc]
  apply (le_abs_self _).trans (h₂.trans _)
  have h₃ := hs.nohit hp' hJ (fun P hP => hF P (mem_union_right _ hP)) hε T hT y k
  have h₄ : 0 < L := by linarith [hs.1]
  apply mul_le_mul (walk_cost hs hA hp hg n) _ _ (by positivity)
  · unfold selWalkGap T at *
    split <;> linarith
  · unfold T at ha'
    split <;> positivity

end
end Sixteen.Front.Sieve

end

section
-- SpectralRow
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℂ}
  {s k l : ℕ} {r t x y d : ℝ}

/- A localized spectral measure of a Hermitian matrix at one row of H.
   Its total mass is the leverage of that row for a projection H. -/
def localPower (H A : Matrix V V ℂ) (k : ℕ) (v : V) : ℝ :=
  ((H*A^k*Hᴴ) v v).re

def breadth (H : Matrix V V ℂ) (v : V) : ℝ := ((H*Hᴴ) v v).re

def stripe (H : Matrix V V ℂ) (ha : A.IsHermitian) (v i : V) : ℝ :=
  ‖(H*(ha.eigenvectorUnitary : Matrix V V ℂ)) v i‖^2

lemma stripe_nn (H : Matrix V V ℂ) (ha : A.IsHermitian) (v i : V) :
    0 ≤ stripe H ha v i := sq_nonneg _

lemma spectral_formula (H : Matrix V V ℂ) (ha : A.IsHermitian)
    (k : ℕ) (v : V) :
    (H*A^k*Hᴴ) v v = ↑(∑ i, stripe H ha v i * ha.eigenvalues i ^ k) := by
  let U := (ha.eigenvectorUnitary : Matrix V V ℂ)
  have he : A^k = U * diagonal (fun i => (ha.eigenvalues i : ℂ)^k) * Uᴴ := by
    conv_lhs => rw [ha.spectral_theorem,← map_pow,Unitary.conjStarAlgAut_apply,
      Matrix.diagonal_pow]
    rfl
  rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc (H*U*diagonal _),← Matrix.conjTranspose_mul,
    Matrix.mul_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Complex.ofReal_mul,
    Complex.ofReal_pow,stripe,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  simp only [U,starRingEnd_apply,star_trivial]
  ring

lemma row_moment (H : Matrix V V ℂ) (ha : A.IsHermitian)
    (k : ℕ) (v : V) : localPower H A k v = ∑ i, stripe H ha v i * ha.eigenvalues i ^ k := by
  rw [localPower,spectral_formula H ha,Complex.ofReal_re]

lemma stripe_sum (H : Matrix V V ℂ) (ha : A.IsHermitian) (v : V) :
    ∑ i, stripe H ha v i = breadth H v := by
  simpa [localPower,breadth] using (row_moment H ha 0 v).symm

lemma breadth_nn (H : Matrix V V ℂ) (v : V) : 0 ≤ breadth H v := by
  rw [← stripe_sum H (Matrix.isHermitian_one : (1 : Matrix V V ℂ).IsHermitian)]
  exact sum_nonneg fun _ _ => stripe_nn _ _ _ _

lemma row_even_nn (H : Matrix V V ℂ) (ha : A.IsHermitian)
    (s : ℕ) (v : V) : 0 ≤ localPower H A (2*s) v := by
  rw [row_moment H ha]
  refine sum_nonneg fun _ _ => mul_nonneg (stripe_nn _ _ _ _) ?_
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

end
end Sixteen.Front.Project

end

section
-- MixedLine
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℂ}
  {s k l : ℕ} {r t x y d : ℝ}

lemma doubled (x : ℝ) (s : ℕ) : |x|^(2*s) = x^(2*s) := by
  rw [pow_mul,pow_mul,sq_abs]

lemma triangle_power (hu : 0 ≤ t) (hv : 0 ≤ x) (s : ℕ) :
    t*x^s ≤ t^(s+1) + x^(s+1) := by
  rcases le_total t x with h|h
  · exact (mul_le_mul_of_nonneg_right h (pow_nonneg hv _)).trans
      ((pow_succ' x s).symm.le.trans (le_add_of_nonneg_left (by positivity)))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv h s) hu).trans
    ((pow_succ' t s).symm.le.trans (le_add_of_nonneg_right (by positivity)))

lemma two_power (hu : 0 ≤ t) (x y : ℝ) (he : k+l = 2*s) :
    t*x^k*y^l ≤ t^(s+1) + x^(2*(s+1)) + y^(2*(s+1)) := by
  let z := max |x| |y|
  have hz : 0 ≤ z := (abs_nonneg _).trans (le_max_left _ _)
  have h₁ : t*x^k*y^l ≤ t*(z^2)^s := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hu,← pow_mul,← he,pow_add,← mul_assoc,
      abs_pow,abs_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (le_max_left _ _) _) hu) (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _)
      (by positivity) (by positivity)
  refine (h₁.trans (triangle_power hu (sq_nonneg _) _)).trans ?_
  rw [← pow_mul,add_assoc,← doubled x,← doubled y]
  rcases le_total |x| |y| with h|h
  · rw [show z = |y| from max_eq_right h]
    exact add_le_add_right (le_add_of_nonneg_left (by positivity)) _
  rw [show z = |x| from max_eq_left h]
  exact add_le_add_right (le_add_of_nonneg_right (by positivity)) _

lemma line_price (H : Matrix V V ℂ) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hu : 0 ≤ t) (he : k+l = 2*s) (v : V) :
    t * localPower H A k v * localPower H B l v ≤
      t^(s+1)*breadth H v^2 + breadth H v *
        (localPower H A (2*(s+1)) v + localPower H B (2*(s+1)) v) := by
  have hh : ∀ i j, (stripe H ha v i * stripe H hb v j) *
      (t * ha.eigenvalues i ^ k * hb.eigenvalues j ^ l) ≤
      (stripe H ha v i * stripe H hb v j) *
      (t^(s+1)+ha.eigenvalues i^(2*(s+1))+hb.eigenvalues j^(2*(s+1))) := by
    intro i j
    exact mul_le_mul_of_nonneg_left (two_power hu _ _ he)
      (mul_nonneg (stripe_nn _ _ _ _) (stripe_nn _ _ _ _))
  have ht := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => hh i j))
  simp_rw [show ∀ (a b x y : ℝ), (a*b)*(t*x*y) = t*(a*x)*(b*y) from
    fun a b x y => by ring,
    show ∀ (a b x y z : ℝ), (a*b)*(x+y+z) = a*x*b+(a*y)*b+a*(b*z) from
      fun a b x y z => by ring,
    sum_add_distrib,← mul_sum,← sum_mul,stripe_sum] at ht
  rw [row_moment H ha,row_moment H hb,row_moment H ha,row_moment H hb]
  rw [← mul_sum] at ht
  linarith only [ht]

end
end Sixteen.Front.Project

end

section
-- OneEntry
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.WedgeWalk
variable {V : Type*} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℂ}
  {s k l : ℕ} {r t x y d : ℝ}
variable {f g : V → ℝ}

def pinch (H : Matrix V V ℂ) (f : V → ℝ) := Hᴴ * diagX f * H

lemma pinch_hermitian (H : Matrix V V ℂ) (f : V → ℝ) : (pinch H f).IsHermitian := by
  rw [IsHermitian,pinch,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,diagX_star,Matrix.mul_assoc]

lemma pinch_sub (H : Matrix V V ℂ) (f g : V → ℝ) :
    pinch H f - pinch H g = pinch H (f-g) := by
  rw [pinch,pinch,pinch,← Matrix.sub_mul,← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases he : i = j
  · subst j; simp [diagX]
  simp [diagX,he]

lemma local_cast (H : Matrix V V ℂ) (ha : A.IsHermitian) (n : ℕ) (v : V) :
    (H*A^n*Hᴴ) v v = ↑(localPower H A n v) := by
  rw [row_moment H ha,spectral_formula H ha]

lemma one_update (H : Matrix V V ℂ) (v : V)
    (ha : A = pinch H f) (hb : B = pinch H g) (h : ∀ i, i ≠ v → f i = g i) (k l : ℕ) :
    (H * (A^k*(A-B)*B^l) * Hᴴ) v v =
      ↑(localPower H A k v * (f v-g v) * localPower H B l v) := by
  have hs : H * (A^k*(A-B)*B^l) * Hᴴ =
      (H*A^k*Hᴴ) * diagX (f-g) * (H*B^l*Hᴴ) := by
    rw [show A-B = pinch H (f-g) by rw [ha,hb,pinch_sub]]
    simp only [pinch,Matrix.mul_assoc]
  have ha' : A.IsHermitian := ha ▸ pinch_hermitian H f
  have hb' : B.IsHermitian := hb ▸ pinch_hermitian H g
  rw [hs,Matrix.mul_apply,sum_eq_single_of_mem v (mem_univ _)]
  · rw [diagX,Matrix.mul_diagonal,Pi.sub_apply,local_cast H ha',local_cast H hb',
      Complex.ofReal_mul,Complex.ofReal_mul]
  intro j _ hj
  rw [diagX,Matrix.mul_diagonal,Pi.sub_apply,h j hj,sub_self,Complex.ofReal_zero,
    mul_zero,zero_mul]

lemma diff_power (A B : Matrix V V ℂ) (n : ℕ) :
    A^n-B^n = ∑ i ∈ range n, A^i*(A-B)*B^(n-1-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',pow_succ',pow_succ' B,
      show A*A^n-B*B^n = A*(A^n-B^n)+(A-B)*B^n by noncomm_ring,
      ih,Finset.mul_sum]
    simp only [pow_zero,one_mul,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
    refine congrArg (· + (A-B)*B^n) (sum_congr rfl fun i hi => ?_)
    rw [pow_succ',Matrix.mul_assoc,Matrix.mul_assoc]
    have hh : n-(i+1) = n-1-i := by omega
    rw [hh,Matrix.mul_assoc A (A^i)]

theorem local_difference (H : Matrix V V ℂ) (v : V)
    (ha : A = pinch H f) (hb : B = pinch H g) (h : ∀ i, i ≠ v → f i = g i) (n : ℕ) :
    localPower H A n v - localPower H B n v =
      ∑ i ∈ range n, localPower H A i v * (f v-g v) * localPower H B (n-1-i) v := by
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_sub,← local_cast H (show A.IsHermitian by rw [ha]; exact pinch_hermitian _ _),
    ← local_cast H (show B.IsHermitian by rw [hb]; exact pinch_hermitian _ _),
    ← Matrix.sub_apply,← Matrix.sub_mul,← Matrix.mul_sub,diff_power,Finset.mul_sum,
    Finset.sum_mul,Matrix.sum_apply,Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => one_update H v ha hb h _ _

end
end Sixteen.Front.Project

end

section
-- Replacement
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℂ}
  {s k l : ℕ} {r t x y d : ℝ}
variable {f g : V → ℝ}

def penalty (s : ℕ) (r : ℝ) := (2*((2*s+1:ℕ):ℝ)*r)^(s+1)*r

lemma step_bound (H : Matrix V V ℂ) (v : V) (ha : A.IsHermitian)
    (hb : B.IsHermitian) (hr : 0 < r) (hm : breadth H v ≤ r) (d : ℝ)
    (he : k+l = 2*s) :
    (2*((2*s+1:ℕ):ℝ)) * (d*(localPower H A k v * d * localPower H B l v)) ≤
      penalty s r * d^(2*(s+1)) +
        (localPower H A (2*(s+1)) v + localPower H B (2*(s+1)) v) := by
  let u := 2*((2*s+1:ℕ):ℝ)*r
  have hu : 0 ≤ u := by unfold u; positivity
  have hh := line_price H ha hb (mul_nonneg hu (sq_nonneg d)) he v
  have hj := (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (breadth_nn H v) hm 2)
      (show 0 ≤ (u*d^2)^(s+1) by positivity))
    (mul_le_mul_of_nonneg_right hm (add_nonneg (row_even_nn H ha (s+1) v)
      (row_even_nn H hb (s+1) v))))
  have hk := hh.trans hj
  rw [mul_pow (u) (d^2),← pow_mul] at hk
  apply le_of_mul_le_mul_left _ hr
  change _ ≤ r*(u^(s+1)*r*d^(2*(s+1))+_)
  refine le_trans (le_of_eq ?_) (hk.trans_eq ?_)
  · unfold u; ring
  ring

theorem replace_bound (H : Matrix V V ℂ) (v : V) (hr : 0 < r)
    (hm : breadth H v ≤ r) (h : ∀ i, i ≠ v → f i = g i) (s : ℕ) :
    2*((f v-g v)*(localPower H (pinch H f) (2*s+1) v -
        localPower H (pinch H g) (2*s+1) v)) ≤
      penalty s r * (f v-g v)^(2*(s+1)) +
        (localPower H (pinch H f) (2*(s+1)) v + localPower H (pinch H g) (2*(s+1)) v) := by
  rw [local_difference H v rfl rfl h]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (2*s+1:ℕ))
  rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum]
  have hh (i : ℕ) (hi : i ∈ range (2*s+1)) :=
    step_bound H v (pinch_hermitian H f) (pinch_hermitian H g) hr hm
      (f v-g v) (k:=i) (l:=2*s+1-1-i) (s:=s) (by have := mem_range.mp hi; omega)
  have ht := sum_le_sum hh
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm 2 ((2*s+1:ℕ):ℝ)] at ht
  exact ht

end
end Sixteen.Front.Project

end

section
-- TraceLines
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sixteen.WedgeWalk
variable {V : Type*} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℂ}
  {s k l : ℕ} {r t x y d : ℝ}

def pulse (H : Matrix V V ℂ) (f : V → ℝ) (n : ℕ) :=
  (trace ((pinch H f)^n)).re

lemma pulse_terms (H : Matrix V V ℂ) (f : V → ℝ) (n : ℕ) :
    pulse H f (n+1) = ∑ v, f v * localPower H (pinch H f) n v := by
  have he : (pinch H f)^(n+1) = Hᴴ * (diagX f * H * (pinch H f)^n) := by
    rw [pow_succ']
    simp only [pinch,Matrix.mul_assoc]
  rw [pulse,he,trace_mul_comm,Matrix.mul_assoc,Matrix.mul_assoc,
    trace,Complex.re_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [diag_apply,diagX,Matrix.diagonal_mul,Complex.re_ofReal_mul]
  simp only [localPower,pinch,Matrix.mul_assoc]

structure Compression (H : Matrix V V ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  small : ∀ v, breadth H v ≤ r
  same : Hᴴ * H = H
  idem : H * H = H

lemma Compression.apply (hp : Compression H r) (f : V → ℝ) (n : ℕ) :
    H * pinch H f ^ (n+1) = pinch H f ^ (n+1) := by
  have h : Hᴴ = H := by
    have hs := congrArg Matrix.conjTranspose hp.same
    rw [conjTranspose_mul,conjTranspose_conjTranspose,hp.same] at hs
    exact hs.symm
  rw [pow_succ',← Matrix.mul_assoc]
  have ht : H * pinch H f = pinch H f := by
    rw [pinch,h,← Matrix.mul_assoc,← Matrix.mul_assoc,hp.idem]
  rw [ht]

lemma Compression.total (hp : Compression H r) (f : V → ℝ) (n : ℕ) :
    ∑ v, localPower H (pinch H f) (n+1) v = pulse H f (n+1) := by
  have hh : (trace (H * pinch H f ^ (n+1) * Hᴴ)).re =
      ∑ v, localPower H (pinch H f) (n+1) v := by rw [trace,Complex.re_sum]; rfl
  rw [← hh,trace_mul_comm,← Matrix.mul_assoc,hp.same,hp.apply]
  rfl

lemma pulse_nn [Nonempty V] (H : Matrix V V ℂ) (f : V → ℝ) (s : ℕ) :
    0 ≤ pulse H f (2*s) :=
  (by positivity : 0 ≤ ‖pinch H f‖^(2*s)).trans (trace_even (pinch_hermitian H f) s)

end
end Sixteen.Front.Project

end

section
-- Decouple
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {H A B : Matrix V V ℂ}
  {s k l : ℕ} {r t x y d : ℝ}
variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → V → ℝ}

def avg (μ f : Ω → ℝ) : ℝ := ∑ x, μ x * f x

lemma avg_mono (hm : ∀ x, 0 ≤ μ x) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    avg μ f ≤ avg μ g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hm x)

lemma avg_add (μ f g : Ω → ℝ) :
    avg μ (fun x => f x + g x) = avg μ f + avg μ g := by simp [avg,mul_add,sum_add_distrib]

lemma avg_sub (μ f g : Ω → ℝ) :
    avg μ (fun x => f x - g x) = avg μ f - avg μ g := by simp [avg,mul_sub,sum_sub_distrib]

lemma avg_factor (μ : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    avg μ (fun x => c * f x) = c * avg μ f := by
  unfold avg
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma avg_sums {ι : Type*} (μ : Ω → ℝ) (t : Finset ι) (f : ι → Ω → ℝ) :
    (∑ i ∈ t, avg μ (f i)) = avg μ (fun x => ∑ i ∈ t, f i x) := by
  simp only [avg,Finset.mul_sum]
  rw [sum_comm]

lemma avg_swap {e : Ω → Ω} (he : Function.Involutive e) (hp : ∀ x, μ (e x) = μ x)
    (f : Ω → ℝ) : avg μ (fun x => f (e x)) = avg μ f := by
  simpa only [Function.Involutive.coe_toPerm,hp,avg] using
    Equiv.sum_comp he.toPerm (fun x => μ x*f x)

structure Mirror (μ : Ω → ℝ) (X : Ω → V → ℝ) (v : V) (e : Ω → Ω) : Prop where
  twice : Function.Involutive e
  law : ∀ x, μ (e x) = μ x
  rest : ∀ x j, j ≠ v → X x j = X (e x) j
  fresh : ∀ f : (V → ℝ) → ℝ, avg μ (fun x => X (e x) v * f (X x)) = 0

variable {v : V} {e : Ω → Ω}

theorem Mirror.cancel (h : Mirror μ X v e) (g : (V → ℝ) → ℝ) :
    avg μ (fun x => 2*((X x v-X (e x) v)*(g (X x)-g (X (e x))))) =
      4*avg μ (fun x => X x v*g (X x)) := by
  have h₁ := avg_swap h.twice h.law (fun x => X x v*g (X x))
  have h₂ := avg_swap h.twice h.law (fun x => X (e x) v*g (X x))
  simp only [h.twice _] at h₂
  rw [avg_factor]
  simp only [sub_mul,mul_sub,avg_sub]
  linarith only [h₁,h₂,h.fresh g]

end
end Sixteen.Front.Project

end
