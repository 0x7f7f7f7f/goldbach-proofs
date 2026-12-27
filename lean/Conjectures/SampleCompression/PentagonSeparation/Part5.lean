import Conjectures.SampleCompression.PentagonSeparation.Part4
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

-- Sample compression project, local proof sources, adapted for v4.36.

-- SampleCompressionProbeCompression
namespace SampleCompression.SeedResearch.Probe
open scoped Classical
open SampleCompression.SideInformation
variable {I X : Type} {q r d : ℕ} {H : Set (X → Bool)}
variable {E : X → Finset I} {g : (I → Fin q) → X → Bool}
variable {G : I → Set (X → Bool)} {D : I → Sample X → X → Bool}

noncomputable def slots (E : X → Finset I) (K : Finset X) (i : I) : Sample X :=
  (K.filter (fun x => i ∈ E x)).product Finset.univ

noncomputable def keys (E : X → Finset I) (r : ℕ) (K : Finset X) (i : I) :=
  (slots E K i).powerset.filter (fun T => T.card ≤ r)

lemma key_spec {K : Finset X} {i : I} {T : Sample X} :
    T ∈ keys E r K i ↔ T ⊆ slots E K i ∧ T.card ≤ r := by simp [keys]

noncomputable def trim (F : Set (X → Bool)) (L : Finset (X → Bool)) : Finset (X → Bool) :=
  if hf : ∃ B : Finset (X → Bool), (∀ f, f ∈ F ↔ f ∈ B) ∧ B.card ≤ L.card then
    Classical.choose hf else L

lemma trim_le (F : Set (X → Bool)) (L : Finset (X → Bool)) : (trim F L).card ≤ L.card := by
  unfold trim
  split
  · rename_i h
    exact (Classical.choose_spec h).2
  exact le_rfl

lemma trim_size {F : Set (X → Bool)} {B : Finset (X → Bool)} (h : ∀ f ∈ F, f ∈ B)
    (L : Finset (X → Bool)) : (trim F L).card ≤ B.card := by
  by_cases le : L.card ≤ B.card
  · exact (trim_le F L).trans le

  have hs : ∃ A : Finset (X → Bool), (∀ f, f ∈ F ↔ f ∈ A) ∧ A.card ≤ L.card := by
    refine ⟨B.filter (fun f => f ∈ F),?_,(Finset.card_filter_le _ _).trans (le_of_not_ge le)⟩
    intro f
    exact ⟨fun hf => Finset.mem_filter.mpr ⟨h f hf,hf⟩,fun hf => (Finset.mem_filter.mp hf).2⟩
  rw [trim,dite_eq_left hs]
  exact Finset.card_le_card (fun f hf => h f (((Classical.choose_spec hs).1 f).mpr hf))

lemma trim_use {F : Set (X → Bool)} {L : Finset (X → Bool)}
    {f u : X → Bool} (hf : f ∈ F) (hu : u ∈ L) :
    f ∈ trim F L ∨ u ∈ trim F L := by
  unfold trim
  split
  · rename_i h
    exact Or.inl (((Classical.choose_spec h).1 f).mp hf)
  exact Or.inr hu

noncomputable def choices (G : I → Set (X → Bool)) (D : I → Sample X → X → Bool)
    (E : X → Finset I) (r : ℕ) (K : Finset X) (i : I) :=
  trim (G i) ((keys E r K i).image (D i))

def Small (G : I → Set (X → Bool)) (q r : ℕ) : Prop :=
  ∀ i, ∃ B : Finset (X → Bool), (∀ f ∈ G i, f ∈ B) ∧ B.card ≤ (q+2)^r

lemma choices_le (K : Finset X) (i : I) :
    (choices G D E r K i).card ≤ (keys E r K i).card :=
  (trim_le _ _).trans Finset.card_image_le

lemma choices_affordable (K : Finset X) :
    Affordable E K r (fun i => (choices G D E r K i).card) := by
  intro i m hm
  exact small_rate (fun _ h => key_spec.mp h)
    (by simp [slots,degree,Finset.card_product]) (choices_le K i) hm

lemma choices_capped (K : Finset X) (hq : 2 ≤ q) (hs : Small G q r) :
    Capped q r (fun i => (choices G D E r K i).card) := by
  intro i
  obtain ⟨B,hB,hc⟩ := hs i
  apply Nat.clog_le_of_le_pow
  apply (trim_size hB _).trans
  apply hc.trans
  have h : q+2 ≤ 2^(2*width q) := by
    rw [mul_comm,pow_mul]
    exact (show q+2 ≤ q^2 by nlinarith).trans (Nat.pow_le_pow_left (width_le q) 2)
  apply (Nat.pow_le_pow_left h r).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by rw [add_mul,one_mul]; omega)

variable [Fintype I]

lemma list_by_bits {b : ℕ} {K : Finset X}
    (bound : ∑ i ∈ K.biUnion E, Nat.clog 2 (choices G D E r K i).card ≤ b) :
    (Fintype.piFinset (choices G D E r K)).card ≤ 2^b := by
  let a (i) := (choices G D E r K i).card
  let U := K.biUnion E
  have he : ∑ i, Nat.clog 2 (a i) = ∑ i ∈ U, Nat.clog 2 (a i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ U)
    intro i _ hi
    have empty : K.filter (fun x => i ∈ E x) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact hi (Finset.mem_biUnion.mpr ⟨x,Finset.mem_filter.mp hx⟩)
    have ha : a i ≤ 1 := by
      apply (choices_le K i).trans
      unfold keys
      apply (Finset.card_filter_le _ _).trans
      simp [slots,empty]
    exact Nat.eq_zero_of_le_zero (Nat.clog_le_of_le_pow (by simpa using ha))
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ i, 2^(Nat.clog 2 (a i)) := Finset.prod_le_prod
      (fun i _ => Nat.le_pow_clog (by decide) (a i))
    _ = 2^(∑ i, Nat.clog 2 (a i)) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := by
      rw [he]
      apply Nat.pow_le_pow_right (by decide)
      exact bound

lemma list_count (hd : VCAtMost H d) (hr : Rich E g) (hq : 2 ≤ q)
    (hg : ∀ v, g v ∈ H) (hs : ∀ x, q < (E x).card → Small G q r)
    (K : Finset X) (hk : K.card ≤ r*d) (hp : 0 < r) :
    (Fintype.piFinset (choices G D E r K)).card ≤ 2^(36*(r*d)) := by
  let a (i) := (choices G D E r K i).card
  let U := K.biUnion E
  have hu : ∀ i ∈ U, ∃ x ∈ K, i ∈ E x := fun _ hi => Finset.mem_biUnion.mp hi
  have lim := budget hd hr hq hg a (choices_affordable K)
    (fun x _ hx => choices_capped K hq (hs x hx)) U hu
  apply list_by_bits
  apply lim.trans
  have h := Nat.mul_le_mul_right d hp
  nlinarith

noncomputable def combine (E : X → Finset I) (gate : X → (I → Bool) → Bool)
    (f : I → X → Bool) (x : X) : Bool :=
  gate x (fun i => if i ∈ E x then f i x else false)

def Model (E : X → Finset I) (gate : X → (I → Bool) → Bool)
    (G : I → Set (X → Bool)) : Set (X → Bool) :=
  {h | ∃ f, (∀ i, f i ∈ G i) ∧ h = combine E gate f}

variable {gate : X → (I → Bool) → Bool}

theorem select_by_count (boundU : ∀ V : Finset X, (V.biUnion E).card ≤ d)
    (localCode : ∀ i S, Realizable (G i) S →
      ∃ T ⊆ S, T.card ≤ r ∧ Fits (D i T) S)
    {S : Sample X} (hS : Realizable (Model E gate G) S) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r*d ∧
      ∃ f ∈ Fintype.piFinset (choices G D E r (K.image Prod.fst)), Fits (combine E gate f) S := by
  obtain ⟨_,⟨f,hf,rfl⟩,fit⟩ := hS
  let V := S.image Prod.fst
  let U := V.biUnion E
  have bound : U.card ≤ d := boundU V
  let L (i : I) := (V.filter fun x => i ∈ E x).image (fun x => (x,f i x))
  have real (i : I) : Realizable (G i) (L i) := by
    refine ⟨f i,hf i,?_⟩
    intro x b hx
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hx
    have hh := Prod.mk.inj he
    exact (congrArg (f i) hh.1.symm).trans hh.2
  choose T sub hc ht using fun i => localCode i _ (real i)
  let draw (p : X × Bool) := (p.1,combine E gate f p.1)
  let K := U.biUnion fun i => (T i).image draw
  have loc (i) (p) (hp : p ∈ T i) : p.1 ∈ V ∧ i ∈ E p.1 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (sub i hp)
    exact Finset.mem_filter.mp hx
  have hk (i) (p) (hp : p ∈ T i) : draw p ∈ K :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_biUnion.mpr ⟨p.1,loc i p hp⟩,
      Finset.mem_image_of_mem draw hp⟩
  have ks : K ⊆ S := by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨x,b⟩,hx,he⟩ := Finset.mem_image.mp (loc i z hz).1
    change x = z.1 at he
    change (z.1,combine E gate f z.1) ∈ S
    rwa [← he,fit x b hx]
  have ck : K.card ≤ r*d := by
    rw [mul_comm]
    exact (Finset.card_biUnion_le_card_mul U (fun i => (T i).image draw) r
      (fun i _ => Finset.card_image_le.trans (hc i))).trans (Nat.mul_le_mul_right _ bound)
  have cand (i) : ∃ u ∈ choices G D E r (K.image Prod.fst) i, Fits u (L i) := by
    have avail : T i ∈ keys E r (K.image Prod.fst) i := by
      refine key_spec.mpr ⟨?_,hc i⟩
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨draw p,hk i p hp,rfl⟩,(loc i p hp).2⟩,Finset.mem_univ _⟩
    rcases trim_use (hf i) (Finset.mem_image_of_mem (D i) avail) with h|h
    · exact ⟨f i,h,by
        intro x b hx
        obtain ⟨y,_,he⟩ := Finset.mem_image.mp hx
        have hh := Prod.mk.inj he
        exact (congrArg (f i) hh.1.symm).trans hh.2⟩
    exact ⟨D i (T i),h,ht i⟩
  choose u hu hw using cand
  refine ⟨K,ks,ck,u,Fintype.mem_piFinset.mpr hu,?_⟩
  intro x b hx
  apply Eq.trans _ (fit x b hx)
  apply congrArg (gate x)
  funext i
  by_cases hi : i ∈ E x
  · simp only [ite_eq_left hi]
    exact hw i x _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(x,b),hx,rfl⟩,hi⟩,rfl⟩)
  simp only [ite_eq_right hi]

theorem select_keys (hd : VCAtMost H d) (hr : Rich E g) (hq : 2 ≤ q)
    (hg : ∀ v, g v ∈ H)
    (localCode : ∀ i S, Realizable (G i) S →
      ∃ T ⊆ S, T.card ≤ r ∧ Fits (D i T) S)
    {S : Sample X} (hS : Realizable (Model E gate G) S) :
    ∃ K : Sample X, K ⊆ S ∧ K.card ≤ r*d ∧
      ∃ f ∈ Fintype.piFinset (choices G D E r (K.image Prod.fst)), Fits (combine E gate f) S := by
  refine select_by_count (d := d) ?_ localCode hS
  intro V
  obtain ⟨W,hw,hc⟩ := all_coords hr hq (V.biUnion E) (fun i hi => by
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hi
    exact ⟨x,hx⟩)
  rw [← hc]
  exact hw.bound hg hd

theorem side_by_count {b : ℕ} (boundU : ∀ V : Finset X, (V.biUnion E).card ≤ d)
    (count : ∀ (D : I → Sample X → X → Bool) (K : Finset X), K.card ≤ r*d →
      (Fintype.piFinset (choices G D E r K)).card ≤ 2^b)
    (hl : ∀ i, Compressible (G i) r) (gate : X → (I → Bool) → Bool) :
    SideCompressible (Model E gate G) (r*d) b := by
  choose enc D good using hl
  let L (K : Sample X) := Fintype.piFinset (choices G D E r (K.image Prod.fst))
  let M := 2^b
  have size (K : Sample X) (hk : K.card ≤ r*d) : (L K).card ≤ M :=
    count D _ (Finset.card_image_le.trans hk)
  let rank (K : Sample X) (hk : K.card ≤ r*d) : ↥(L K) ↪ Fin M :=
    (Fintype.equivFin _).toEmbedding.trans
      (Fin.castLEEmb (by rw [Fintype.card_coe]; exact size K hk))
  let which (p : Sample X × Fin M) (f : ↥(L p.1)) :=
    ∃ hk : p.1.card ≤ r*d, rank p.1 hk f = p.2
  let out (p : Sample X × Fin M) :=
    if h : ∃ f, which p f then combine E gate (Classical.choose h).val else fun _ => false
  have pick (S) (hs : Realizable (Model E gate G) S) :
      ∃ p : Sample X × Fin M, p.1 ⊆ S ∧ p.1.card ≤ r*d ∧ Fits (out p) S := by
    obtain ⟨K,hk,hc,f,hf,hfit⟩ := select_by_count (D := D) boundU
      (fun i T ht => ⟨enc i T,good i T ht⟩) hs
    let u : ↥(L K) := ⟨f,hf⟩
    let p := (K,rank K hc u)
    have hit : ∃ w, which p w := ⟨u,hc,rfl⟩
    obtain ⟨hk',he⟩ := Classical.choose_spec hit
    have eq : Classical.choose hit = u := (rank K hc).injective he
    refine ⟨p,hk,hc,?_⟩
    unfold out
    rw [dite_eq_left hit,eq]
    exact hfit
  refine ⟨fun S => if h : Realizable (Model E gate G) S then Classical.choose (pick S h)
    else (∅,⟨0,by positivity⟩),out,?_⟩
  intro S h
  simpa only [dite_eq_left h] using Classical.choose_spec (pick S h)

theorem side (hd : VCAtMost H d) (hr : Rich E g) (hq : 2 ≤ q)
    (hg : ∀ v, g v ∈ H) (hs : ∀ x, q < (E x).card → Small G q r)
    (hp : 0 < r) (hl : ∀ i, Compressible (G i) r) (gate : X → (I → Bool) → Bool) :
    SideCompressible (Model E gate G) (r*d) (36*(r*d)) := by
  refine side_by_count (d := d) ?_ (fun _ K hk => list_count hd hr hq hg hs K hk hp) hl gate
  intro V
  obtain ⟨W,hw,hc⟩ := all_coords hr hq (V.biUnion E) (fun i hi => by
    obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hi
    exact ⟨x,hx⟩)
  rw [← hc]
  exact hw.bound hg hd

theorem compress (hd : VCAtMost H d) (hr : Rich E g) (hq : 2 ≤ q)
    (hg : ∀ v, g v ∈ H) (hs : ∀ x, q < (E x).card → Small G q r)
    (hp : 0 < r) (hl : ∀ i, Compressible (G i) r) (gate : X → (I → Bool) → Bool) :
    Compressible (Model E gate G) (120*(r*d)) := by
  by_cases hn : 0 < d
  · have h := eliminate_all FiniteTransport.bit_elimination (side hd hr hq hg hs hp hl gate)
    exact compressible_mono h (by have := Nat.mul_pos hp hn; omega)
  have emp (x) : E x = ∅ := by
    apply Finset.card_eq_zero.mp
    obtain ⟨W,hw,hh⟩ := all_coords hr hq (E x) (fun i hi => ⟨x,hi⟩)
    have := hw.bound hg hd
    omega
  refine ⟨fun _ => ∅,fun _ x => gate x (fun _ => false),?_⟩
  rintro S ⟨_,⟨f,_,rfl⟩,h⟩
  exact ⟨Finset.empty_subset _,by simp,fun x b hb => by simpa [combine,emp] using h x b hb⟩

end SampleCompression.SeedResearch.Probe

-- SampleCompressionSupportRank
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {I X : Type} {E : X → Finset I} {S T : Finset X} {w : I → ℚ} {d : ℕ}

lemma prod_mono {s : Finset I} {a b : I → ℚ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) :
    ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,Finset.prod_insert hj]
    have hp : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have he : ∀ i ∈ s, a i ≤ b i := fun i hi => hab i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hab _ (Finset.mem_insert_self _ _)) (ih hp he)
      (Finset.prod_nonneg hp)
      ((ha _ (Finset.mem_insert_self _ _)).trans (hab _ (Finset.mem_insert_self _ _)))

lemma product_est (a : I → ℚ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ 1)
    (V : Finset I) :
    (1 + ∑ i ∈ V, a i) ≤ ∏ i ∈ V, (1+a i) ∧
    (1 - (∑ i ∈ V, a i)/2) ≤ ∏ i ∈ V, (1-a i/2) := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    have hp := Finset.sum_nonneg (s := V) (fun j _ => ha j)
    have h := mul_nonneg (ha i) hp
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 1+a i by linarith [ha i])]
    nlinarith [mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ 1-a i/2 by linarith [hb i])]

variable [Fintype I]

lemma growth (a : I → ℚ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    2 ≤ ∏ i, (1+a i) ∧ ∏ i, (1+a i) ≤ 4 := by
  have hb (i) : a i ≤ 1 := (Finset.single_le_sum (fun j _ => ha j)
    (Finset.mem_univ i)).trans_eq hs
  obtain ⟨h1,h2⟩ := product_est a ha hb Finset.univ
  rw [hs] at h1 h2
  refine ⟨by linarith,?_⟩
  have sub : ∏ i, ((1+a i)*(1-a i/2)^2) ≤ ∏ _i : I, (1:ℚ) := by
    apply prod_mono
    · exact fun i _ => mul_nonneg (by linarith [ha i]) (sq_nonneg _)
    intro i _
    nlinarith [mul_le_mul_of_nonneg_right (hb i) (sq_nonneg (a i))]
  rw [Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_const_one] at sub
  have bb : (1:ℚ)/4 ≤ (∏ i, (1-a i/2))^2 := by nlinarith
  have nn : 0 ≤ ∏ i, (1+a i) := by linarith
  linarith [mul_le_mul_of_nonneg_left bb nn]

noncomputable def volume (E : X → Finset I) (T : Finset X) (i : I) : ℚ :=
  1+2*(degree E T i : ℚ)

def Dense (E : X → Finset I) (S : Finset X) : Prop :=
  ∀ T ⊆ S, (2:ℚ)^T.card ≤ ∏ i, volume E T i

def Bound (E : X → Finset I) (d : ℕ) : Prop := ∀ S, Dense E S → S.card ≤ d

def Certificate (E : X → Finset I) (S : Finset X) (w : I → ℚ) : Prop :=
  (∀ i, 1 ≤ w i) ∧ (∏ i, w i) ≤ 4^S.card ∧
  ∀ T ⊆ S, (2:ℚ)^T.card ≤ ∏ i, min (w i) (volume E T i)

omit [Fintype I] in
lemma vol_one (E : X → Finset I) (T : Finset X) (i : I) : 1 ≤ volume E T i := by
  unfold volume
  simp

theorem Certificate.dense (h : Certificate E S w) : Dense E S := by
  intro T ht
  apply (h.2.2 T ht).trans
  exact prod_mono (fun i _ => le_min (by linarith [h.1 i]) (by linarith [vol_one E T i]))
    (fun _ _ => min_le_right _ _)

def cost (w : I → ℚ) (B : Finset I) := ∑ i ∈ B, (w i)⁻¹

omit [Fintype I] in
lemma vol_insert {x : X} (hx : x ∉ T) (E : X → Finset I) (i : I) :
    volume E (insert x T) i = volume E T i + if i ∈ E x then 2 else 0 := by
  unfold volume degree
  by_cases he : i ∈ E x
  · simp [Finset.filter_insert,he,hx]
    ring
  simp [Finset.filter_insert,he]

lemma Certificate.extend (h : Certificate E S w) {x : X} (hx : x ∉ S)
    (he : 1/2 ≤ cost w (E x)) : ∃ z, Certificate E (insert x S) z := by
  let c := cost w (E x)
  have hc : 0 < c := by change (1:ℚ)/2 ≤ c at he; linarith
  have hp (i) : 0 < w i := by linarith [h.1 i]
  let u (i) := if i ∈ E x then (w i)⁻¹ / c else 0
  have hn (i) : 0 ≤ u i := by
    unfold u
    split
    · exact div_nonneg (inv_nonneg.mpr (hp i).le) hc.le
    exact le_rfl
  have norm : ∑ i, u i = 1 := by
    unfold u
    rw [Finset.sum_ite_mem,Finset.univ_inter]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ hc.ne'
  obtain ⟨lo,up⟩ := growth u hn norm
  let z (i) := w i * (1+u i)
  have raised (i) : w i ≤ z i := by
    unfold z
    nlinarith [mul_nonneg (hp i).le (hn i)]
  refine ⟨z,fun i => (h.1 i).trans (raised i),?_,?_⟩
  · unfold z
    rw [Finset.prod_mul_distrib,Finset.card_insert_of_notMem hx,pow_succ]
    exact mul_le_mul h.2.1 up (by linarith) (by positivity)
  intro T ht
  have nn (A : Finset X) (i) : 0 ≤ min (w i) (volume E A i) :=
    le_min (hp i).le (by linarith [vol_one E A i])
  by_cases xt : x ∈ T
  · let B := T.erase x
    have bs : B ⊆ S := by
      intro y hy
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hy
      exact (Finset.mem_insert.mp (ht mem)).resolve_left ne
    have eq : T = insert x B := (Finset.insert_erase xt).symm
    rw [eq,Finset.card_insert_of_notMem (show x ∉ B by simp [B]),pow_succ]
    apply (mul_le_mul (h.2.2 B bs) lo (by norm_num)
      (Finset.prod_nonneg (fun i _ => nn B i))).trans
    rw [← Finset.prod_mul_distrib]
    apply prod_mono
    · exact fun i _ => mul_nonneg (nn B i) (by linarith [hn i])
    intro i _
    refine le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith [hn i])) ?_
    rw [vol_insert (show x ∉ B by simp [B]),mul_add,mul_one]
    apply add_le_add (min_le_right _ _)
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (hn i)).trans
    by_cases hi : i ∈ E x
    · simp only [u,ite_eq_left hi,← mul_div_assoc,mul_inv_cancel₀ (hp i).ne']
      apply (div_le_iff₀ hc).mpr
      change (1:ℚ)/2 ≤ c at he
      linarith
    simp [u,hi]
  have ts : T ⊆ S := fun y hy =>
    (Finset.mem_insert.mp (ht hy)).resolve_left (by rintro rfl; contradiction)
  apply (h.2.2 _ ts).trans
  exact prod_mono (fun i _ => nn T i) (fun i _ => min_le_min (raised i) le_rfl)

theorem split (hd : Bound E d) :
    ∃ S : Finset X, ∃ w : I → ℚ, S.card ≤ d ∧ (∀ i, 1 ≤ w i) ∧
      (∏ i, w i) ≤ 4^d ∧ ∀ x ∉ S, cost w (E x) < 1/2 := by
  let P (n : ℕ) := ∃ S : Finset X, ∃ w, Certificate E S w ∧ S.card = n
  have base : P 0 := by
    refine ⟨∅,fun _ => 1,⟨by simp,by simp,?_⟩,rfl⟩
    intro T ht
    have e := Finset.subset_empty.mp ht
    simp [e,volume,degree]
  obtain ⟨S,w,h,eq⟩ := Nat.findGreatest_spec (Nat.zero_le d) base
  have le := hd S h.dense
  refine ⟨S,w,le,h.1,h.2.1.trans (pow_le_pow_right₀ (by norm_num) le),?_⟩
  intro x hx
  by_contra! he
  obtain ⟨z,hz⟩ := h.extend hx he
  have hb := Nat.le_findGreatest (P := P) (hd _ hz.dense) ⟨_,_,hz,rfl⟩
  rw [Finset.card_insert_of_notMem hx] at hb
  omega

end SampleCompression.SeedResearch.Support

-- SampleCompressionSupportRate
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {I X : Type} [Fintype I] {E : X → Finset I} {w : I → ℚ} {d r : ℕ}

structure Cheap (E : X → Finset I) (w : I → ℚ) (d : ℕ) : Prop where
  one : ∀ i, 1 ≤ w i
  prod : (∏ i, w i) ≤ 4^d
  low : ∀ x, cost w (E x) < 1/2

lemma Cheap.large (h : Cheap E w d) {x : X} {i : I} (hi : i ∈ E x) : 2 ≤ w i := by
  have hn (j) : 0 ≤ (w j)⁻¹ := inv_nonneg.mpr (by linarith [h.one j])
  have hh : (w i)⁻¹ < 1/2 :=
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => hn j) hi) (h.low x)
  rw [← one_div,div_lt_div_iff₀ (by linarith [h.one i]) (by norm_num)] at hh
  linarith

lemma Cheap.subprod (h : Cheap E w d) (U : Finset I) :
    ∏ i ∈ U, w i ≤ (2 : ℚ)^(2*d) := by
  have eq : (∏ i ∈ U, w i) = ∏ i, if i ∈ U then w i else 1 := by
    rw [Finset.prod_ite_mem,Finset.univ_inter]
  rw [eq,pow_mul]
  apply le_trans _ h.prod
  apply prod_mono
  · intro i _
    split <;> linarith [h.one i]
  intro i _
  split
  · exact le_rfl
  exact h.one _

lemma Cheap.active (h : Cheap E w d) (K : Finset X) : (K.biUnion E).card ≤ 2*d := by
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp
  apply le_trans _ (h.subprod (K.biUnion E))
  rw [← Finset.prod_const]
  apply prod_mono (fun _ _ => by norm_num)
  intro i hi
  obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hi
  exact h.large hx

lemma Cheap.bits (h : Cheap E w d) (K : Finset X) :
    ∑ i ∈ K.biUnion E, width ⌊w i⌋₊ ≤ 4*d := by
  let U := K.biUnion E
  have le : ∑ i ∈ U, Nat.log 2 ⌊w i⌋₊ ≤ 2*d := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp
    apply le_trans _ (h.subprod U)
    rw [← Finset.prod_pow_eq_pow_sum]
    apply prod_mono (fun _ _ => by positivity)
    intro i _
    have hn : 1 ≤ ⌊w i⌋₊ := Nat.le_floor (by simpa using h.one i)
    have hpow : (2:ℚ)^Nat.log 2 ⌊w i⌋₊ ≤ (⌊w i⌋₊:ℚ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show ⌊w i⌋₊ ≠ 0 by omega)
    exact hpow.trans (Nat.floor_le (by linarith [h.one i]))
  unfold width
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  unfold U at le
  have := h.active K
  omega

lemma Cheap.total (h : Cheap E w d) (K : Finset X) :
    (∑ i ∈ K.biUnion E, 2*((degree E K i : ℚ)/(⌊w i⌋₊:ℚ)^2)) ≤ (K.card:ℚ) := by
  let U := K.biUnion E
  have swap : ∑ i ∈ U, (degree E K i : ℚ) * (w i)⁻¹ = ∑ x ∈ K, cost w (E x) := by
    have one (i) : (degree E K i : ℚ) * (w i)⁻¹ =
        ∑ x ∈ K, if i ∈ E x then (w i)⁻¹ else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      rfl
    simp_rw [one]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    have sub : E x ⊆ U := fun i hi => Finset.mem_biUnion.mpr ⟨x,hx,hi⟩
    rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr sub,cost]
  rw [← Finset.mul_sum]
  calc
    _ ≤ 2 * ∑ i ∈ U, (degree E K i : ℚ) * (w i)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hi
      have hf : 2 ≤ ⌊w i⌋₊ := Nat.le_floor (by simpa using h.large hx)
      have hh : (2:ℚ) ≤ ⌊w i⌋₊ := by exact_mod_cast hf
      have he : w i ≤ (⌊w i⌋₊:ℚ)^2 := by nlinarith [Nat.lt_floor_add_one (w i)]
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith [h.one i]) he
    _ ≤ _ := by
      rw [swap]
      have hh := Finset.sum_le_sum (s := K) (fun x _ => (h.low x).le)
      rw [Finset.sum_const,nsmul_eq_mul] at hh
      linarith

theorem Cheap.pay (h : Cheap E w d) {K : Finset X} (hk : K.card ≤ r*(2*d))
    (hr : 0 < r) (A : I → ℕ) (ha : Affordable E K r A) :
    ∑ i ∈ K.biUnion E, Nat.clog 2 (A i) ≤ 14*(r*d) := by
  let U := K.biUnion E
  have hh := Finset.sum_le_sum (s := U) (fun i _ => ha i ⌊w i⌋₊
    (show 0 < ⌊w i⌋₊ from Nat.le_floor (by simpa using h.one i)))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  have h1 : ∑ i ∈ U, (width ⌊w i⌋₊ : ℚ) ≤ 4*d := by exact_mod_cast h.bits K
  have h2 : (U.card:ℚ) ≤ 2*d := by exact_mod_cast h.active K
  have h3 : (K.card:ℚ) ≤ (r:ℚ)*(2*d) := by exact_mod_cast hk
  have h4 : (1:ℚ) ≤ r := by exact_mod_cast hr
  have h5 : ∑ i ∈ U, (Nat.clog 2 (A i) : ℚ) ≤ 14*((r:ℚ)*d) := by
    have ht := h.total K
    change (∑ i ∈ U, _) ≤ _ at ht
    linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℚ) r),
      mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℚ) r),
      mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℚ) d)]
  exact_mod_cast h5

end SampleCompression.SeedResearch.Support

-- SampleCompressionSupportCompression
namespace SampleCompression.SeedResearch.Support
open Probe SideInformation
open scoped Classical
variable {I X : Type} [Fintype I] {E : X → Finset I} {w : I → ℚ} {d r : ℕ}
variable {G : I → Set (X → Bool)} {gate : X → (I → Bool) → Bool}

noncomputable def remove (E : X → Finset I) (F : Finset X) (x : X) :=
  if x ∈ F then ∅ else E x

theorem residual (h : Cheap E w d) (hr : 0 < r) (hl : ∀ i, Compressible (G i) r)
    (gate : X → (I → Bool) → Bool) :
    SideCompressible (Model E gate G) (r*(2*d)) (14*(r*d)) := by
  refine side_by_count h.active ?_ hl gate
  intro D K hk
  exact list_by_bits (h.pay hk hr _ (choices_affordable K))

omit [Fintype I] in
lemma outside (F : Finset X) (E : X → Finset I) (gate : X → (I → Bool) → Bool)
    (f : I → X → Bool) {x : X} (hx : x ∉ F) :
    combine (remove E F) gate f x = combine E gate f x := by
  simp only [combine,remove,ite_eq_right hx]

omit [Fintype I] in
lemma restore {k : ℕ} (F : Finset X) (h : Compressible (Model (remove E F) gate G) k) :
    Compressible (Model E gate G) (F.card+k) := by
  obtain ⟨e,u,he⟩ := h
  let keep (S : Sample X) := S.filter fun p => p.1 ∈ F
  let rest (S : Sample X) := S.filter fun p => p.1 ∉ F
  let out (K : Sample X) (x : X) :=
    if x ∈ F then decide ((x,true) ∈ K) else u (rest K) x
  refine ⟨fun S => keep S ∪ e (rest S),out,?_⟩
  rintro S ⟨_,⟨f,hf,rfl⟩,fit⟩
  have real : Realizable (Model (remove E F) gate G) (rest S) := by
    refine ⟨_,⟨f,hf,rfl⟩,?_⟩
    intro x b hx
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hx
    exact (outside F E gate f hx).trans (fit _ _ hs)
  obtain ⟨hs,hc,hu⟩ := he _ real
  have hsub : keep S ∪ e (rest S) ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ _) (hs.trans (Finset.filter_subset _ _))
  have eq : rest (keep S ∪ e (rest S)) = e (rest S) := by
    ext p
    constructor
    · intro hp
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
      exact (Finset.mem_union.mp h1).resolve_left (fun h => h2 (Finset.mem_filter.mp h).2)
    exact fun hp => Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ hp,(Finset.mem_filter.mp (hs hp)).2⟩
  have ck : (keep S).card ≤ F.card := by
    have sub : keep S ⊆ F.image (fun x => (x,combine E gate f x)) := by
      rintro ⟨x,b⟩ hx
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_image.mpr ⟨x,h2,Prod.ext rfl (fit _ _ h1)⟩
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  refine ⟨hsub,(Finset.card_union_le _ _).trans (Nat.add_le_add ck hc),?_⟩
  intro x b hx
  unfold out
  by_cases hin : x ∈ F
  · rw [ite_eq_left hin]
    cases b with
    | true => exact decide_eq_true (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hin⟩))
    | false =>
      apply decide_eq_false
      intro hit
      exact Bool.false_ne_true ((fit _ _ hx).symm.trans (fit _ _ (hsub hit)))
  rw [ite_eq_right hin,eq]
  exact hu _ _ (Finset.mem_filter.mpr ⟨hx,hin⟩)

theorem compress (hd : Bound E d) (hr : 0 < r) (hl : ∀ i, Compressible (G i) r)
    (gate : X → (I → Bool) → Bool) :
    Compressible (Model E gate G) (64*(r*d)) := by
  obtain ⟨F,z,hf,hz,hp,hx⟩ := split hd
  have cheap : Cheap (remove E F) z d := by
    refine ⟨hz,hp,fun x => ?_⟩
    unfold remove
    split
    · norm_num [cost]
    exact hx x (by assumption)
  have side := residual cheap hr hl gate
  by_cases he : d = 0
  · subst d
    simp only [mul_zero] at side ⊢
    exact compressible_mono (restore F (zeroBits side)) (by omega)
  have h := restore F (eliminate_all FiniteTransport.bit_elimination side)
  apply compressible_mono h
  have le : d ≤ r*d := by simpa using Nat.mul_le_mul_right d hr
  rw [show r*(2*d) = 2*(r*d) by ring]
  omega

end SampleCompression.SeedResearch.Support

-- SampleCompressionSupportMean
namespace SampleCompression.SeedResearch.Support
open scoped Classical
variable {A B : Type}

noncomputable def bit (p : Prop) : ℚ := if p then 1 else 0

lemma bit_pos (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num

@[simp] lemma bit_true : bit True = 1 := by simp [bit]
@[simp] lemma bit_false : bit False = 0 := by simp [bit]

lemma bit_or {p q : Prop} : bit (p ∨ q) ≤ bit p + bit q := by
  unfold bit
  by_cases hp : p <;> by_cases hq : q <;> norm_num [hp,hq]

lemma bit_prod (s : Finset A) (p : A → Prop) :
    (∏ i ∈ s, bit (p i)) = bit (∀ i ∈ s, p i) := by
  by_cases h : ∀ i ∈ s, p i
  · simp only [bit,ite_eq_left h]
    exact Finset.prod_eq_one (fun i hi => ite_eq_left (h i hi))
  rw [show bit (∀ i ∈ s, p i) = 0 from ite_eq_right h]
  push Not at h
  obtain ⟨i,hi,hp⟩ := h
  exact Finset.prod_eq_zero hi (ite_eq_right hp)

noncomputable def avg [Fintype A] (f : A → ℚ) := (∑ a, f a) / (Fintype.card A : ℚ)

variable [Fintype A]

lemma avg_congr {f g : A → ℚ} (h : ∀ a, f a = g a) : avg f = avg g :=
  congrArg avg (funext h)

lemma avg_le {f g : A → ℚ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

lemma avg_nonneg {f : A → ℚ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg (fun i _ => h i)) (by positivity)

lemma avg_const [Nonempty A] (c : ℚ) : avg (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℚ) ≠ 0 := by positivity
  simp [avg,mul_comm, h]

lemma avg_bound [Nonempty A] {f : A → ℚ} {c : ℚ} (h : ∀ a, f a ≤ c) : avg f ≤ c :=
  (avg_le (g := fun _ => c) h).trans_eq (avg_const c)

lemma avg_equiv (e : A ≃ A) (f : A → ℚ) : avg (fun a => f (e a)) = avg f := by
  rw [avg,avg,Equiv.sum_comp]

lemma avg_add (f g : A → ℚ) : avg (fun a => f a + g a) = avg f + avg g := by
  simp only [avg,Finset.sum_add_distrib,add_div]

lemma avg_mul (c : ℚ) (f : A → ℚ) : avg (fun a => c * f a) = c*avg f := by
  rw [avg,avg,← Finset.mul_sum,mul_div_assoc]

lemma avg_sum (s : Finset B) (f : A → B → ℚ) :
    avg (fun a => ∑ b ∈ s, f a b) = ∑ b ∈ s, avg (fun a => f a b) := by
  simp only [avg,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]

lemma avg_swap [Fintype B] (f : A → B → ℚ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  simp only [avg,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm,mul_right_comm]

lemma avg_pi [Fintype B] (f : A → B → ℚ) :
    avg (fun v : A → B => ∏ i, f i (v i)) = ∏ i, avg (f i) := by
  simp only [avg,Fintype.card_fun,Finset.prod_div_distrib,Fintype.prod_sum,Finset.prod_const,
    Finset.card_univ,Nat.cast_pow]

lemma avg_pi_sub [Fintype B] [Nonempty B] (s : Finset A) (f : A → B → ℚ) :
    avg (fun v : A → B => ∏ i ∈ s, f i (v i)) = ∏ i ∈ s, avg (f i) := by
  let g (i : A) (b : B) := if i ∈ s then f i b else 1
  have h (i) : avg (g i) = if i ∈ s then avg (f i) else 1 := by
    by_cases hi : i ∈ s
    · simp only [g,ite_eq_left hi]
    simp only [g,ite_eq_right hi,avg_const]
  have he := avg_pi g
  simp_rw [h] at he
  simpa only [g,Finset.prod_ite_mem,Finset.univ_inter] using he

lemma avg_exists [Nonempty A] (f : A → ℚ) : ∃ a, f a ≤ avg f := by
  obtain ⟨a,_,h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨a,(avg_const (A := A) (f a)).symm.le.trans
    (avg_le (fun b => h b (Finset.mem_univ _)))⟩

end SampleCompression.SeedResearch.Support

-- SampleCompressionSupportOrder
namespace SampleCompression.SeedResearch.Support
open scoped Classical
variable {A : Type} {B : Finset A} {a b : A}

def Last (B : Finset A) (r : A → ℕ) (a : A) : Prop := ∀ c ∈ B, r c ≤ r a

def Next (B : Finset A) (r : A → ℕ) (a b : A) : Prop :=
  r a < r b ∧ ∀ c ∈ B, r a < r c → r b ≤ r c

lemma swap_all [DecidableEq A] (ha : a ∈ B) (hb : b ∈ B) (P : A → Prop) :
    (∀ c ∈ B, P (Equiv.swap a b c)) ↔ ∀ c ∈ B, P c := by
  have hm (c) (hc : c ∈ B) : Equiv.swap a b c ∈ B := by
    by_cases e : c = a
    · simpa [e] using hb
    by_cases e' : c = b
    · simpa [e'] using ha
    rwa [Equiv.swap_apply_of_ne_of_ne e e']
  exact ⟨fun h c hc => by simpa using h _ (hm c hc),fun h c hc => h _ (hm c hc)⟩

variable [Fintype A]

noncomputable def order (p : Equiv.Perm A) (a : A) := ((Fintype.equivFin A) (p a)).val

lemma order_inj (p : Equiv.Perm A) : Function.Injective (order p) :=
  fun _ _ he => p.injective ((Fintype.equivFin A).injective (Fin.ext he))

variable [DecidableEq A]

lemma last_bound (ha : a ∈ B) :
    1 ≤ (B.card:ℚ) * avg (fun p => bit (Last B (order p) a)) := by
  have eq (b) (hb : b ∈ B) :
      avg (fun p => bit (Last B (order p) b)) = avg (fun p => bit (Last B (order p) a)) := by
    rw [← avg_equiv (Equiv.mulRight (Equiv.swap a b)) (fun p => bit (Last B (order p) a))]
    apply avg_congr
    intro p
    change _ = bit (∀ c ∈ B, order p (Equiv.swap a b c) ≤ order p (Equiv.swap a b a))
    rw [Equiv.swap_apply_left,swap_all ha hb (fun c => order p c ≤ order p b)]
    rfl
  have one (p) : 1 ≤ ∑ b ∈ B, bit (Last B (order p) b) := by
    obtain ⟨b,hb,hm⟩ := Finset.exists_max_image B (order p) ⟨a,ha⟩
    have he : bit (Last B (order p) b) = 1 := ite_eq_left hm
    exact he.symm.le.trans (Finset.single_le_sum (fun _ _ => bit_pos _) hb)
  have hh := avg_le one
  rw [avg_const,avg_sum] at hh
  rwa [Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul] at hh

lemma next_bound (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b) :
    avg (fun p => bit (Next B (order p) a b)) ≤ 1/B.card := by
  let L := avg (fun p => bit (Last B (order p) a))
  let P := avg (fun p => bit (Next B (order p) a b))
  have eq (c) (hc : c ∈ B.erase a) :
      avg (fun p => bit (Next B (order p) a c)) = P := by
    obtain ⟨hne',hm⟩ := Finset.mem_erase.mp hc
    unfold P
    rw [← avg_equiv (Equiv.mulRight (Equiv.swap b c)) (fun p => bit (Next B (order p) a b))]
    apply avg_congr
    intro p
    change _ = bit (order p (Equiv.swap b c a) < order p (Equiv.swap b c b) ∧
      ∀ j ∈ B, order p (Equiv.swap b c a) < order p (Equiv.swap b c j) →
        order p (Equiv.swap b c b) ≤ order p (Equiv.swap b c j))
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hne hne'.symm,
      swap_all hb hm (fun j => order p a < order p j → order p c ≤ order p j)]
    rfl
  have one (p) : bit (Last B (order p) a) +
      (∑ c ∈ B.erase a, bit (Next B (order p) a c)) ≤ 1 := by
    let U := (B.erase a).filter (Next B (order p) a)
    have hc : (∑ c ∈ B.erase a, bit (Next B (order p) a c)) = (U.card:ℚ) := by
      simp only [bit,Finset.sum_boole,U]
    rw [hc]
    by_cases he : Last B (order p) a
    · have hz : U = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro c h
        obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
        exact h2.1.not_ge (he c (Finset.mem_erase.mp h1).2)
      simp [hz,bit,he]
    have hu : U.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro c h1 e h2
      obtain ⟨hc,hc'⟩ := Finset.mem_filter.mp h1
      obtain ⟨he,he'⟩ := Finset.mem_filter.mp h2
      exact order_inj p (le_antisymm (hc'.2 e (Finset.mem_erase.mp he).2 he'.1)
        (he'.2 c (Finset.mem_erase.mp hc).2 hc'.1))
    rw [show bit (Last B (order p) a) = 0 from ite_eq_right he,zero_add]
    exact_mod_cast hu
  have hh := avg_le one
  rw [avg_add,avg_const,avg_sum,Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul] at hh
  have hsize : 1 < B.card := Finset.one_lt_card.mpr ⟨a,ha,b,hb,hne⟩
  have nn : (1:ℚ) < B.card := by exact_mod_cast hsize
  rw [Finset.card_erase_of_mem ha,Nat.cast_sub hsize.le,Nat.cast_one] at hh
  change L + ((B.card:ℚ)-1)*P ≤ 1 at hh
  have hl : 1 ≤ (B.card:ℚ)*L := last_bound ha
  change P ≤ _
  apply (le_div_iff₀ (by linarith : (0:ℚ)<B.card)).mpr
  by_contra! bad
  nlinarith [mul_le_mul_of_nonneg_left hh (by linarith : (0:ℚ) ≤ B.card),
    mul_pos (sub_pos.mpr nn) (sub_pos.mpr bad)]

variable {X : Type} [Fintype X] {q : ℕ}

abbrev Perm (X : Type) (q : ℕ) := Equiv.Perm (X ⊕ Fin q)

noncomputable def cut (p : Perm X q) (j : Fin q) (x : X) : Bool :=
  decide (order p (.inl x) < order p (.inr j))

lemma cut_vc (p : Perm X q) : VCAtMost (Set.range (cut p)) 1 := by
  intro U hu
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra ne
  have step (u v : X) (h : u ∈ U) (k : v ∈ U) (n : u ≠ v) :
      order p (.inl u) < order p (.inl v) := by
    obtain ⟨_,⟨j,rfl⟩,hf⟩ := hu (fun z => decide (z = u))
    have h1 := hf u h
    have h2 := hf v k
    simp [cut,n.symm] at h1 h2
    exact h1.trans_le h2
  exact (step x y hx hy ne).not_ge (step y x hy hx (Ne.symm ne)).le

def Agree (T : Finset X) (p : Perm X q) (a b : Fin q) : Prop :=
  ∀ x ∈ T, cut p a x = cut p b x

lemma agree_bound (T : Finset X) (a b : Fin q) (ne : a ≠ b) :
    avg (fun p => bit (Agree T p a b)) ≤ 2/((T.card:ℚ)+2) := by
  let A := (Sum.inr a : X ⊕ Fin q)
  let B := (Sum.inr b : X ⊕ Fin q)
  have nab : A ≠ B := fun e => ne (Sum.inr.inj e)
  let U := insert A (insert B (T.image (Sum.inl : X → X ⊕ Fin q)))
  have ha : A ∈ U := Finset.mem_insert_self _ _
  have hb : B ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hc : U.card = T.card + 2 := by
    simp [U,A,B,ne,Finset.card_image_of_injective _ Sum.inl_injective]
  have step (p : Perm X q) : bit (Agree T p a b) ≤
      bit (Next U (order p) A B) + bit (Next U (order p) B A) := by
    by_cases h : Agree T p a b
    · apply le_trans _ bit_or
      have facts (x) (hx : x ∈ T) :
          order p (.inl x) < order p A ↔ order p (.inl x) < order p B := by
        simpa [cut,A,B] using h x hx
      have alt : Next U (order p) A B ∨ Next U (order p) B A := by
        rcases lt_or_gt_of_ne ((order_inj p).ne nab) with he|he
        · refine Or.inl ⟨he,?_⟩
          intro j hj hlt
          rcases Finset.mem_insert.mp hj with rfl|hj
          · exact (lt_irrefl _ hlt).elim
          rcases Finset.mem_insert.mp hj with rfl|hj
          · exact le_rfl
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
          exact le_of_not_gt (fun e => hlt.not_ge ((facts x hx).mpr e).le)
        refine Or.inr ⟨he,?_⟩
        intro j hj hlt
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact le_rfl
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact (lt_irrefl _ hlt).elim
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
        exact le_of_not_gt (fun e => hlt.not_ge ((facts x hx).mp e).le)
      simp [h,alt]
    rw [show bit (Agree T p a b) = 0 from ite_eq_right h]
    exact add_nonneg (bit_pos _) (bit_pos _)
  apply (avg_le step).trans
  rw [avg_add]
  apply (add_le_add (next_bound ha hb nab) (next_bound hb ha nab.symm)).trans
  rw [hc,Nat.cast_add,Nat.cast_ofNat,← add_div,one_add_one_eq_two]

noncomputable def moment (q : ℕ) (T : Finset X) :=
  avg fun a : Fin q => avg fun b : Fin q => avg fun p => bit (Agree T p a b)

lemma moment_pos (T : Finset X) : 0 ≤ moment q T :=
  avg_nonneg fun _ => avg_nonneg fun _ => avg_nonneg fun _ => bit_pos _

lemma moment_le (T : Finset X) (hq : 4*(T.card+2) ≤ q) :
    (moment q T)^4 * (1+2*(T.card:ℚ)) ≤ 1 := by
  have pos : 0 < q := by omega
  let _ : NeZero q := ⟨pos.ne'⟩
  by_cases hT : T.card = 0
  · rw [hT]
    simp [moment,Finset.card_eq_zero.mp hT,Agree,avg_const]
  let n : ℚ := T.card
  let R := moment q T
  have hp : 0 < (q:ℚ) := by exact_mod_cast pos
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ T.card by omega)
  have he : 4*(n+2) ≤ (q:ℚ) := by unfold n; exact_mod_cast hq
  have bound : R ≤ 2/(n+2)+1/(q:ℚ) := by
    apply avg_bound
    intro a
    have step (b : Fin q) : avg (fun p => bit (Agree T p a b)) ≤
        2/(n+2) + (if a = b then 1 else 0 : ℚ) := by
      by_cases h : a = b
      · subst b
        simp only [ite_true]
        apply avg_bound
        intro p
        rw [show bit (Agree T p a a) = 1 from ite_eq_left (fun _ _ => rfl)]
        exact le_add_of_nonneg_left (by positivity)
      rw [ite_eq_right h,add_zero]
      exact agree_bound T _ _ h
    apply (avg_le step).trans
    rw [avg_add,avg_const]
    simp [avg]
  have hr : 0 ≤ R := moment_pos T
  have h1 : R * (n+2) ≤ 9/4 := by
    have hn' : 0 < n+2 := by linarith
    have hh := mul_le_mul_of_nonneg_right bound hn'.le
    rw [add_mul,div_mul_cancel₀ _ hn'.ne',div_mul_eq_mul_div,one_mul] at hh
    have hl : (n+2)/(q:ℚ) ≤ 1/4 := (div_le_div_iff₀ hp (by norm_num)).mpr (by linarith)
    linarith
  change R^4 * (1+2*n) ≤ 1
  by_cases h : T.card = 1
  · have eq : n = 1 := by unfold n; exact_mod_cast h
    have le : R ≤ 3/4 := by rw [eq] at h1; linarith
    rw [eq]
    nlinarith [pow_le_pow_left₀ hr le 4]
  have hn' : 2 ≤ n := by unfold n; exact_mod_cast (show 2 ≤ T.card by omega)
  have le : R ≤ 9/16 := by nlinarith
  have aux := mul_le_mul h1 (pow_le_pow_left₀ hr le 3) (pow_nonneg hr 3) (by norm_num)
  nlinarith [pow_nonneg hr 4]

end SampleCompression.SeedResearch.Support

-- SampleCompressionSupportCollision
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X I A : Type} [Fintype X] [Fintype I] {E : X → Finset I} {q : ℕ}

lemma random_gate [Fintype A] [DecidableEq A] (a b : A) :
    avg (fun f : A → Bool => bit (f a = f b)) = (bit (a = b)+1)/2 := by
  by_cases h : a = b
  · subst b
    simp [avg_const]
  let flip (f : A → Bool) (x : A) := if x = b then !(f x) else f x
  have hf : Function.Involutive flip := by
    intro f
    funext x
    by_cases hx : x = b <;> simp [flip,hx]
  let e := hf.toPerm
  let t (f : A → Bool) := bit (f a = f b)
  have one (f : A → Bool) : t f + t (e f) = 1 := by
    change bit (f a = f b) + bit (flip f a = flip f b) = _
    simp only [flip,ite_eq_right h,ite_true]
    cases f a <;> cases f b <;> norm_num [bit]
  have eq := avg_congr one
  rw [avg_add,avg_const,avg_equiv] at eq
  change avg t = _
  rw [show bit (a=b) = 0 from ite_eq_right h]
  linarith

abbrev Table (X I : Type) := X → (I → Bool) → Bool

noncomputable def collision {Y : Type} [Fintype Y] (S : Finset X) (h : Y → X → Bool) :=
  avg fun v => avg fun w => bit (∀ x ∈ S, h v x = h w x)

noncomputable def view (E : X → Finset I) (p : I → Perm X q)
    (v : I → Fin q) (x : X) (i : I) :=
  if i ∈ E x then cut (p i) (v i) x else false

noncomputable def run (E : X → Finset I) (p : I → Perm X q) (f : Table X I)
    (v : I → Fin q) : X → Bool :=
  combine E f (fun i => cut (p i) (v i))

noncomputable def fiber (E : X → Finset I) (T : Finset X) (i : I) :=
  T.filter fun x => i ∈ E x

lemma by_coord (p : I → Perm X q) (v w : I → Fin q) (T : Finset X) :
    (∏ x ∈ T, bit (view E p v x = view E p w x)) =
    ∏ i, bit (Agree (fiber E T i) (p i) (v i) (w i)) := by
  rw [bit_prod,bit_prod]
  apply congrArg bit
  apply propext
  constructor
  · intro h i _ x hx
    obtain ⟨hx,hi⟩ := Finset.mem_filter.mp hx
    simpa only [view,ite_eq_left hi] using congrFun (h _ hx) i
  intro h x hx
  funext i
  by_cases hi : i ∈ E x
  · simp only [view,ite_eq_left hi]
    exact h i (Finset.mem_univ _) x (Finset.mem_filter.mpr ⟨hx,hi⟩)
  simp only [view,ite_eq_right hi]

lemma gate_average (E : X → Finset I) (p : I → Perm X q) (v w : I → Fin q) (S : Finset X) :
    avg (fun f : Table X I => bit (∀ x ∈ S, run E p f v x = run E p f w x)) =
    (1/2:ℚ)^S.card * ∑ T ∈ S.powerset, ∏ i, bit (Agree (fiber E T i) (p i) (v i) (w i)) := by
  let h (x : X) (f : (I → Bool) → Bool) := bit (f (view E p v x) = f (view E p w x))
  have he (f : Table X I) : bit (∀ x ∈ S, run E p f v x = run E p f w x) =
      ∏ x ∈ S, h x (f x) := (bit_prod _ _).symm
  simp_rw [he]
  rw [avg_pi_sub S h]
  have hh (x) : avg (h x) = (1/2:ℚ)*(bit (view E p v x = view E p w x)+1) := by
    unfold h
    rw [random_gate]
    ring
  simp_rw [hh]
  rw [Finset.prod_mul_distrib,Finset.prod_const,
    Finset.prod_add (fun x => bit (view E p v x = view E p w x)) (fun _ => (1:ℚ))]
  simp only [Finset.prod_const_one,mul_one,by_coord]

lemma reorder {B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (p : A → B → C → D → ℚ) :
    avg (fun a => avg fun b => avg fun c => avg fun e => p a b c e) =
    avg (fun c => avg fun e => avg fun a => avg fun b => p a b c e) := by
  have move {U V W : Type} [Fintype U] [Fintype V] [Fintype W] (h : U → V → W → ℚ) :
      avg (fun u => avg fun v => avg fun w => h u v w) =
      avg (fun w => avg fun u => avg fun v => h u v w) := by
    calc
      _ = avg (fun u => avg fun w => avg fun v => h u v w) :=
        avg_congr (fun u => avg_swap (h u))
      _ = _ := avg_swap _
  refine (move (fun a b c => avg (p a b c))).trans ?_
  exact avg_congr (fun c => move (fun a b e => p a b c e))

lemma formula (E : X → Finset I) (S : Finset X) (q : ℕ) :
    avg (fun p : I → Perm X q => avg fun f => collision S (run E p f)) =
      (1/2:ℚ)^S.card * ∑ T ∈ S.powerset, ∏ i, moment q (fiber E T i) := by
  unfold collision
  rw [reorder]
  simp_rw [gate_average,avg_mul,avg_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T _
  let h (i : I) (a b : Fin q) (p : Perm X q) := bit (Agree (fiber E T i) p a b)
  have eq (v w : I → Fin q) :
      avg (fun p : I → Perm X q => ∏ i, bit (Agree (fiber E T i) (p i) (v i) (w i))) =
      ∏ i, avg (h i (v i) (w i)) := avg_pi (fun i => h i (v i) (w i))
  have eq' (v : I → Fin q) :
      avg (fun w : I → Fin q => ∏ i, avg (h i (v i) (w i))) =
      ∏ i, avg (fun b => avg (h i (v i) b)) := avg_pi (fun i b => avg (h i (v i) b))
  simp_rw [eq,eq']
  exact avg_pi (fun i a => avg (fun b => avg (h i a b)))

lemma small_product {S T : Finset X} (hs : Dense E S) (ht : T ⊆ S)
    (hq : 4*(S.card+2) ≤ q) :
    ∏ i, moment q (fiber E T i) ≤ (27/32:ℚ)^T.card := by
  let P := ∏ i, moment q (fiber E T i)
  have non : 0 ≤ P := Finset.prod_nonneg (fun _ _ => moment_pos _)
  have lim : P^4 * (∏ i, volume E T i) ≤ 1 := by
    have he : ∏ i, (moment q (fiber E T i)^4 * volume E T i) ≤ ∏ _i : I, (1:ℚ) := by
      apply prod_mono
      · exact fun i _ => mul_nonneg (by positivity) (by linarith [vol_one E T i])
      intro i _
      have hh : (fiber E T i).card ≤ S.card :=
        (Finset.card_filter_le _ _).trans (Finset.card_le_card ht)
      exact moment_le (fiber E T i) (by omega)
    rw [Finset.prod_mul_distrib,Finset.prod_pow,Finset.prod_const_one] at he
    exact he
  have hh : P^4 * (2:ℚ)^T.card ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hs _ ht) (by positivity)).trans lim
  have h1 : P^4 ≤ (1/2:ℚ)^T.card := by
    rw [div_pow,one_pow]
    exact (le_div_iff₀ (by positivity)).mpr hh
  by_contra! bad
  have h2 : ((27/32:ℚ)^T.card)^4 < P^4 := pow_lt_pow_left₀ bad (by positivity) (by decide)
  rw [← pow_mul,mul_comm T.card 4,pow_mul] at h2
  exact h2.not_ge (h1.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _))

theorem collision_witness {S : Finset X} (hs : Dense E S) (hq : 4*(S.card+2) ≤ q) :
    ∃ (p : I → Perm X q) (f : Table X I), collision S (run E p f) ≤ (59/64:ℚ)^S.card := by
  obtain ⟨p,hp⟩ := avg_exists (fun p : I → Perm X q => avg fun f => collision S (run E p f))
  obtain ⟨f,hf⟩ := avg_exists (fun f => collision S (run E p f))
  refine ⟨p,f,hf.trans (hp.trans ?_)⟩
  rw [formula]
  have he : ∑ T ∈ S.powerset, (27/32:ℚ)^T.card = (27/32+1:ℚ)^S.card := by
    simpa only [Finset.prod_const,one_pow,mul_one] using
      (Finset.prod_add (fun _ : X => (27/32:ℚ)) (fun _ => 1) S).symm
  calc
    _ ≤ (1/2:ℚ)^S.card * ∑ T ∈ S.powerset, (27/32:ℚ)^T.card :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        (fun _ ht => small_product hs (Finset.mem_powerset.mp ht) hq)) (by positivity)
    _ = _ := by rw [he,← mul_pow]; norm_num

end SampleCompression.SeedResearch.Support

-- SampleCompressionSupportTrace
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X Y I : Type} {S U : Finset X} {G : Set (X → Bool)} {d : ℕ}

noncomputable def label (S : Finset X) (g : X → Bool) := S.filter fun x => g x = true

noncomputable def patterns (S : Finset X) (G : Set (X → Bool)) :=
  S.powerset.filter fun U => ∃ g ∈ G, label S g = U

lemma mem_patterns {g : X → Bool} (S : Finset X) (hg : g ∈ G) :
    label S g ∈ patterns S G :=
  Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),g,hg,rfl⟩

lemma sub_patterns (hu : U ∈ patterns S G) : U ⊆ S :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1

lemma shatter_patterns (hu : U ∈ (patterns S G).shatterer) :
    U ⊆ S ∧ Shatters G U := by
  have h := Finset.mem_shatterer.mp hu
  obtain ⟨V,hv,hs⟩ := h.exists_superset
  have sub := hs.trans (sub_patterns hv)
  refine ⟨sub,fun b => ?_⟩
  obtain ⟨W,hw,he⟩ := h (Finset.filter_subset (fun x => b x = true) U)
  obtain ⟨g,hg,rfl⟩ := (Finset.mem_filter.mp hw).2
  refine ⟨g,hg,fun x hx => Bool.eq_iff_iff.mpr ?_⟩
  simpa only [Finset.mem_inter,label,Finset.mem_filter,hx,sub hx,true_and] using
    Finset.ext_iff.mp he x

lemma label_eq {g k : X → Bool} : label S g = label S k ↔ ∀ x ∈ S, g x = k x := by
  constructor
  · intro he x hx
    apply Bool.eq_iff_iff.mpr
    simpa only [label,Finset.mem_filter,hx,true_and] using Finset.ext_iff.mp he x
  intro he
  ext x
  by_cases hx : x ∈ S
  · simp [label,hx,he x hx]
  simp [label,hx]

lemma collision_bound [Fintype Y] [Nonempty Y] (S : Finset X) (h : Y → X → Bool) :
    1 ≤ ((patterns S (Set.range h)).card:ℚ) * collision S h := by
  let F := patterns S (Set.range h)
  let L (v) := label S (h v)
  let a (v) (U) := bit (L v = U)
  let p (U) := avg (fun v => a v U)
  have mem (v) : L v ∈ F := mem_patterns _ (Set.mem_range_self v)
  have one : ∑ U ∈ F, p U = 1 := by
    unfold p
    rw [← avg_sum,← avg_const (A := Y) 1]
    apply avg_congr
    intro v
    rw [Finset.sum_eq_single_of_mem (L v) (mem v)]
    · simp [a]
    exact fun _ _ hn => ite_eq_right (Ne.symm hn)
  have sq : ∑ U ∈ F, p U ^ 2 = collision S h := by
    have he (U) : p U ^ 2 = avg (fun v => avg fun w => a v U * a w U) := by
      simp_rw [avg_mul]
      change p U ^ 2 = avg (fun v => a v U * p U)
      simp_rw [mul_comm _ (p U),avg_mul]
      exact pow_two _
    simp_rw [he]
    rw [← avg_sum]
    apply avg_congr
    intro v
    rw [← avg_sum]
    apply avg_congr
    intro w
    rw [Finset.sum_eq_single_of_mem (L v) (mem v)]
    · simp only [a,L,eq_self,bit_true,one_mul,← label_eq,eq_comm]
    intro U _ hn
    rw [show a v U = 0 from ite_eq_right (Ne.symm hn),zero_mul]
  have he := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℚ)) p
  simpa only [one_mul,one,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,sq] using he

lemma weighted64_sum (T : Finset X) :
    ∑ K ∈ T.powerset, 64^(T.card-K.card) = 65^T.card := by
  have h := Finset.prod_add (fun _ : X => (1:ℕ)) (fun _ => 64) T
  simp only [show (1:ℕ)+64=65 by decide,Finset.prod_const,one_pow,one_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro K hK
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hK)]

lemma weighted64 (T : Finset X) (A : Finset (Finset X))
    (hsub : ∀ S ∈ A, S ⊆ T) {d : ℕ} (hd : ∀ S ∈ A.shatterer, S.card ≤ d) :
    A.card * 64^T.card ≤ 65^T.card * 64^d := by
  have sub : A.shatterer ⊆ T.powerset := by
    intro S hs
    obtain ⟨U,hu,h⟩ := (Finset.mem_shatterer.mp hs).exists_superset
    exact Finset.mem_powerset.mpr (h.trans (hsub U hu))
  calc
    _ ≤ A.shatterer.card * 64^T.card := Nat.mul_le_mul_right _ A.card_le_card_shatterer
    _ = ∑ _S ∈ A.shatterer, 64^T.card := by simp
    _ ≤ ∑ S ∈ A.shatterer, 64^(T.card-S.card) * 64^d := by
      apply Finset.sum_le_sum
      intro S hs
      rw [← pow_add]
      have := hd S hs
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ S ∈ T.powerset, 64^(T.card-S.card) * 64^d :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
    _ = _ := by rw [← Finset.sum_mul,weighted64_sum]

lemma count_cost {n M d : ℕ} (h : 1 ≤ (M:ℚ)*(59/64:ℚ)^n)
    (hm : M * 64^n ≤ 65^n * 64^d) : n ≤ 64*d := by
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at h
  have left : 64^n ≤ M*59^n := by exact_mod_cast h
  have h0 : 4096^n ≤ 3835^n * 64^d := by
    calc
      _ = 64^n * 64^n := by rw [← mul_pow]; rfl
      _ ≤ M*59^n * 64^n := Nat.mul_le_mul_right _ left
      _ = M*64^n * 59^n := by ring
      _ ≤ 65^n * 64^d * 59^n := Nat.mul_le_mul_right _ hm
      _ = _ := by rw [mul_right_comm,← mul_pow]; rfl
  by_contra! hn
  have bad : (4096^64)^n ≤ (3835^64*64)^n := by
    calc
      _ = (4096^n)^64 := by rw [← pow_mul,← pow_mul,mul_comm]
      _ ≤ (3835^n * 64^d)^64 := Nat.pow_le_pow_left h0 _
      _ = (3835^64)^n * 64^(64*d) := by
        rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm n 64,mul_comm d 64]
      _ ≤ (3835^64)^n * 64^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn.le)
      _ = _ := by rw [mul_pow]
  exact (Nat.pow_lt_pow_left (by decide : 3835^64*64 < 4096^64) (by omega : n ≠ 0)).not_ge bad

theorem collision_vc [Fintype Y] [Nonempty Y] {h : Y → X → Bool}
    (hd : VCAtMost (Set.range h) d) (hl : collision S h ≤ (59/64:ℚ)^S.card) :
    S.card ≤ 64*d := by
  exact count_cost ((collision_bound S h).trans (mul_le_mul_of_nonneg_left hl (by positivity)))
    (weighted64 S _ (fun _ hu => sub_patterns hu) (fun U hu => hd U (shatter_patterns hu).2))

variable [Fintype I] {E : X → Finset I}

def UniformVC (E : X → Finset I) (d : ℕ) : Prop :=
  ∀ G : I → Set (X → Bool), (∀ i, VCAtMost (G i) 1) →
    ∀ f : Table X I, VCAtMost (Model E f G) d

theorem finite_lower [Fintype X] (hd : UniformVC E d) : Bound E (64*d) := by
  intro S hs
  let q := 4*(S.card+2)
  let _ : NeZero q := ⟨by unfold q; omega⟩
  obtain ⟨p,f,hc⟩ := collision_witness (q := q) hs le_rfl
  apply collision_vc _ hc
  intro T ht
  apply hd (fun i => Set.range (cut (p i))) (fun i => cut_vc (p i)) f T
  intro b
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := ht b
  exact ⟨_,⟨fun i => cut (p i) (v i),fun i => Set.mem_range_self _,rfl⟩,hv⟩

end SampleCompression.SeedResearch.Support

-- SampleCompressionSupportUniform
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X I : Type} {S : Finset X} {d r : ℕ}

lemma one_patterns {G : Set (X → Bool)} (h : VCAtMost G 1) (T : Finset X) :
    (patterns T G).card ≤ T.card+1 := by
  have sub : (patterns T G).shatterer ⊆ insert ∅ (T.image fun x => {x}) := by
    intro U hu
    obtain ⟨hs,ht⟩ := shatter_patterns hu
    have hh := h _ ht
    by_cases e : U = ∅
    · rw [e]; exact Finset.mem_insert_self _ _
    have he : U.card = 1 := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e); omega
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp he
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨x,hs (Finset.mem_singleton_self _),rfl⟩)
  exact (patterns T G).card_le_card_shatterer.trans ((Finset.card_le_card sub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)))

variable [Fintype I] {E : X → Finset I} {G : I → Set (X → Bool)}

lemma shattered_count {f : Table X I} (hs : Shatters (Model E f G) S)
    {T : Finset X} (ht : T ⊆ S) :
    (2:ℚ)^T.card ≤ ∏ i, ((patterns (fiber E T i) (G i)).card:ℚ) := by
  let P (i : I) := patterns (fiber E T i) (G i)
  let C (v : I → Finset X) := label T (combine E f (fun i x => decide (x ∈ v i)))
  have sub : T.powerset ⊆ (Fintype.piFinset P).image C := by
    intro U hu
    have hU := Finset.mem_powerset.mp hu
    obtain ⟨_,⟨g,hg',rfl⟩,he⟩ := hs (fun x => decide (x ∈ U))
    let v (i) := label (fiber E T i) (g i)
    refine Finset.mem_image.mpr ⟨v,Fintype.mem_piFinset.mpr
      (fun i => mem_patterns _ (hg' i)),?_⟩
    ext x
    by_cases hx : x ∈ T
    · have eq : combine E f (fun i x => decide (x ∈ v i)) x = combine E f g x := by
        unfold combine
        apply congrArg (f x)
        funext i
        by_cases hi : i ∈ E x <;> simp [hi,v,label,fiber,hx]
      change x ∈ T.filter _ ↔ x ∈ U
      rw [Finset.mem_filter,eq,he x (ht hx)]
      simp [hx]
    have hnx : x ∉ U := fun h => hx (hU h)
    simp [C,label,hx,hnx]
  have hc := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_powerset,Fintype.card_piFinset] at hc
  exact_mod_cast hc

lemma model_dense {f : Table X I} (hg : ∀ i, VCAtMost (G i) 1)
    (hs : Shatters (Model E f G) S) : Dense E S := by
  intro T ht
  let P (i : I) := patterns (fiber E T i) (G i)
  have h := shattered_count hs ht
  apply h.trans
  apply prod_mono (fun _ _ => by positivity)
  intro i _
  have hp : (P i).card ≤ degree E T i + 1 := one_patterns (hg i) _
  have he : ((P i).card:ℚ) ≤ (degree E T i : ℚ) + 1 := by exact_mod_cast hp
  unfold volume
  linarith [Nat.cast_nonneg (α := ℚ) (degree E T i)]

theorem upper (h : Bound E d) : UniformVC E d :=
  fun _ hg _ S hs => h S (model_dense hg hs)

noncomputable def extend (S : Finset X) (g : S → Bool) (x : X) :=
  if h : x ∈ S then g ⟨x,h⟩ else false

lemma extend_in (g : S → Bool) (x : S) : extend S g x.val = g x := by
  simp [extend,x.property]

lemma extend_vc {H : Set (S → Bool)} (hh : VCAtMost H d) :
    VCAtMost (extend S '' H) d := by
  intro T ht
  have sub : T ⊆ S := by
    intro x hx
    obtain ⟨_,⟨g,_,rfl⟩,he⟩ := ht (fun _ => true)
    by_contra hn
    simpa [extend,hn] using he x hx
  have h : Shatters H (T.subtype (· ∈ S)) := by
    intro b
    obtain ⟨_,⟨g,hg,rfl⟩,he⟩ := ht (extend S b)
    refine ⟨g,hg,fun x hx => ?_⟩
    simpa only [extend_in] using he x.val (Finset.mem_subtype.mp hx)
  have hc := hh _ h
  rwa [Finset.card_subtype,Finset.filter_eq_self.mpr (fun _ hx => sub hx)] at hc

omit [Fintype I] in
lemma restrict_uniform (hd : UniformVC E d) (S : Finset X) :
    UniformVC (fun x : S => E x.val) d := by
  intro H hh f T ht
  let a : S ↪ X := Function.Embedding.subtype (· ∈ S)
  let g (x : X) (z : I → Bool) := if h : x ∈ S then f ⟨x,h⟩ z else false
  suffices h : Shatters (Model E g (fun i => extend S '' H i)) (T.map a) by
    simpa only [Finset.card_map] using hd _ (fun i => extend_vc (hh i)) g _ h
  intro b
  obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := ht (fun x => b x.val)
  refine ⟨_,⟨fun i => extend S (v i),fun i => ⟨_,hv i,rfl⟩,rfl⟩,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
  change combine E g (fun i => extend S (v i)) y.val = b y.val
  simpa only [combine,g,dite_eq_left y.property,extend_in] using he _ hy

theorem lower (hd : UniformVC E d) : Bound E (64*d) := by
  intro S hs
  let a : S ↪ X := Function.Embedding.subtype (· ∈ S)
  rw [← Finset.card_attach]
  apply finite_lower (restrict_uniform hd S)
  intro T _
  have sub : T.map a ⊆ S := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  have h := hs _ sub
  simp only [volume,degree,Finset.card_map,Finset.filter_map] at h
  exact h

theorem uniform_compress (hd : UniformVC E d) (hr : 0 < r)
    (hl : ∀ i, Compressible (G i) r) (f : Table X I) :
    Compressible (Model E f G) (4096*(r*d)) := by
  rw [show 4096*(r*d) = 64*(r*(64*d)) by ring]
  exact compress (lower hd) hr hl f

end SampleCompression.SeedResearch.Support

-- SampleCompressionSupportCopies
namespace SampleCompression.SeedResearch.Support
open Probe SideInformation
open scoped Classical
variable {X I : Type} {r d : ℕ} {E : X → Finset I}

noncomputable def copies (E : X → Finset I) (a : X → I → Fin r) (x : X) :=
  (E x).image (fun i => (i,a x i))

lemma mem_copies {x : X} {i : I} {j : Fin r} {a : X → I → Fin r} :
    (i,j) ∈ copies E a x ↔ i ∈ E x ∧ a x i = j := by
  simp [copies]

lemma vol_congr {T : Finset X} {A B : X → Finset I} (i : I)
    (h : ∀ x ∈ T, A x = B x) : volume A T i = volume B T i := by
  unfold volume degree
  refine congrArg (fun U : Finset X => 1+2*(U.card:ℚ)) ?_
  apply Finset.filter_congr
  intro y hy
  rw [h y hy]

variable [Fintype I]

def CopiesBound (E : X → Finset I) (r d : ℕ) : Prop :=
  ∀ a : X → I → Fin r, Bound (copies E a) d

lemma change_at {S : Finset X} {a : X → I → Fin r} {z : I × Fin r → ℚ}
    (h : Certificate (copies E a) S z) {x : X} (hx : x ∉ S) (b : I → Fin r) :
    Certificate (copies E (Function.update a x b)) S z := by
  refine ⟨h.1,h.2.1,fun T ht => ?_⟩
  have he (i : I × Fin r) :
      volume (copies E (Function.update a x b)) T i = volume (copies E a) T i := by
    apply vol_congr
    intro y hy
    have ne : y ≠ x := by rintro rfl; exact hx (ht hy)
    simp only [copies,Function.update_of_ne ne]
  simp_rw [he]
  exact h.2.2 T ht

theorem prices (hd : CopiesBound E r d) (hr : 0 < r) :
    ∃ S : Finset X, ∃ w : I → ℚ, S.card ≤ d ∧ (∀ i, 1 ≤ w i) ∧
      (∏ i, w i)^r ≤ 4^d ∧ ∀ x ∉ S, cost w (E x) < 1/2 := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let P (n : ℕ) := ∃ S : Finset X, ∃ a : X → I → Fin r, ∃ z,
    Certificate (copies E a) S z ∧ S.card = n
  have base : P 0 := by
    refine ⟨∅,fun _ _ => 0,fun _ => 1,⟨by simp,by simp,?_⟩,rfl⟩
    intro T ht
    have e := Finset.subset_empty.mp ht
    simp [e,volume,degree]
  obtain ⟨S,a,z,h,eq⟩ := Nat.findGreatest_spec (Nat.zero_le d) base
  have le := hd a S h.dense
  choose b _ hb using fun i : I =>
    Finset.exists_min_image Finset.univ (fun j : Fin r => z (i,j)) Finset.univ_nonempty
  let w (i) := z (i,b i)
  refine ⟨S,w,le,fun i => h.1 _,?_,?_⟩
  · have hp : (∏ i, w i)^r = ∏ p : I × Fin r, w p.1 := by
      rw [Fintype.prod_prod_type]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow]
    rw [hp]
    apply le_trans _ (h.2.1.trans (pow_le_pow_right₀ (by norm_num) le))
    exact prod_mono (fun i _ => (by norm_num : (0:ℚ) ≤ 1).trans (h.1 _))
      (fun i _ => hb _ _ (Finset.mem_univ _))
  intro x hx
  by_contra! he
  have hc : cost z (copies E (Function.update a x b) x) = cost w (E x) := by
    simp only [cost,copies,Function.update_self]
    exact Finset.sum_image (fun i _ k _ h => congrArg Prod.fst h)
  rw [← hc] at he
  obtain ⟨v,hv⟩ := (change_at h hx b).extend hx he
  have hn := Nat.le_findGreatest (P := P) (hd _ _ hv.dense) ⟨_,_,_,hv,rfl⟩
  rw [Finset.card_insert_of_notMem hx] at hn
  omega

theorem split_copies (hd : CopiesBound E r d) (hr : 0 < r) :
    ∃ F : Finset X, ∃ w, F.card ≤ d ∧ Cheap (remove E F) w (2*d/r) := by
  obtain ⟨F,w,hf,hw,hp,hx⟩ := prices hd hr
  let b := 2*d/r
  have low (x) : cost w (remove E F x) < 1/2 := by
    unfold remove
    split
    · norm_num [cost]
    exact hx x (by assumption)
  have small : ∏ i, w i < (2:ℚ)^(b+1) := by
    by_contra! h
    have he := (pow_le_pow_left₀ (by positivity) h r).trans hp
    rw [← pow_mul,mul_comm (b+1) r,show (4:ℚ) = 2^2 by norm_num,← pow_mul] at he
    exact (Nat.lt_mul_div_succ (2*d) hr).not_ge
      ((pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp he)
  by_cases hb : b = 0
  · rw [hb,pow_one] at small
    have empty (x) : remove E F x = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have nn (j) : 0 ≤ (w j)⁻¹ := inv_nonneg.mpr (by linarith [hw j])
      have hh : (w i)⁻¹ < 1/2 :=
        lt_of_le_of_lt (Finset.single_le_sum (fun j _ => nn j) hi) (low x)
      rw [← one_div,div_lt_div_iff₀ (by linarith [hw i]) (by norm_num)] at hh
      have hle : w i ≤ ∏ j, w j := by
        calc
          _ = ∏ j, if i = j then w j else 1 := by simp
          _ ≤ _ := by
            apply prod_mono
            · intro j _; split <;> linarith [hw j]
            intro j _
            split
            · exact le_rfl
            exact hw _
      linarith
    refine ⟨F,fun _ => 1,hf,fun _ => le_rfl,?_,?_⟩
    · change _ ≤ (4:ℚ)^b
      simp [hb]
    intro x
    rw [empty]
    norm_num [cost]
  refine ⟨F,w,hf,hw,small.le.trans ?_,low⟩
  change _ ≤ (4:ℚ)^b
  rw [show (4:ℚ) = 2^2 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem compress_copies {G : I → Set (X → Bool)} (hd : CopiesBound E r d) (hr : 0 < r)
    (hl : ∀ i, Compressible (G i) r) (f : Table X I) :
    Compressible (Model E f G) (124*d) := by
  obtain ⟨F,w,hf,h⟩ := split_copies hd hr
  have side := residual h hr hl f
  have le := Nat.mul_div_le (2*d) r
  have eq : r*(2*(2*d/r)) = 2*(r*(2*d/r)) := by ring
  by_cases hz : d = 0
  · subst d
    simp only [mul_zero,Nat.zero_div] at side ⊢
    exact compressible_mono (restore F (zeroBits side)) (by omega)
  apply compressible_mono (restore F (eliminate_all FiniteTransport.bit_elimination side))
  omega

end SampleCompression.SeedResearch.Support

-- SampleCompressionSupportPartition
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X I : Type} {r d : ℕ} {E : X → Finset I}

def mix (b : X → Fin r) (H : Fin r → Set (X → Bool)) : Set (X → Bool) :=
  {g | ∃ v : Fin r → X → Bool, (∀ j, v j ∈ H j) ∧ g = fun x => v (b x) x}

lemma mix_vc (b : X → Fin r) {H : Fin r → Set (X → Bool)}
    (hv : ∀ j, VCAtMost (H j) 1) : VCAtMost (mix b H) r := by
  intro S hs
  have he (j) : Shatters (H j) (S.filter fun x => b x = j) := by
    intro u
    obtain ⟨_,⟨v,hh,rfl⟩,fit⟩ := hs u
    refine ⟨v j,hh j,fun x hx => ?_⟩
    obtain ⟨hx,hj⟩ := Finset.mem_filter.mp hx
    simpa only [hj] using fit x hx
  rw [Finset.card_eq_sum_card_fiberwise (f := b) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact (Finset.sum_le_sum (fun j _ => hv j _ (he j))).trans_eq (by simp)

lemma mix_code (b : X → Fin r) {H : Fin r → Set (X → Bool)}
    (hv : ∀ j, VCAtMost (H j) 1) : Compressible (mix b H) r := by
  choose c u good using fun j => VCOne.compress_one (hv j)
  let part (S : Sample X) (j) := S.filter fun p => b p.1 = j
  let take (S : Sample X) := Finset.univ.biUnion fun j => c j (part S j)
  refine ⟨take,fun K x => u (b x) (part K (b x)) x,?_⟩
  rintro S ⟨_,⟨v,hv',rfl⟩,fit⟩
  have real (j) : Realizable (H j) (part S j) := by
    refine ⟨v j,hv' j,fun x y h => ?_⟩
    obtain ⟨hx,hj⟩ := Finset.mem_filter.mp h
    change b x = j at hj
    simpa only [hj] using fit x y hx
  have eq (j) : part (take S) j = c j (part S j) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hj⟩ := Finset.mem_filter.mp hp
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
      have he := (Finset.mem_filter.mp ((good i _ (real i)).1 hi)).2
      rwa [← hj,he]
    intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hp⟩,
      (Finset.mem_filter.mp ((good j _ (real j)).1 hp)).2⟩
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp ((good i _ (real i)).1 hi)).1
  · exact (Finset.card_biUnion_le_card_mul Finset.univ (fun j => c j (part S j)) 1
      (fun i _ => (good i _ (real i)).2.1)).trans_eq (by simp)
  intro x y hx
  change u (b x) (part (take S) (b x)) x = y
  rw [eq]
  exact (good _ _ (real _)).2.2 x y (Finset.mem_filter.mpr ⟨hx,rfl⟩)

def Test (E : X → Finset I) (r d : ℕ) : Prop :=
  ∀ H : I → Set (X → Bool), (∀ i, VCAtMost (H i) r) → (∀ i, Compressible (H i) r) →
    ∀ f : Table X I, VCAtMost (Model E f H) d

lemma test_copies (ht : Test E r d) (a : X → I → Fin r) : UniformVC (copies E a) d := by
  intro G hg f S hs
  let H (i) := mix (fun x => a x i) (fun j => G (i,j))
  let g (x : X) (v : I → Bool) := f x (fun p => if a x p.1 = p.2 then v p.1 else false)
  apply ht H (fun i => mix_vc _ (fun j => hg (i,j)))
    (fun i => mix_code _ (fun j => hg (i,j))) g S
  intro b
  obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := hs b
  let w (i) (x) := v (i,a x i) x
  refine ⟨_,⟨w,fun i => ⟨fun j => v (i,j),fun j => hv _,rfl⟩,rfl⟩,?_⟩
  intro x hx
  apply Eq.trans _ (he x hx)
  unfold combine g
  apply congrArg (f x)
  funext p
  obtain ⟨i,j⟩ := p
  by_cases hj : a x i = j <;> simp [mem_copies,w,hj]

variable [Fintype I]

theorem copies_lower (ht : Test E r d) : CopiesBound E r (64*d) :=
  fun a => lower (test_copies ht a)

theorem transfer {G : I → Set (X → Bool)} (ht : Test E r d) (hr : 0 < r)
    (hl : ∀ i, Compressible (G i) r) (f : Table X I) :
    Compressible (Model E f G) (7936*d) := by
  rw [show 7936*d = 124*(64*d) by ring]
  exact compress_copies (copies_lower ht) hr hl f

end SampleCompression.SeedResearch.Support

-- SampleCompressionSupportGrowth
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X I : Type} {r d : ℕ} {E : X → Finset I}

lemma growth_vc {H : Set (X → Bool)} (h : VCAtMost H r) (T : Finset X)
    {m : ℚ} (hm : 1 ≤ m) :
    ((patterns T H).card:ℚ) ≤ m^r * (m⁻¹+1)^T.card := by
  let A := (patterns T H).shatterer
  have hp : 0 < m := by linarith
  have sub : A ⊆ T.powerset :=
    fun _ hu => Finset.mem_powerset.mpr (shatter_patterns hu).1
  have eq : ∑ U ∈ T.powerset, (m⁻¹)^U.card = (m⁻¹+1)^T.card := by
    simpa only [Finset.prod_const,one_pow,mul_one] using
      (Finset.prod_add (fun _ : X => m⁻¹) (fun _ => 1) T).symm
  calc
    _ ≤ (A.card:ℚ) := by exact_mod_cast (patterns T H).card_le_card_shatterer
    _ = ∑ _U ∈ A, (1:ℚ) := by simp
    _ ≤ ∑ U ∈ A, m^r * (m⁻¹)^U.card := by
      apply Finset.sum_le_sum
      intro U hu
      rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
      exact pow_le_pow_right₀ hm (h _ (shatter_patterns hu).2)
    _ ≤ ∑ U ∈ T.powerset, m^r * (m⁻¹)^U.card :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = _ := by rw [← Finset.mul_sum,eq]

lemma small_sum {a : I → ℚ} (ha : ∀ i, 0 ≤ a i) (V : Finset I) :
    (∏ i ∈ V, (a i+1)) * (1 - ∑ i ∈ V, a i) ≤ 1 := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert j V hj ih =>
    rw [Finset.prod_insert hj,Finset.sum_insert hj,mul_comm (a j+1),mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left
    · nlinarith [sq_nonneg (a j),mul_nonneg (ha j) (Finset.sum_nonneg (s := V) (fun i _ => ha i))]
    exact Finset.prod_nonneg (fun i _ => by linarith [ha i])

variable {w : I → ℚ}

lemma cheap_factor (hw : ∀ i, 1 ≤ w i) {V : Finset I} (hv : cost w V < 1/2) :
    ∏ i ∈ V, ((w i ^ 2)⁻¹+1) ≤ 4/3 := by
  have hp (i) : 0 < w i := by linarith [hw i]
  have hn (i) : 0 ≤ (w i)⁻¹ := inv_nonneg.mpr (hp i).le
  have he : ∑ i ∈ V, (w i ^ 2)⁻¹ ≤ 1/4 := by
    calc
      _ ≤ ∑ i ∈ V, (w i)⁻¹ * (1/2) := by
        apply Finset.sum_le_sum
        intro i hi
        have hh : (w i)⁻¹ ≤ 1/2 := (Finset.single_le_sum (fun j _ => hn j) hi).trans hv.le
        rw [← inv_pow,pow_two]
        exact mul_le_mul_of_nonneg_left hh (hn i)
      _ = cost w V * (1/2) := by rw [← Finset.sum_mul,cost]
      _ ≤ _ := by linarith
  have lim := small_sum (a := fun i => (w i ^ 2)⁻¹) (by intro i; positivity) V
  have np : 0 ≤ ∏ i ∈ V, ((w i ^ 2)⁻¹+1) := Finset.prod_nonneg (fun i _ => by positivity)
  linarith [mul_le_mul_of_nonneg_left he np]

variable [Fintype I]

lemma cheap_product {T : Finset X} (hw : ∀ i, 1 ≤ w i)
    (hx : ∀ x ∈ T, cost w (E x) < 1/2) :
    ∏ i, ((w i ^ 2)⁻¹+1)^(fiber E T i).card ≤ (4/3:ℚ)^T.card := by
  let a (i : I) := (w i ^ 2)⁻¹+1
  have eq (i) : (a i)^(fiber E T i).card = ∏ x ∈ T, if i ∈ E x then a i else 1 := by
    rw [← Finset.prod_filter,Finset.prod_const]
    rfl
  change ∏ i, (a i)^(fiber E T i).card ≤ _
  simp_rw [eq]
  rw [Finset.prod_comm,← Finset.prod_const]
  simp only [Finset.prod_ite_mem,Finset.univ_inter]
  apply prod_mono
  · exact fun _ _ => Finset.prod_nonneg (fun _ _ => by unfold a; positivity)
  exact fun x hx' => cheap_factor hw (hx x hx')

theorem copies_upper {G : I → Set (X → Bool)} (hd : CopiesBound E r d) (hr : 0 < r)
    (hv : ∀ i, VCAtMost (G i) r) (f : Table X I) : VCAtMost (Model E f G) (8*d) := by
  obtain ⟨F,w,hf,hw,hp,hx⟩ := prices hd hr
  intro S hs
  let T := S \ F
  have good (x) (h : x ∈ T) : cost w (E x) < 1/2 := hx x (Finset.mem_sdiff.mp h).2
  have pr : ∏ i, (w i ^ 2)^r ≤ (16:ℚ)^d := by
    rw [Finset.prod_pow,Finset.prod_pow,← pow_mul,mul_comm 2 r,pow_mul]
    apply le_trans (pow_le_pow_left₀ (pow_nonneg (Finset.prod_nonneg
      (fun i _ => by linarith [hw i])) r) hp 2)
    rw [← pow_mul,mul_comm d 2,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have lim : (2:ℚ)^T.card ≤ 16^d * (4/3:ℚ)^T.card := by
    apply (shattered_count hs (show T ⊆ S from Finset.sdiff_subset)).trans
    apply le_trans (prod_mono (fun _ _ => by positivity)
      (fun i _ => growth_vc (hv i) _ (show 1 ≤ w i ^ 2 by nlinarith [hw i])))
    rw [Finset.prod_mul_distrib]
    exact mul_le_mul pr (cheap_product hw good)
      (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
  have he : (3/2:ℚ)^T.card ≤ (3/2:ℚ)^(7*d) := by
    rw [show (3/2:ℚ) = 2/(4/3) by norm_num,div_pow,div_le_iff₀ (by positivity),pow_mul]
    exact lim.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))
  have le := (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<3/2)).mp he
  have sub := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := F))
  have eq : T.card + (S ∩ F).card = S.card := Finset.card_sdiff_add_card_inter S F
  omega

end SampleCompression.SeedResearch.Support

-- SampleCompressionSupportExtremal
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X I : Type} {r d k : ℕ} {E : X → Finset I}

theorem vc_from_code {H : Set (X → Bool)} (h : Compressible H k) :
    VCAtMost H (6*k) := by
  intro S hs
  have hu : Compactness.Restrict H S = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨f,hf,he⟩ := hs (extend S g)
    refine ⟨f,hf,?_⟩
    funext x
    exact (he _ x.property).trans (extend_in g x)
  have hc := Compactness.compressible_restrict h S
  rw [hu] at hc
  have hf := FiniteTransport.compressible_equiv (Fintype.equivFin S) hc
  have h' : FiniteTransport.PullClass (Fintype.equivFin S) Set.univ = Set.univ := rfl
  rw [h'] at hf
  simpa only [Fintype.card_coe] using full_cube_linear_lower hf

def CodeBound (E : X → Finset I) (r k : ℕ) : Prop :=
  ∀ G : I → Set (X → Bool), (∀ i, Compressible (G i) r) →
    ∀ f : Table X I, Compressible (Model E f G) k

def VCBound (E : X → Finset I) (r d : ℕ) : Prop :=
  ∀ G : I → Set (X → Bool), (∀ i, VCAtMost (G i) r) →
    ∀ f : Table X I, VCAtMost (Model E f G) d

variable [Fintype I]

lemma dense_finite (E : X → Finset I) :
    Bound E ((2*Fintype.card I+3)^2) := by
  intro S hs
  let m := Fintype.card I
  let t := 2*m+3
  by_contra! h
  obtain ⟨T,ht,he⟩ := Finset.exists_subset_card_eq h.le
  change T.card = t^2 at he
  have hb : 1+2*t^2 ≤ 2^(2+2*t) := by
    have h1 : 1 ≤ t := by unfold t; omega
    have h2 : t^2 ≤ (2^t)^2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    rw [pow_add,mul_comm 2 t,pow_mul 2 t 2]
    nlinarith
  have hv (i : I) : volume E T i ≤ (2:ℚ)^(2+2*t) := by
    have hl : degree E T i ≤ t^2 := (Finset.card_filter_le _ _).trans_eq he
    unfold volume
    exact_mod_cast (show 1+2*degree E T i ≤ 2^(2+2*t) by omega)
  have lim := (hs T ht).trans (prod_mono (fun i _ => by linarith [vol_one E T i])
    (fun i _ => hv i))
  rw [he,Finset.prod_const,Finset.card_univ,← pow_mul] at lim
  have bad := (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp lim
  change t^2 ≤ (2+2*t)*m at bad
  unfold t at bad
  nlinarith

lemma bounded (E : X → Finset I) (r : ℕ) : ∃ d, CopiesBound E r d :=
  ⟨(2*Fintype.card (I × Fin r)+3)^2,fun _ => dense_finite _⟩

noncomputable def rank (E : X → Finset I) (r : ℕ) := Nat.find (bounded E r)

theorem rank_spec (E : X → Finset I) (r : ℕ) : CopiesBound E r (rank E r) :=
  Nat.find_spec (bounded E r)

theorem extremal (E : X → Finset I) (hr : 0 < r) :
    VCBound E r (8*rank E r) ∧ CodeBound E r (124*rank E r) ∧
    (∀ d, Test E r d → rank E r ≤ 64*d) ∧
    (∀ k, CodeBound E r k → rank E r ≤ 384*k) := by
  refine ⟨fun _ hv => copies_upper (rank_spec E r) hr hv,
    fun _ hc => compress_copies (rank_spec E r) hr hc,?_,?_⟩
  · exact fun _ ht => Nat.find_min' (bounded E r) (copies_lower ht)
  intro k hc
  have ht : Test E r (6*k) := fun G _ hg f => vc_from_code (hc G hg f)
  rw [show 384*k = 64*(6*k) by ring]
  exact Nat.find_min' (bounded E r) (copies_lower ht)

end SampleCompression.SeedResearch.Support

-- SampleCompressionSupportGap
namespace SampleCompression.SeedResearch.Support
open Probe
open scoped Classical
variable {X : Type} [Fintype X]

def full (X : Type) [Fintype X] (_ : X) : Finset (Option X) := Finset.univ

def binary (X : Type) (_ : Option X) := ConstantClass X

def sensitive {I : Type} (f : Table X I) :=
  ∀ x i, ∃ v w : I → Bool, (∀ j, j ≠ i → v j = w j) ∧ f x v ≠ f x w

noncomputable def conjunction (_ : X) (z : Option X → Bool) : Bool :=
  decide (∀ i, z i = true)

noncomputable def toggle (x : X) (z : Option X → Bool) : Bool :=
  if z none then !(decide (∀ y, z (some y) = true)) else z (some x)

lemma gates : sensitive (conjunction (X := X)) ∧ sensitive (toggle (X := X)) := by
  constructor
  · intro x i
    refine ⟨fun _ => true,fun j => decide (j ≠ i),fun j hj => by simp [hj],?_⟩
    simp [conjunction]
  intro x i
  refine ⟨fun _ => true,fun j => decide (j ≠ i),fun j hj => by simp [hj],?_⟩
  cases i <;> simp [toggle]

theorem gap (X : Type) [Fintype X] :
    rank (full X) 1 = Fintype.card X ∧
    Model (full X) conjunction (binary X) = ConstantClass X ∧
    Shatters (Model (full X) toggle (binary X)) Finset.univ := by
  have sh : Shatters (Model (full X) toggle (binary X)) Finset.univ := by
    intro b
    let v (i : Option X) := Option.elim i false b
    refine ⟨_,⟨fun i _ => v i,fun i => ⟨v i,fun _ => rfl⟩,rfl⟩,?_⟩
    intro x _
    simp [combine,full,toggle,v]
  refine ⟨?_,?_,sh⟩
  · apply le_antisymm
    · exact Nat.find_min' (bounded _ _) (fun _ S _ => Finset.card_le_univ S)
    let a (_ : X) (_ : Option X) := (0 : Fin 1)
    let f (x : X) (z : Option X × Fin 1 → Bool) := z (some x,0)
    have h : Shatters (Model (copies (full X) a) f (fun _ => ConstantClass X)) Finset.univ := by
      intro b
      let v (i : Option X × Fin 1) := Option.elim i.1 false b
      refine ⟨_,⟨fun i _ => v i,fun i => ⟨v i,fun _ => rfl⟩,rfl⟩,?_⟩
      intro x _
      simp [combine,f,mem_copies,full,a,v]
    simpa only [Finset.card_univ] using
      rank_spec (full X) 1 a _ (model_dense (fun _ => constantClass_vc_one _) h)
  ext g
  constructor
  · rintro ⟨v,hv,rfl⟩
    choose c hc using hv
    refine ⟨decide (∀ i, c i = true),fun x => ?_⟩
    simp [combine,full,conjunction,hc]
  rintro ⟨b,hb⟩
  refine ⟨fun _ _ => b,fun _ => ⟨b,fun _ => rfl⟩,?_⟩
  funext x
  simp [combine,full,conjunction,hb]

end SampleCompression.SeedResearch.Support

-- SampleCompressionExchangeOrder
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X : Type} {H : Set (X → Bool)} {k : ℕ} {T S : Sample X}
variable {F : Finset (Sample X)}

def Fresh (T : Sample X) (x : X) := ∀ b, (x,b) ∉ T

noncomputable def swapIn (T : Sample X) (p : X × Bool) (x : X) (b : Bool) :=
  insert (x,b) (T.erase p)

def Legal (H : Set (X → Bool)) (k : ℕ) (T : Sample X) :=
  Realizable H T ∧ T.card = k

def Move (H : Set (X → Bool)) (F : Finset (Sample X)) (T : Sample X) (x : X) :=
  Fresh T x ∧ ∀ b, Realizable H (insert (x,b) T) ∧ ∀ p ∈ T, swapIn T p x b ∈ F

structure Core (H : Set (X → Bool)) (k : ℕ) (F : Finset (Sample X)) : Prop where
  nonempty : F.Nonempty
  legal : ∀ T ∈ F, Legal H k T
  move : ∀ T ∈ F, ∃ x, Move H F T x

def Priority (H : Set (X → Bool)) (F : Finset (Sample X)) (s : Sample X → ℕ) :=
  ∀ T ∈ F, ∀ x, Move H F T x → ∃ b, ∃ p ∈ T, s T < s (swapIn T p x b)

lemma peel (hn : ∀ A, ¬ Core H k A) (hl : ∀ T ∈ F, Legal H k T) :
    ∃ s, Priority H F s := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases h : F.Nonempty
    · have hbad : ¬ ∀ T ∈ F, ∃ x, Move H F T x :=
        fun he => hn F ⟨h,hl,he⟩
      push Not at hbad
      obtain ⟨U,hu,stop⟩ := hbad
      obtain ⟨s,hs⟩ := ih (F.erase U) (Finset.erase_ssubset hu)
        (fun T ht => hl T (Finset.mem_of_mem_erase ht))
      let m := F.sup s + 1
      let v (T) := if T = U then m else s T
      refine ⟨v,fun T ht x hx => ?_⟩
      have tu : T ≠ U := by rintro rfl; exact stop x hx
      by_cases hit : ∃ b, ∃ p ∈ T, swapIn T p x b = U
      · obtain ⟨b,p,hp,eq⟩ := hit
        refine ⟨b,p,hp,?_⟩
        simp only [v,eq,tu,ite_false,ite_true]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := s) ht)
      push Not at hit
      have he : Move H (F.erase U) T x :=
        ⟨hx.1,fun b => ⟨(hx.2 b).1,fun p hp =>
          Finset.mem_erase.mpr ⟨hit b p hp,(hx.2 b).2 p hp⟩⟩⟩
      obtain ⟨b,p,hp,lt⟩ := hs T (Finset.mem_erase.mpr ⟨tu,ht⟩) x he
      exact ⟨b,p,hp,by simpa only [v,ite_eq_right tu,ite_eq_right (hit b p hp)] using lt⟩
    exact ⟨fun _ => 0,fun T ht => (h ⟨T,ht⟩).elim⟩

noncomputable def layer [Fintype X] (H : Set (X → Bool)) (k : ℕ) :=
  Finset.univ.filter (Legal H k)

@[simp] lemma mem_layer [Fintype X] : T ∈ layer H k ↔ Legal H k T := by simp [layer]

theorem priority_iff [Fintype X] :
    (∃ s, Priority H (layer H k) s) ↔ ∀ A, ¬ Core H k A := by
  refine ⟨?_,fun hn => peel hn (fun _ h => mem_layer.mp h)⟩
  rintro ⟨s,hs⟩ A ha
  obtain ⟨T,ht,hm⟩ := Finset.exists_max_image _ s ha.nonempty
  obtain ⟨x,hx⟩ := ha.move _ ht
  have he : Move H (layer H k) T x :=
    ⟨hx.1,fun b => ⟨(hx.2 b).1,fun p hp =>
      mem_layer.mpr (ha.legal _ ((hx.2 b).2 p hp))⟩⟩
  obtain ⟨b,p,hp,lt⟩ := hs _ (mem_layer.mpr (ha.legal _ ht)) _ he
  exact lt.not_ge (hm _ ((hx.2 b).2 p hp))

def Best (s : Sample X → ℕ) (T S : Sample X) :=
  T ⊆ S ∧ ∀ U ⊆ S, U.card = T.card → s U ≤ s T

lemma below (h : Realizable H S) (sub : T ⊆ S) : Realizable H T := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,fun _ _ hx => he _ _ (sub hx)⟩

lemma swap_sub {p : X × Bool} {x : X} {b : Bool} (ht : T ⊆ S) (hx : (x,b) ∈ S) :
    swapIn T p x b ⊆ S := Finset.insert_subset hx ((Finset.erase_subset _ _).trans ht)

lemma swap_card {x : X} (hx : Fresh T x) (b : Bool) {p : X × Bool} (hp : p ∈ T) :
    (swapIn T p x b).card = T.card := by
  rw [swapIn,Finset.card_insert_of_notMem (fun h => hx b (Finset.mem_of_mem_erase h)),
    Finset.card_erase_add_one hp]

lemma agree [Fintype X] {s : Sample X → ℕ} (hs : Priority H (layer H k) s)
    (ht : Legal H k T) {x : X}
    (h : ∀ b, ∃ S, Realizable H S ∧ Best s T S ∧ (x,b) ∈ S) : False := by
  choose A ha hm hy using h
  have hx : Fresh T x := by
    intro b hb
    obtain ⟨f,_,fit⟩ := ha (!b)
    have hh := (fit x b ((hm (!b)).1 hb)).symm.trans (fit x _ (hy (!b)))
    cases b <;> contradiction
  have mv : Move H (layer H k) T x := by
    refine ⟨hx,fun b => ⟨below (ha b) (Finset.insert_subset (hy b) (hm b).1),?_⟩⟩
    intro p hp
    exact mem_layer.mpr ⟨below (ha b) (swap_sub (hm b).1 (hy b)),
      (swap_card hx b hp).trans ht.2⟩
  obtain ⟨b,p,hp,lt⟩ := hs T (mem_layer.mpr ht) x mv
  exact lt.not_ge ((hm b).2 _ (swap_sub (hm b).1 (hy b)) (swap_card hx b hp))

theorem compress [Fintype X] (hn : ∀ A, ¬ Core H k A) : Compressible H k := by
  obtain ⟨s,hs⟩ := priority_iff.mpr hn
  let out (T : Sample X) (x : X) : Bool :=
    if T.card < k then decide ((x,true) ∈ T)
    else decide (∃ S, Realizable H S ∧ Best s T S ∧ (x,true) ∈ S)
  have pick (S) (hr : Realizable H S) :
      ∃ T ⊆ S, T.card ≤ k ∧ Fits (out T) S := by
    by_cases small : S.card < k
    · refine ⟨S,Finset.Subset.refl _,small.le,?_⟩
      intro x b hx
      simp only [out,ite_eq_left small]
      cases b with
      | true => exact decide_eq_true hx
      | false =>
        obtain ⟨f,_,hf⟩ := hr
        exact decide_eq_false (fun ht => Bool.false_ne_true
          ((hf _ _ hx).symm.trans (hf _ _ ht)))
    obtain ⟨T,ht,hm⟩ := Finset.exists_max_image _ s
      (Finset.powersetCard_nonempty.mpr (le_of_not_gt small))
    obtain ⟨sub,hc⟩ := Finset.mem_powersetCard.mp ht
    have hb : Best s T S := ⟨sub,fun U hu eq =>
      hm U (Finset.mem_powersetCard.mpr ⟨hu,eq.trans hc⟩)⟩
    refine ⟨T,sub,hc.le,fun x b hx => ?_⟩
    simp only [out,ite_eq_right (not_lt.mpr hc.ge)]
    cases b with
    | true => exact decide_eq_true ⟨S,hr,hb,hx⟩
    | false =>
      apply decide_eq_false
      intro he
      apply agree (x := x) hs ⟨below hr sub,hc⟩
      intro b
      cases b
      · exact ⟨S,hr,hb,hx⟩
      exact he
  refine ⟨fun S => if h : Realizable H S then Classical.choose (pick S h) else ∅,out,?_⟩
  intro S hr
  simpa only [dite_eq_left hr] using Classical.choose_spec (pick S hr)

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeFlow
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {A : Type} [Fintype A] [Nonempty A]

theorem stationary (P : A → A → ℚ) (c : ℚ) (hc : 0 ≤ c)
    (hp : ∀ i j, 0 ≤ P i j) (row : ∀ i, ∑ j, P i j = c) :
    ∃ w : A → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ j, ∑ i, w i * P i j = c * w j := by
  let L : (A → ℚ) →ₗ[ℚ] (A → ℚ) :=
    { toFun := fun v j => (∑ i, v i * P i j) - c*v j
      map_add' := by
        intro u v
        ext j
        simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
        ring
      map_smul' := by
        intro a u
        ext j
        simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,RingHom.id_apply]
        ring }
  have total (v : A → ℚ) : ∑ j, ∑ i, v i * P i j = ∑ j, c * v j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum,row,mul_comm]
  have bad : ¬ Function.Surjective L := by
    intro h
    obtain ⟨u,hu⟩ := h (fun _ => 1)
    have hz : ∑ j, L u j = 0 := by
      change ∑ j, ((∑ i, u i * P i j) - c*u j) = 0
      rw [Finset.sum_sub_distrib,total,sub_self]
    rw [hu,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hz
    exact (by positivity : (Fintype.card A : ℚ) ≠ 0) hz
  have nad : ¬ Function.Injective L := fun h => bad (LinearMap.injective_iff_surjective.mp h)
  unfold Function.Injective at nad
  push Not at nad
  obtain ⟨a,b,hab,ne⟩ := nad
  let v := a-b
  have hv : L v = 0 := by rw [show v = a-b from rfl,map_sub,hab,sub_self]
  have le (j : A) : c*|v j| ≤ ∑ i, |v i| * P i j := by
    have h : (∑ i, v i * P i j) - c*v j = 0 := congrFun hv j
    have e (i : A) : |v i| * P i j = |v i*P i j| := by rw [abs_mul,abs_of_nonneg (hp i j)]
    rw [← abs_of_nonneg hc,← abs_mul,← sub_eq_zero.mp h]
    simp_rw [e]
    exact Finset.abs_sum_le_sum_abs _ _
  have eq := (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp (total (fun i => |v i|)).symm
  have nz : v ≠ 0 := sub_ne_zero.mpr ne
  have ex : ∃ i, v i ≠ 0 := Function.ne_iff.mp nz
  obtain ⟨i,hi⟩ := ex
  let z := ∑ j, |v j|
  have pos : 0 < z := Finset.sum_pos' (fun _ _ => abs_nonneg _)
    ⟨i,Finset.mem_univ i,abs_pos.mpr hi⟩
  refine ⟨fun j => |v j|/z,fun _ => by positivity,?_,fun j => ?_⟩
  · simp only [div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ pos.ne'
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [← eq j (Finset.mem_univ j),mul_assoc]

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeSlice
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X : Type} {H : Set (X → Bool)} {k : ℕ} {F : Finset (Sample X)}

def Flow (F : Finset (Sample X)) (k : ℕ) (x : ↥F → X) (w : ↥F → ℚ) :=
  ∀ g : Sample X → ℚ, (2*(k:ℚ)) * (∑ t, w t * g t.val) =
    ∑ t, w t * ∑ p ∈ t.val, (g (swapIn t.val p (x t) false) + g (swapIn t.val p (x t) true))

lemma Core.flow (h : Core H k F) :
    ∃ (x : ↥F → X) (w : ↥F → ℚ), (∀ t, Move H F t.val (x t)) ∧
      (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧ Flow F k x w := by
  let _ : Nonempty ↥F := h.nonempty.to_subtype
  choose x hx using fun t : ↥F => h.move t.val t.property
  let atB (t u : ↥F) (p : X × Bool) (b : Bool) : ℚ :=
    if swapIn t.val p (x t) b = u.val then 1 else 0
  let P (t u : ↥F) := ∑ p ∈ t.val, (atB t u p false + atB t u p true)
  have pos (t u) : 0 ≤ P t u := by
    apply Finset.sum_nonneg
    intro p _
    unfold atB
    split <;> split <;> norm_num
  have step (t : ↥F) (g : Sample X → ℚ) : ∑ u, P t u * g u.val =
      ∑ p ∈ t.val, (g (swapIn t.val p (x t) false) + g (swapIn t.val p (x t) true)) := by
    unfold P
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    have one (b : Bool) : ∑ u : ↥F, atB t u p b * g u.val = g (swapIn t.val p (x t) b) := by
      let v : ↥F := ⟨_,((hx t).2 b).2 p hp⟩
      rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
      · simp [atB,v]
      intro u _ ne
      have nu : swapIn t.val p (x t) b ≠ u.val := fun e => ne (Subtype.ext e.symm)
      simp [atB,nu]
    simp only [add_mul,Finset.sum_add_distrib,one]
  have row (t) : ∑ u, P t u = 2*(k:ℚ) := by
    simpa [one_add_one_eq_two,(h.legal t.val t.property).2,mul_comm] using
      step t (fun _ => 1)
  obtain ⟨w,hw,hs,he⟩ := stationary P _ (by positivity) pos row
  refine ⟨x,w,hx,hw,hs,fun g => ?_⟩
  simp_rw [← step _ g]
  rw [Finset.mul_sum]
  simp only [← mul_assoc,← he,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeTrace
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X : Type} {H : Set (X → Bool)} {k : ℕ} {F : Finset (Sample X)}
variable {T : Sample X} {D : Finset X} {f : X × Bool → ℚ}

noncomputable def test (f : X × Bool → ℚ) (D : Finset X) (T : Sample X) :=
  ∏ p ∈ T, if p.1 ∈ D then f p else 1

lemma unique (hr : Realizable H T) {p q : X × Bool} (hp : p ∈ T) (hq : q ∈ T)
    (he : p.1 = q.1) : p = q := by
  obtain ⟨g,_,hg⟩ := hr
  exact Prod.ext he ((hg _ _ hp).symm.trans ((congrArg g he).trans (hg _ _ hq)))

lemma drop_input (hr : Realizable H T) {p} (hp : p ∈ T) :
    test f (D.erase p.1) T = test f D (T.erase p) := by
  unfold test
  rw [← Finset.prod_erase_mul T _ hp,ite_eq_right (Finset.notMem_erase _ _),mul_one]
  apply Finset.prod_congr rfl
  intro q hq
  obtain ⟨ne,hq⟩ := Finset.mem_erase.mp hq
  have hn : q.1 ≠ p.1 := fun he => ne (unique hr hq hp he)
  simp [hn]

lemma delete_sum (hr : Realizable H T) (D : Finset X) (f : X × Bool → ℚ) :
    ∑ p ∈ T, (test f D (T.erase p) - test f D T) =
    ∑ i ∈ D, (test f (D.erase i) T - test f D T) := by
  let g (i : X) := test f (D.erase i) T - test f D T
  have zero (i : X) (hi : i ∉ D) : g i = 0 := by simp [g,Finset.erase_eq_of_notMem hi]
  have one (p : X × Bool) (hp : p ∈ T) :
      test f D (T.erase p) - test f D T = ∑ i ∈ D, if i = p.1 then g i else 0 := by
    rw [← drop_input hr hp,Finset.sum_ite_eq' D p.1 g]
    by_cases hi : p.1 ∈ D
    · exact (ite_eq_left hi).symm
    rw [ite_eq_right hi]
    exact zero _ hi
  rw [Finset.sum_congr rfl one,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  change _ = g i
  by_cases h : ∃ p ∈ T, i = p.1
  · obtain ⟨p,hp,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem p hp]
    · simp
    intro q hq ne
    exact ite_eq_right (fun e => ne (unique hr hq hp e.symm))
  push Not at h
  rw [Finset.sum_eq_zero (fun p hp => ite_eq_right (h p hp))]
  symm
  apply sub_eq_zero.mpr
  apply Finset.prod_congr rfl
  intro p hp
  simp [(h p hp).symm]

lemma step_test {x : X} (hx : Fresh T x) (D : Finset X) (p : X × Bool)
    (hf : ∀ i, f (i,false) + f (i,true) = 2) :
    test f D (swapIn T p x false) + test f D (swapIn T p x true) =
      2 * test f D (T.erase p) := by
  have ne (b : Bool) : (x,b) ∉ T.erase p := fun h => hx b (Finset.mem_of_mem_erase h)
  simp only [test,swapIn,Finset.prod_insert (ne _),← add_mul]
  by_cases h : x ∈ D
  · simp only [ite_eq_left h,hf]
  simp only [ite_eq_right h,one_add_one_eq_two]

def Balanced (F : Finset (Sample X)) (w : ↥F → ℚ) : Prop :=
  ∀ (f : X × Bool → ℚ), (∀ i, f (i,false) + f (i,true) = 2) →
    ∀ D : Finset X, ∑ t : ↥F, w t * test f D t.val = 1

theorem balanced {x : ↥F → X} {w : ↥F → ℚ} (h : Core H k F)
    (hx : ∀ t, Move H F t.val (x t)) (hn : ∑ t, w t = 1)
    (hw : Flow F k x w) : Balanced F w := by
  intro f hf D
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hd : D.Nonempty
    · have he := hw (test f D)
      have step (t : ↥F) :
          (∑ p ∈ t.val, (test f D (swapIn t.val p (x t) false) +
            test f D (swapIn t.val p (x t) true))) =
          2*((∑ i ∈ D, (test f (D.erase i) t.val - test f D t.val)) +
            (k:ℚ)*test f D t.val) := by
        simp_rw [step_test (hx t).1 D _ hf]
        rw [← Finset.mul_sum,← delete_sum (h.legal t.val t.property).1,
          Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,(h.legal t.val t.property).2,
          sub_add_cancel]
      simp_rw [step] at he
      let m := ∑ t : ↥F, w t * test f D t.val
      have eq : ∑ t : ↥F, w t * (2*((∑ i ∈ D, (test f (D.erase i) t.val -
          test f D t.val)) + (k:ℚ)*test f D t.val)) =
          2*((D.card:ℚ)*(1-m) + (k:ℚ)*m) := by
        have hh : ∑ t : ↥F, w t * ∑ i ∈ D, (test f (D.erase i) t.val - test f D t.val) =
            (D.card:ℚ)*(1-m) := by
          simp only [Finset.mul_sum,mul_sub]
          rw [Finset.sum_comm]
          have hh (i) (hi : i ∈ D) :
              ∑ t : ↥F, (w t * test f (D.erase i) t.val - w t * test f D t.val) = 1-m := by
            rw [Finset.sum_sub_distrib,ih _ (Finset.erase_ssubset hi)]
          rw [Finset.sum_congr rfl hh,Finset.sum_const,nsmul_eq_mul,mul_sub]
        simp only [mul_left_comm (w _) 2,← Finset.mul_sum,mul_add,Finset.sum_add_distrib,
          mul_left_comm (w _) (k:ℚ),hh]
        rfl
      rw [eq] at he
      change 2*(k:ℚ)*m = _ at he
      have hp : 0 < (D.card:ℚ) := by exact_mod_cast Finset.card_pos.mpr hd
      apply mul_left_cancel₀ hp.ne'
      change (D.card:ℚ)*m = _
      linarith
    simp [Finset.not_nonempty_iff_eq_empty.mp hd,test]
    exact hn

theorem Core.law (h : Core H k F) :
    ∃ w : ↥F → ℚ, (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧ Balanced F w := by
  obtain ⟨x,w,hx,hp,hn,hw⟩ := h.flow
  exact ⟨w,hp,hn,balanced h hx hn hw⟩

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangePairs
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {Y : Type} {m d : ℕ} {H : Set (Y → Bool)}

abbrev Pair (Y : Type) (m : ℕ) := (Fin m → Y) × (Fin m → Y)

def point (z : Pair Y m) (i : Fin m) (s : Bool) := if s then z.2 i else z.1 i

def flip (a : Fin m → Bool) (z : Pair Y m) : Pair Y m :=
  (fun i => point z i (a i),fun i => point z i (!a i))

lemma inverse (a : Fin m → Bool) : Function.Involutive (flip (Y := Y) a) := by
  intro z
  apply Prod.ext <;> funext i <;> cases he : a i <;> simp [flip,point,he]

def reward (b c : Bool) : ℚ := if b then (if c then 1 else 2) else 0

lemma reward_nonneg (b c) : 0 ≤ reward b c := by
  cases b <;> cases c <;> norm_num [reward]

lemma reward_avg (p : Bool → Bool) : avg (fun a => reward (p a) (p (!a))) ≤ 1 := by
  simp only [avg,Fintype.sum_bool,Fintype.card_bool,Bool.not_true,Bool.not_false]
  cases p false <;> cases p true <;> norm_num [reward]

def pay (r : Fin m → Bool → Bool) (a : Fin m → Bool) :=
  ∏ i, reward (r i (a i)) (r i (!a i))

lemma pay_pos (r : Fin m → Bool → Bool) (a : Fin m → Bool) : 0 ≤ pay r a :=
  Finset.prod_nonneg (fun _ _ => reward_nonneg _ _)

lemma mean_pi {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (f : A → B → ℚ) :
    avg (fun v : A → B => ∏ i, f i (v i)) = ∏ i, avg (f i) := by
  simp only [avg,Fintype.card_fun,Finset.prod_div_distrib,Fintype.prod_sum,Finset.prod_const,
    Finset.card_univ,Nat.cast_pow]

lemma pay_avg (r : Fin m → Bool → Bool) : avg (pay r) ≤ 1 := by
  rw [show avg (pay r) = ∏ i, avg (fun b => reward (r i b) (r i (!b))) from
    mean_pi (fun i b => reward (r i b) (r i (!b)))]
  apply le_trans _ (Finset.prod_const_one (s := Finset.univ (α := Fin m)) (M := ℚ)).le
  apply prod_mono (fun i _ => avg_nonneg (fun _ => reward_nonneg _ _))
  exact fun i _ => reward_avg _

def matchBits (b : Y → Bool) (z : Pair Y m) (U : Finset (Fin m × Bool)) (i : Fin m) (a : Bool) :=
  decide (decide ((i,a) ∈ U) = b (point z i a))

lemma swapped (hd : VCAtMost H d) (b : Y → Bool) (z : Pair Y m)
    (g : Pair Y m → Y → Bool) (hg : ∀ y, g y ∈ H) :
    avg (fun a => ∏ i, reward
      (decide (g (flip a z) ((flip a z).1 i) = b ((flip a z).1 i)))
      (decide (g (flip a z) ((flip a z).2 i) = b ((flip a z).2 i)))) ≤
      (16:ℚ)^d*(17/16:ℚ)^(m*2) := by
  let v (j : Fin m × Bool) := point z j.1 j.2
  let A := patterns Finset.univ (PullbackClass H v)
  let w (a) (U) := pay (matchBits b z U) a
  have he : (A.card:ℚ) ≤ (16:ℚ)^d*(17/16:ℚ)^(m*2) := by
    have h := growth_vc (pullback_vcAtMost hd v) Finset.univ (show (1:ℚ) ≤ 16 by norm_num)
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      show (16:ℚ)⁻¹+1 = 17/16 by norm_num] at h
    exact h
  refine le_trans (b := ∑ U ∈ A, avg (fun a => w a U)) ?_ ?_
  · rw [← avg_sum]
    apply avg_le
    intro a
    let u := g (flip a z)
    let U := label Finset.univ (u ∘ v)
    have hu : U ∈ A := mem_patterns _ ⟨_,hg _,rfl⟩
    apply le_trans _ (Finset.single_le_sum (f := w a) (fun _ _ => pay_pos _ _) hu)
    have eq (i j) : matchBits b z U i j =
        decide (g (flip a z) (point z i j) = b (point z i j)) := by
      simp [matchBits,U,label,u,v]
    unfold w pay
    simp_rw [eq]
    exact le_rfl
  apply le_trans _ he
  exact (Finset.sum_le_sum (s := A) (fun U _ => pay_avg (matchBits b z U))).trans_eq (by simp)

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeNet
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {Y : Type} {d m : ℕ} {H : Set (Y → Bool)}

lemma pair_avg {A : Type} [Fintype A] (g : A × A → ℚ) :
    avg g = avg (fun u => avg fun v => g (u,v)) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,
    ← Finset.sum_mul,mul_assoc,mul_inv_rev]

lemma bound_pairs [Fintype Y] [Nonempty Y] (hd : VCAtMost H d) (b : Y → Bool)
    (g : (Fin m → Y) → Y → Bool) (hg : ∀ u, g u ∈ H)
    (ht : ∀ u i, g u (u i) = b (u i)) :
    avg (fun u => (avg (fun y => if g u y = b y then (1:ℚ) else 2))^m) ≤
      (16:ℚ)^d*(17/16:ℚ)^(m*2) := by
  let R (z : Pair Y m) := ∏ i, reward
    (decide (g z.1 (z.1 i) = b (z.1 i))) (decide (g z.1 (z.2 i) = b (z.2 i)))
  have up : avg R ≤ (16:ℚ)^d*(17/16:ℚ)^(m*2) := by
    have s (a : Fin m → Bool) : avg (fun z => R (flip a z)) = avg R :=
      avg_equiv (inverse a).toPerm R
    have e := avg_swap (fun (a : Fin m → Bool) (z : Pair Y m) => R (flip a z))
    simp_rw [s,avg_const] at e
    rw [e]
    exact avg_bound (fun z => swapped hd b z (fun y => g y.1) (fun y => hg y.1))
  rw [pair_avg] at up
  apply le_trans _ up
  apply le_of_eq
  apply avg_congr
  intro u
  let f (y : Y) : ℚ := if g u y = b y then 1 else 2
  have eq (v : Fin m → Y) : R (u,v) = ∏ i, f (v i) := by
    simp [R,reward,ht,f]
  simp_rw [eq]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (mean_pi (fun _ : Fin m => f)).symm

theorem net [Fintype Y] [Nonempty Y] (hd : VCAtMost H d) (hp : 0 < d) (b : Y → Bool) :
    ∃ u : Fin (32*d) → Y, ∀ g ∈ H, (∀ i, g (u i) = b (u i)) →
      4*(Finset.univ.filter fun y => g y ≠ b y).card < Fintype.card Y := by
  by_contra! h
  choose g hg ht he using h
  have low (u) : (5/4:ℚ) ≤ avg (fun y => if g u y = b y then (1:ℚ) else 2) := by
    have e (y) : (if g u y = b y then (1:ℚ) else 2) =
        1 + if g u y ≠ b y then 1 else 0 := by
      by_cases h : g u y = b y <;> simp [h]; norm_num
    rw [avg,le_div_iff₀ (by positivity)]
    simp_rw [e]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Finset.sum_boole]
    have hi : (Fintype.card Y : ℚ) ≤ 4*((Finset.univ.filter fun y => g u y ≠ b y).card:ℚ) :=
      by exact_mod_cast he u
    linarith
  have lim : (5/4:ℚ)^(32*d) ≤ 16^d*(17/16:ℚ)^(32*d*2) := by
    apply le_trans _ (bound_pairs hd b g hg ht)
    exact (avg_const (A := Fin (32*d) → Y) _).symm.le.trans
      (avg_le (fun u => pow_le_pow_left₀ (by norm_num) (low u) _))
  rw [mul_right_comm 32 d 2,pow_mul,pow_mul (17/16:ℚ),← mul_pow] at lim
  exact (pow_lt_pow_left₀ (by norm_num : (16:ℚ)*(17/16)^(32*2) < (5/4)^32)
    (by positivity) hp.ne').not_ge lim

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeMass
namespace SampleCompression.SeedResearch.Exchange
open Support
open scoped Classical
variable {X : Type} {G : Finset (X → Bool)} {H : Set (X → Bool)}
variable {k d L : ℕ} {F : Finset (Sample X)} {T : Sample X}

noncomputable def bet (g : X → Bool) (p : X × Bool) : ℚ :=
  if g p.1 = p.2 then 3/2 else 1/2

noncomputable def wealth (g : X → Bool) (T : Sample X) := ∏ p ∈ T, bet g p

lemma wealth_nonneg (g : X → Bool) (T : Sample X) : 0 ≤ wealth g T := by
  apply Finset.prod_nonneg
  intro p _
  unfold bet
  split <;> norm_num

lemma wealth_large (g : X → Bool) (hL : 6*L ≤ T.card)
    (he : 4*(Finset.univ.filter fun p : ↥T => g p.val.1 ≠ p.val.2).card ≤ Fintype.card ↥T) :
    (2:ℚ)^L ≤ wealth g T := by
  let n := (Finset.univ.filter fun p : ↥T => g p.val.1 ≠ p.val.2).card
  have eq (p : ↥T) : bet g p.val * (if g p.val.1 ≠ p.val.2 then 3 else 1) = 3/2 := by
    unfold bet
    by_cases h : g p.val.1 = p.val.2 <;> norm_num [h]
  have hx := Finset.prod_congr (s₁ := Finset.univ) rfl (fun p _ => eq p)
  rw [Finset.prod_mul_distrib,← Finset.prod_filter,Finset.prod_const,Finset.prod_const,
    Finset.card_univ,Fintype.card_coe,← Finset.prod_subtype T (fun _ => Iff.rfl) (bet g)] at hx
  change wealth g T * (3:ℚ)^n = (3/2:ℚ)^T.card at hx
  rw [Fintype.card_coe] at he
  change 4*n ≤ T.card at he
  apply (pow_le_pow_iff_left₀ (by positivity) (wealth_nonneg g T) (by decide : 4 ≠ 0)).mp
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < ((3:ℚ)^n)^4 by positivity)
  rw [← mul_pow (wealth g T),hx]
  calc
    _ ≤ ((9/8:ℚ)^T.card)^4 * ((3:ℚ)^n)^4 := by
      have hl : (2:ℚ)^L ≤ (9/8:ℚ)^T.card := by
        apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 9/8) hL)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 4) (by positivity)
    _ ≤ ((9/8:ℚ)^4)^T.card * 3^T.card := by
      rw [← pow_mul,← pow_mul,← pow_mul,mul_comm T.card 4,mul_comm n 4]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) he) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow,← pow_mul (3/2:ℚ),mul_comm T.card 4,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma least [Fintype X] (h : Core H k F) (G : Finset (X → Bool)) :
    ∃ T ∈ F, ∑ g ∈ G, wealth g T ≤ (G.card:ℚ) := by
  obtain ⟨w,hw,hn,hb⟩ := h.law
  have one (g : X → Bool) : ∑ t : ↥F, w t * wealth g t.val = 1 := by
    have good (x) : bet g (x,false) + bet g (x,true) = 2 := by
      cases he : g x <;> norm_num [bet,he]
    simpa only [test,Finset.mem_univ,ite_true,wealth] using hb (bet g) good Finset.univ
  obtain ⟨T,ht,hm⟩ := Finset.exists_min_image F (fun U => ∑ g ∈ G, wealth g U) h.nonempty
  refine ⟨T,ht,?_⟩
  calc
    _ = ∑ t : ↥F, w t * ∑ g ∈ G, wealth g T := by rw [← Finset.sum_mul,hn,one_mul]
    _ ≤ ∑ t : ↥F, w t * ∑ g ∈ G, wealth g t.val :=
      Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hm _ t.property) (hw t))
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [one,Finset.sum_const,nsmul_eq_mul,mul_one]

noncomputable def stay (G : Finset (X → Bool)) (B : Sample X) :=
  G.filter (fun g => Fits g B)

theorem shrink [Fintype X] (h : Core (↑G : Set (X → Bool)) k F) (hd : VCAtMost (↑G : Set (X → Bool)) d)
    (hp : 0 < d) (hk : 0 < k) (hL : 6*L ≤ k) :
    ∃ T ∈ F, ∃ B ⊆ T, B.card ≤ 32*d ∧ 2^L*(stay G B).card ≤ G.card := by
  obtain ⟨T,ht,hm⟩ := least h G
  have hc := (h.legal T ht).2
  have hn : T.Nonempty := Finset.card_pos.mp (by omega)
  let _ : Nonempty ↥T := hn.to_subtype
  let v (p : ↥T) := p.val.1
  obtain ⟨u,hu⟩ := net (pullback_vcAtMost hd v) hp (fun p => p.val.2)
  let B := Finset.univ.image fun i => (u i).val
  have lim (g) (hg : g ∈ stay G B) : (2:ℚ)^L ≤ wealth g T := by
    obtain ⟨hg,fit⟩ := Finset.mem_filter.mp hg
    apply wealth_large _ (by omega)
    have hh (i) : (g ∘ v) (u i) = (u i).val.2 :=
      fit _ _ (Finset.mem_image_of_mem (fun j => (u j).val) (Finset.mem_univ i))
    exact (hu _ ⟨g,hg,rfl⟩ hh).le
  refine ⟨T,ht,B,?_,Finset.card_image_le.trans_eq (by simp),?_⟩
  · intro p hB
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
    exact (u i).property
  have le : (2:ℚ)^L*((stay G B).card:ℚ) ≤ (G.card:ℚ) := by
    calc
      _ = ∑ _g ∈ stay G B, (2:ℚ)^L := by simp [mul_comm]
      _ ≤ ∑ g ∈ stay G B, wealth g T := Finset.sum_le_sum lim
      _ ≤ ∑ g ∈ G, wealth g T := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => wealth_nonneg _ _)
      _ ≤ _ := hm
  exact_mod_cast le

variable {B : Sample X}

noncomputable def residual (F : Finset (Sample X)) (B : Sample X) :=
  (F.filter fun U => B ⊆ U).image fun U => U \ B

lemma mem_residual {V : Sample X} :
    V ∈ residual F B ↔ ∃ U ∈ F, B ⊆ U ∧ U \ B = V := by
  simp [residual,and_assoc]

def Replies (G : Set (X → Bool)) (F : Finset (Sample X)) (B : Sample X) :=
  ∀ U ∈ F, B ⊆ U → ∃ x, Move G (residual F B) (U \ B) x

lemma reply_core {H J : Set (X → Bool)} {T : Sample X} (h : Core H k F)
    (ht : T ∈ F) (hb : B ⊆ T) (hr : Replies J F B) :
    Core J (k-B.card) (residual F B) := by
  have mv (V) (hv : V ∈ residual F B) : ∃ x, Move J (residual F B) V x := by
    obtain ⟨U,hu,he,rfl⟩ := mem_residual.mp hv
    exact hr U hu he
  refine ⟨⟨_,mem_residual.mpr ⟨T,ht,hb,rfl⟩⟩,?_,mv⟩
  intro V hv
  obtain ⟨x,_,hx⟩ := mv V hv
  refine ⟨below (hx false).1 (Finset.subset_insert _ _),?_⟩
  obtain ⟨U,hu,he,rfl⟩ := mem_residual.mp hv
  rw [Finset.card_sdiff_of_subset he,(h.legal U hu).2]

lemma full_replies {G : Finset (X → Bool)} (h : Core (↑G : Set (X → Bool)) k F) :
    Replies (↑(stay G B) : Set (X → Bool)) F B := by
  intro U hu sub
  obtain ⟨x,hx,ms⟩ := h.move U hu
  refine ⟨x,fun b e => hx b (Finset.mem_sdiff.mp e).1,fun b => ?_⟩
  obtain ⟨⟨g,hg,fit⟩,next⟩ := ms b
  refine ⟨⟨g,Finset.mem_filter.mpr
    ⟨hg,fun _ _ e => fit _ _ (Finset.mem_insert_of_mem (sub e))⟩,?_⟩,?_⟩
  · exact fun _ _ e => fit _ _ (Finset.insert_subset_insert _ Finset.sdiff_subset e)
  intro p hp
  obtain ⟨hp,out⟩ := Finset.mem_sdiff.mp hp
  refine mem_residual.mpr ⟨_,next _ hp,?_,?_⟩
  · intro q hq
    have ne : q ≠ p := by rintro rfl; contradiction
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,sub hq⟩)
  ext q
  by_cases he : q = (x,b)
  · have n : (x,b) ∉ B := fun he => hx b (sub he)
    simp [he,swapIn,n]
  simp [swapIn,he,and_assoc]

lemma lock (h : Core (↑G : Set (X → Bool)) k F) (ht : T ∈ F) (hb : B ⊆ T) :
    ∃ A, Core (↑(stay G B) : Set (X → Bool)) (k-B.card) A := by
  exact ⟨_,reply_core h ht hb (full_replies h)⟩

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeBound
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X : Type} {G : Finset (X → Bool)} {k d L r : ℕ} {F : Finset (Sample X)}

lemma core_two (h : Core (↑G : Set (X → Bool)) k F) : 1 < G.card := by
  obtain ⟨T,ht⟩ := h.nonempty
  obtain ⟨x,_,hx⟩ := h.move T ht
  obtain ⟨a,ha,ea⟩ := (hx false).1
  obtain ⟨b,hb,eb⟩ := (hx true).1
  refine Finset.one_lt_card.mpr ⟨a,ha,b,hb,?_⟩
  rintro rfl
  exact Bool.false_ne_true ((ea x false (Finset.mem_insert_self _ _)).symm.trans
    (eb x true (Finset.mem_insert_self _ _)))

theorem core_size [Fintype X] (hd : VCAtMost (↑G : Set (X → Bool)) d)
    (hp : 0 < d) (h : Core (↑G : Set (X → Bool)) k F)
    (hk : 32*d*r+6*L ≤ k) : 2^(r*L) < G.card := by
  induction r generalizing G F k with
  | zero => simpa using core_two h
  | succ r ih =>
    rw [Nat.mul_succ] at hk
    obtain ⟨_,ht,B,sub,hb,le⟩ := shrink h hd hp (by omega) (show 6*L ≤ k by omega)
    obtain ⟨A,ha⟩ := lock h ht sub
    have hv : VCAtMost (↑(stay G B) : Set (X → Bool)) d := by
      intro U hu
      apply hd
      intro b
      obtain ⟨g,hg,he⟩ := hu b
      exact ⟨g,(Finset.mem_filter.mp hg).1,he⟩
    have lt := ih hv ha (by omega)
    rw [Nat.succ_mul,add_comm,pow_add]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (by positivity)) le

theorem finite [Fintype X] (hd : VCAtMost (↑G : Set (X → Bool)) d)
    (hn : G.card ≤ 2^(r*L)) :
    Compressible (↑G : Set (X → Bool)) (32*d*r+6*L) := by
  by_cases hp : 0 < d
  · exact compress (fun _ h => (core_size hd hp h le_rfl).not_ge hn)
  have hz : d = 0 := by omega
  subst d
  exact SideInformation.compressible_mono (compress_zero hd) (Nat.zero_le _)

theorem size_bound (hd : VCAtMost (↑G : Set (X → Bool)) d) (hn : G.card ≤ 2^(r*L)) :
    Compressible (↑G : Set (X → Bool)) (32*d*r+6*L) := by
  apply Compactness.compressible_of_finite_restrictions
  intro A
  let M := G.image fun g => fun x : ↥A => g x.val
  have eq : Compactness.Restrict (↑G : Set (X → Bool)) A = ↑M := by
    ext u
    simp only [Compactness.Restrict,M,Set.mem_image,Finset.mem_coe,Finset.mem_image]
  have hv := Compactness.vcAtMost_restrict hd A
  rw [eq] at hv ⊢
  exact finite hv (Finset.card_image_le.trans hn)

theorem root_bound {t : ℕ} (hd : VCAtMost (↑G : Set (X → Bool)) d)
    (hn : G.card ≤ 2^(d*t^2)) :
    Compressible (↑G : Set (X → Bool)) (38*d*t) := by
  rw [show 38*d*t = 32*d*t+6*(d*t) by ring]
  rw [show d*t^2 = t*(d*t) by ring] at hn
  exact size_bound hd hn

open Support

lemma elementary (m : ℕ) (hm : 0 < m) : ((m:ℚ)⁻¹+1)^m ≤ 4 := by
  have pos : (m:ℚ) ≠ 0 := by positivity
  have hs : ∑ _i : Fin m, (m:ℚ)⁻¹ = 1 := by simp [mul_inv_cancel₀ pos]
  have h := (growth (fun _ : Fin m => (m:ℚ)⁻¹) (by intro _; positivity) hs).2
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,add_comm] using h

lemma trace_bound [Fintype X] {a : ℕ} (hd : VCAtMost (↑G : Set (X → Bool)) d)
    (hn : Fintype.card X ≤ d*2^a) : G.card ≤ 2^((a+2)*d) := by
  let S := (Finset.univ : Finset X)
  have sub : G.card ≤ (patterns S (↑G : Set (X → Bool))).card := by
    apply Finset.card_le_card_of_injOn (label S)
    · exact fun _ hg => mem_patterns _ hg
    intro g _ u _ he
    exact funext fun x => label_eq.mp he x (Finset.mem_univ _)
  let m : ℕ := 2^a
  have hm : 0 < m := by unfold m; positivity
  have hp : 1 ≤ (m:ℚ) := by exact_mod_cast hm
  have hl : (G.card:ℚ) ≤ 2^((a+2)*d) := by
    apply (show (G.card:ℚ) ≤ ((patterns S (↑G : Set (X → Bool))).card:ℚ) from
      by exact_mod_cast sub).trans
    apply (growth_vc hd S hp).trans
    have he : S.card ≤ m*d := by
      rw [mul_comm m d]
      simpa only [S,Finset.card_univ] using hn
    have hu : ((m:ℚ)⁻¹+1)^S.card ≤ 4^d := by
      apply le_trans (pow_le_pow_right₀ (show (1:ℚ) ≤ (m:ℚ)⁻¹+1 by
        linarith [inv_nonneg.mpr (show (0:ℚ) ≤ m by positivity)]) he)
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (elementary m hm) _
    rw [pow_mul,pow_add,show (2:ℚ)^a = (m:ℚ) by simp [m],mul_pow]
    have eq : (2:ℚ)^2 = 4 := by norm_num
    rw [eq]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  exact_mod_cast hl

theorem domain_bound [Fintype X] {H : Set (X → Bool)} {a t : ℕ} (hd : VCAtMost H d)
    (hn : Fintype.card X ≤ d*2^a) (ht : a+2 ≤ t^2) : Compressible H (38*d*t) := by
  let G := H.toFinset
  have eq : (↑G : Set (X → Bool)) = H := Set.coe_toFinset _
  rw [← eq] at hd ⊢
  apply root_bound hd
  apply (trace_bound hd hn).trans
  rw [mul_comm d (t^2)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right d ht)

end SampleCompression.SeedResearch.Exchange

-- SampleCompressionExchangeWitness
namespace SampleCompression.SeedResearch.Exchange
open scoped Classical
variable {X : Type} {k : ℕ} {F : Finset (Sample X)}

def Large (F : Finset (Sample X)) (k : ℕ) :=
  ∀ T ∈ F, ∀ B ⊆ T, ∀ (G : Finset (X → Bool)) (d r L : ℕ), 0 < d →
    Replies (↑G : Set (X → Bool)) F B →
    VCAtMost (↑G : Set (X → Bool)) d →
    B.card + 32*d*r + 6*L ≤ k → 2^(r*L) < G.card

theorem Core.large [Fintype X] {H : Set (X → Bool)} (h : Core H k F) : Large F k := by
  intro T ht B hb G d r L hp hr hv hs
  exact core_size hv hp (reply_core h ht hb hr) (by omega)

theorem witness {H : Set (X → Bool)} (hn : ¬ Compressible H k) :
    ∃ A : Finset X, ∃ F, Core (Compactness.Restrict H A) k F ∧ Large F k := by
  by_contra! bad
  apply hn
  apply Compactness.compressible_of_finite_restrictions
  intro A
  exact compress (fun F h => bad A F h h.large)

end SampleCompression.SeedResearch.Exchange
