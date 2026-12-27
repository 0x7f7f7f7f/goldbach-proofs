import Mathlib
import Conjectures.Erdos.P89.HeavyRows

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- NormalizePlaces -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pack_forbidden (hP : 0 < P.card) (hu : U ⊆ P) (hJ : 0 ≤ J)
    (q : Finset ℂ → Prop) (hc : ∀ D ⊆ U, q D → (P.card:ℝ) ≤ J*D.card) :
    ∃ L : Finset (Finset ℂ), (L.card:ℝ) ≤ J ∧
      (L:Set (Finset ℂ)).PairwiseDisjoint id ∧ (∀ D ∈ L, D ⊆ U ∧ q D) ∧
      ∀ D ⊆ U \ L.biUnion id, ¬ q D := by
  let p := fun L : Finset (Finset ℂ) =>
    (L:Set (Finset ℂ)).PairwiseDisjoint id ∧ ∀ D ∈ L, q D
  have hn : (U.powerset.powerset.filter p).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [p]⟩⟩
  obtain ⟨L,hL,hmax⟩ := exists_max_image _ Finset.card hn
  obtain ⟨hs,ho,hq⟩ := mem_filter.mp hL
  have hd : ∀ D ∈ L, D ⊆ U := fun _ h => mem_powerset.mp (mem_powerset.mp hs h)
  have hp : 0 < (P.card:ℝ) := Nat.cast_pos.mpr hP
  refine ⟨L,?_,ho,fun _ hx => ⟨hd _ hx,hq _ hx⟩,?_⟩
  · apply le_of_mul_le_mul_right _ hp
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum (fun i (hi : i ∈ L) => hc i (hd _ hi) (hq _ hi)))
    rw [← mul_sum,← Nat.cast_sum]
    apply mul_le_mul_of_nonneg_left _ hJ
    apply Nat.cast_le.mpr
    rw [show (∑ i ∈ L, i.card) = (L.biUnion id).card from (card_biUnion ho).symm]
    exact card_le_card ((biUnion_subset.mpr hd).trans hu)
  · intro D he h
    have he' : D ⊆ U := he.trans sdiff_subset
    have h₁ : ∀ E ∈ L, Disjoint D E := fun _ hx => disjoint_left.mpr fun x hm hy =>
      (mem_sdiff.mp (he hm)).2 (mem_biUnion.mpr ⟨_,hx,hy⟩)
    have h₂ : D ∉ L := by
      intro hh
      have hm := hc _ he' h
      rw [disjoint_self.mp (h₁ _ hh),bot_eq_empty,card_empty,Nat.cast_zero,mul_zero] at hm
      exact hp.not_ge hm
    have h₃ : insert D L ∈ U.powerset.powerset.filter p := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_powerset.mpr he')
        (mem_powerset.mp hs)),?_,?_⟩
      · rw [coe_insert]
        exact ho.insert (fun _ hx _ => h₁ _ hx)
      · intro E hE
        rcases mem_insert.mp hE with rfl|he
        · exact h
        · exact hq _ he
    have hm := hmax _ h₃
    rw [card_insert_of_notMem h₂] at hm
    omega

end Erdos89.Local

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}

namespace Pair

variable {X : Pair P F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Balanced.fixed_partner (h : Balanced X p) (hu : U ⊆ common X p P)
    (hl : 3*P.card ≤ 4*U.card) (hv : V ⊆ U) (b : Bool) (i : Res p)
    (hc : ∀ x ∈ V, (X b).residue p x = i) :
    ∃ S ⊆ V, ∃ T ⊆ U, V.card ≤ 2*S.card ∧ P.card ≤ 8*T.card ∧
      (X b).Normal p S T ∧ ∀ s ∈ S ×ˢ T, product X p s = 1 := by
  let D := U.filter fun y => ¬ (X b).residue p y = i
  have hd : D ⊆ U := filter_subset _ _
  have hh : P.card ≤ 2*D.card := by
    have := h.shrink hu b i
    have := card_filter_add_card_filter_not (s := U) (fun x => (X b).residue p x = i)
    unfold D
    omega
  obtain ⟨S,hs,T,ht,he,hm,hn⟩ := h.partner (hd.trans hu) (by omega) (!b) V
  have hl' := union_subset (hs.trans hv) (ht.trans hd)
  have hs' : S ×ˢ T ⊆ U ×ˢ U := product_subset_product (hs.trans hv) (ht.trans hd)
  have hu' := within hu b
  have ha : (X b).units p (S ×ˢ T) := by
    intro s hst
    obtain ⟨hx,hy⟩ := mem_product.mp hst
    exact hu'.unit (hv (hs hx)) (hd (ht hy)) (fun h =>
      (mem_filter.mp (ht hy)).2 (h.symm.trans (hc _ (hs hx))))
  refine ⟨S,hs,T,ht.trans hd,he,by omega,⟨within (hl'.trans hu) b,ha⟩,?_⟩
  intro s hst
  rw [both X p b,ha s hst,one_mul]
  exact le_antisymm (bound hu _ (hs' hst))
    (hn _ (mem_product.mp hst).1 _ (mem_product.mp hst).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem clean (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i))
    (hu : U ⊆ P) (hl : 3*P.card ≤ 4*U.card)
    (hs : ∀ i ∈ I, U ⊆ common (axes i) (ps i) P) :
    ∃ S ⊆ U, R*((U \ S).card:ℝ) < 96*P.card ∧
      ∀ i ∈ I, ∀ b t, Erdos89.freq S ((axes i b).residue (ps i)) t * J < P.card := by
  let q := fun D : Finset ℂ => (P.card:ℝ) ≤ J*D.card ∧
    ∃ i ∈ I, ∃ b t, ∀ x ∈ D, (axes i b).residue (ps i) x = t
  obtain ⟨L,hL,ho,hd,he⟩ := pack_forbidden a.nonempty hu a.jp.le q (fun _ _ h => h.1)
  have hc : ∀ D ∈ L, ∃ S ⊆ D, ∃ T ⊆ U, D.card ≤ 2*S.card ∧ P.card ≤ 8*T.card ∧
      ∃ (p : Place F.K) (b : Bool) (A : Axis P F b), M^50 ≤ (prime p:ℝ) ∧ A.Normal p S T ∧
      (∀ x ∈ S, ∀ y ∈ S, A.residue p x = A.residue p y) ∧
      ∀ z ∈ all P, z.1 ∈ S ×ˢ T → z.2 ∈ U ×ˢ U → val p (A.delta z.2) = 1 := by
    intro D h
    obtain ⟨hD,_,i,hi,b,t,ht⟩ := hd D h
    obtain ⟨S,hs',T,ht',hx,hy,hn,hp'⟩ :=
      (hh i hi).fixed_partner (hs i hi) hl hD b t ht
    refine ⟨S,hs',T,ht',hx,hy,ps i,b,axes i b,hp i hi,hn,
      fun _ hu _ hv => (ht _ (hs' hu)).trans (ht _ (hs' hv)).symm,?_⟩
    exact fun _ hz h₁ h₂ => is_unit b hz (product_subset_product (hs i hi) (hs i hi) h₂)
      (hp' _ h₁)
  choose! S h₁ T h₂ h₃ h₄ h₅ using hc
  have hu' : ∀ i ∈ L, S i ⊆ U := fun i hi => (h₁ i hi).trans (hd _ hi).1
  have hb : R * ∑ i ∈ L, (((S i).card:ℝ)*(T i).card) < (P.card:ℝ)^2 := by
    apply small_family (F := F) a r hL
    · intro i hi j hj hne
      exact disjoint_product.mpr (Or.inl ((ho hi hj hne).mono (h₁ i hi) (h₁ j hj)))
    · exact fun i hi => (hu' i hi).trans hu
    · exact fun i hi => (h₂ i hi).trans hu
    · intro i hi
      obtain ⟨p,b,A,hp,hn,ht,hg⟩ := h₅ i hi
      exact ⟨p,b,A,hp,hn,ht,fun j hj => ⟨A,fun z hz hsrc htgt =>
        hg z hz hsrc (product_subset_product (hu' j hj) (h₂ j hj) htgt)⟩⟩
  have hc' := area_charge (D := id) (U := S) a
    (fun D h => (h₃ D h).trans (Nat.mul_le_mul_right _ (by decide))) h₄
    (hb.trans_le (by nlinarith [sq_nonneg (P.card:ℝ)]))
  refine ⟨U \ L.biUnion id,sdiff_subset,?_,?_⟩
  · apply lt_of_le_of_lt _ hc'
    apply mul_le_mul_of_nonneg_left _ a.rp.le
    apply Nat.cast_le.mpr
    exact card_le_card (fun _ hx => of_not_not fun h => (mem_sdiff.mp hx).2
      (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
  · intro i hi b t
    by_contra! h
    rw [mul_comm] at h
    exact he _ (filter_subset ..) ⟨h,i,hi,b,t,fun _ hx => (mem_filter.mp hx).2⟩

end Pair

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}

structure Normalized (P S : Finset ℂ) (I : Finset α) (ps : α → Place F.K)
    (axes : α → Pair P F) (J : ℝ) : Prop where
  sub : S ⊆ P
  bounded : ∀ i ∈ I, S ⊆ Pair.common (axes i) (ps i) P
  diffuse : ∀ i ∈ I, ∀ b t, Erdos89.freq S ((axes i b).residue (ps i)) t * J < P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Normalized.mono {S S' : Finset ℂ} (h : Normalized P S I ps axes J) (hs : S' ⊆ S) :
    Normalized P S' I ps axes J where
  sub := hs.trans h.sub
  bounded i hi := hs.trans (h.bounded i hi)
  diffuse i hi b t := by
    by_cases hj : 0 ≤ J
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))) hj) (h.diffuse i hi b t)
    · have hh := h.diffuse i hi b t
      rcases P.eq_empty_or_nonempty with hp|hp
      · have he : S = ∅ := by simpa [hp] using h.sub
        simp [he,hp,Erdos89.freq] at hh
      · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge hj))
          (Nat.cast_pos.mpr (card_pos.mpr hp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem normalize_places (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 4096 ≤ R) (h : Realization P F) (hi : (I.card:ℝ) ≤ N)
    (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ)) :
    ∃ (S : Finset ℂ) (axes : α → Pair P F),
      R*((P \ S).card:ℝ) < 192*P.card ∧ Normalized P S I ps axes J := by
  have hn : 16 < (P.card:ℝ) := by linarith [r.ble,r.top,a.cap]
  let _ : Nonempty (Pair P F) := ⟨Axis.original h⟩
  choose! X hx using fun i hi => Pair.balance a r hR hn h (hp i hi)
  obtain ⟨U,hu,h₁,_,h₂⟩ := Pair.integral a r hR hi hp hx
  have hl : 3*P.card ≤ 4*U.card := by
    have ht : 4*(P \ U).card ≤ P.card := by
      have : (4:ℝ)*(P \ U).card ≤ P.card := by
        linarith only [h₁,a.np,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (P \ U).card)]
      exact_mod_cast this
    have := card_sdiff_add_card_eq_card hu
    omega
  obtain ⟨S,hs,h₃,h₄⟩ := Pair.clean a r hp hx hu hl h₂
  refine ⟨S,X,?_,hs.trans hu,fun _ hm => hs.trans (h₂ _ hm),h₄⟩
  have he : (P \ S).card = (P \ U).card + (U \ S).card := by
    have := card_sdiff_add_card_eq_card hu
    have := card_sdiff_add_card_eq_card hs
    have := card_sdiff_add_card_eq_card (hs.trans hu)
    omega
  rw [he,Nat.cast_add,mul_add]
  linarith only [h₁,h₃]

end Erdos89.FinitePlace

end
end


/- CorrGroup -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

open Spatial.BSG

variable {G : Type*} [Group G] [DecidableEq G]
    {A B D H S : Finset G} {x y z : G} {k m n : ℕ} {K M t r : ℝ}
    {R : Finset (G × G)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def quotKey (p : G × G) := p.1 / p.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def report (x y : G) (p : (_ : G) × G × G) : (G × G) × G × G :=
  ((x/p.2.1,p.1/p.2.1),(p.1/p.2.2,y/p.2.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def balance (p : (G × G) × G × G) : G := p.1.1 / p.1.2 * (p.2.1 / p.2.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def four (D : Finset G) := (D ×ˢ D) ×ˢ D ×ˢ D

omit [DecidableEq G] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem report_inj (x y : G) : Function.Injective (report x y) := by
  rintro ⟨z,a,b⟩ ⟨w,c,d⟩ h
  obtain ⟨e,f⟩ := Prod.mk.inj h
  obtain ⟨ha,hz⟩ := Prod.mk.inj e
  obtain ⟨_,hb⟩ := Prod.mk.inj f
  have ea : a = c := div_right_inj.mp ha
  have eb : b = d := div_right_inj.mp hb
  subst c d
  have ew : z = w := div_left_inj.mp hz
  subst w; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem walk_count {R : Finset (G × G)} {x y : G} {t : ℝ} (ht : 0 ≤ t)
    (hd : R.image quotKey ⊆ D)
    (hc : ∀ z ∈ A, t ≤ ((common R B (x,z)).card:ℝ) ∧ t ≤ ((common R B (y,z)).card:ℝ)) :
    A.card*t^2 ≤ ((atKey (four D) balance (x/y)).card:ℝ) := by
  let S := A.sigma fun z => common R B (x,z) ×ˢ common R B (y,z)
  have hs : A.card*t^2 ≤ (S.card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const,show S = _ from rfl,card_sigma,Nat.cast_sum]
    refine sum_le_sum fun z hz => ?_
    rw [card_product,Nat.cast_mul,sq]
    exact mul_le_mul (hc z hz).1 (hc z hz).2 ht (Nat.cast_nonneg _)
  apply hs.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (report x y) _ (report_inj x y).injOn
  rintro ⟨z,a,b⟩ hp
  have hh := mem_product.mp (mem_sigma.mp hp).2
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hh.1).2
  obtain ⟨h₃,h₄⟩ := (mem_filter.mp hh.2).2
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
    ⟨hd (mem_image_of_mem quotKey h₁),hd (mem_image_of_mem quotKey h₂)⟩,mem_product.mpr
    ⟨hd (mem_image_of_mem quotKey h₄),hd (mem_image_of_mem quotKey h₃)⟩⟩,?_⟩
  simp only [balance,report]
  simp [div_eq_mul_inv,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem extract {R : Finset (G × G)} (hm : 0 < M) (hk : 10 ≤ K)
    (ha : (A.card:ℝ) ≤ M*K) (hb : (B.card:ℝ) ≤ M*K) (hr : R ⊆ A ×ˢ B)
    (he : M^2/K ≤ R.card) (hd : ((R.image quotKey).card:ℝ) ≤ M*K) :
    ∃ S ⊆ A, M/K^4 ≤ S.card ∧ ((S/S).card:ℝ) ≤ M*K^28 := by
  have hk' : 0 < K := by linarith
  obtain ⟨U,hu,hu',hc⟩ := neighborhood hm hk ha hb hr he
  obtain ⟨S,hs,h₁,h₂⟩ := core hc (lt_of_lt_of_le (by positivity) hu')
  have hh : M/K^4 ≤ (U.card:ℝ)/2 := by
    apply le_trans _ (div_le_div_of_nonneg_right hu' (by norm_num : (0:ℝ) ≤ 2))
    field_simp; linarith
  refine ⟨S,hs.trans hu,hh.trans h₁,?_⟩
  let D := R.image quotKey
  have ht : (S/S).card*(M/K^4*(M/K^10)^2) ≤ ((four D).card:ℝ) := by
    apply count_popular (f:=balance)
    intro d h
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp h
    obtain ⟨Z,_,hz,hz'⟩ := h₂ x hx y hy
    exact (mul_le_mul_of_nonneg_right (hh.trans hz) (sq_nonneg _)).trans
      (walk_count (by positivity) Subset.rfl hz')
  apply le_of_mul_le_mul_right _ (show 0 < M/K^4*(M/K^10)^2 by positivity)
  apply ht.trans
  simp only [four,card_product,Nat.cast_mul]
  calc
    _ ≤ M*K*(M*K)*(M*K*(M*K)) := by unfold D; gcongr
    _ = _ := by field_simp

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

open Spatial.BSG

variable {G : Type*} [Group G] [DecidableEq G]
    {A B D H S : Finset G} {x y z : G} {k m n : ℕ} {K M t r : ℝ}
    {R : Finset (G × G)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def starters (A : Finset G) (x : G) := A.filter fun z => z*x ∈ A

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def overlap (A : Finset G) (x : G) := ((starters A x).card : ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem overlap_le (A : Finset G) (x : G) : overlap A x ≤ A.card :=
  Nat.cast_le.mpr (card_filter_le ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem overlap_flip (A : Finset G) (x : G) : overlap A x ≤ overlap A x⁻¹ := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (· * x) _ (mul_left_injective _).injOn
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).2,by simpa using (mem_filter.mp hy).1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem overlap_energy (A : Finset G) :
    (A.card:ℝ)^4 ≤ (A/A).card * ∑ x ∈ A, ∑ y ∈ A, overlap A (x⁻¹*y) := by
  have h := comparisons_cs (S := A ×ˢ A) (f := quotKey) (B := A / A) fun p hp =>
    mem_div.mpr ⟨_,(mem_product.mp hp).1,_,(mem_product.mp hp).2,rfl⟩
  let T := A.sigma fun x => A.sigma fun y => starters A (x⁻¹*y)
  have he : (comparisons (A ×ˢ A) quotKey).card ≤ T.card := by
    let f := fun p : (G × G) × G × G =>
      (⟨p.1.1,⟨p.2.1,p.1.2⟩⟩ : (_ : G) × (_ : G) × G)
    have h₁ : ∀ p ∈ comparisons (A ×ˢ A) quotKey,
        p.1.2 * (p.1.1⁻¹*p.2.1) = p.2.2 := by
      rintro ⟨⟨a,b⟩,c,d⟩ hp
      have h₂ : a/b = c/d := (mem_comparisons.mp hp).2.2
      have h₃ : c = (a/b)*d := by rw [h₂]; simp
      change b*(a⁻¹*c) = d
      rw [h₃]
      simp [div_eq_mul_inv,← mul_assoc]
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨ha,hb,_⟩ := mem_comparisons.mp hp
      exact mem_sigma.mpr ⟨(mem_product.mp ha).1,mem_sigma.mpr ⟨(mem_product.mp hb).1,
        mem_filter.mpr ⟨(mem_product.mp ha).2,(h₁ p hp).symm ▸ (mem_product.mp hb).2⟩⟩⟩
    · rintro ⟨⟨a,b⟩,c,d⟩ hp ⟨⟨x,y⟩,u,v⟩ hq he
      simp [f] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact Prod.ext rfl (Prod.ext rfl ((h₁ _ hp).symm.trans (h₁ _ hq)))
  have hc := Nat.cast_le (α := ℝ) |>.mpr (h.trans (Nat.mul_le_mul_left _ he))
  simp only [T,card_sigma,card_product,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow] at hc
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq (A.card:ℝ)]
  exact hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem many_starters (hp : 0 < (A.card:ℝ)) (hk : 2 ≤ K)
    (hd : ((A/A).card:ℝ) ≤ A.card*K) :
    ∃ x ∈ A, (A.card:ℝ) / K^2 ≤
      ((A.filter fun y => (A.card:ℝ) / K^2 ≤ overlap A (x⁻¹*y)).card:ℝ) := by
  let t := (A.card:ℝ) / K^2
  have ht : 0 < t := by unfold t; positivity
  have hn (x : G) : 0 ≤ ∑ y ∈ A, overlap A (x⁻¹*y) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hr : ∃ x ∈ A, 2*A.card*t ≤ ∑ y ∈ A, overlap A (x⁻¹*y) := by
    by_contra! h
    have hs := sum_lt_sum_of_nonempty (card_pos.mp (Nat.cast_pos.mp hp)) h
    rw [sum_const,nsmul_eq_mul] at hs
    have h₁ := (overlap_energy A).trans (mul_le_mul_of_nonneg_right hd
      (sum_nonneg fun x _ => hn x))
    have hk' : 0 < K := by linarith
    apply (h₁.trans_lt (mul_lt_mul_of_pos_left hs (by positivity))).not_ge
    unfold t
    field_simp
    linarith
  obtain ⟨x,hx,he⟩ := hr
  refine ⟨x,hx,?_⟩
  let p := fun y => t ≤ overlap A (x⁻¹*y)
  rw [← sum_filter_add_sum_filter_not A p] at he
  have h₁ := sum_le_card_nsmul (A.filter p) (fun y => overlap A (x⁻¹*y)) A.card
    (fun y _ => overlap_le _ _)
  have h₂ := sum_le_card_nsmul (A.filter (fun y => ¬p y)) (fun y => overlap A (x⁻¹*y)) t
    (fun _ hy => le_of_not_ge (mem_filter.mp hy).2)
  rw [nsmul_eq_mul] at h₁ h₂
  change t ≤ ((A.filter p).card:ℝ)
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,h₁,h₂,mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_filter_le A (fun y => ¬p y))) ht.le]

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

open Spatial.BSG

variable {G : Type*} [Group G] [DecidableEq G]
    {A B D H S : Finset G} {x y z : G} {k m n : ℕ} {K M t r : ℝ}
    {R : Finset (G × G)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def popular (A : Finset G) (t : ℝ) := (A⁻¹*A).filter fun g => t ≤ overlap A g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem popular_symm (hx : x ∈ popular A t) : x⁻¹ ∈ popular A t := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨?_,he.trans (overlap_flip _ _)⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hx
  obtain ⟨a,ha',rfl⟩ := mem_inv.mp ha
  rw [mul_inv_rev,inv_inv]
  exact mul_mem_mul (inv_mem_inv hb) ha'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem popular_one (hp : A.Nonempty) (ht : t ≤ A.card) : 1 ∈ popular A t := by
  obtain ⟨a,ha⟩ := hp
  exact mem_filter.mpr ⟨mem_mul.mpr ⟨_,inv_mem_inv ha,_,ha,inv_mul_cancel _⟩,
    by simpa [overlap,starters] using ht⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem popular_mul (A B : Finset G) (t : ℝ) :
    ((B*popular A t*A⁻¹).card:ℝ) * t ≤ (B*A⁻¹).card * (A/A).card := by
  rw [← Nat.cast_mul,← card_product]
  apply count_popular (f := fun p => p.1*p.2)
  intro g hg
  obtain ⟨b,hb,y,hy,rfl⟩ := mem_mul.mp hg
  obtain ⟨c,hc,x,hx,rfl⟩ := mem_mul.mp hb
  obtain ⟨d,hd,rfl⟩ := mem_inv.mp hy
  apply (mem_filter.mp hx).2.trans
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun a => (c*a⁻¹,a*x/d)) ?_ ?_
  · intro a ha
    obtain ⟨ha,hax⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mul_mem_mul hc (inv_mem_inv ha),
      mem_div.mpr ⟨_,hax,_,hd,rfl⟩⟩,by simp [div_eq_mul_inv,mul_assoc]⟩
  · intro a _ b _ h
    exact inv_injective (mul_left_cancel (congrArg Prod.fst h : c*a⁻¹ = c*b⁻¹))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem popular_power (hp : 0 < (A.card:ℝ)) (hk : 2 ≤ K)
    (hd : ((A/A).card:ℝ) ≤ A.card*K) (n : ℕ) :
    (((popular A (A.card/K^2))^n).card:ℝ) ≤ A.card * (K^3)^n := by
  have hk' : 0 < K := by linarith
  let t := A.card/K^2
  let H := popular A t
  have h (n : ℕ) : ((H^n*A⁻¹).card:ℝ) ≤ A.card * (K^3)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply le_of_mul_le_mul_right _ (show 0 < t by unfold t; positivity)
      rw [pow_succ H]
      apply (popular_mul A (H^n) t).trans
      apply le_trans (mul_le_mul ih hd (Nat.cast_nonneg _) (by positivity))
      unfold t
      rw [pow_succ' (K^3)]
      apply le_of_eq
      field_simp
  exact (Nat.cast_le.mpr (card_le_card_mul_right
    (show (A⁻¹).Nonempty from card_pos.mp (by rw [card_inv]; exact Nat.cast_pos.mp hp)))).trans
      (h n)

structure Cluster (H B : Finset G) (x : G) (K : ℝ) : Prop where
  unit : 1 ∈ H
  symm : ∀ g ∈ H, g⁻¹ ∈ H
  sub : ∀ g ∈ B, x⁻¹*g ∈ H
  size : ∀ n : ℕ, ((H^n).card:ℝ) ≤ B.card * K^(n+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem popular_cluster (hp : 0 < (A.card:ℝ)) (hk : 2 ≤ K)
    (hd : ((A/A).card:ℝ) ≤ A.card*K) :
    ∃ B ⊆ A, (A.card:ℝ)/K^2 ≤ B.card ∧ ∃ H x, Cluster H B x (K^3) := by
  obtain ⟨x,hx,he⟩ := many_starters hp hk hd
  have hk' : 0 < K := by linarith
  let t := (A.card:ℝ) / K^2
  let B := A.filter fun y => t ≤ overlap A (x⁻¹*y)
  have ht : t ≤ A.card := div_le_self hp.le (one_le_pow₀ (by linarith))
  refine ⟨B,filter_subset _ _,he,popular A t,x,popular_one ⟨_,hx⟩ ht,
    fun _ => popular_symm,?_,?_⟩
  · intro y hy
    exact mem_filter.mpr ⟨mul_mem_mul (inv_mem_inv hx) (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  · intro n
    have hh : (A.card:ℝ) ≤ B.card * K^2 := (div_le_iff₀ (by positivity)).mp he
    refine (popular_power hp hk hd n).trans ?_
    rw [pow_succ' (K^3),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (by decide)) (Nat.cast_nonneg _))) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bs_group (hp : 0 < (S.card:ℝ)) (hk : 10 ≤ K)
    (hr : R ⊆ S ×ˢ S) (he : (S.card:ℝ)^2/K ≤ R.card)
    (hd : ((R.image quotKey).card:ℝ) ≤ S.card*K) :
    ∃ B ⊆ S, (S.card:ℝ)/K^68 ≤ B.card ∧ ∃ H x, Cluster H B x (K^96) := by
  have hk' : 1 ≤ K := by linarith
  have hk'' : 0 < K := by linarith
  have hs := le_mul_of_one_le_right hp.le hk'
  obtain ⟨A,ha,ha',hd'⟩ := extract hp hk hs hs hr he hd
  have hk32 : 2 ≤ K^32 := (show 2 ≤ K by linarith).trans (le_self_pow₀ hk' (by decide))
  have hd32 : ((A/A).card:ℝ) ≤ A.card*K^32 := by
    refine hd'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right ha' (by positivity)))
    apply le_of_eq
    field_simp
  obtain ⟨B,hb,hb',H,x,hh⟩ := popular_cluster (lt_of_lt_of_le (by positivity) ha') hk32 hd32
  refine ⟨B,hb.trans ha,?_,H,x,by rw [← pow_mul] at hh; exact hh⟩
  refine le_trans ?_ ((div_le_div_of_nonneg_right ha' (sq_nonneg _)).trans hb')
  apply le_of_eq; field_simp

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {G X : Type*} [Group G] [DecidableEq G] [Fintype X] [MulAction G X]
    {A B S H : Finset G} {g h : G} {f a b : X → ℝ} {r K L M Z : ℝ} {n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def sqMass (f : X → ℝ) := ∑ x, f x ^ 2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def mass (f : X → ℝ) := ∑ x, |f x|
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def corr (f b : X → ℝ) (g : G) := ∑ x, f (g • x) * b x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sqMass_nn (f : X → ℝ) : 0 ≤ sqMass f := sum_nonneg fun _ _ => sq_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma perm_sum (g : G) (f : X → ℝ) : ∑ x, f (g • x) = ∑ x, f x :=
  Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ => rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma corr_inv (f b : X → ℝ) (g : G) : corr f b g⁻¹ = corr b f g := by
  unfold corr
  rw [← perm_sum g (fun x => f (g⁻¹ • x) * b x)]
  simp only [inv_smul_smul,mul_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma corr_div (f b : X → ℝ) (g h : G) :
    corr f b (g / h) = ∑ x, f (g • x) * b (h • x) := by
  unfold corr
  rw [← perm_sum h (fun x => f ((g/h) • x)*b x)]
  simp [div_eq_mul_inv,mul_smul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma corr_cs (f b : X → ℝ) (g : G) : corr f b g ^ 2 ≤ sqMass f * sqMass b := by
  refine (sum_mul_sq_le_sq_mul_sq univ (fun x => f (g • x)) b).trans ?_
  rw [perm_sum g (fun x => f x ^ 2)]
  exact le_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma self_corr_le (f : X → ℝ) (g : G) : corr f f g ≤ sqMass f := by
  nlinarith [corr_cs f f g,sqMass_nn f]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pair_energy (S : Finset G) (f b : X → ℝ) :
    (∑ g ∈ S, corr f b g)^2 ≤ (∑ p ∈ S ×ˢ S, corr f f (quotKey p)) * sqMass b := by
  let w := fun x => ∑ g ∈ S, f (g • x)
  have hc : (∑ g ∈ S, corr f b g) = ∑ x, w x * b x := by
    simp only [corr,w,sum_mul]
    rw [sum_comm]
  have hd : (∑ p ∈ S ×ˢ S, corr f f (quotKey p)) = ∑ x, w x ^ 2 := by
    simp only [sum_product,quotKey,corr_div,w,sq,sum_mul,mul_sum]
    simp_rw [sum_comm (s := S) (t := (univ : Finset X))]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
  rw [hc,hd]
  exact sum_mul_sq_le_sq_mul_sq univ w b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pair_lower (hr : 0 < r) (hk : 0 < K) (hb : sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr f b g) :
    S.card^2 * (r / K^3) ≤ ∑ p ∈ S ×ˢ S, corr f f (quotKey p) := by
  have h : (S.card:ℝ) * (r/K) ≤ ∑ g ∈ S, corr f b g := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum hs
  have hh := pair_energy S f b
  have hh' : 0 ≤ ∑ p ∈ S ×ˢ S, corr f f (quotKey p) := by
    rw [sum_product]
    simp only [quotKey,corr_div]
    simp_rw [sum_comm (s := S) (t := (univ : Finset X))]
    refine sum_nonneg fun x _ => ?_
    simp_rw [← mul_sum,← sum_mul]
    exact mul_self_nonneg _
  apply le_of_mul_le_mul_right _ (show 0 < r*K by positivity)
  calc
    _ = ((S.card:ℝ)*(r/K))^2 := by field_simp
    _ ≤ (∑ g ∈ S, corr f b g)^2 := by gcongr
    _ ≤ _ := hh.trans (mul_le_mul_of_nonneg_left hb hh')

variable [Fintype G]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rich (G : Type*) [Group G] [Fintype G] [MulAction G X] (f : X → ℝ) (r K : ℝ) :=
  (univ : Finset G).filter (fun g => r/K ≤ corr f f g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mem_rich : g ∈ rich G f r K ↔ r/K ≤ corr f f g := by simp [rich]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rich_step (hr : 0 < r) (hk : 10 ≤ K) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr f b g) :
    ∃ R ⊆ S ×ˢ S, (S.card:ℝ)^2 / K^6 ≤ R.card ∧ R.image quotKey ⊆ rich G f r (K^6) := by
  have hk' : 0 < K := by linarith
  let T := S ×ˢ S
  let good := fun p : G × G => r/K^6 ≤ corr f f (quotKey p)
  let R := T.filter good
  refine ⟨R,filter_subset _ _,?_,?_⟩
  · have hc : ∑ p ∈ T, corr f f (quotKey p) ≤ T.card * (r/K^6) + R.card * (r*K) := by
      rw [← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const]
      unfold R
      rw [sum_filter,← sum_add_distrib]
      refine sum_le_sum fun p _ => ?_
      by_cases hp : good p
      · rw [if_pos hp]
        exact ((self_corr_le f _).trans hf).trans (le_add_of_nonneg_left (by positivity))
      · rw [if_neg hp,add_zero]
        exact le_of_not_ge hp
    rw [show T = S ×ˢ S from rfl,card_product,Nat.cast_mul,← sq] at hc
    have h := (pair_lower hr hk' hb hs).trans hc
    have hh : (r/K^6) + (1/K^6)*(r*K) ≤ r/K^3 := by
      field_simp
      nlinarith [show K^2 ≤ K^3 from pow_le_pow_right₀ (by linarith) (by decide)]
    apply le_of_mul_le_mul_right _ (show 0 < r*K by positivity)
    have hh' := (mul_le_mul_of_nonneg_left hh (sq_nonneg (S.card:ℝ))).trans h
    rw [mul_add,← mul_assoc,← div_eq_mul_one_div] at hh'
    exact (le_of_add_le_add_left hh')
  · intro g hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hg
    exact mem_rich.mpr (mem_filter.mp hp).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem first_rich (hr : 0 < r) (hk : 10 ≤ K) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr f b g) (hp : 0 < (S.card:ℝ)) :
    (S.card:ℝ) / K^6 ≤ (rich G f r (K^6)).card := by
  obtain ⟨R,hR,he,hd⟩ := rich_step hr hk hf hb hs
  apply le_of_mul_le_mul_right _ hp
  rw [div_mul_eq_mul_div,← sq]
  apply he.trans
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun p => (quotKey p,p.2)) (fun p h => mem_product.mpr
    ⟨hd (mem_image_of_mem quotKey h),(mem_product.mp (hR h)).2⟩) ?_
  rintro ⟨x,y⟩ _ ⟨z,w⟩ _ h
  obtain ⟨hx,rfl⟩ := Prod.mk.inj h
  exact Prod.ext (div_left_inj.mp hx) rfl

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {G X : Type*} [Group G] [DecidableEq G] [Fintype X] [MulAction G X]
    {A B S H : Finset G} {g h : G} {f a b : X → ℝ} {r K L M Z : ℝ} {n : ℕ}

variable [Fintype G]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma ten_pow {K : ℝ} (hk : 10 ≤ K) {n : ℕ} (hn : n ≠ 0) : 10 ≤ K^n :=
  hk.trans (le_self_pow₀ (by linarith) hn)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem grow_loop (hr : 0 < r) (hk : 10 ≤ K) (hf : sqMass f ≤ r*K)
    (hz : Z ≤ L) (hu : ((rich G f r Z).card:ℝ) ≤ M) (n : ℕ)
    (hK : K^(6^n) ≤ Z)
    (hp : 0 < ((rich G f r K).card:ℝ))
    (hm : M < ((rich G f r K).card:ℝ) * L^n) :
    ∃ B ⊆ rich G f r Z, ((rich G f r K).card:ℝ)/L^68 ≤ B.card ∧
      ∃ H x, Cluster H B x (L^96) := by
  induction n generalizing K with
  | zero =>
    simp only [pow_zero,pow_one,mul_one] at hK hm
    refine False.elim (not_le.mpr hm (le_trans (Nat.cast_le.mpr (card_le_card ?_)) hu))
    exact fun g h => mem_rich.mpr ((div_le_div_of_nonneg_left hr.le (by linarith) hK).trans
      (mem_rich.mp h))
  | succ n ih =>
    rw [pow_succ',pow_mul] at hK
    have hk6 := ten_pow hk (by decide : (6:ℕ) ≠ 0)
    have hk6' : K^6 ≤ Z := (le_self_pow₀ (by linarith) (by positivity : (6:ℕ)^n ≠ 0)).trans hK
    have hk' : K ≤ K^6 := le_self_pow₀ (by linarith) (by decide)
    have hl : 10 ≤ L := hk6.trans (hk6'.trans hz)
    have hl' : 0 < L := by linarith
    by_cases hh : ((rich G f r (K^6)).card:ℝ) ≤ (rich G f r K).card*L
    · obtain ⟨R,hR,he,hd⟩ := rich_step hr hk hf hf
        (S:=rich G f r K) (fun g hg => mem_rich.mp hg)
      obtain ⟨B,hb,ht⟩ := bs_group hp hl hR
        ((div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (hk6'.trans hz)).trans he)
        ((Nat.cast_le.mpr (card_le_card hd)).trans hh)
      refine ⟨B,fun g h => mem_rich.mpr ((div_le_div_of_nonneg_left hr.le (by linarith)
        (hk'.trans hk6')).trans (mem_rich.mp (hb h))),ht⟩
    · have hh' : ((rich G f r K).card:ℝ) * L < (rich G f r (K^6)).card := lt_of_not_ge hh
      rw [pow_succ' L,← mul_assoc] at hm
      obtain ⟨B,hb,he,hd⟩ := ih hk6 (hf.trans (mul_le_mul_of_nonneg_left hk' hr.le)) hK
        (lt_trans (by positivity) hh')
        (hm.trans_le (mul_le_mul_of_nonneg_right hh'.le (by positivity)))
      exact ⟨B,hb,(div_le_div_of_nonneg_right
        ((le_mul_of_one_le_right hp.le (by linarith)).trans hh'.le) (by positivity)).trans he,hd⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem corr_group (hr : 0 < r) (hk : 10 ≤ K) (hf : sqMass f ≤ r*K) (hb : sqMass b ≤ r*K)
    (hs : ∀ g ∈ S, r/K ≤ corr b f g) (hs' : r ≤ (S.card:ℝ)) (hz : Z ≤ L)
    (hu : ((rich G f r Z).card:ℝ) ≤ r^2 * L^10) (n : ℕ)
    (hK : K^(6^(n+1)) ≤ Z) (hm : r*L^11 < L^n) :
    ∃ B ⊆ rich G f r Z, (S.card:ℝ)/L^69 ≤ B.card ∧ ∃ H x, Cluster H B x (L^96) := by
  have h₁ : 0 < (S⁻¹.card:ℝ) := by rw [card_inv]; exact hr.trans_le hs'
  have hh := first_rich hr hk hf hb (S:=S⁻¹) (by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_inv.mp hg
    rw [corr_inv]
    exact hs x hx) h₁
  rw [card_inv] at hh
  rw [pow_succ',pow_mul] at hK
  have hk6 := ten_pow hk (by decide : (6:ℕ) ≠ 0)
  have hl : K^6 ≤ L := ((le_self_pow₀ (by linarith)
    (by positivity : (6:ℕ)^n ≠ 0)).trans hK).trans hz
  have hl' : 0 < L := by linarith
  have hs'' := (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hl).trans hh
  have ht := (div_le_div_of_nonneg_right hs' hl'.le).trans hs''
  have ht' : r^2 * L^10 < ((rich G f r (K^6)).card:ℝ) * L^n := by
    calc
      _ = r/L * (r*L^11) := by field_simp
      _ < r/L * L^n := by gcongr
      _ ≤ _ := by gcongr
  obtain ⟨B,hB,hB',hH⟩ := grow_loop hr hk6 (hf.trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (by linarith) (by decide)) hr.le)) hz hu n hK
    (lt_of_lt_of_le (by positivity) ht) ht'
  refine ⟨B,hB,?_,hH⟩
  rw [show (S.card:ℝ)/L^69 = S.card/L/L^68 by field_simp]
  exact (div_le_div_of_nonneg_right hs'' (by positivity)).trans hB'

end Erdos89.Symmetry

end
end


/- FieldDepth -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {F : Type*} [Field F] [DecidableEq F] {A D : Finset F} {x y s : F} {m n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem collision_lower {α β : Type*} [DecidableEq α] [DecidableEq β] (U : Finset α) (w : α → β) (N : ℝ)
    (h : ((U.image w).card:ℝ) ≤ N) :
    (U.card:ℝ)^2 ≤ N * ((U.card:ℝ) +
      ((U ×ˢ U).filter (fun p => p.1 ≠ p.2 ∧ w p.1 = w p.2)).card) := by
  let C := fun b => ((U.filter fun a => w a = b).card:ℝ)
  have hs (f : α → ℝ) := sum_fiberwise_of_maps_to (s:=U) (t:=U.image w)
    (g:=w) (fun a ha => mem_image_of_mem w ha) f
  have ht : ∑ b ∈ U.image w, C b = (U.card:ℝ) := by
    simpa [C] using hs (fun _ => 1)
  have hh : (∑ b ∈ U.image w, C b ^ 2) =
      (((U ×ˢ U).filter (fun p => w p.1 = w p.2)).card:ℝ) := by
    have he := hs (fun a => C (w a))
    have he' : (∑ b ∈ U.image w, C b ^ 2) = ∑ a ∈ U, C (w a) := by
      rw [← he]
      refine sum_congr rfl fun b _ => ?_
      rw [sq,show C b * C b = ((U.filter fun a => w a = b).card:ℝ) * C b from rfl,
        ← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
    rw [he',← sum_boole, sum_product]
    simp [C,eq_comm]
  have he : (((U ×ˢ U).filter (fun p => w p.1 = w p.2)).card:ℝ) ≤
      (U.card:ℝ) + ((U ×ˢ U).filter (fun p => p.1 ≠ p.2 ∧ w p.1 = w p.2)).card := by
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    rw [← diag_card U]
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    by_cases h : p.1 = p.2
    · exact mem_union_left _ (mem_diag.mpr ⟨(mem_product.mp h₁).1,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h₁,h,h₂⟩)
  have hc := sum_mul_sq_le_sq_mul_sq (U.image w) (fun _ => (1:ℝ)) C
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,ht,hh] at hc
  exact hc.trans (mul_le_mul h he (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def mix (s : F) (p : F × F) := p.1 + s * p.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mix_unique {x y : F × F} {s t : F} (hxy : x ≠ y)
    (hs : mix s x = mix s y) (ht : mix t x = mix t y) : s = t := by
  unfold mix at *
  have ha : x.2 ≠ y.2 := fun e => hxy (Prod.ext (by rw [e] at hs; exact add_right_cancel hs) e)
  exact mul_right_cancel₀ (sub_ne_zero.mpr ha) (by linear_combination hs - ht)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mix_bound {N : ℝ} (hu : 0 < (A.card:ℝ))
    (hn : N * 2 < (A.card:ℝ)^2) (hn' : 0 ≤ N)
    (h : ∀ s ∈ D, (((A ×ˢ A).image (mix s)).card:ℝ) ≤ N) :
    (D.card:ℝ) < N * 2 ∨ D = ∅ := by
  by_cases hd : D = ∅
  · exact Or.inr hd
  left
  have hd' : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hd)
  let U := A ×ˢ A
  let bad := fun s (p : (F × F) × F × F) => p.1 ≠ p.2 ∧ mix s p.1 = mix s p.2
  have hh : ∑ s ∈ D, (((U ×ˢ U).filter (bad s)).card:ℝ) ≤ (U.card:ℝ)^2 := by
    simp_rw [← sum_boole]
    rw [sum_comm]
    rw [sq,← Nat.cast_mul,← card_product,← mul_one (((U ×ˢ U).card):ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p _ => ?_
    rw [sum_boole,Nat.cast_le_one,card_le_one]
    intro s hs t ht
    exact mix_unique (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2 (mem_filter.mp ht).2.2
  have he : D.card * (U.card:ℝ)^2 ≤ N * (D.card * (U.card:ℝ) + (U.card:ℝ)^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) hn')
    rw [← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,← sum_add_distrib,mul_sum]
    exact sum_le_sum (fun s hs => collision_lower U (mix s) N (h s hs))
  have hm : (U.card:ℝ) = (A.card:ℝ)^2 := by simp [U,sq]
  rw [← hm] at hn
  have hv : 0 < (U.card:ℝ) := hm.symm ▸ by positivity
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (U.card:ℝ))
  linarith only [he,mul_lt_mul_of_pos_left hn (mul_pos hd' hv)]

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {R S : Type*} [CommRing R] [CommRing S] [DecidableEq R] [DecidableEq S]
    {A : Finset R} {x y : R} {m n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pool (A : Finset R) : ℕ → Finset R
  | 0 => A
  | n + 1 =>
    let B := pool A n
    B ∪ (-B ∪ ((B+B) ∪ (B*B)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pool_succ (A : Finset R) (n : ℕ) : pool A n ⊆ pool A (n+1) := by
  rw [pool]
  exact subset_union_left

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pool_mono (h : m ≤ n) : pool A m ⊆ pool A n :=
  by
    induction h with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (pool_succ _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pool_mem (hx : x ∈ A) (n : ℕ) : x ∈ pool A n :=
  pool_mono (Nat.zero_le n) (show x ∈ pool A 0 from hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pool_neg (hx : x ∈ pool A n) : -x ∈ pool A (n+1) :=
  mem_union_right _ (mem_union_left _ (neg_mem_neg hx))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pool_add (hx : x ∈ pool A n) (hy : y ∈ pool A n) : x+y ∈ pool A (n+1) :=
  mem_union_right _ (mem_union_right _ (mem_union_left _ (add_mem_add hx hy)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pool_mul (hx : x ∈ pool A n) (hy : y ∈ pool A n) : x*y ∈ pool A (n+1) :=
  mem_union_right _ (mem_union_right _ (mem_union_right _ (mul_mem_mul hx hy)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pool_sub (hx : x ∈ pool A n) (hy : y ∈ pool A n) : x-y ∈ pool A (n+2) := by
  rw [sub_eq_add_neg]
  exact pool_add (pool_succ A n hx) (pool_neg hy)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pool_pool (A : Finset R) (m n : ℕ) : pool (pool A m) n = pool A (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.add_succ,pool.eq_2,ih]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pool_image (A : Finset R) (f : R →+* S) (n : ℕ) :
    (pool A n).image f = pool (A.image f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pool.eq_2,image_union,image_neg,image_add,image_mul,ih]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pool_subring (D : Set R) (h : ∀ a ∈ A, a ∈ D)
    (ha : ∀ x ∈ D, ∀ y ∈ D, x+y ∈ D) (hm : ∀ x ∈ D, ∀ y ∈ D, x*y ∈ D)
    (hn : ∀ x ∈ D, -x ∈ D) (n : ℕ) : ∀ x ∈ pool A n, x ∈ D := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro x hx
    simp only [pool.eq_2,mem_union] at hx
    rcases hx with h | h | h | h
    · exact ih _ h
    · obtain ⟨y,hy,rfl⟩ := mem_neg.mp h
      exact hn _ (ih _ hy)
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
      exact ha _ (ih _ hx) _ (ih _ hy)
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp h
      exact hm _ (ih _ hx) _ (ih _ hy)

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {F : Type*} [Field F] [DecidableEq F] {A D : Finset F} {x y s : F} {m n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Quotients (A : Finset F) (s : F) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, c ≠ d ∧ s = (a-b)/(c-d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rep (A : Finset F) (n : ℕ) (s : F) : Prop :=
  ∃ u ∈ pool A n, ∃ v ∈ pool A n, v ≠ 0 ∧ s = u/v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Quotients.rep2 (h : Quotients A s) : rep A 2 s := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,he,rfl⟩ := h
  exact ⟨_,pool_sub (pool_mem ha 0) (pool_mem hb 0),_,
    pool_sub (pool_mem hc 0) (pool_mem hd 0),sub_ne_zero.mpr he,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rep.up (h : rep A m s) (h' : m ≤ n) : rep A n s := by
  obtain ⟨u,hu,v,hv,he,rfl⟩ := h
  exact ⟨_,pool_mono h' hu,_,pool_mono h' hv,he,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rep.add (hx : rep A n x) (hy : rep A n y) : rep A (n+2) (x+y) := by
  obtain ⟨u,hu,v,hv,he,rfl⟩ := hx
  obtain ⟨a,ha,b,hb,hb',rfl⟩ := hy
  exact ⟨_,pool_add (pool_mul hu hb) (pool_mul ha hv),_,pool_succ _ _ (pool_mul hv hb),
    mul_ne_zero he hb',by field_simp⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rep.mul (hx : rep A n x) (hy : rep A n y) : rep A (n+1) (x*y) := by
  obtain ⟨u,hu,v,hv,he,rfl⟩ := hx
  obtain ⟨a,ha,b,hb,hb',rfl⟩ := hy
  exact ⟨_,pool_mul hu ha,_,pool_mul hv hb,mul_ne_zero he hb',div_mul_div_comm _ _ _ _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rep.mix_card (h : rep A n s) :
    ((A ×ˢ A).image (mix s)).card ≤ (pool A (n+2)).card := by
  obtain ⟨u,hu,v,hv,he,rfl⟩ := h
  refine card_le_card_of_injOn (fun x => v*x) ?_ (mul_right_injective₀ he).injOn
  intro x hx
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp h
  change v * (a + u / v * b) ∈ _
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ he]
  exact pool_add (pool_mul hv (pool_mem ha n)) (pool_mul hu (pool_mem hb n))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma quotients_of_small (h : ((A ×ˢ A).image (mix s)).card < A.card ^ 2) : Quotients A s := by
  by_contra hn
  have hi : Set.InjOn (mix s) ↑(A ×ˢ A) := by
    rintro ⟨a,b⟩ hp ⟨c,d⟩ hq h
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hc,hd⟩ := mem_product.mp hq
    change a + s*b = c + s*d at h
    by_cases he : b = d
    · rw [he] at h
      exact Prod.ext (add_right_cancel h) he
    · exact False.elim (hn ⟨c,hc,a,ha,b,hb,d,hd,he,
        (eq_div_iff (sub_ne_zero.mpr he)).mpr (by linear_combination h)⟩)
  rw [card_image_of_injOn hi,card_product,sq] at h
  exact lt_irrefl _ h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma quotients_field (h₀ : 0 ∈ A) (h₁ : 1 ∈ A)
    (h : (pool A 6).card < A.card ^ 2) :
    ∃ E : Subfield F, ∀ x, x ∈ E ↔ Quotients A x := by
  have grow : ∀ x, rep A 4 x → Quotients A x := fun _ hx =>
    quotients_of_small (lt_of_le_of_lt hx.mix_card h)
  have ha : ∀ x ∈ A, Quotients A x := fun x hx =>
    ⟨x,hx,0,h₀,1,h₁,0,h₀,one_ne_zero,by simp⟩
  refine ⟨{ carrier := {x | Quotients A x}
            zero_mem' := ha _ h₀
            one_mem' := ha _ h₁, add_mem' := fun hx hy => grow _ ((Quotients.rep2 hx).add (Quotients.rep2 hy))
            mul_mem' := fun hx hy => grow _ (((Quotients.rep2 hx).mul (Quotients.rep2 hy)).up
              (by decide))
            neg_mem' := ?_
            inv_mem' := ?_ },fun _ => Iff.rfl⟩
  · rintro _ ⟨a,ha,b,hb,c,hc,d,hd,he,rfl⟩
    exact ⟨b,hb,a,ha,c,hc,d,hd,he,by rw [← neg_div,neg_sub]⟩
  · rintro _ ⟨a,hax,b,hb,c,hc,d,hd,he,rfl⟩
    by_cases h' : a = b
    · simpa only [Set.mem_ofPred_eq,h',sub_self,zero_div,inv_zero] using ha 0 h₀
    · exact ⟨c,hc,d,hd,a,hax,b,hb,h',inv_div _ _⟩

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {F : Type*} [Field F] [DecidableEq F] {A D : Finset F} {x y s : F} {m n : ℕ}

variable [Fintype F]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pool_in_field (E : Subfield F) (h : ∀ x ∈ A, x ∈ E) (n : ℕ) : ∀ x ∈ pool A n, x ∈ E :=
  pool_subring (E : Set F) h (fun _ hx _ hy => E.add_mem hx hy)
    (fun _ hx _ hy => E.mul_mem hx hy) (fun _ hx => E.neg_mem hx) n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pool_grow (h₀ : 0 ∈ A) (h₁ : 1 ∈ A) (h : (pool A 6).card * 2 < A.card ^ 2) :
    ∃ E : Subfield F, ∀ x, x ∈ E ↔ x ∈ pool A 8 := by
  obtain ⟨E,he⟩ := quotients_field h₀ h₁ (by omega)
  have ha : ∀ x ∈ A, x ∈ E := fun x hx => (he x).mpr
    ⟨x,hx,0,h₀,1,h₁,0,h₀,one_ne_zero,by simp⟩
  let D := univ.filter (fun x => x ∈ E)
  have hd (x : F) : x ∈ D ↔ x ∈ E := by simp [D]
  have hh : (D.card:ℝ) < (pool A 6).card * 2 := by
    have hv : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,h₀⟩)
    refine (mix_bound hv (by exact_mod_cast h) (Nat.cast_nonneg (pool A 6).card)
      (D:=D) ?_).resolve_right (nonempty_iff_ne_empty.mp ⟨0,(hd _).mpr (E.zero_mem)⟩)
    intro s hs
    exact Nat.cast_le.mpr ((((he s).mp ((hd _).mp hs)).rep2.up
      (by decide : 2 ≤ 4)).mix_card)
  have ht : D.card < (pool A 6).card * 2 := by exact_mod_cast hh
  refine ⟨E,fun x => ⟨fun hx => ?_,fun h' => pool_in_field E ha _ _ h'⟩⟩
  let B := pool A 6
  let U := B.image (fun y => x+y)
  have hb : ∀ y ∈ B, y ∈ E := pool_in_field E ha 6
  have hm : B ∪ U ⊆ D := by
    intro y hy
    apply (hd y).mpr
    rcases mem_union.mp hy with hy | hy
    · exact hb _ hy
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact E.add_mem hx (hb _ hz)
  have hd' : ¬Disjoint B U := by
    intro h'
    have h'₁ := card_le_card hm
    rw [card_union_of_disjoint h',show U.card = B.card from
      card_image_of_injOn (add_right_injective x).injOn] at h'₁
    rw [mul_two] at ht
    exact (not_le.mpr ht) h'₁
  obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp hd'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy'
  simpa using pool_sub (show x+z ∈ pool A 6 from hy) (show z ∈ pool A 6 from hz)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem field_depth {T : ℝ} (ht : 10 ≤ T) (h₀ : 0 ∈ A) (h₁ : 1 ∈ A)
    (ha : T^2 < (A.card:ℝ)) (n : ℕ) (hu : ((pool A (8*n)).card:ℝ) ≤ T^(n+1)) :
    ∃ E : Subfield F, ∀ x, x ∈ E ↔ x ∈ pool A (8*n) := by
  by_contra hn
  have ht' : 0 < T := by linarith
  have h (k : ℕ) (hk : k ≤ n) : T^(k+1) < ((pool A (8*k)).card:ℝ) := by
    induction k with
    | zero => simpa [pool] using (show T < (A.card:ℝ) by nlinarith)
    | succ k ih =>
      let B := pool A (8*k)
      have hsize : T^2 < (B.card:ℝ) := ha.trans_le
        (Nat.cast_le.mpr (card_le_card fun x hx => pool_mem hx _))
      have hg : B.card ^ 2 ≤ (pool B 6).card * 2 := by
        by_contra! he
        obtain ⟨E,he'⟩ := pool_grow (pool_mem h₀ (8*k)) (pool_mem h₁ (8*k)) he
        apply hn
        refine ⟨E,fun x => ⟨fun hx => ?_,fun hx => ?_⟩⟩
        · have hx' := (he' x).mp hx
          rw [pool_pool] at hx'
          exact pool_mono (by omega : 8*k+8 ≤ 8*n) hx'
        · exact pool_in_field E (fun y hy => (he' y).mpr (pool_mem
            (pool_mem hy (8*k)) 8)) _ _ hx
      have hg' : (B.card:ℝ)^2 ≤ (pool B 6).card * 2 := by exact_mod_cast hg
      rw [pow_succ T (k+1)]
      calc
        _ < (B.card:ℝ) * T := mul_lt_mul_of_pos_right (ih (by omega)) ht'
        _ ≤ (B.card:ℝ) ^ 2 / 2 := by
          have : 2*T ≤ (B.card:ℝ) := by nlinarith
          nlinarith
        _ ≤ ((pool B 6).card:ℝ) := by linarith
        _ ≤ _ := by
          unfold B
          rw [pool_pool]
          exact Nat.cast_le.mpr (card_le_card (pool_mono (by omega)))
  exact (not_lt.mpr hu) (h n le_rfl)

end Erdos89.Symmetry

end
end
