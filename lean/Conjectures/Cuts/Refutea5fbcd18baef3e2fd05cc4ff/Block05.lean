import Conjectures.Cuts.Refutea5fbcd18baef3e2fd05cc4ff.Block04

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Obinna Okechukwu, Universality of double-critical graphs,
   https://github.com/obinnaokechukwu/math-results
   25bef282fb194241d77b24c1fa26aa758fcf7e1e,
   results/double-critical-conjecture, Apache-2.0.
   Changes include regrouping, library compatibility, proof adjustments
   and the bridge to the chromatic splitting statement. -/

-- DoubleCritical.PrivateCover.NarrowLemma31
section
namespace DoubleCritical.PrivateCover

theorem lemma31_narrow (j : ℕ) (hj : 3≤j) (hodd : Odd j)
    (U : Type*) [Fintype U]
    (hlo : 2^j/2≤Fintype.card U) (hhi : Fintype.card U≤2^j) :
    Lemma31Conclusion j U := by
  classical
  have hj0 : j≠0 := by omega
  let : Fintype (Narrow.RootField j) := Fintype.ofFinite _
  have hcard : Fintype.card (Narrow.RootField j)=2^j := by
    rw [← Nat.card_eq_fintype_card,Narrow.rootField_card j hj0]
  refine lemma31_from_field (K:=Narrow.RootField j) (U:=U) j hj
    ?_ hcard (Narrow.cube_bijective j hodd hj0) hlo hhi
  apply Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
  change (2 : ℕ) ^ _ = 2 ^ j
  rw [← Narrow.rootField_card j hj0]
  symm
  conv_rhs =>
    arg 1
    rw [← Nat.card_zmod 2]
  let kf : Field (ZMod 2) := inferInstance
  let vf : Field (Narrow.RootField j) := inferInstance
  let m := @Algebra.toModule (ZMod 2) (Narrow.RootField j) _ _ (Narrow.rootAlgebra j)
  exact @Module.natCard_eq_pow_finrank (ZMod 2) (Narrow.RootField j)
    kf.toDivisionRing vf.toCommRing.toRing.toAddCommGroup m
    (@Module.Finite.of_finite (ZMod 2) (Narrow.RootField j) _ _ m inferInstance)

end DoubleCritical.PrivateCover
end

-- DoubleCritical.ActualReportSystem
section
namespace DoubleCritical.ProductIsolation

open DoubleCritical.PrivateCover

theorem reindex_requestConditions {V I J L : Type*} {F : SimpleGraph V}
    {X : Set V} {B : I→Finset L} {Q : L→Set V} (e : I≃J)
    (h : RequestConditions F X B Q) :
    RequestConditions F X (fun j=>B (e.symm j)) Q := by
  have lift (D : Set L) (hD : Transversal B D) :
      Transversal (fun j=>B (e.symm j)) D := fun j => hD (e.symm j)
  refine ⟨h.proper,fun j=>h.block_nonempty (e.symm j),?_,?_,?_⟩
  · intro C
    obtain ⟨i,hi⟩ := h.obstruction C
    exact ⟨e i,by simpa using hi⟩
  · obtain ⟨C,D,hD,hserv⟩ := h.target
    exact ⟨C,D,lift D hD,hserv⟩
  · intro l z hz
    obtain ⟨D,hl,hD,C,hC⟩ := h.incidences l z hz
    exact ⟨D,hl,lift D hD,C,hC⟩

theorem actual_request_counts_positive {V I L : Type*} [Finite V] [Fintype I] [Fintype L]
    {F : SimpleGraph V} {X : Set V} {B : I→Finset L} {Q : L→Set V}
    (h : RequestConditions F X B Q) :
    0<Fintype.card I ∧ 0<Fintype.card L := by
  obtain ⟨C⟩ := colorable_chi F
  obtain ⟨i,_⟩ := h.obstruction C
  obtain ⟨l,_⟩ := h.block_nonempty i
  exact ⟨Fintype.card_pos_iff.mpr ⟨i⟩,Fintype.card_pos_iff.mpr ⟨l⟩⟩

theorem actual_report_system {V I L : Type*} [Finite V] [Fintype I] [Fintype L]
    {F : SimpleGraph V} {X : Set V} {B : I→Finset L} {Q : L→Set V}
    (hV : Nonempty V) (h : RequestConditions F X B Q) :
    ∃ (ell j : ℕ) (width : Fin (Fintype.card I)→ℕ)
      (S : ReportSystem (PaddedLabel L) (Fintype.card I) ell width),
      3≤ell ∧ 0<Fintype.card I ∧ Fintype.card I<ell ∧
      2^j<12*Fintype.card L*(Fintype.card I+3) ∧
      (∀ g,width g≤96*j) ∧
      RequestConditions F X S.blocks (padAllowed Q) := by
  classical
  obtain ⟨hb,hs⟩ := actual_request_counts_positive h
  let b := Fintype.card I
  let s := Fintype.card L
  let e : I≃Fin b := Fintype.equivFin I
  let B0 : Fin b→Finset (PaddedLabel L) := fun g=>padBlock (B (e.symm g))
  have hpadded : RequestConditions F X B0 (padAllowed Q) :=
    reindex_requestConditions e (padding_preserves_requests hV h)
  have hN : 2<3*s*(b+3) := by
    have hmul := Nat.mul_le_mul (show 3≤3*s by omega) (show 4≤b+3 by omega)
    omega
  obtain ⟨j,hj,ho,hQ,hupper,_⟩ := exists_least_odd_power (3*s*(b+3)) hN
  let ell := 2^j/(3*s)
  have hodd : Odd j := ⟨j/2,by omega⟩
  have each (g : Fin b) :
      ∃ n, 0<n ∧ n≤96*j ∧
        ∃ ρ : Word n → ({l : PaddedLabel L // l∈B0 g} × Fin ell),
          ReportingProperties ρ := by
    have hcard := padBlock_bounds (B (e.symm g))
    have ha := padded_alphabet_arithmetic s b (2^j) (B0 g).card hs hb hQ hcard
    have hlower : 2^j/2≤Fintype.card ({l : PaddedLabel L // l∈B0 g} × Fin ell) := by
      rw [Fintype.card_prod,Fintype.card_fin]
      rw [Fintype.card_coe]
      exact ha.2.1.trans ha.2.2.1
    have hhi : Fintype.card ({l : PaddedLabel L // l∈B0 g} × Fin ell)≤2^j := by
      rw [Fintype.card_prod,Fintype.card_fin]
      rw [Fintype.card_coe]
      exact ha.2.2.2.1.trans ha.2.2.2.2
    exact lemma31_narrow j hj hodd _ hlower hhi
  choose width hpos hwidth ρ hρ using each
  let g₀ : Fin b := ⟨0,hb⟩
  have hlen : b+3≤ell :=
    (padded_alphabet_arithmetic s b (2^j) (B0 g₀).card hs hb hQ
      (padBlock_bounds (B (e.symm g₀)))).1
  let S := reportSystemOfPrivateCover B0 hpos (show 3≤ell by omega) ρ hρ
  have hpow : 2^j<12*s*(b+3) := by
    have heq : 4*(3*s*(b+3))=12*s*(b+3) := by
      rw [← Nat.mul_assoc,show 4*(3*s)=12*s by
        rw [← Nat.mul_assoc]]
    rw [← heq]
    exact hupper
  refine ⟨ell,j,width,S,by omega,hb,by omega,hpow,hwidth,?_⟩
  exact hpadded

theorem proposition41_constructed {V W E I L : Type*}
    [Fintype V] [Fintype W] [Fintype E] [Fintype I] [Fintype L]
    (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E) (β : W→Bool)
    (hF : VertexCritical F) (hbit : BitProperty P β)
    (hH : ∀ x : E,chi (deleteVertices H {x})+1=chi H)
    (X : Set V) (B : I→Finset L) (Q : L→Set V)
    (hReq : RequestConditions F X B Q) :
    ∃ (ell j : ℕ) (width : Fin (Fintype.card I)→ℕ)
      (S : ReportSystem (PaddedLabel L) (Fintype.card I) ell width),
      3≤ell ∧ 0<Fintype.card I ∧ Fintype.card I<ell ∧
      2^j<12*Fintype.card L*(Fintype.card I+3) ∧
      (∀ g,width g≤96*j) ∧
      ∀ extra : ℕ,
        IsExtension (productBase width extra F P H)
          (productNeighbors (E:=E) S (padAllowed Q) β extra) ∧
        chi (deleteVertices (realizedGraph S (padAllowed Q) β extra F P H)
          (joinVertexSet (joinVertexSet X ∅) ∅)) =
        chi (deleteVertices (productBase width extra F P H) (joinVertexSet X ∅)) := by
  obtain ⟨ell,j,width,S,he,hb,hbl,hj,hw,hp⟩ := actual_report_system hF.1 hReq
  refine ⟨ell,j,width,S,he,hb,hbl,hj,hw,?_⟩
  intro extra
  exact realized_extension_and_target_cost S (padAllowed Q) β extra F P H
    he hb hbl hF hbit hH X hp

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.AppendixAConstants
section
theorem dcExpNat (n : ℕ) (x : ℝ) : Real.exp ((n:ℝ)*x) = Real.exp x ^ n := Real.exp_nat_mul x n
namespace DoubleCritical.ExplicitConstants

open scoped BigOperators

def p96 : ℕ := 3^95
def s96 : ℕ := 9*p96
def t96 : ℕ := 10*p96
def f96 : ℕ := 579
def q96 : ℕ := 480
def D96 : ℕ := 2^21
def M96 : ℕ := 393216
def m96 : ℕ := 2*D96^2*M96
def P96 : ℕ := f96*m96
def n96 : ℕ := 3*p96*m96
def R96 : ℕ := 2^90
def w96 : ℕ := 2^10
def k96 : ℕ := w96*R96*t96+1

theorem appendixA_scale :
    2^150 < p96 ∧ p96 < 2^151 ∧ s96 < 2^155 ∧ t96 < 2^155 ∧
    m96 < 2^62 ∧ P96 < 2^72 ∧ n96 < 2^215 := by decide +kernel

theorem appendixA_side_conditions :
    p96/3 < p96-3 ∧ q96-3>200 ∧ 2*3<10*p96 ∧
    2*P96<3*p96 ∧ n96≥4*t96 := by decide +kernel

set_option maxRecDepth 4096 in

theorem appendixA_bound9_num :
    16*P96*s96*(1+q96)*2 < 2^q96 := by decide +kernel

set_option maxRecDepth 4096 in

theorem appendixA_bound10_num :
    16*n96*s96*P96*(m96*P96)^32 < (2*p96)^32 := by
  have hb : 16*n96*s96*P96 < 2^(17*32) := by decide +kernel
  have hratio : 2^17*(m96*P96) ≤ 2*p96 := by decide +kernel
  have hpos : 0<(m96*P96)^32 := Nat.pow_pos (by decide +kernel)
  calc
    _ < 2^(17*32)*(m96*P96)^32 := Nat.mul_lt_mul_of_pos_right hb hpos
    _ = (2^17*(m96*P96))^32 :=
      (congrArg (fun z : ℕ => z*(m96*P96)^32) (pow_mul (2:ℕ) 17 32)).trans
        (mul_pow (2^17 : ℕ) (m96*P96) 32).symm
    _ ≤ _ := Nat.pow_le_pow_left hratio 32

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem appendixA_bound11_num :
    16*n96^200*(200*P96)^640 < (2*p96)^640 := by
  obtain ⟨_,_,_,_,_,_,hn0⟩ := appendixA_scale
  have hn : n96≤2^215 := hn0.le
  have hbase : 1 < (2 : ℕ) := by decide +kernel
  have hexponents : 4+215*200 < 71*640 := by decide +kernel
  have hmono : ∀ m n : ℕ, m < n → (2 : ℕ)^m < 2^n :=
    fun _ _ h => Nat.pow_lt_pow_right hbase h
  have hbound : 16*n96^200 < 2^(71*640) := by
    calc
      _ ≤ 16*(2^215 : ℕ)^200 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hn 200)
      _ = 2^(4+215*200) := by rw [show (16:ℕ)=2^4 by decide +kernel, pow_add,pow_mul]
      _ < 2^(71*640) := hmono (4+215*200) (71*640) hexponents
  have hratio : 2^71*(200*P96)≤2*p96 := by decide +kernel
  generalize he640 : (640:ℕ) = s at hbound ⊢
  have hpos : 0<(200*P96)^s := Nat.pow_pos (by decide +kernel)
  calc
    _ < 2^(71*s)*(200*P96)^s := Nat.mul_lt_mul_of_pos_right hbound hpos
    _ = (2^71*(200*P96))^s :=
      (congrArg (fun z : ℕ => z*(200*P96)^s) (pow_mul (2:ℕ) 71 s)).trans
        (mul_pow (2^71 : ℕ) (200*P96) s).symm
    _ ≤ _ := Nat.pow_le_pow_left hratio s

def bracket13Num : ℕ := s96*(1+s96*P96)*2^q96
def bracket13Den : ℕ := 12^(q96-200-3)

set_option maxRecDepth 4096 in

theorem appendixA_bound13_num :
    bracket13Num < bracket13Den ∧
    16*P96*bracket13Num < bracket13Den-bracket13Num := by decide +kernel

theorem appendixA_coverage_num :
    1+s96*P96 < 2^228 ∧ s96+1 < 2^156 ∧
    M96*P96*156 < p96 ∧ 5800*200*p96 < 3*p96*M96 := by decide +kernel

private theorem two_le_exp_one : (2:ℝ) ≤ Real.exp 1 := by
  calc
    (2:ℝ) = 1+1 := by norm_num
    _ ≤ Real.exp 1 := Real.add_one_le_exp 1

private theorem two_pow_le_exp (a : ℕ) : (2:ℝ)^a ≤ Real.exp (a:ℝ) := by
  calc
    _ ≤ (Real.exp 1)^a := pow_le_pow_left₀ (by norm_num) two_le_exp_one a
    _ = _ := by rw [← dcExpNat]; simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem appendixA_bound12_real :
    ((1+s96*P96 : ℕ):ℝ)^(10*p96) * ((s96+1 : ℕ):ℝ)^(M96*P96) *
      Real.exp (2000*(p96:ℝ) - 3*(p96:ℝ)*(M96:ℝ)/200) < (1:ℝ)/16 := by
  have h1 := appendixA_coverage_num.1
  have h2 := appendixA_coverage_num.2.1
  have h3 := appendixA_coverage_num.2.2.1
  have h4 := appendixA_coverage_num.2.2.2
  have hA : ((1+s96*P96 : ℕ):ℝ) ≤ Real.exp 228 := by
    calc
      _ ≤ (2:ℝ)^228 := by exact_mod_cast h1.le
      _ ≤ _ := two_pow_le_exp 228
  have hB : ((s96+1 : ℕ):ℝ) ≤ Real.exp 156 := by
    calc
      _ ≤ (2:ℝ)^156 := by exact_mod_cast h2.le
      _ ≤ _ := two_pow_le_exp 156
  have hA0 : 0 ≤ ((1+s96*P96 : ℕ):ℝ) := Nat.cast_nonneg _
  have hB0 : 0 ≤ ((s96+1 : ℕ):ℝ) := Nat.cast_nonneg _
  have hAp :
      ((1+s96*P96 : ℕ):ℝ)^(10*p96) ≤ Real.exp (((10*p96 : ℕ):ℝ)*228) := by
    calc
      _ ≤ (Real.exp 228)^(10*p96) := pow_le_pow_left₀ hA0 hA _
      _ = _ := (dcExpNat (10*p96) 228).symm
  have hBp :
      ((s96+1 : ℕ):ℝ)^(M96*P96) ≤ Real.exp (((M96*P96 : ℕ):ℝ)*156) := by
    calc
      _ ≤ (Real.exp 156)^(M96*P96) := pow_le_pow_left₀ hB0 hB _
      _ = _ := (dcExpNat (M96*P96) 156).symm
  have h3r : (((M96*P96 : ℕ):ℝ)*156) < (p96:ℝ) := by exact_mod_cast h3
  have h4r0 : (5800:ℝ)*200*(p96:ℝ) < 3*(p96:ℝ)*(M96:ℝ) := by exact_mod_cast h4
  have h4r : 5800*(p96:ℝ)<3*(p96:ℝ)*(M96:ℝ)/200 := by linarith
  have hp : (1:ℝ)≤(p96:ℝ) := by
    exact_mod_cast (show (1:ℕ)≤p96 by decide +kernel)
  let E : ℝ := 2000*(p96:ℝ)-3*(p96:ℝ)*(M96:ℝ)/200
  calc
    _ ≤ Real.exp (((10*p96 : ℕ):ℝ)*228) *
          Real.exp (((M96*P96 : ℕ):ℝ)*156) * Real.exp E :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hAp hBp (pow_nonneg hB0 _) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp ((((10*p96 : ℕ):ℝ)*228) + (((M96*P96 : ℕ):ℝ)*156) + E) := by
      rw [Real.exp_add,Real.exp_add]
    _ ≤ Real.exp (-16) := Real.exp_le_exp.mpr (by
      dsimp [E]
      push_cast at h3r ⊢
      linarith only [h3r,h4r,hp])
    _ < (1:ℝ)/16 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      linarith [Real.add_one_le_exp (16:ℝ)]

theorem finite_positive_geom_bound (x : ℝ) (hx : 0≤x) (h1 : x<1) (K : ℕ) :
    (∑ u ∈ Finset.range K, x^(u+1)) ≤ x/(1-x) := by
  have hpos : 0<(1-x) := by linarith
  have hm : (∑ u ∈ Finset.range K, x^u)*(1-x)=1-x^K := geom_sum_mul_neg x K
  apply (le_div_iff₀ hpos).2
  have he : (∑ u ∈ Finset.range K, x^(u+1)) =
      (∑ u ∈ Finset.range K, x^u)*x := by
    simp_rw [pow_succ]
    rw [Finset.sum_mul]
  rw [he,mul_right_comm,hm]
  have hnon : 0≤x^K := pow_nonneg hx _
  have hp := mul_nonneg hnon hx
  nlinarith

theorem appendixA_bound13_real (K : ℕ) :
    (P96:ℝ) * (∑ u ∈ Finset.range K,
      ((bracket13Num:ℝ)/(bracket13Den:ℝ))^(u+1)) < (1:ℝ)/16 := by
  let x : ℝ := (bracket13Num:ℝ)/(bracket13Den:ℝ)
  have hden : (0:ℝ)<(bracket13Den:ℝ) := by
    exact Nat.cast_pos.mpr (show (0:ℕ)<bracket13Den from Nat.pow_pos (by decide +kernel : 0 < 12))
  have hx : 0≤x := div_nonneg (Nat.cast_nonneg _) hden.le
  have hnum : (bracket13Num:ℝ)<(bracket13Den:ℝ) := by
    exact_mod_cast appendixA_bound13_num.1
  have h1 : x<1 := by
    apply (div_lt_iff₀ hden).2
    simpa only [one_mul] using hnum
  have hratio0 : (16:ℝ)*(P96:ℝ)*(bracket13Num:ℝ) <
      (bracket13Den:ℝ)-(bracket13Num:ℝ) := by
    have hh : ((16*P96*bracket13Num : ℕ):ℝ) <
        ((bracket13Den-bracket13Num : ℕ):ℝ) := by
      exact_mod_cast appendixA_bound13_num.2
    push_cast [Nat.cast_sub appendixA_bound13_num.1.le] at hh
    exact hh
  have hratio : (P96:ℝ)*(x/(1-x)) < (1:ℝ)/16 := by
    dsimp [x]
    have hd : (0:ℝ) < (bracket13Den:ℝ)-(bracket13Num:ℝ) := sub_pos.mpr hnum
    have he : 1-(bracket13Num:ℝ)/(bracket13Den:ℝ) =
        ((bracket13Den:ℝ)-(bracket13Num:ℝ))/(bracket13Den:ℝ) := by
      field_simp [hden.ne']
    rw [he,div_div_div_cancel_right₀ hden.ne']
    rw [←mul_div_assoc]
    apply (div_lt_div_iff₀ hd (by norm_num : (0:ℝ)<16)).2
    nlinarith
  exact (mul_le_mul_of_nonneg_left (finite_positive_geom_bound x hx h1 K)
    (Nat.cast_nonneg P96)).trans_lt hratio

set_option maxRecDepth 4096 in

theorem appendixA_extension_sizes :
    n96+3<2^216 ∧ 4*P96+12+3<2^75 ∧
      12*(2^216)*(2^75)<2^300 ∧
      1+96*300*2^75<R96 ∧ R96*n96<2^305 ∧
      2^1023>2^11*(2^610+8) := by decide +kernel

theorem appendixA_bit_budget (s0 b j : ℕ)
    (hs : s0≤n96+3) (hb : b≤4*P96+12)
    (hpow : 2^j<12*s0*(b+3)) :
    j<300 ∧ 1+96*b*j<R96 := by
  obtain ⟨hS,hB,hQ,hR,_,_⟩ := appendixA_extension_sizes
  have hs' : s0≤2^216 := hs.trans hS.le
  have hb' : b+3≤2^75 := by omega
  have hprod : 12*s0*(b+3)≤12*(2^216)*(2^75) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 12 hs') hb'
  have he : 2^j<2^300 := hpow.trans_le (hprod.trans hQ.le)
  have hbase : 1 < (2 : ℕ) := by decide +kernel
  have hreflect : ∀ a b : ℕ, (2 : ℕ)^a < 2^b → a < b :=
    fun a b h => (Nat.pow_lt_pow_iff_right (a:=2) (n:=a) (m:=b) hbase).1 h
  have hj : j<300 := hreflect j 300 he
  have hbudget : 96*b*j≤96*2^75*300 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 96 (by omega : b≤2^75)) hj.le
  have heq : 96*2^75*300=96*300*2^75 := by ac_rfl
  rw [heq] at hbudget
  exact ⟨hj,lt_of_le_of_lt (by omega : 1+96*b*j≤1+96*300*2^75) hR⟩

theorem appendixA_line_budget (targets : ℕ)
    (h : targets≤(R96*n96)^2+8) :
    2*w96*targets<2^(w96-1) := by
  obtain ⟨_,_,_,_,hN,hline⟩ := appendixA_extension_sizes
  have hh : (R96*n96)^2≤2^610 := by
    calc
      _ ≤ (2^305 : ℕ)^2 := Nat.pow_le_pow_left hN.le 2
      _ = 2^(305*2) := (pow_mul (2:ℕ) 305 2).symm
      _ = 2^610 := congrArg (fun n : ℕ => (2:ℕ)^n) (by decide +kernel : 305*2=610)
  have ht : targets≤2^610+8 := h.trans (Nat.add_le_add_right hh 8)
  have ht' : 2*w96*targets≤2^11*(2^610+8) := by
    have e : 2*w96=2^11 := by decide +kernel
    rw [e]
    exact Nat.mul_le_mul_left _ ht
  have e : w96-1=1023 := by decide +kernel
  rw [e]
  exact ht'.trans_lt hline

theorem exact_k_star : k96=10*2^100*3^95+1 ∧ k96<2^254 := by decide +kernel

end DoubleCritical.ExplicitConstants
end

-- DoubleCritical.UniformBitBudget
section
namespace DoubleCritical.ProductIsolation

open scoped BigOperators

def requestLabelBound (n h : ℕ) := n+h
def requestBlockBound (P h : ℕ) := P+h*(P+h+1)

def uniformCopyCount (n P h : ℕ) :=
  2+96*requestBlockBound P h*(12*requestLabelBound n h*(requestBlockBound P h+3))

theorem width_sum_le {b j : ℕ} (width : Fin b→ℕ) (hw : ∀ g,width g≤96*j) :
    (∑ g,width g)≤96*b*j := by
  calc
    _ ≤ ∑ _g : Fin b,96*j := Finset.sum_le_sum (fun g _ => hw g)
    _ = 96*b*j := by simp [Nat.mul_comm,Nat.mul_left_comm]

theorem uniform_width_fits {n P h s0 b j : ℕ} (width : Fin b→ℕ)
    (hs : s0≤requestLabelBound n h) (hb : b≤requestBlockBound P h)
    (hj : 2^j<12*s0*(b+3)) (hw : ∀ g,width g≤96*j) :
    (∑ g,width g)+1≤uniformCopyCount n P h := by
  have hb' : b+3≤requestBlockBound P h+3 := Nat.add_le_add_right hb _
  have hjmax : j≤12*requestLabelBound n h*(requestBlockBound P h+3) := by
    have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 12 hs) hb'
    have hjlt : j < 2^j := Nat.lt_two_pow_self
    exact hjlt.le.trans (hj.le.trans hh)
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 96 hb) hjmax
  have hsum := width_sum_le width hw
  unfold uniformCopyCount
  omega

theorem uniform_odd_exponent (s0 b : ℕ) (hs : 0<s0) (hb : 0<b) :
    ∃ j, 3≤j ∧ j % 2=1 ∧ 3*s0*(b+3)≤2^j ∧ 2^j<12*s0*(b+3) := by
  have hN : 2<3*s0*(b+3) := by
    have h1 : 3≤3*s0 := by omega
    have h2 : 4≤b+3 := by omega
    have hn := Nat.mul_le_mul h1 h2
    omega
  obtain ⟨j,h3,ho,hl,hu,_⟩ := exists_least_odd_power (3*s0*(b+3)) hN
  have he : 4*(3*s0*(b+3))=12*s0*(b+3) := by
    calc
      4*(3*s0*(b+3)) = (4*(3*s0))*(b+3) := (Nat.mul_assoc 4 (3*s0) (b+3)).symm
      _ = ((4*3)*s0)*(b+3) := congrArg (fun k : ℕ => k*(b+3)) (Nat.mul_assoc 4 3 s0).symm
      _ = 12*s0*(b+3) := rfl
  exact ⟨j,h3,ho,hl,he ▸ hu⟩

theorem appendixA_uniform_width_fits {s0 b j : ℕ} (width : Fin b→ℕ)
    (hs : s0≤ExplicitConstants.n96+3)
    (hb : b≤4*ExplicitConstants.P96+12)
    (hj : 2^j<12*s0*(b+3)) (hw : ∀ g,width g≤96*j) :
    (∑ g,width g)+1≤ExplicitConstants.R96 := by
  have ha := (ExplicitConstants.appendixA_bit_budget s0 b j hs hb hj).2
  have hbnd := width_sum_le width hw
  omega

theorem requestBlockBound_three (P : ℕ) : requestBlockBound P 3=4*P+12 := by
  simp [requestBlockBound,Nat.mul_add]
  omega

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.ExtensionTransport
section
namespace DoubleCritical

universe u v w
variable {V : Type u} {W : Type v} {A : Type w}
variable {J : SimpleGraph V} {K : SimpleGraph W}

def transportNeighborhood (e : J ≃g K) (N : A→Set V) (a : A) : Set W :=
  e '' N a

theorem transportNeighborhood_mem (e : J ≃g K) (N : A→Set V)
    (a : A) (x : V) :
    e x ∈ transportNeighborhood e N a ↔ x ∈ N a := by
  constructor
  · rintro ⟨y,hy,he⟩
    exact (e.toEquiv.injective he) ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

def extensionTransportIso (e : J ≃g K) (N : A→Set V) :
    extensionGraph J N ≃g extensionGraph K (transportNeighborhood e N) where
  toEquiv := Equiv.sumCongr e.toEquiv (Equiv.refl A)
  map_rel_iff' := by
    rintro (x|a) (y|b)
    · exact e.map_adj_iff
    · exact transportNeighborhood_mem e N b x
    · exact transportNeighborhood_mem e N a y
    · rfl

theorem vertexCritical_transport [Finite V] [Finite W] (e : J ≃g K)
    (h : VertexCritical J) : VertexCritical K := by
  obtain ⟨x⟩ := h.1
  refine ⟨⟨e x⟩,?_⟩
  intro y
  obtain ⟨z,rfl⟩ := e.toEquiv.surjective y
  have he := chi_congr (deleteIso e ({z}:Set V))
  rw [Set.image_singleton] at he
  change chi (deleteVertices K {e z}) + 1 = chi K
  rw [← he,← chi_congr e]
  exact h.2 z

theorem isExtension_transport [Finite V] [Finite W] [Finite A]
    (e : J ≃g K) (N : A→Set V) (h : IsExtension J N) :
    IsExtension K (transportNeighborhood e N) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite A
  let E := extensionTransportIso e N
  have hc := chi_congr E
  refine ⟨h.1,?_,vertexCritical_transport e h.2.2.1,?_,?_⟩
  · intro a
    obtain ⟨x,hx⟩ := h.2.1 a
    exact ⟨e x,⟨x,hx,rfl⟩⟩
  · rw [← hc,← chi_congr e]
    exact h.2.2.2.1
  · intro a y hy
    obtain ⟨x,rfl⟩ := e.toEquiv.surjective y
    have hx := (transportNeighborhood_mem e N a x).mp hy
    have he := chi_delete_pair_congr E (Sum.inr a) (Sum.inl x)
    change chi (deleteVertices (extensionGraph J N) {Sum.inr a,Sum.inl x}) =
      chi (deleteVertices (extensionGraph K (transportNeighborhood e N)) {Sum.inr a,Sum.inl (e x)}) at he
    change chi (deleteVertices (extensionGraph K (transportNeighborhood e N)) {Sum.inr a,Sum.inl (e x)}) + 2 =
      chi (extensionGraph K (transportNeighborhood e N))
    rw [← he,← hc]
    exact h.2.2.2.2 a x hx

theorem extensionTransport_image_target (e : J ≃g K) (N : A→Set V) (X : Set V) :
    extensionTransportIso e N '' joinVertexSet X (∅:Set A) =
      joinVertexSet (e '' X) (∅:Set A) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    cases x with
    | inl x => exact ⟨x,hx,rfl⟩
    | inr a => exact False.elim hx
  · cases z with
    | inl y =>
      rintro ⟨x,hx,rfl⟩
      exact ⟨Sum.inl x,hx,rfl⟩
    | inr a =>
      intro ha
      exact False.elim ha

theorem target_cost_transport [Finite V] [Finite W] [Finite A]
    (e : J ≃g K) (N : A→Set V) (X : Set V)
    (h : chi (deleteVertices (extensionGraph J N) (joinVertexSet X (∅:Set A))) =
      chi (deleteVertices J X)) :
    chi (deleteVertices (extensionGraph K (transportNeighborhood e N))
      (joinVertexSet (e '' X) (∅:Set A))) =
      chi (deleteVertices K (e '' X)) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite A
  have he := chi_congr (deleteIso (extensionTransportIso e N) (joinVertexSet X (∅:Set A)))
  rw [extensionTransport_image_target] at he
  rw [← he,h]
  exact chi_congr (deleteIso e X)

end DoubleCritical
end

-- DoubleCritical.ProductBaseReindex
section
namespace DoubleCritical.ProductIsolation

universe u v w

variable {I : Type u} {V : Type v} [DecidableEq I]
variable {b : ℕ} {width : Fin b→ℕ} {extra : ℕ}

def productBaseSplitIso (F : SimpleGraph V) (i : I)
    (e : Slots width extra ≃ OtherCopies i) :
    productBase width extra F F (⊥ : SimpleGraph PEmpty) ≃g
      join F (copyJoin (I:=OtherCopies i) F) where
  toEquiv := Equiv.sumCongr (Equiv.refl V)
    ((Equiv.sumEmpty (Slots width extra × V) PEmpty).trans
      (Equiv.prodCongr e (Equiv.refl V)))
  map_rel_iff' := by
    rintro (x | x | x) (y | y | y)
    · rfl
    · rfl
    · exact y.elim
    · rfl
    · change (e x.1 ≠ e y.1 ∨ F.Adj x.2 y.2) ↔
        (x.1 ≠ y.1 ∨ F.Adj x.2 y.2)
      simp
    · exact y.elim
    · exact x.elim
    · exact x.elim
    · exact x.elim

def productBaseIso (F : SimpleGraph V) (i : I)
    (e : Slots width extra ≃ OtherCopies i) :
    productBase width extra F F (⊥ : SimpleGraph PEmpty) ≃g
      copyJoin (I:=I) F :=
  (productBaseSplitIso F i e).trans (splitCopyIso F i).symm

theorem productBaseIso_selected (F : SimpleGraph V) (i : I)
    (e : Slots width extra ≃ OtherCopies i) (x : V) :
    productBaseIso F i e (Sum.inl x)=(i,x) := by
  rfl

theorem productBaseIso_target_image (F : SimpleGraph V) (i : I)
    (e : Slots width extra ≃ OtherCopies i) (X : Set V) :
    productBaseIso.{u,v,w} F i e '' (Sum.inl '' X) = (fun x => (i,x)) '' X := by
  ext z
  constructor
  · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(productBaseIso_selected.{u,v,w} F i e x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨Sum.inl x,⟨x,hx,rfl⟩,productBaseIso_selected.{u,v,w} F i e x⟩

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.SlotFilling
section
namespace DoubleCritical.ProductIsolation

open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem otherCopies_card (i : I) :
    Fintype.card (OtherCopies i) = Fintype.card I-1 := by
  change Fintype.card {j : I // ¬j=i}=_
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]

theorem slots_card {b : ℕ} (width : Fin b→ℕ) (extra : ℕ) :
    Fintype.card (Slots width extra) = (∑ g, width g)+extra := by
  simp [Slots,Fintype.card_sigma]

def surplusSlots {b : ℕ} (width : Fin b→ℕ) : ℕ :=
    Fintype.card I-1-(∑ g,width g)

noncomputable def fillSlotsEquiv {b : ℕ} (width : Fin b→ℕ) (i : I)
    (h : (∑ g,width g)+1≤Fintype.card I) :
    Slots width (surplusSlots (I:=I) width) ≃ OtherCopies i :=
  Fintype.equivOfCardEq (by
    rw [slots_card,otherCopies_card]
    unfold surplusSlots
    omega)

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.LocalToCommonExtension
section
namespace DoubleCritical.ProductIsolation

open scoped BigOperators

universe uE

variable {I V L : Type*} [Fintype I] [DecidableEq I] [Fintype V]

omit [Fintype V] in
theorem joinVertexSet_left_image {W : Type*} (X : Set V) :
    joinVertexSet X (∅ : Set W) = Sum.inl '' X := by
  ext z
  cases z with
  | inl x => simp [joinVertexSet]
  | inr y => simp [joinVertexSet]

theorem localToCommonExtension {b ell : ℕ} {width : Fin b→ℕ}
    (F : SimpleGraph V) (i : I) (S : ReportSystem L b ell width)
    (Q : L→Set V) (β : V→Bool) (X : Set V)
    (hwidth : (∑ g,width g)+1≤Fintype.card I)
    (hExt : IsExtension
      (productBase width (surplusSlots (I:=I) width) F F (⊥ : SimpleGraph PEmpty.{uE+1}))
      (productNeighbors (E:=PEmpty.{uE+1}) S Q β (surplusSlots (I:=I) width)))
    (hcost : chi (deleteVertices
      (realizedGraph S Q β (surplusSlots (I:=I) width) F F (⊥ : SimpleGraph PEmpty.{uE+1}))
      (joinVertexSet (joinVertexSet X ∅) ∅)) =
      chi (deleteVertices
        (productBase width (surplusSlots (I:=I) width) F F (⊥ : SimpleGraph PEmpty.{uE+1}))
        (joinVertexSet X ∅))) :
    ∃ N : ProductVertex S → Set (I×V),
      IsExtension (copyJoin F) N ∧
      chi (deleteVertices (extensionGraph (copyJoin F) N)
        (joinVertexSet ((fun x=>(i,x)) '' X) ∅)) =
      chi (deleteVertices (copyJoin F) ((fun x=>(i,x)) '' X)) := by
  classical
  let e : productBase width (surplusSlots (I:=I) width) F F
      (⊥ : SimpleGraph PEmpty.{uE+1}) ≃g copyJoin (I:=I) F :=
    productBaseIso F i (fillSlotsEquiv width i hwidth)
  let N := productNeighbors (E:=PEmpty.{uE+1}) S Q β (surplusSlots (I:=I) width)
  refine ⟨transportNeighborhood e N,isExtension_transport e N hExt,?_⟩
  have he := target_cost_transport e N (joinVertexSet X ∅) hcost
  have ht : e '' joinVertexSet X ∅ = (fun x=>(i,x)) '' X := by
    rw [joinVertexSet_left_image]
    exact productBaseIso_target_image F i (fillSlotsEquiv width i hwidth) X
  rw [ht] at he
  exact he

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.ConstructedLocalExtension
section
namespace DoubleCritical.ProductIsolation

open scoped BigOperators
variable {I O V L : Type*} [Fintype I] [DecidableEq I]
variable [Fintype O] [Fintype V] [Fintype L]

theorem constructed_local_extension
    (F : SimpleGraph V) (β : V→Bool) (hbit : BitProperty F β)
    (i : I) (X : Set V) (B : O→Finset L) (Q : L→Set V)
    (hReq : RequestConditions F X B Q)
    (hwidth : ∀ (j : ℕ) (width : Fin (Fintype.card O)→ℕ),
      2^j<12*Fintype.card L*(Fintype.card O+3) →
      (∀ g,width g≤96*j) → (∑ g,width g)+1≤Fintype.card I) :
    ∃ (A : Type) (_ : Fintype A) (N : A→Set (I×V)),
      IsExtension (copyJoin F) N ∧
      chi (deleteVertices (extensionGraph (copyJoin F) N)
        (joinVertexSet ((fun x=>(i,x)) '' X) ∅)) =
      chi (deleteVertices (copyJoin F) ((fun x=>(i,x)) '' X)) := by
  classical
  have hH : ∀ x : PEmpty.{1},chi (deleteVertices (⊥ : SimpleGraph PEmpty.{1}) {x})+1=
      chi (⊥ : SimpleGraph PEmpty.{1}) := fun x=>x.elim
  obtain ⟨ell,j,width,S,_,_,_,hj,hw,hProp⟩ :=
    proposition41_constructed F F (⊥ : SimpleGraph PEmpty.{1}) β hbit.1 hbit hH X B Q hReq
  have hfit := hwidth j width hj hw
  obtain ⟨hExt,hcost⟩ := hProp (surplusSlots (I:=I) width)
  obtain ⟨N,hN,hNC⟩ :=
    localToCommonExtension F i S (padAllowed Q) β X hfit hExt hcost
  exact ⟨ProductVertex S,Fintype.ofFinite _,N,hN,hNC⟩

theorem uniform_constructed_local_extension
    (F : SimpleGraph V) (β : V→Bool) (hbit : BitProperty F β)
    (i : I) (X : Set V) (B : O→Finset L) (Q : L→Set V)
    (hReq : RequestConditions F X B Q) (P h : ℕ)
    (hs : Fintype.card L≤requestLabelBound (Fintype.card V) h)
    (hb : Fintype.card O≤requestBlockBound P h)
    (hR : uniformCopyCount (Fintype.card V) P h≤Fintype.card I) :
    ∃ (A : Type) (_ : Fintype A) (N : A→Set (I×V)),
      IsExtension (copyJoin F) N ∧
      chi (deleteVertices (extensionGraph (copyJoin F) N)
        (joinVertexSet ((fun x=>(i,x)) '' X) ∅)) =
      chi (deleteVertices (copyJoin F) ((fun x=>(i,x)) '' X)) := by
  apply constructed_local_extension F β hbit i X B Q hReq
  intro j width hj hw
  exact (uniform_width_fits width hs hb hj hw).trans hR

theorem appendixA_constructed_local_extension
    (F : SimpleGraph V) (β : V→Bool) (hbit : BitProperty F β)
    (i : I) (X : Set V) (B : O→Finset L) (Q : L→Set V)
    (hReq : RequestConditions F X B Q)
    (hs : Fintype.card L≤ExplicitConstants.n96+3)
    (hb : Fintype.card O≤4*ExplicitConstants.P96+12)
    (hR : ExplicitConstants.R96≤Fintype.card I) :
    ∃ (A : Type) (_ : Fintype A) (N : A→Set (I×V)),
      IsExtension (copyJoin F) N ∧
      chi (deleteVertices (extensionGraph (copyJoin F) N)
        (joinVertexSet ((fun x=>(i,x)) '' X) ∅)) =
      chi (deleteVertices (copyJoin F) ((fun x=>(i,x)) '' X)) := by
  apply constructed_local_extension F β hbit i X B Q hReq
  intro j width hj hw
  exact (appendixA_uniform_width_fits width hs hb hj hw).trans hR

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.CommonBitExtension
section
namespace DoubleCritical.ProductIsolation

variable {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V]

def commonBitNeighborhood (F : SimpleGraph V) (i : I) (β : V→Bool) :
    Bool → Set (I×V) :=
  transportNeighborhood (splitCopyIso F i).symm (joinExtensionNeighborhood (bitNeighborhood β))

theorem commonBitExtension (F : SimpleGraph V) (β : V→Bool)
    (hbit : BitProperty F β) (i j : I) (hij : j≠i) :
    IsExtension (copyJoin F) (commonBitNeighborhood F i β) := by
  classical
  let _ : Nonempty (OtherCopies i) := ⟨⟨j,hij⟩⟩
  have hother : VertexCritical (copyJoin (I:=OtherCopies i) F) :=
    vertexCritical_copyJoin F hbit.1
  have he := bit_property_join_extension F (copyJoin (I:=OtherCopies i) F) β hbit hother
  exact isExtension_transport (splitCopyIso F i).symm
    (joinExtensionNeighborhood (bitNeighborhood β)) he

end DoubleCritical.ProductIsolation
end

-- DoubleCritical.HeadlineFromBase
section
namespace DoubleCritical

universe u v
variable {V : Type u} {W : Type v}

theorem join_universal_left (G : SimpleGraph V) (H : SimpleGraph W) (x : V) :
    (join G H).IsUniversal (Sum.inl x) ↔ G.IsUniversal x := by
  constructor
  · intro hu y hy
    exact hu (fun he=>hy (Sum.inl.inj he))
  · intro hu z hz
    cases z with
    | inl y => exact hu (fun he=>hz (congrArg Sum.inl he))
    | inr y => exact join_adj_cross G H x y

theorem join_universal_right (G : SimpleGraph V) (H : SimpleGraph W) (x : W) :
    (join G H).IsUniversal (Sum.inr x) ↔ H.IsUniversal x := by
  constructor
  · intro hu y hy
    exact hu (fun he=>hy (Sum.inr.inj he))
  · intro hu z hz
    cases z with
    | inl y => exact join_adj_cross_rev G H y x
    | inr y => exact hu (fun he=>hz (congrArg Sum.inr he))

theorem cone_unique_universal (G : SimpleGraph V) (hn : ∀ x : V,¬G.IsUniversal x) :
    ∃! x : V⊕PUnit.{v+1}, (cone G).IsUniversal x := by
  refine ⟨Sum.inr PUnit.unit,?_ ,?_⟩
  · apply (join_universal_right G (⊥:SimpleGraph PUnit.{v+1}) PUnit.unit).mpr
    intro y hy
    exact (hy (Subsingleton.elim _ _)).elim
  · intro z hz
    cases z with
    | inl x => exact (hn x ((join_universal_left G (⊥:SimpleGraph PUnit.{v+1}) x).mp hz)).elim
    | inr x => exact congrArg Sum.inr (Subsingleton.elim _ _)

theorem cone_counterexample_succ (k : ℕ) (h : CounterexampleAt k) : CounterexampleAt (k+1) := by
  obtain ⟨n,G,hDC,hG,hk⟩ := h
  let _ : Nonempty (Fin n) := hDC.1.nonempty
  let C : SimpleGraph (Fin n⊕PUnit.{1}) := cone G
  exact counterexampleAt_of_finite C (k+1) ((doubleCritical_cone_iff G).mpr hDC)
    (fun he=>hG ((cone_complete_iff G).mp he)) (by rw [show C=cone G from rfl,chi_cone,hk])

theorem all_counterexamples_above (k : ℕ) (h : CounterexampleAt k) :
    ∀ j : ℕ,k≤j → CounterexampleAt j := by
  have hs : ∀ d : ℕ,CounterexampleAt (k+d) := by
    intro d
    induction d with
    | zero => simpa using h
    | succ d ih =>
      rw [Nat.add_succ]
      exact cone_counterexample_succ (k+d) ih
  intro j hj
  have hsum : k+(j-k)=j := Nat.add_sub_of_le hj
  exact hsum ▸ hs (j-k)

theorem relabel_counterexample_no_universal (G : SimpleGraph V) [Finite V] (k : ℕ)
    (hDC : IsDoubleCritical G) (hG : G≠⊤) (hk : chi G=k)
    (hu : ∀ x : V,¬G.IsUniversal x) :
    ∃ n : ℕ,∃ H : SimpleGraph (Fin n),
      IsDoubleCritical H ∧ H≠⊤ ∧ chi H=k ∧ ∀ x : Fin n,¬H.IsUniversal x := by
  classical
  let _ := Fintype.ofFinite V
  let n := Fintype.card V
  let H := G.overFin (n:=n) rfl
  let e : G≃g H := G.overFinIso (n:=n) rfl
  refine ⟨n,H,doubleCritical_of_iso e hDC,noncomplete_of_iso e hG,(chi_congr e).symm.trans hk,?_⟩
  intro x hx
  obtain ⟨z,rfl⟩ := e.toEquiv.surjective x
  exact hu z ((universal_congr e z).mpr hx)

theorem relabel_counterexample_one_universal (G : SimpleGraph V) [Finite V] (k : ℕ)
    (hDC : IsDoubleCritical G) (hG : G≠⊤) (hk : chi G=k)
    (hu : ∃! x : V,G.IsUniversal x) :
    ∃ n : ℕ,∃ H : SimpleGraph (Fin n),
      IsDoubleCritical H ∧ H≠⊤ ∧ chi H=k ∧ ∃! x : Fin n,H.IsUniversal x := by
  classical
  let _ := Fintype.ofFinite V
  let n := Fintype.card V
  let H := G.overFin (n:=n) rfl
  let e : G≃g H := G.overFinIso (n:=n) rfl
  obtain ⟨x,hx,huniq⟩ := hu
  refine ⟨n,H,doubleCritical_of_iso e hDC,noncomplete_of_iso e hG,(chi_congr e).symm.trans hk,
    ⟨e x,(universal_congr e x).mp hx,?_⟩⟩
  intro y hy
  obtain ⟨z,rfl⟩ := e.toEquiv.surjective y
  exact congrArg e (huniq z ((universal_congr e z).mpr hy))

theorem headline_of_explicit_base (G : SimpleGraph V) [Finite V]
    (hDC : IsDoubleCritical G) (hk : chi G=kStar)
    (hu : ∀ x : V,¬G.IsUniversal x) : MainCounterexampleClaim := by
  let _ : Nonempty V := hDC.1.nonempty
  have hn : G≠⊤ := by
    intro he
    obtain ⟨x⟩ := ‹Nonempty V›
    exact hu x (SimpleGraph.eq_top_iff_forall_isUniversal.mp he x)
  let _ : Fintype V := Fintype.ofFinite V
  let C : SimpleGraph (V⊕PUnit.{1}) := cone G
  refine ⟨all_counterexamples_above kStar (counterexampleAt_of_finite G kStar hDC hn hk),
    relabel_counterexample_no_universal G kStar hDC hn hk hu,?_⟩
  exact relabel_counterexample_one_universal C (kStar+1)
    ((doubleCritical_cone_iff G).mpr hDC)
    (fun he=>hn ((cone_complete_iff G).mp he))
    (by rw [show C=cone G from rfl,chi_cone,hk])
    (cone_unique_universal G hu)

end DoubleCritical
end

-- DoubleCritical.NoUniversalExtension
section
namespace DoubleCritical.PhaseData

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B]
variable [Nontrivial K]
variable (D : PhaseData V P B K) {p s q h : ℕ} (H : D.Conditions p s q h)

omit [Fintype P] [DecidableEq B] in
include H in
theorem phase_has_nonneighbor (hroot : Function.Surjective D.root) (hq : 2≤q) (v : V) :
    ∃ w : V,v≠w ∧ ¬D.graph.Adj v w := by
  classical
  obtain ⟨k,hk⟩ := exists_ne (D.block v)
  obtain ⟨π,hπ⟩ := hroot k
  have hv : v∉D.special π := fun he=>hk (hπ.symm.trans (D.specialRoot π v he).symm)
  obtain hs | ⟨b,hb⟩ := D.partition π v
  · exact (hv hs).elim
  · have hc : 1<(H.witness π b).card := by rw [H.witnessCard]; omega
    obtain ⟨x,y,hx,hy,hne⟩ := Finset.one_lt_card_iff.mp hc
    by_cases he : x=v
    · exact ⟨y,he ▸ hne,D.bin_stable π b v hb y (H.witnessSubset π b hy)⟩
    · exact ⟨x,(fun hvx => he hvx.symm),D.bin_stable π b v hb x (H.witnessSubset π b hx)⟩

omit [Fintype P] [DecidableEq B] in
include H in
theorem phase_no_universal (hroot : Function.Surjective D.root) (hq : 2≤q) :
    ∀ v : V,¬D.graph.IsUniversal v := by
  intro v hv
  obtain ⟨w,hne,hn⟩ := D.phase_has_nonneighbor H hroot hq v
  exact hn (hv hne)

end DoubleCritical.PhaseData

namespace DoubleCritical

universe u v w
variable {V : Type u} {A : Type v} {I : Type w}

theorem copyJoin_no_universal (G : SimpleGraph V) (h : ∀ x : V,¬G.IsUniversal x) :
    ∀ v : I×V,¬(ProductIsolation.copyJoin G).IsUniversal v := by
  intro ⟨i,x⟩ hv
  apply h x
  intro y hy
  have hh := hv (w:=(i,y)) (fun he=>hy (congrArg Prod.snd he))
  rcases hh with hi | ha
  · exact (hi rfl).elim
  · exact ha

theorem stable_extension_no_universal (J : SimpleGraph V) (N : A→Set V)
    (hold : ∀ x : V,¬J.IsUniversal x) (hnew : ∀ a : A,∃ b : A,a≠b) :
    ∀ v : V⊕A,¬(extensionGraph J N).IsUniversal v := by
  intro v hv
  cases v with
  | inl x =>
    apply hold x
    intro y hy
    exact hv (w:=Sum.inl y) (fun he=>hy (Sum.inl.inj he))
  | inr a =>
    obtain ⟨b,hne⟩ := hnew a
    exact hv (w:=Sum.inr b) (fun he=>hne (Sum.inr.inj he))

theorem nontrivial_cells_of_cover {W : Type*} [Fintype W] [DecidableEq W]
    (cells : A→Finset W) (hc : ∀ a,(cells a).card≤2)
    (hcover : ∀ w : W,∃ a,w∈cells a) (hword : 2<Fintype.card W) :
    ∀ a : A,∃ b : A,a≠b := by
  classical
  intro a
  by_contra hn
  have hsub : (Finset.univ : Finset W)⊆cells a := by
    intro x _
    obtain ⟨b,hb⟩ := hcover x
    have he : a=b := by by_contra he; exact hn ⟨b,he⟩
    exact he.symm ▸ hb
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ] at hle
  exact (not_le_of_gt hword) (hle.trans (hc a))

end DoubleCritical
end

-- DoubleCritical.ExponentialDominance
section
namespace DoubleCritical.ExplicitGrowth

theorem nat_le_two_pow (r : ℕ) : r≤2^r := by
  induction r with
  | zero=>simp
  | succ r ih=>
    rw [pow_succ]
    have hp : 0<(2:ℕ)^r := Nat.pow_pos (by decide)
    omega

theorem square_le_two_pow (r : ℕ) (hr : 4≤r) : r*r≤2^r := by
  induction r,hr using Nat.le_induction with
  | base=>decide
  | succ n hn ih=>
    rw [pow_succ]
    calc
      (n+1)*(n+1) = n*n+2*n+1 := by ring
      _ ≤ (n*n)*2 := by
        have h4n : 4*n≤n*n := Nat.mul_le_mul_right n hn
        omega
      _ ≤ 2^n*2 := Nat.mul_le_mul_right _ ih

theorem choose_large_d (C k n₀ : ℕ) :
    ∃ d : ℕ,n₀≤d ∧ 8≤d ∧ 8∣d ∧ C*d^k≤2^(d/8) := by
  let r := C+4*k+n₀+4
  let d := 8*2^r
  have hr : 4≤r := by dsimp [r]; omega
  have hn : n₀≤r := by dsimp [r]; omega
  have hrp := nat_le_two_pow r
  have hpos : 0<(2:ℕ)^r := Nat.pow_pos (by decide)
  have hC : C+3*k≤r := by dsimp [r]; omega
  have hk : k+1≤r := by dsimp [r]; omega
  have he : C+(3+r)*k≤r*r := by
    calc
      _ = C+3*k+r*k := by rw [Nat.add_mul,Nat.add_assoc]
      _ ≤ r+r*k := Nat.add_le_add_right hC _
      _ = r*(k+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.add_comm]
      _ ≤ r*r := Nat.mul_le_mul_left _ hk
  have he' := he.trans (square_le_two_pow r hr)
  have hdv : d/8=2^r := by dsimp [d]; omega
  refine ⟨d,?_,?_,⟨2^r,rfl⟩,?_⟩
  · dsimp [d]; omega
  · dsimp [d]; omega
  · calc
      C*d^k ≤ 2^C*d^k := Nat.mul_le_mul_right _ (nat_le_two_pow C)
      _ = 2^(C+(3+r)*k) := by
        dsimp [d]
        rw [show (8:ℕ)=2^3 from rfl,←pow_add,←pow_mul,←pow_add]
      _ ≤ 2^(2^r) := Nat.pow_le_pow_right (by decide) he'
      _ = _ := by rw [hdv]

end DoubleCritical.ExplicitGrowth
end

-- DoubleCritical.GeneralParameterEnvelope
section
namespace DoubleCritical.ExplicitGrowth

def fGeneral (d : ℕ) : ℕ := 6*d+3
def qGeneral (d : ℕ) : ℕ := 5*d
def pGeneral (d : ℕ) : ℕ := 3^(d-1)
def sGeneral (d : ℕ) : ℕ := 9*pGeneral d
def MGeneral (d : ℕ) : ℕ := 4096*d

theorem power_above (n : ℕ) : ∃ k : ℕ,n≤2^k := ⟨n,nat_le_two_pow n⟩
noncomputable def leastPowerExponent (n : ℕ) : ℕ := Nat.find (power_above n)
noncomputable def leastPower (n : ℕ) : ℕ := 2^leastPowerExponent n

theorem least_power_above (n : ℕ) : n≤leastPower n := Nat.find_spec (power_above n)

theorem least_power_lt_double (n : ℕ) (hn : 1<n) : leastPower n<2*n := by
  have hpos : 0<leastPowerExponent n := by
    by_contra hno
    have hz : leastPowerExponent n=0 := by omega
    have he := least_power_above n
    simp [leastPower,hz] at he
    omega
  have hsm : leastPowerExponent n-1<leastPowerExponent n := by omega
  have ht : (2:ℕ)^(leastPowerExponent n-1)<n :=
    Nat.lt_of_not_ge (Nat.find_min (power_above n) hsm)
  unfold leastPower
  rw [show leastPowerExponent n=(leastPowerExponent n-1)+1 by omega,pow_succ]
  simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right ht (by decide : 0<2)

noncomputable def DGeneral (d : ℕ) : ℕ := leastPower (6*fGeneral d*qGeneral d)
noncomputable def mGeneral (d : ℕ) : ℕ := 2*(DGeneral d)^2*MGeneral d
noncomputable def PGeneral (d : ℕ) : ℕ := fGeneral d*mGeneral d

def polyM : ℕ := 8192*540^2
def polyP : ℕ := 9*polyM
def polyEnvelope : ℕ := 4096*polyP

theorem general_D_bound (d : ℕ) (hd : 1≤d) : DGeneral d≤540*d^2 := by
  have hf : fGeneral d≤9*d := by unfold fGeneral; omega
  have hn : 1<6*fGeneral d*qGeneral d := by
    have hf' : 0<fGeneral d := by unfold fGeneral; omega
    have hq' : 1≤qGeneral d := by unfold qGeneral; omega
    have hprod : 1≤fGeneral d*qGeneral d := Nat.mul_pos hf' (by omega)
    rw [Nat.mul_assoc]; omega
  have he := (least_power_lt_double (6*fGeneral d*qGeneral d) hn).le
  unfold DGeneral
  calc
    _ ≤ 2*(6*fGeneral d*qGeneral d) := he
    _ ≤ 2*(6*(9*d)*(5*d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hf) (by rfl))
    _ = _ := by ring

theorem general_m_bound (d : ℕ) (hd : 1≤d) : mGeneral d≤polyM*d^5 := by
  unfold mGeneral MGeneral polyM
  calc
    _ ≤ 2*(540*d^2)^2*(4096*d) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (general_D_bound d hd) 2))
    _ = _ := by ring

theorem general_P_bound (d : ℕ) (hd : 1≤d) : PGeneral d≤polyP*d^6 := by
  unfold PGeneral polyP
  have hf : fGeneral d≤9*d := by unfold fGeneral; omega
  calc
    _ ≤ (9*d)*(polyM*d^5) := Nat.mul_le_mul hf (general_m_bound d hd)
    _ = _ := by ring

theorem general_MP_bound (d : ℕ) (hd : 1≤d) : MGeneral d*PGeneral d≤polyEnvelope*d^7 := by
  unfold MGeneral polyEnvelope
  calc
    _ ≤ (4096*d)*(polyP*d^6) := Nat.mul_le_mul_left _ (general_P_bound d hd)
    _ = _ := by ring

theorem choose_general_margin (n₀ : ℕ) :
    ∃ d : ℕ,n₀≤d ∧ 8≤d ∧ 8∣d ∧
      mGeneral d≤2^(d/8) ∧ PGeneral d≤2^(d/8) ∧
      MGeneral d*PGeneral d≤2^(d/8) ∧ 1+qGeneral d≤2^(d/8) := by
  obtain ⟨d,hd,h8,hdvd,hdom⟩ := choose_large_d polyEnvelope 7 n₀
  have hd1 : 1≤d := by omega
  have hm : polyM*d^5≤polyEnvelope*d^7 :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hd1 (by decide))
  have hP : polyP*d^6≤polyEnvelope*d^7 :=
    Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hd1 (by decide))
  have hq : 1+qGeneral d≤polyEnvelope*d^7 := by
    have hq0 : 1+qGeneral d≤6*d := by unfold qGeneral; omega
    have hq1 : 6*d≤polyEnvelope*d^7 := by
      have hdp : d≤d^7 := by simpa using Nat.pow_le_pow_right hd1 (show 1≤7 by decide)
      exact Nat.mul_le_mul (by decide) hdp
    exact hq0.trans hq1
  exact ⟨d,hd,h8,hdvd,((general_m_bound d hd1).trans hm).trans hdom,
    ((general_P_bound d hd1).trans hP).trans hdom,(general_MP_bound d hd1).trans hdom,hq.trans hdom⟩

end DoubleCritical.ExplicitGrowth
end

-- DoubleCritical.GeneralErrorBounds
section
namespace DoubleCritical.ExplicitGrowth

noncomputable def nGeneral (d : ℕ) : ℕ := 3*pGeneral d*mGeneral d

theorem p_general_upper (d : ℕ) : pGeneral d≤2^(2*d) := by
  calc
    _ ≤ (4:ℕ)^(d-1) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*(d-1)) := by rw [pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem p_general_lower (d : ℕ) (hd : 1≤d) : 2^d≤2*pGeneral d := by
  have hc : 2^(d-1)≤3^(d-1) := Nat.pow_le_pow_left (by decide) _
  calc
    _ = 2^(d-1)*2 := by rw [←pow_succ]; congr 1; omega
    _ ≤ 3^(d-1)*2 := Nat.mul_le_mul_right _ hc
    _ = _ := by unfold pGeneral; ring

theorem s_general_upper (d : ℕ) : sGeneral d≤2^(2*d+4) := by
  unfold sGeneral
  calc
    _ ≤ 16*2^(2*d) := Nat.mul_le_mul (by decide) (p_general_upper d)
    _ = _ := by rw [pow_add]; ring

theorem n_general_upper (d : ℕ) (hm : mGeneral d≤2^(d/8)) :
    nGeneral d≤2^(2*d+d/8+2) := by
  unfold nGeneral
  calc
    _ ≤ 4*2^(2*d)*2^(d/8) := Nat.mul_le_mul
      (Nat.mul_le_mul (by decide) (p_general_upper d)) hm
    _ = _ := by rw [pow_add,pow_add]; ring

theorem general_bound9 (d : ℕ) (hd : 8≤d)
    (hP : PGeneral d≤2^(d/8)) (hq : 1+qGeneral d≤2^(d/8)) :
    16*PGeneral d*sGeneral d*(1+qGeneral d)*2<2^(qGeneral d) := by
  calc
    _ ≤ 16*2^(d/8)*2^(2*d+4)*2^(d/8)*2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hP) (s_general_upper d)) hq)
    _ = 2^(2*d+2*(d/8)+9) := by
      change 2^4*2^(d/8)*2^(2*d+4)*2^(d/8)*2^1=_
      simp only [←pow_add]
      congr 1
      omega
    _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold qGeneral; omega)

theorem general_bound10 (d : ℕ) (hd : 8≤d)
    (hm : mGeneral d≤2^(d/8)) (hP : PGeneral d≤2^(d/8)) :
    16*nGeneral d*sGeneral d*PGeneral d*(mGeneral d*PGeneral d)^32 < (2*pGeneral d)^32 := by
  have hmp : mGeneral d*PGeneral d≤2^(2*(d/8)) := by
    rw [Nat.two_mul,pow_add]; exact Nat.mul_le_mul hm hP
  calc
    _ ≤ 16*2^(2*d+d/8+2)*2^(2*d+4)*2^(d/8)*(2^(2*(d/8)):ℕ)^32 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (n_general_upper d hm)) (s_general_upper d)) hP)
        (Nat.pow_le_pow_left hmp _)
    _ = 2^(4*d+66*(d/8)+10) := by
      rw [show (16:ℕ)=2^4 from rfl,←pow_mul]
      simp only [←pow_add]
      congr 1
      omega
    _ < 2^(d*32) := Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (p_general_lower d (by omega)) _

set_option maxRecDepth 4096 in
theorem general_bound11 (d : ℕ) (hd : 128≤d)
    (hm : mGeneral d≤2^(d/8)) (hP : PGeneral d≤2^(d/8)) :
    16*nGeneral d^200*(200*PGeneral d)^640 < (2*pGeneral d)^640 := by
  have hP200 : 200*PGeneral d≤2^(8+d/8) := by
    rw [pow_add]; exact Nat.mul_le_mul (by decide +kernel) hP
  generalize hr : (640:ℕ) = r
  calc
    _ ≤ 16*(2^(2*d+d/8+2):ℕ)^200*(2^(8+d/8):ℕ)^r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (n_general_upper d hm) _))
        (Nat.pow_le_pow_left hP200 _)
    _ = 2^(400*d+840*(d/8)+5524) := by
      rw [show (16:ℕ)=2^4 from rfl,←pow_mul,←pow_mul]
      simp only [←pow_add]
      congr 1
      subst r
      omega
    _ < 2^(d*r) := Nat.pow_lt_pow_right (by decide) (by subst r; omega)
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (p_general_lower d (by omega)) _

noncomputable def generalBracketNum (d : ℕ) : ℕ :=
    sGeneral d*(1+sGeneral d*PGeneral d)*2^(qGeneral d)
noncomputable def generalBracketDen (d h : ℕ) : ℕ :=
    12^(qGeneral d-200-h)

theorem general_list_base_upper (d : ℕ) (hP : PGeneral d≤2^(d/8)) :
    1+sGeneral d*PGeneral d≤2^(2*d+d/8+5) := by
  have hp : sGeneral d*PGeneral d≤2^(2*d+4)*2^(d/8) := Nat.mul_le_mul (s_general_upper d) hP
  have hpos : 1≤2^(2*d+4)*2^(d/8) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  calc
    _ ≤ (2^(2*d+4)*2^(d/8))*2 := by omega
    _ = _ := by
      change (2^(2*d+4)*2^(d/8))*2^1=2^(2*d+d/8+5)
      simp only [←pow_add]
      congr 1
      omega

theorem general_bracket_num_upper (d : ℕ) (hP : PGeneral d≤2^(d/8)) :
    generalBracketNum d≤2^(9*d+d/8+9) := by
  unfold generalBracketNum
  calc
    _ ≤ 2^(2*d+4)*2^(2*d+d/8+5)*2^(qGeneral d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (s_general_upper d) (general_list_base_upper d hP))
    _ = _ := by
      simp only [←pow_add,qGeneral]
      congr 1
      omega

theorem general_bound13 (d h : ℕ) (hd : 204+h≤d) (hP : PGeneral d≤2^(d/8)) :
    generalBracketNum d<generalBracketDen d h ∧
      16*PGeneral d*generalBracketNum d<generalBracketDen d h-generalBracketNum d := by
  have hpos : 1≤(16:ℕ)*2^(d/8) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hp : 16*PGeneral d+1≤2^(d/8+5) := by
    have he := Nat.mul_le_mul_left 16 hP
    rw [pow_add]
    change 16*PGeneral d+1≤2^(d/8)*32
    omega
  have hh : (16*PGeneral d+1)*generalBracketNum d<generalBracketDen d h := by
    calc
      _ ≤ 2^(d/8+5)*2^(9*d+d/8+9) := Nat.mul_le_mul hp (general_bracket_num_upper d hP)
      _ = 2^(9*d+2*(d/8)+14) := by rw [←pow_add]; congr 1; omega
      _ < 2^(3*(qGeneral d-200-h)) := Nat.pow_lt_pow_right (by decide) (by unfold qGeneral; omega)
      _ ≤ _ := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide : (2:ℕ)^3≤12) _
  unfold generalBracketDen at hh ⊢
  rw [Nat.add_mul,one_mul] at hh
  exact ⟨by omega,by omega⟩

end DoubleCritical.ExplicitGrowth
end

-- DoubleCritical.GeneralCoverageBound
section
namespace DoubleCritical.ExplicitGrowth
open ExplicitConstants

private theorem general_two_pow_le_exp (a : ℕ) : (2:ℝ)^a ≤ Real.exp (a:ℝ) := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by
    calc
      (2:ℝ) = 1+1 := by norm_num
      _ ≤ Real.exp 1 := Real.add_one_le_exp 1
  calc
    _ ≤ (Real.exp 1)^a := pow_le_pow_left₀ (by norm_num) h2 a
    _ = _ := by rw [← dcExpNat]; simp

theorem general_s_plus_one_upper (d : ℕ) :
    sGeneral d+1≤2^(2*d+5) := by
  have hp := s_general_upper d
  have hpos : 1≤(2:ℕ)^(2*d+4) := Nat.pow_pos (by decide)
  calc
    _ ≤ (2^(2*d+4))*2 := by omega
    _ = (2:ℕ)^((2*d+4)+1) := (pow_succ (2:ℕ) (2*d+4)).symm
    _ = _ := congrArg (fun n : ℕ => (2:ℕ)^n) (by omega)

theorem general_MP_log_bound (d : ℕ) (hd : 8≤d)
    (hMP : MGeneral d*PGeneral d≤2^(d/8)) :
    (MGeneral d*PGeneral d)*(2*d+5)≤pGeneral d*d := by
  have hD : 2*d+5≤4*d := by omega
  have hp : 2^(d-1)≤pGeneral d := Nat.pow_le_pow_left (by decide) _
  calc
    _ ≤ 2^(d/8)*(4*d) := Nat.mul_le_mul hMP hD
    _ = 2^(d/8+2)*d := by rw [pow_add]; ring
    _ ≤ 2^(d-1)*d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := Nat.mul_le_mul_right _ hp

theorem general_coverage_bound12 (d : ℕ) (hd : 128≤d)
    (hP : PGeneral d≤2^(d/8)) (hMP : MGeneral d*PGeneral d≤2^(d/8)) :
    ((1+sGeneral d*PGeneral d:ℕ):ℝ)^(10*pGeneral d) *
      ((sGeneral d+1:ℕ):ℝ)^(MGeneral d*PGeneral d) *
      Real.exp (2000*(pGeneral d:ℝ)-3*(pGeneral d:ℝ)*(MGeneral d:ℝ)/200) < (1:ℝ)/16 := by
  have hA : ((1+sGeneral d*PGeneral d:ℕ):ℝ)≤Real.exp ((3*d:ℕ):ℝ) := by
    calc
      _ ≤ (2:ℝ)^(2*d+d/8+5) := by exact_mod_cast general_list_base_upper d hP
      _ ≤ (2:ℝ)^(3*d) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := general_two_pow_le_exp _
  have hB : ((sGeneral d+1:ℕ):ℝ)≤Real.exp ((2*d+5:ℕ):ℝ) := by
    exact (show ((sGeneral d+1:ℕ):ℝ)≤(2:ℝ)^(2*d+5) by exact_mod_cast general_s_plus_one_upper d).trans (general_two_pow_le_exp _)
  have hAp : ((1+sGeneral d*PGeneral d:ℕ):ℝ)^(10*pGeneral d)≤
      Real.exp (((10*pGeneral d:ℕ):ℝ)*((3*d:ℕ):ℝ)) := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hA _).trans_eq (dcExpNat _ _).symm
  have hBp : ((sGeneral d+1:ℕ):ℝ)^(MGeneral d*PGeneral d)≤
      Real.exp (((MGeneral d*PGeneral d:ℕ):ℝ)*((2*d+5:ℕ):ℝ)) := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hB _).trans_eq (dcExpNat _ _).symm
  have hlog : (((MGeneral d*PGeneral d:ℕ):ℝ)*((2*d+5:ℕ):ℝ))≤(pGeneral d:ℝ)*(d:ℝ) := by
    exact_mod_cast general_MP_log_bound d (by omega) hMP
  have hp : (1:ℝ)≤(pGeneral d:ℝ) := by exact_mod_cast (Nat.pow_pos (by decide : 0<3) : 1≤pGeneral d)
  have hd' : (128:ℝ)≤d := by exact_mod_cast hd
  have hdP : (128:ℝ)*(pGeneral d:ℝ)≤(d:ℝ)*(pGeneral d:ℝ) :=
    mul_le_mul_of_nonneg_right hd' (by linarith)
  let E : ℝ := 2000*(pGeneral d:ℝ)-3*(pGeneral d:ℝ)*(MGeneral d:ℝ)/200
  calc
    _ ≤ Real.exp (((10*pGeneral d:ℕ):ℝ)*((3*d:ℕ):ℝ))*
          Real.exp (((MGeneral d*PGeneral d:ℕ):ℝ)*((2*d+5:ℕ):ℝ))*Real.exp E :=
      mul_le_mul_of_nonneg_right (mul_le_mul hAp hBp (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp ((((10*pGeneral d:ℕ):ℝ)*((3*d:ℕ):ℝ))+
          (((MGeneral d*PGeneral d:ℕ):ℝ)*((2*d+5:ℕ):ℝ))+E) := by rw [Real.exp_add,Real.exp_add]
    _ ≤ Real.exp (-16) := Real.exp_le_exp.mpr (by
      calc
        _ ≤ (((10*pGeneral d:ℕ):ℝ)*((3*d:ℕ):ℝ)) + (pGeneral d:ℝ)*(d:ℝ) + E :=
          (add_le_add (add_le_add (le_refl (((10*pGeneral d:ℕ):ℝ)*((3*d:ℕ):ℝ))) hlog) (le_refl E))
        _ ≤ -16 := by
          dsimp [E]
          unfold MGeneral
          push_cast
          nlinarith only [hdP,hp])
    _ < (1:ℝ)/16 := by
      rw [Real.exp_neg,inv_eq_one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      linarith [Real.add_one_le_exp (16:ℝ)]

end DoubleCritical.ExplicitGrowth
end

-- DoubleCritical.GeneralProbabilityEnvelope
section
namespace DoubleCritical.ExplicitGrowth
open ExplicitConstants
open scoped BigOperators

theorem general_geometric_bound13 (d h K : ℕ) (hd : 204+h≤d)
    (hP : PGeneral d≤2^(d/8)) :
    (PGeneral d:ℝ)*(∑ u∈Finset.range K,
      ((generalBracketNum d:ℝ)/(generalBracketDen d h:ℝ))^(u+1)) < (1:ℝ)/16 := by
  let x : ℝ := (generalBracketNum d:ℝ)/(generalBracketDen d h:ℝ)
  have hb := general_bound13 d h hd hP
  have hden : (0:ℝ)<(generalBracketDen d h:ℝ) := by
    exact_mod_cast (show (0:ℕ)<generalBracketDen d h from Nat.pow_pos (by decide))
  have hx : 0≤x := div_nonneg (Nat.cast_nonneg _) hden.le
  have hnum : (generalBracketNum d:ℝ)<(generalBracketDen d h:ℝ) := by exact_mod_cast hb.1
  have h1 : x<1 := by
    apply (div_lt_iff₀ hden).mpr
    simpa only [one_mul] using hnum
  have hratio0 : (16:ℝ)*(PGeneral d:ℝ)*(generalBracketNum d:ℝ)<
      (generalBracketDen d h:ℝ)-(generalBracketNum d:ℝ) := by
    have hh : ((16*PGeneral d*generalBracketNum d:ℕ):ℝ)<
        ((generalBracketDen d h-generalBracketNum d:ℕ):ℝ) := by exact_mod_cast hb.2
    push_cast [Nat.cast_sub hb.1.le] at hh
    exact hh
  have hratio : (PGeneral d:ℝ)*(x/(1-x))<(1:ℝ)/16 := by
    dsimp [x]
    have hp : (0:ℝ)<(generalBracketDen d h:ℝ)-(generalBracketNum d:ℝ) := sub_pos.mpr hnum
    have he : 1-(generalBracketNum d:ℝ)/(generalBracketDen d h:ℝ)=
        ((generalBracketDen d h:ℝ)-(generalBracketNum d:ℝ))/(generalBracketDen d h:ℝ) := by
      field_simp [hden.ne']
    rw [he,div_div_div_cancel_right₀ hden.ne',←mul_div_assoc]
    apply (div_lt_div_iff₀ hp (by norm_num : (0:ℝ)<16)).mpr
    nlinarith
  exact (mul_le_mul_of_nonneg_left (finite_positive_geom_bound x hx h1 K)
    (Nat.cast_nonneg _)).trans_lt hratio

structure GeneralNumericCertificate (d h : ℕ) : Prop where
  lower : 204+h≤d
  multipleEight : 8∣d
  typeBound : 16*PGeneral d*sGeneral d*(1+qGeneral d)*2<2^(qGeneral d)
  recognitionBound : 16*nGeneral d*sGeneral d*PGeneral d*(mGeneral d*PGeneral d)^32<(2*pGeneral d)^32
  diffuseBound : 16*nGeneral d^200*(200*PGeneral d)^640<(2*pGeneral d)^640
  coverageBound : ((1+sGeneral d*PGeneral d:ℕ):ℝ)^(10*pGeneral d)*
    ((sGeneral d+1:ℕ):ℝ)^(MGeneral d*PGeneral d)*
    Real.exp (2000*(pGeneral d:ℝ)-3*(pGeneral d:ℝ)*(MGeneral d:ℝ)/200)<(1:ℝ)/16
  missingBound : ∀ K : ℕ,(PGeneral d:ℝ)*(∑ u∈Finset.range K,
    ((generalBracketNum d:ℝ)/(generalBracketDen d h:ℝ))^(u+1))<(1:ℝ)/16

theorem choose_general_numeric_certificate (h n₀ : ℕ) :
    ∃ d : ℕ,n₀≤d ∧ GeneralNumericCertificate d h := by
  obtain ⟨d,hd,h8,hdvd,hm,hP,hMP,hq⟩ := choose_general_margin (max n₀ (204+h))
  have hn : n₀≤d := (le_max_left _ _).trans hd
  have hh : 204+h≤d := (le_max_right _ _).trans hd
  refine ⟨d,hn,⟨hh,hdvd,?_,?_,?_,?_,?_⟩⟩
  · exact general_bound9 d h8 hP hq
  · exact general_bound10 d h8 hm hP
  · exact general_bound11 d (by omega) hm hP
  · exact general_coverage_bound12 d (by omega) hP hMP
  · intro K
    exact general_geometric_bound13 d h K hh hP

end DoubleCritical.ExplicitGrowth
end

-- DoubleCritical.Lemma51Parameters
section
namespace DoubleCritical.ExplicitGrowth

open DoubleCritical.PrivateCover.Narrow DoubleCritical.ExplicitConstants

theorem lemma51_least_general_dimension (h c : ℕ) :
    ∃ d : ℕ, 10*h+c+10≤d ∧ GeneralNumericCertificate d h ∧
      ∀ e : ℕ, 10*h+c+10≤e → GeneralNumericCertificate e h → d≤e := by
  classical
  let ex := choose_general_numeric_certificate h (10*h+c+10)
  exact ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,
    fun e he hn=>Nat.find_min' ex ⟨he,hn⟩⟩

noncomputable def lemma51Exponent (d : ℕ) : ℕ :=
  leastPowerExponent (6*fGeneral d*qGeneral d)

abbrev Lemma51Field (d : ℕ) := RootField (lemma51Exponent d)

noncomputable def lemma51Half (d : ℕ) : ℕ := 2^(lemma51Exponent d-1)

noncomputable abbrev lemma51FieldFintype (d : ℕ) : Fintype (Lemma51Field d) :=
  Fintype.ofFinite _

theorem lemma51_exponent_pos {d : ℕ} (hd : 1≤d) :
    0<lemma51Exponent d := by
  have hf : 0<fGeneral d := by unfold fGeneral; omega
  have hq : 0<qGeneral d := by unfold qGeneral; omega
  have hm : 0<fGeneral d*qGeneral d := Nat.mul_pos hf hq
  have hbig : 1<6*fGeneral d*qGeneral d := by rw [Nat.mul_assoc]; omega
  have he := least_power_above (6*fGeneral d*qGeneral d)
  by_contra hn
  have hz : lemma51Exponent d=0 := by omega
  change 6*fGeneral d*qGeneral d≤2^lemma51Exponent d at he
  rw [hz,pow_zero] at he
  omega

theorem lemma51_field_natcard {d : ℕ} (hd : 1≤d) :
    Nat.card (Lemma51Field d)=DGeneral d := by
  exact rootField_card (lemma51Exponent d) (Nat.ne_of_gt (lemma51_exponent_pos hd))

theorem lemma51_field_card {d : ℕ} (hd : 1≤d) :
    @Fintype.card (Lemma51Field d) (lemma51FieldFintype d)=DGeneral d := by
  let : Fintype (Lemma51Field d) := lemma51FieldFintype d
  rw [← Nat.card_eq_fintype_card]
  exact lemma51_field_natcard hd

theorem lemma51_field_half {d : ℕ} (hd : 1≤d) :
    DGeneral d=2*lemma51Half d := by
  change 2^lemma51Exponent d=2*2^(lemma51Exponent d-1)
  have hp := lemma51_exponent_pos hd
  calc
    _ = 2^(lemma51Exponent d-1+1) := congrArg (fun e : ℕ=>2^e) (by omega)
    _ = 2*2^(lemma51Exponent d-1) := by rw [pow_succ']

theorem lemma51_field_room {d : ℕ} (hd : 1≤d) :
    fGeneral d*3*qGeneral d≤lemma51Half d := by
  have he := least_power_above (6*fGeneral d*qGeneral d)
  change 6*fGeneral d*qGeneral d≤DGeneral d at he
  rw [lemma51_field_half hd] at he
  have hmul : 6*fGeneral d*qGeneral d=2*(fGeneral d*3*qGeneral d) := by ring
  rw [hmul] at he
  omega

theorem lemma51_least_power {d e : ℕ}
    (he : 6*fGeneral d*qGeneral d≤2^e) :
    DGeneral d≤2^e := by
  have h : lemma51Exponent d≤e :=
    Nat.find_min' (power_above (6*fGeneral d*qGeneral d)) he
  exact Nat.pow_le_pow_right (by decide : 0<2) h

theorem lemma51_exponent96 : lemma51Exponent 96=21 := by
  have hle : lemma51Exponent 96≤21 :=
    Nat.find_min' (power_above (6*fGeneral 96*qGeneral 96)) (by decide)
  have he := least_power_above (6*fGeneral 96*qGeneral 96)
  change 6*fGeneral 96*qGeneral 96≤2^lemma51Exponent 96 at he
  by_contra hn
  have h20 : lemma51Exponent 96≤20 := by omega
  have hb : (2:ℕ)^lemma51Exponent 96≤2^20 :=
    Nat.pow_le_pow_right (by decide) h20
  have hc : (2:ℕ)^20<6*fGeneral 96*qGeneral 96 := by decide
  exact (Nat.not_lt_of_ge (he.trans hb)) hc

private theorem lemma51_parameters_transport
    (d k p s f q M D half m P n : ℕ)
    (hk : lemma51Exponent d=k) (hp : pGeneral d=p)
    (hf : fGeneral d=f) (hq : qGeneral d=q) (hM : MGeneral d=M)
    (hs : 9*p=s) (hD : 2^k=D) (hh : 2^(k-1)=half)
    (hm : 2*D^2*M=m) (hP : f*m=P) (hn : 3*p*m=n) :
    pGeneral d=p ∧ sGeneral d=s ∧ fGeneral d=f ∧
      qGeneral d=q ∧ MGeneral d=M ∧ DGeneral d=D ∧
      lemma51Half d=half ∧ mGeneral d=m ∧ PGeneral d=P ∧ nGeneral d=n := by
  have hD' : DGeneral d=D := by
    change 2^lemma51Exponent d=D
    rw [hk]
    exact hD
  have hh' : lemma51Half d=half := by
    unfold lemma51Half
    rw [hk]
    exact hh
  have hs' : sGeneral d=s := by
    unfold sGeneral
    rw [hp]
    exact hs
  have hm' : mGeneral d=m := by
    unfold mGeneral
    rw [hD',hM]
    exact hm
  have hP' : PGeneral d=P := by
    unfold PGeneral
    rw [hf,hm']
    exact hP
  have hn' : nGeneral d=n := by
    unfold nGeneral
    rw [hp,hm']
    exact hn
  exact ⟨hp,hs',hf,hq,hM,hD',hh',hm',hP',hn'⟩

set_option maxRecDepth 2048 in

theorem lemma51_parameters96 :
    pGeneral 96=p96 ∧ sGeneral 96=s96 ∧ fGeneral 96=f96 ∧
    qGeneral 96=q96 ∧ MGeneral 96=M96 ∧ DGeneral 96=D96 ∧
    lemma51Half 96=2^20 ∧ mGeneral 96=m96 ∧ PGeneral 96=P96 ∧
    nGeneral 96=n96 := by
  exact lemma51_parameters_transport 96 21 p96 s96 f96 q96 M96 D96
    (2^20) m96 P96 n96 lemma51_exponent96
    (show pGeneral 96=p96 from rfl)
    (show fGeneral 96=f96 from rfl)
    (show qGeneral 96=q96 from rfl)
    (show MGeneral 96=M96 from rfl)
    (show 9*p96=s96 from rfl)
    (show 2^21=D96 from rfl)
    (show 2^(21-1)=2^20 from rfl)
    (show 2*D96^2*M96=m96 from rfl)
    (show f96*m96=P96 from rfl)
    (show 3*p96*m96=n96 from rfl)

end DoubleCritical.ExplicitGrowth
end

-- DoubleCritical.Lemma51MarkEmbedding
section
namespace DoubleCritical.SpecialForms

open Function

universe u v

theorem lemma51_dimension_le_ternary_card (d : ℕ) :
    d≤Fintype.card (Fin d→ZMod 3) := by
  rw [Fintype.card_fun,Fintype.card_fin,ternary_card]
  induction d with
  | zero => decide
  | succ n ih =>
    have hp : 0<(3:ℕ)^n := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega

theorem lemma51_mark_embedding {α : Type u} [Fintype α] {h c d : ℕ}
    (hh : Fintype.card α≤h) (hd : 10*h+c+10≤d) :
    Nonempty (α ↪ (Fin d→ZMod 3)) := by
  exact Function.Embedding.nonempty_of_card_le
    (hh.trans ((show h≤d by omega).trans (lemma51_dimension_le_ternary_card d)))

def markFaceEmbedding {α : Type u} {β : Type v} (i : α ↪ β) :
    Finset α ↪ Finset β :=
  ⟨Finset.map i,Finset.map_injective i⟩

variable {α : Type u} {β : Type v}
variable (i : α ↪ β)

theorem mark_faces_card (K : Finset (Finset α)) :
    (K.map (markFaceEmbedding i)).card=K.card := Finset.card_map _

theorem mark_faces_mem_iff (K : Finset (Finset α)) (X : Finset α) :
    X.map i∈K.map (markFaceEmbedding i) ↔ X∈K :=
  Finset.mem_map' (markFaceEmbedding i)

theorem mark_subset_pullback (A : Finset α) (Y : Finset β)
    (hY : Y⊆A.map i) :
    ∃ B : Finset α,B⊆A ∧ B.map i=Y := by
  classical
  let B := A.filter (fun x=>i x∈Y)
  refine ⟨B,Finset.filter_subset _ _,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    exact (Finset.mem_filter.mp hx).2
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp (hY hy)
    exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hy⟩,rfl⟩

theorem mark_faces_hereditary (K : Finset (Finset α))
    (hK : ∀ A∈K,∀ B,B⊆A → B∈K) :
    ∀ A∈K.map (markFaceEmbedding i),∀ Y,Y⊆A → Y∈K.map (markFaceEmbedding i) := by
  intro A hA Y hY
  obtain ⟨X,hX,rfl⟩ := Finset.mem_map.mp hA
  obtain ⟨B,hB,hBY⟩ := mark_subset_pullback i X Y hY
  rw [← hBY]
  exact (mark_faces_mem_iff i K B).mpr (hK X hX B hB)

theorem mark_faces_empty (K : Finset (Finset α)) (he : ∅∈K) :
    ∅∈K.map (markFaceEmbedding i) := by
  have h := (mark_faces_mem_iff i K ∅).mpr he
  simpa only [Finset.map_empty] using h

theorem mark_faces_singleton [Fintype α] (K : Finset (Finset α))
    (hs : ∀ x : α,({x}:Finset α)∈K)
    (y : β) (hy : y∈(Finset.univ : Finset α).map i) :
    ({y}:Finset β)∈K.map (markFaceEmbedding i) := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hy
  have h := (mark_faces_mem_iff i K {x}).mpr (hs x)
  simpa only [Finset.map_singleton] using h

theorem mark_faces_inside [Fintype α] (K : Finset (Finset α)) :
    ∀ A∈K.map (markFaceEmbedding i),A⊆(Finset.univ : Finset α).map i := by
  intro A hA
  obtain ⟨X,_,rfl⟩ := Finset.mem_map.mp hA
  exact Finset.map_subset_map.mpr (Finset.subset_univ X)

theorem mark_graph_adj (G : SimpleGraph α) (x y : α) :
    (G.map i).Adj (i x) (i y) ↔ G.Adj x y := SimpleGraph.map_adj_apply

theorem mark_faces_clique (K : Finset (Finset α)) (G : SimpleGraph α)
    (hK : ∀ A∈K,∀ x∈A,∀ y∈A,x≠y → G.Adj x y) :
    ∀ A∈K.map (markFaceEmbedding i),∀ x∈A,∀ y∈A,x≠y → (G.map i).Adj x y := by
  intro A hA x hx y hy hne
  obtain ⟨X,hX,rfl⟩ := Finset.mem_map.mp hA
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hy
  exact (mark_graph_adj i G z w).mpr (hK X hX z hz w hw (fun h=>hne (congrArg i h)))

variable [DecidableEq α] [DecidableEq β]

theorem mark_faces_loss (K : Finset (Finset α)) (X : Finset α) :
    ((K.map (markFaceEmbedding i)).filter (fun A=>A⊆X.map i)).sup Finset.card =
      (K.filter (fun A=>A⊆X)).sup Finset.card := by
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hB).1
    have hs : A⊆X := Finset.map_subset_map.mp (Finset.mem_filter.mp hB).2
    change (A.map i).card≤_
    rw [Finset.card_map]
    exact Finset.le_sup (f:=Finset.card) (Finset.mem_filter.mpr ⟨hA,hs⟩)
  · apply Finset.sup_le_iff.mpr
    intro A hA
    have hm : A.map i∈(K.map (markFaceEmbedding i)).filter (fun B=>B⊆X.map i) :=
      Finset.mem_filter.mpr ⟨(mark_faces_mem_iff i K A).mpr (Finset.mem_filter.mp hA).1,
        Finset.map_subset_map.mpr (Finset.mem_filter.mp hA).2⟩
    have hc := Finset.le_sup (f:=Finset.card) hm
    rw [Finset.card_map] at hc
    exact hc

end DoubleCritical.SpecialForms
end

-- DoubleCritical.IncidencePlane
section
namespace DoubleCritical.IncidencePlane

universe u
variable {E : Type u} [Field E]
abbrev Point (E : Type u) := E × E
abbrev Line (E : Type u) := E × E

def Incident (p : Point E) (l : Line E) : Prop := p.2 = l.1 * p.1 + l.2

instance [DecidableEq E] (p : Point E) (l : Line E) : Decidable (Incident p l) :=
  inferInstanceAs (Decidable (p.2 = l.1 * p.1 + l.2))

def pointNeighbors (p : Point E) : {l : Line E // Incident p l} ≃ E where
  toFun l := l.val.1
  invFun a := ⟨(a, p.2 - a * p.1), by simp [Incident]⟩
  left_inv l := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change p.2 - l.val.1 * p.1 = l.val.2
      rw [show p.2 = l.val.1 * p.1 + l.val.2 from l.property]
      ring
  right_inv := fun _ => rfl

def lineNeighbors (l : Line E) : {p : Point E // Incident p l} ≃ E where
  toFun p := p.val.1
  invFun x := ⟨(x, l.1 * x + l.2), rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact p.property.symm
  right_inv := fun _ => rfl

theorem point_degree [Fintype E] [DecidableEq E] (p : Point E) :
    Fintype.card {l : Line E // Incident p l} = Fintype.card E :=
  Fintype.card_congr (pointNeighbors p)

theorem line_degree [Fintype E] [DecidableEq E] (l : Line E) :
    Fintype.card {p : Point E // Incident p l} = Fintype.card E :=
  Fintype.card_congr (lineNeighbors l)

theorem abscissa_ne_of_distinct {p q : Point E} {l : Line E}
    (hpq : p ≠ q) (hpl : Incident p l) (hql : Incident q l) : p.1 ≠ q.1 := by
  intro he
  apply hpq
  apply Prod.ext he
  exact hpl.trans (by rw [he]; exact hql.symm)

theorem common_line_unique {p q : Point E} {l m : Line E}
    (hpq : p ≠ q) (hpl : Incident p l) (hql : Incident q l)
    (hpm : Incident p m) (hqm : Incident q m) : l = m := by
  have hx := abscissa_ne_of_distinct hpq hpl hql
  have h₁ : l.1 * p.1 + l.2 = m.1 * p.1 + m.2 := hpl.symm.trans hpm
  have h₂ : l.1 * q.1 + l.2 = m.1 * q.1 + m.2 := hql.symm.trans hqm
  have hzero : (l.1 - m.1) * (p.1 - q.1) = 0 := by
    calc
      _ = (l.1 * p.1 + l.2) - (l.1 * q.1 + l.2) -
          ((m.1 * p.1 + m.2) - (m.1 * q.1 + m.2)) := by ring
      _ = 0 := by rw [h₁, h₂]; ring
  have ha : l.1 = m.1 := sub_eq_zero.mp
    ((mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hx))
  apply Prod.ext ha
  rw [ha] at h₁
  exact add_left_cancel h₁

def PointSends (θ : E → Bool) (p : Point E) (l : Line E) : Prop :=
  Incident p l ∧ θ p.1 = θ l.1

def LineSends (θ : E → Bool) (l : Line E) (p : Point E) : Prop :=
  Incident p l ∧ θ p.1 ≠ θ l.1

theorem exclusive_orientation (θ : E → Bool) (p : Point E) (l : Line E)
    (h : Incident p l) :
    (PointSends θ p l ∨ LineSends θ l p) ∧ ¬ (PointSends θ p l ∧ LineSends θ l p) := by
  constructor
  · by_cases e : θ p.1 = θ l.1
    · exact Or.inl ⟨h, e⟩
    · exact Or.inr ⟨h, e⟩
  · intro he
    exact he.2.2 he.1.2

def pointOutgoingEquiv (θ : E → Bool) (p : Point E) :
    {l : Line E // PointSends θ p l} ≃ {a : E // θ p.1 = θ a} where
  toFun l := ⟨l.val.1, l.property.2⟩
  invFun a := ⟨((pointNeighbors p).symm a.val).val, ⟨((pointNeighbors p).symm a.val).property, a.property⟩⟩
  left_inv l := by
    apply Subtype.ext
    change ((pointNeighbors p).symm l.val.1).val = l.val
    exact congrArg (fun t : {m : Line E // Incident p m} => t.val)
      ((pointNeighbors p).left_inv ⟨l.val, l.property.1⟩)
  right_inv a := by
    apply Subtype.ext
    exact (pointNeighbors p).right_inv a.val

def lineOutgoingEquiv (θ : E → Bool) (l : Line E) :
    {p : Point E // LineSends θ l p} ≃ {x : E // θ x ≠ θ l.1} where
  toFun p := ⟨p.val.1, p.property.2⟩
  invFun x := ⟨((lineNeighbors l).symm x.val).val, ⟨((lineNeighbors l).symm x.val).property, x.property⟩⟩
  left_inv p := by
    apply Subtype.ext
    change ((lineNeighbors l).symm p.val.1).val = p.val
    exact congrArg (fun t : {x : Point E // Incident x l} => t.val)
      ((lineNeighbors l).left_inv ⟨p.val, p.property.1⟩)
  right_inv x := by
    apply Subtype.ext
    exact (lineNeighbors l).right_inv x.val

end DoubleCritical.IncidencePlane
end

-- DoubleCritical.BalancedOrientation
section
namespace DoubleCritical.IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]

instance (θ : E → Bool) (p : Point E) (l : Line E) :
    Decidable (PointSends θ p l) :=
  inferInstanceAs (Decidable (Incident p l ∧ θ p.1 = θ l.1))

instance (θ : E → Bool) (l : Line E) (p : Point E) :
    Decidable (LineSends θ l p) :=
  inferInstanceAs (Decidable (Incident p l ∧ θ p.1 ≠ θ l.1))

noncomputable def halfEquiv (h : ℕ) (hc : Fintype.card E = 2 * h) :
    E ≃ Bool × Fin h :=
  Fintype.equivOfCardEq (by simpa [Fintype.card_prod] using hc)

noncomputable def halfLabel (h : ℕ) (hc : Fintype.card E = 2 * h) : E → Bool :=
  fun x => (halfEquiv h hc x).1

noncomputable def halfFiberEquiv (h : ℕ) (hc : Fintype.card E = 2 * h) (b : Bool) :
    {x : E // halfLabel h hc x = b} ≃ Fin h where
  toFun x := (halfEquiv h hc x.val).2
  invFun j := ⟨(halfEquiv h hc).symm (b,j), by simp [halfLabel]⟩
  left_inv x := by
    apply Subtype.ext
    apply (halfEquiv h hc).injective
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext x.property.symm rfl
  right_inv j := by simp

omit [Field E] [DecidableEq E] in
theorem halfFiber_card (h : ℕ) (hc : Fintype.card E = 2 * h) (b : Bool) :
    Fintype.card {x : E // halfLabel h hc x = b} = h := by
  rw [Fintype.card_congr (halfFiberEquiv h hc b), Fintype.card_fin]

def halfFiberSwapEquiv (θ : E → Bool) (b : Bool) :
    {x : E // b = θ x} ≃ {x : E // θ x = b} where
  toFun x := ⟨x.val, x.property.symm⟩
  invFun x := ⟨x.val, x.property.symm⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def oppositeHalfEquiv (θ : E → Bool) (b : Bool) :
    {x : E // θ x ≠ b} ≃ {x : E // θ x = !b} where
  toFun x := ⟨x.val, Bool.eq_not.mpr x.property⟩
  invFun x := ⟨x.val, Bool.eq_not.mp x.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem point_outdegree_half (h : ℕ) (hc : Fintype.card E = 2 * h) (p : Point E) :
    Fintype.card {l : Line E // PointSends (halfLabel h hc) p l} = h := by
  rw [Fintype.card_congr (pointOutgoingEquiv (halfLabel h hc) p)]
  rw [Fintype.card_congr (halfFiberSwapEquiv (halfLabel h hc) (halfLabel h hc p.1))]
  exact halfFiber_card h hc _

theorem line_outdegree_half (h : ℕ) (hc : Fintype.card E = 2 * h) (l : Line E) :
    Fintype.card {p : Point E // LineSends (halfLabel h hc) l p} = h := by
  rw [Fintype.card_congr (lineOutgoingEquiv (halfLabel h hc) l)]
  rw [Fintype.card_congr (oppositeHalfEquiv (halfLabel h hc) (halfLabel h hc l.1))]
  exact halfFiber_card h hc _

end DoubleCritical.IncidencePlane
end

-- DoubleCritical.WitnessAllocation
section
namespace DoubleCritical.IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]

abbrev Slot (f q : ℕ) := Fin f × Fin 3 × Fin q

theorem slot_card (f q : ℕ) : Fintype.card (Slot f q) = f * 3 * q := by
  simp [Slot, Fintype.card_prod, Nat.mul_assoc]

noncomputable def allocate {A B : Type*} [Fintype A] [Fintype B]
    (h : Fintype.card A ≤ Fintype.card B) : A ↪ B :=
  (Fintype.equivFin A).toEmbedding.trans
    ((Fin.castLEEmb h).trans (Fintype.equivFin B).symm.toEmbedding)

noncomputable def pointAllocation (half f q : ℕ) (hc : Fintype.card E = 2 * half)
    (h : f * 3 * q ≤ half) (p : Point E) :
    Slot f q ↪ {l : Line E // PointSends (halfLabel half hc) p l} :=
  allocate (by rw [slot_card, point_outdegree_half half hc]; exact h)

noncomputable def lineAllocation (half f q : ℕ) (hc : Fintype.card E = 2 * half)
    (h : f * 3 * q ≤ half) (l : Line E) :
    Slot f q ↪ {p : Point E // LineSends (halfLabel half hc) l p} :=
  allocate (by rw [slot_card, line_outdegree_half half hc]; exact h)

theorem pointAllocation_injective_block (half f q : ℕ) (hc : Fintype.card E = 2 * half)
    (h : f * 3 * q ≤ half) (p : Point E) :
    Function.Injective (fun s : Slot f q => (pointAllocation half f q hc h p s).val) :=
  fun _ _ he => (pointAllocation half f q hc h p).injective (Subtype.ext he)

theorem lineAllocation_injective_block (half f q : ℕ) (hc : Fintype.card E = 2 * half)
    (h : f * 3 * q ≤ half) (l : Line E) :
    Function.Injective (fun s : Slot f q => (lineAllocation half f q hc h l s).val) :=
  fun _ _ he => (lineAllocation half f q hc h l).injective (Subtype.ext he)

theorem no_double_allocation (half f q : ℕ) (hc : Fintype.card E = 2 * half)
    (h : f * 3 * q ≤ half) (p : Point E) (l : Line E) (s t : Slot f q) :
    ¬ ((pointAllocation half f q hc h p s).val = l ∧
       (lineAllocation half f q hc h l t).val = p) := by
  rintro ⟨hp, hl⟩
  have hs := (pointAllocation half f q hc h p s).property.2
  have ht := (lineAllocation half f q hc h l t).property.2
  rw [hp] at hs
  rw [hl] at ht
  exact ht hs

end DoubleCritical.IncidencePlane
end

-- DoubleCritical.PaletteLocality
section
namespace DoubleCritical.IncidencePlane

universe u
variable {E : Type u} [Field E]

theorem common_point_unique {l m : Line E} {p q : Point E}
    (hlm : l ≠ m) (hpl : Incident p l) (hql : Incident q l)
    (hpm : Incident p m) (hqm : Incident q m) : p = q := by
  by_contra hpq
  exact hlm (common_line_unique hpq hpl hql hpm hqm)

omit [Field E] in

theorem three_remaining_groups (U V : Finset (Fin 9))
    (hu : U.card ≤ 3) (hv : V.card ≤ 3) :
    ∃ W : Finset (Fin 9), W.card = 3 ∧ Disjoint W U ∧ Disjoint W V := by
  classical
  let S : Finset (Fin 9) := Finset.univ \ (U ∪ V)
  have hU : (U ∪ V).card ≤ 6 :=
    (Finset.card_union_le U V).trans (by omega)
  have hS : 3 ≤ S.card := by
    have hc := Finset.card_sdiff_of_subset (Finset.subset_univ (U ∪ V))
    change (Finset.univ \ (U ∪ V)).card = _ at hc
    rw [Finset.card_univ, Fintype.card_fin] at hc
    change 3 ≤ (Finset.univ \ (U ∪ V)).card
    omega
  obtain ⟨W, hWS, hcard⟩ := Finset.exists_subset_card_eq hS
  refine ⟨W, hcard, Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
  · intro x hx hxu
    exact (Finset.mem_sdiff.mp (hWS hx)).2 (Finset.mem_union_left _ hxu)
  · intro x hx hxv
    exact (Finset.mem_sdiff.mp (hWS hx)).2 (Finset.mem_union_right _ hxv)

end DoubleCritical.IncidencePlane
end

-- DoubleCritical.PhasePalettes
section
namespace DoubleCritical.IncidencePlane

universe u
variable {B : Type u}

def rootPalette : Finset (Fin 9) := {0,1}
def ordinaryNeighborPalette : Finset (Fin 9) := {2,3,4}
def defaultRootPalette : Finset (Fin 9) := {0,1,2}
def defaultOppositePalette : Finset (Fin 9) := {3,4,5}
def assignedPalette (g : Fin 3) : Finset (Fin 9) :=
  if g=0 then {0,1,2} else if g=1 then {3,4,5} else {6,7,8}

theorem root_palette_card : rootPalette.card=2 := by decide
theorem ordinary_neighbor_card : ordinaryNeighborPalette.card=3 := by decide
theorem default_root_card : defaultRootPalette.card=3 := by decide
theorem default_opposite_card : defaultOppositePalette.card=3 := by decide
theorem root_ordinary_disjoint : Disjoint rootPalette ordinaryNeighborPalette := by decide
theorem default_disjoint : Disjoint defaultRootPalette defaultOppositePalette := by decide
theorem assigned_palette_card (g : Fin 3) : (assignedPalette g).card=3 := by
  fin_cases g <;> decide
theorem assigned_palette_partition (i : Fin 9) :
    ∃! g : Fin 3,i∈assignedPalette g := by
  fin_cases i
  · refine ⟨0, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨0, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨0, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨1, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨1, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨1, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨2, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨2, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨2, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide

variable (side : B→Bool) (A : B→B→Prop)
variable (root : B) {q : ℕ} (assign : Fin 3 × Fin q ↪ B)

structure PaletteCertificate (side : B→Bool) (A : B→B→Prop) (root : B)
    (assign : Fin 3 × Fin q ↪ B) where
  groups : B→Finset (Fin 9)
  root_exact : groups root=rootPalette
  ordinary_card : ∀ x,x≠root → (groups x).card=3
  assigned_exact : ∀ t,groups (assign t)=assignedPalette t.1
  disjoint_except_assigned : ∀ x y,A x y →
    ¬((x=root ∧ ∃ t,assign t=y) ∨ (y=root ∧ ∃ t,assign t=x)) →
    Disjoint (groups x) (groups y)

noncomputable def neighborPalette (assign : Fin 3 × Fin q ↪ B) (y : B) : Finset (Fin 9) := by
  classical
  exact if h : ∃ t,assign t=y then assignedPalette (Classical.choose h).1
    else ordinaryNeighborPalette

theorem neighborPalette_card (y : B) : (neighborPalette assign y).card=3 := by
  classical
  unfold neighborPalette
  split
  · exact assigned_palette_card _
  · exact ordinary_neighbor_card

theorem neighborPalette_assigned (t : Fin 3 × Fin q) :
    neighborPalette assign (assign t)=assignedPalette t.1 := by
  classical
  have h : ∃ u,assign u=assign t := ⟨t,rfl⟩
  have he : Classical.choose h=t := assign.injective (Classical.choose_spec h)
  simp only [neighborPalette,dite_eq_left h,he]

theorem neighborPalette_unassigned {y : B} (h : ¬∃ t,assign t=y) :
    neighborPalette assign y=ordinaryNeighborPalette := by
  classical
  simp [neighborPalette,h]

theorem phase_palette_exists
    (hsym : ∀ x y,A x y → A y x)
    (hcross : ∀ x y,A x y → side x≠side y)
    (hunique : ∀ x y z, x≠root → A root y → A x y → A root z → A x z → y=z)
    (hassigned : ∀ t,A root (assign t)) :
    Nonempty (PaletteCertificate side A root assign) := by
  classical
  let common (x : B) := ∃ y,A root y ∧ A x y
  let middle (x : B) (hx : common x) : Finset (Fin 9) :=
    Classical.choose (three_remaining_groups (neighborPalette assign (Classical.choose hx))
      defaultOppositePalette (neighborPalette_card assign (Classical.choose hx)).le default_opposite_card.le)
  have middle_spec (x : B) (hx : common x) :
      (middle x hx).card=3 ∧
      Disjoint (middle x hx) (neighborPalette assign (Classical.choose hx)) ∧
      Disjoint (middle x hx) defaultOppositePalette :=
    Classical.choose_spec (three_remaining_groups (neighborPalette assign (Classical.choose hx))
      defaultOppositePalette (neighborPalette_card assign (Classical.choose hx)).le default_opposite_card.le)
  let groups (x : B) : Finset (Fin 9) :=
    if x=root then rootPalette else
    if side x=side root then
      if hx : common x then middle x hx else defaultRootPalette
    else if A root x then neighborPalette assign x else defaultOppositePalette
  have groot : groups root=rootPalette := by simp [groups]
  have gopp (x : B) (hx : side x≠side root) :
      groups x=(if A root x then neighborPalette assign x else defaultOppositePalette) := by
    have hne : x≠root := fun he=>hx (congrArg side he)
    simp [groups,hne,hx]
  have gnear (x : B) (hn : x≠root) (hs : side x=side root) (hc : common x) :
      groups x=middle x hc := by simp [groups,hn,hs,hc]
  have gfar (x : B) (hn : x≠root) (hs : side x=side root) (hc : ¬common x) :
      groups x=defaultRootPalette := by simp [groups,hn,hs,hc]
  have edge_same_opp (x y : B) (hx : side x=side root) (hy : side y≠side root)
      (hxy : A x y) (hnot : ¬(x=root ∧ ∃ t,assign t=y)) : Disjoint (groups x) (groups y) := by
    by_cases hr : x=root
    · subst x
      rw [groot,gopp y hy,ite_eq_left hxy,neighborPalette_unassigned assign (fun he=>hnot ⟨rfl,he⟩)]
      exact root_ordinary_disjoint
    · by_cases hn : A root y
      · have hc : common x := ⟨y,hn,hxy⟩
        have he : Classical.choose hc=y :=
          hunique x (Classical.choose hc) y hr (Classical.choose_spec hc).1
            (Classical.choose_spec hc).2 hn hxy
        rw [gnear x hr hx hc,gopp y hy,ite_eq_left hn,← he]
        exact (middle_spec x hc).2.1
      · rw [gopp y hy,ite_eq_right hn]
        by_cases hc : common x
        · rw [gnear x hr hx hc]; exact (middle_spec x hc).2.2
        · rw [gfar x hr hx hc]; exact default_disjoint
  refine ⟨{
    groups := groups
    root_exact := groot
    ordinary_card := ?_
    assigned_exact := ?_
    disjoint_except_assigned := ?_ }⟩
  · intro x hn
    by_cases hs : side x=side root
    · by_cases hc : common x
      · rw [gnear x hn hs hc]; exact (middle_spec x hc).1
      · rw [gfar x hn hs hc]; exact default_root_card
    · rw [gopp x hs]
      split
      · exact neighborPalette_card assign x
      · exact default_opposite_card
  · intro t
    have he:=hassigned t
    have hs : side (assign t)≠side root := (hcross root (assign t) he).symm
    rw [gopp _ hs,ite_eq_left he,neighborPalette_assigned]
  · intro x y he hn
    by_cases hx : side x=side root
    · have hy : side y≠side root := fun hy=>hcross x y he (hx.trans hy.symm)
      exact edge_same_opp x y hx hy he (fun he=>hn (Or.inl he))
    · have hy : side y=side root := by
        have hxy := hcross x y he
        cases h₁:side x <;> cases h₂:side y <;> cases h₃:side root <;> simp_all
      exact (edge_same_opp y x hy hx (hsym x y he) (fun he=>hn (Or.inr he))).symm

end DoubleCritical.IncidencePlane
end

-- DoubleCritical.GlobalPaletteAllocation
section
namespace DoubleCritical.IncidencePlane

universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
abbrev Block (E : Type u) (m : ℕ) := Fin m × (Point E ⊕ Line E)

def blockSide {m : ℕ} (x : Block E m) : Bool :=
  match x.2 with | Sum.inl _=>false | Sum.inr _=>true

def blockEdge {m : ℕ} (x y : Block E m) : Prop :=
  x.1=y.1 ∧ match x.2,y.2 with
    | Sum.inl p,Sum.inr l=>Incident p l
    | Sum.inr l,Sum.inl p=>Incident p l
    | _,_=>False

omit [Field E] [DecidableEq E] in
theorem block_card (m : ℕ) :
    Fintype.card (Block E m)=m*(2*Fintype.card E^2) := by
  change Fintype.card (Fin m × ((E × E) ⊕ (E × E))) = _
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,pow_two,two_mul]

omit [Fintype E] [DecidableEq E] in
theorem block_edge_symm {m : ℕ} (x y : Block E m) (h : blockEdge x y) :
    blockEdge y x := by
  rcases x with ⟨i,p|l⟩ <;> rcases y with ⟨j,q|k⟩ <;>
    simp [blockEdge] at h ⊢ <;> exact ⟨h.1.symm,h.2⟩

omit [Fintype E] [DecidableEq E] in
theorem block_edge_cross {m : ℕ} (x y : Block E m) (h : blockEdge x y) :
    blockSide x≠blockSide y := by
  rcases x with ⟨i,p|l⟩ <;> rcases y with ⟨j,q|k⟩ <;>
    simp [blockEdge,blockSide] at h ⊢

omit [Fintype E] [DecidableEq E] in
theorem block_common_unique {m : ℕ} (root x y z : Block E m)
    (hxr : x≠root) (hry : blockEdge root y) (hxy : blockEdge x y)
    (hrz : blockEdge root z) (hxz : blockEdge x z) : y=z := by
  rcases root with ⟨i,p|l⟩ <;> rcases x with ⟨j,q|k⟩ <;>
    rcases y with ⟨a,r|n⟩ <;> rcases z with ⟨b,s|t⟩ <;>
    simp [blockEdge] at hry hxy hrz hxz
  · have hpq : p≠q := fun he=>hxr (Prod.ext (hxy.1.trans hry.1.symm) (congrArg Sum.inl he.symm))
    exact Prod.ext (hry.1.symm.trans hrz.1) (congrArg Sum.inr (common_line_unique hpq hry.2 hxy.2 hrz.2 hxz.2))
  · have hlk : l≠k := fun he=>hxr (Prod.ext (hxy.1.trans hry.1.symm) (congrArg Sum.inr he.symm))
    exact Prod.ext (hry.1.symm.trans hrz.1) (congrArg Sum.inl (common_point_unique hlk hry.2 hrz.2 hxy.2 hxz.2))

variable {m f q half : ℕ} (hc : Fintype.card E=2*half) (hroom : f*3*q≤half)

noncomputable def blockAllocation (root : Block E m) : Slot f q ↪ Block E m :=
  match root with
  | (i,Sum.inl p) => ⟨fun t=>(i,Sum.inr (pointAllocation half f q hc hroom p t).val),
      fun _a _b he => pointAllocation_injective_block half f q hc hroom p (Sum.inr.inj (congrArg Prod.snd he))⟩
  | (i,Sum.inr l) => ⟨fun t=>(i,Sum.inl (lineAllocation half f q hc hroom l t).val),
      fun _a _b he => lineAllocation_injective_block half f q hc hroom l (Sum.inl.inj (congrArg Prod.snd he))⟩

theorem block_allocation_edge (root : Block E m) (s : Slot f q) :
    blockEdge root (blockAllocation hc hroom root s) := by
  rcases root with ⟨i,p|l⟩
  · exact ⟨rfl,(pointAllocation half f q hc hroom p s).property.1⟩
  · exact ⟨rfl,(lineAllocation half f q hc hroom l s).property.1⟩

theorem block_no_double_allocation (root x : Block E m) (s t : Slot f q) :
    ¬(blockAllocation hc hroom root s=x ∧ blockAllocation hc hroom x t=root) := by
  rcases root with ⟨i,p|l⟩ <;> rcases x with ⟨j,a|b⟩ <;>
    intro h
  · cases congrArg Prod.snd h.1
  · exact no_double_allocation half f q hc hroom p b s t
      ⟨Sum.inr.inj (congrArg Prod.snd h.1),Sum.inl.inj (congrArg Prod.snd h.2)⟩
  · exact no_double_allocation half f q hc hroom a l t s
      ⟨Sum.inr.inj (congrArg Prod.snd h.2),Sum.inl.inj (congrArg Prod.snd h.1)⟩
  · cases congrArg Prod.snd h.1

abbrev AllocatedPhase (E : Type u) (m f : ℕ) := Block E m × Fin f

noncomputable def phaseAllocation (π : AllocatedPhase E m f) : Fin 3×Fin q ↪ Block E m :=
    ⟨fun t=>blockAllocation hc hroom π.1 (π.2,t.1,t.2),fun _a _b he=>
      congrArg Prod.snd ((blockAllocation hc hroom π.1).injective he)⟩

theorem phase_allocation_edge (π : AllocatedPhase E m f) (t : Fin 3×Fin q) :
    blockEdge π.1 (phaseAllocation hc hroom π t) :=
    block_allocation_edge hc hroom π.1 (π.2,t.1,t.2)

theorem phase_same_root_distinct (π ρ : AllocatedPhase E m f) (hroot : π.1=ρ.1)
    (hne : π≠ρ) (s t : Fin 3×Fin q) :
    phaseAllocation hc hroom π s≠phaseAllocation hc hroom ρ t := by
  rcases π with ⟨x,i⟩
  rcases ρ with ⟨y,j⟩
  change x=y at hroot
  subst y
  intro he
  have ht := (blockAllocation hc hroom x).injective he
  exact hne (Prod.ext rfl (congrArg Prod.fst ht))

theorem phase_opposite_root_excluded (π ρ : AllocatedPhase E m f) (s t : Fin 3×Fin q) :
    ¬(phaseAllocation hc hroom π s=ρ.1 ∧ phaseAllocation hc hroom ρ t=π.1) :=
    block_no_double_allocation hc hroom π.1 ρ.1 (π.2,s.1,s.2) (ρ.2,t.1,t.2)

noncomputable def globalPalette (π : AllocatedPhase E m f) :
    PaletteCertificate blockSide blockEdge π.1 (phaseAllocation hc hroom π) :=
  Classical.choice (phase_palette_exists blockSide blockEdge π.1 (phaseAllocation hc hroom π)
    block_edge_symm block_edge_cross (block_common_unique π.1) (phase_allocation_edge hc hroom π))

theorem witness_edge_other_phase_disjoint (π ρ : AllocatedPhase E m f) (hne : π≠ρ)
    (s : Fin 3×Fin q) :
    Disjoint ((globalPalette hc hroom ρ).groups π.1)
      ((globalPalette hc hroom ρ).groups (phaseAllocation hc hroom π s)) := by
  apply (globalPalette hc hroom ρ).disjoint_except_assigned π.1 _ (phase_allocation_edge hc hroom π s)
  rintro (⟨hroot,t,he⟩|⟨hop,t,he⟩)
  · exact phase_same_root_distinct hc hroom π ρ hroot hne s t he.symm
  · exact phase_opposite_root_excluded hc hroom π ρ s t ⟨hop,he⟩

end DoubleCritical.IncidencePlane
end

-- DoubleCritical.Lemma51SpecialGeometry
section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth

universe u

theorem lemma51_marked_special_geometry
    {α : Type u} [Fintype α] [DecidableEq α]
    (K : Finset (Finset α)) (hempty : ∅∈K)
    (hsingle : ∀ x : α, ({x} : Finset α)∈K) :
    ∃ d : ℕ,
      10*max 3 (Fintype.card α)+K.card+10≤d ∧
      GeneralNumericCertificate d (max 3 (Fintype.card α)) ∧
      (∀ e : ℕ, 10*max 3 (Fintype.card α)+K.card+10≤e →
        GeneralNumericCertificate e (max 3 (Fintype.card α)) → d≤e) ∧
      ∃ i : α ↪ TernaryWord d,
      ∃ b₀ : Block (Lemma51Field d) (MGeneral d),
      Nonempty (SpecialSetCertificate b₀
        ((Finset.univ : Finset α).map i)
        (K.map (markFaceEmbedding i)) (max 3 (Fintype.card α))) := by
  classical
  let h := max 3 (Fintype.card α)
  obtain ⟨d,hd,cert,hmin⟩ := lemma51_least_general_dimension h K.card
  have hh : Fintype.card α≤h := le_max_right _ _
  have hh3 : 3≤h := le_max_left _ _
  obtain ⟨i⟩ := lemma51_mark_embedding hh hd
  let b₀ : Block (Lemma51Field d) (MGeneral d) :=
    (⟨0,by unfold MGeneral; omega⟩,Sum.inl (0,0))
  have hM : ((Finset.univ : Finset α).map i).card≤h := by
    rw [Finset.card_map,Finset.card_univ]
    exact hh
  have hC : 10*h+(K.map (markFaceEmbedding i)).card+10≤d := by
    rw [mark_faces_card]
    exact hd
  obtain ⟨A⟩ := special_sets_exist b₀ ((Finset.univ : Finset α).map i)
    (K.map (markFaceEmbedding i)) h hh3 hM
    (mark_faces_inside i K) (mark_faces_empty i K hempty)
    (mark_faces_singleton i K hsingle) hC
  exact ⟨d,hd,cert,hmin,i,b₀,⟨A⟩⟩

theorem lemma51_unmarked_special_geometry96 :
    ∃ b₀ : Block (Lemma51Field 96) (MGeneral 96),
      Nonempty (SpecialSetCertificate b₀
        (∅ : Finset (TernaryWord 96))
        ({∅} : Finset (Finset (TernaryWord 96))) 3) := by
  classical
  let b₀ : Block (Lemma51Field 96) (MGeneral 96) :=
    (⟨0,by unfold MGeneral; decide⟩,Sum.inl (0,0))
  refine ⟨b₀,special_sets_exist b₀
    (∅ : Finset (TernaryWord 96))
    ({∅} : Finset (Finset (TernaryWord 96))) 3 (by decide)
    (by simp) ?_ (by simp) ?_ ?_⟩
  · intro A hA
    have he : A=∅ := Finset.mem_singleton.mp hA
    exact he.le
  · intro x hx
    exact (Finset.notMem_empty x hx).elim
  · rw [Finset.card_singleton]
    decide

end DoubleCritical.SpecialForms
end

-- DoubleCritical.FiniteAvoidance
section
namespace DoubleCritical.FiniteAvoidance

open scoped BigOperators
open Finset

theorem exists_avoiding_family {Ω I : Type*} [Fintype Ω] [DecidableEq Ω]
    (events : Finset I) (bad : I → Finset Ω)
    (bound : (∑ i ∈ events, (bad i).card) < Fintype.card Ω) :
    ∃ x : Ω, ∀ i ∈ events, x∉bad i := by
  classical
  let covered := events.biUnion bad
  have hc : covered.card ≤ ∑ i ∈ events, (bad i).card :=
    Finset.card_biUnion_le
  have hlt : covered.card < (Finset.univ : Finset Ω).card := by
    simpa using hc.trans_lt bound
  have hne : covered ≠ (Finset.univ : Finset Ω) :=
    fun e => hlt.ne (congrArg Finset.card e)
  by_contra hn
  have hall : (Finset.univ : Finset Ω) ⊆ covered := by
    intro x _
    by_contra hx
    apply hn
    refine ⟨x,?_⟩
    intro i hi hb
    exact hx (Finset.mem_biUnion.mpr ⟨i,hi,hb⟩)
  exact hne (Finset.Subset.antisymm (Finset.subset_univ _) hall)

theorem five_small_bad_sets {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (bad : Fin 5 → Finset Ω)
    (small : ∀ i, 16*(bad i).card ≤ Fintype.card Ω) :
    ∃ x : Ω, ∀ i, x∉bad i := by
  have hb (s : Finset (Fin 5)) :
      16 * (∑ i ∈ s, (bad i).card) ≤ s.card * Fintype.card Ω := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
        Nat.mul_add, Nat.add_mul, Nat.one_mul]
      have hs := small i
      omega
  have hsum := hb Finset.univ
  simp at hsum
  have hp : 0<Fintype.card Ω := Fintype.card_pos
  have ht : (∑ i : Fin 5, (bad i).card) < Fintype.card Ω := by omega
  obtain ⟨x,hx⟩ := exists_avoiding_family (Finset.univ : Finset (Fin 5)) bad ht
  exact ⟨x,fun i => hx i (Finset.mem_univ _)⟩

abbrev BitWord (q : ℕ) := Fin q → Bool

def WitnessTypeBad {q : ℕ} (w : BitWord q) : Prop :=
  ∃ v : Bool, ((Finset.univ : Finset (Fin q)).filter (fun i => w i≠v)).card≤1

def exceptionalWord {q : ℕ} (a : Bool × Option (Fin q)) : BitWord q :=
  fun i => if a.2=some i then !a.1 else a.1

theorem witnessBad_has_exception_code {q : ℕ} {w : BitWord q}
    (h : WitnessTypeBad w) : ∃ a : Bool × Option (Fin q), exceptionalWord a=w := by
  classical
  obtain ⟨v,hv⟩ := h
  let S := (Finset.univ : Finset (Fin q)).filter (fun i => w i≠v)
  by_cases hn : S.Nonempty
  · obtain ⟨j,hj⟩ := hn
    refine ⟨(v,some j),?_⟩
    funext i
    by_cases e : i=j
    · subst i
      have diff : w j ≠ v := (Finset.mem_filter.mp hj).2
      have he : (!v)=w j := by cases v <;> cases hw : w j <;> simp_all
      change (if (some j : Option (Fin q)) = some j then (!v) else v) = w j
      have ht : (if (some j : Option (Fin q)) = some j then (!v) else v) = (!v) :=
        ite_eq_left rfl
      exact ht.trans he
    · have same : w i=v := by
        by_contra nd
        have mi : i∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nd⟩
        exact e ((Finset.card_le_one.mp hv) i mi j hj)
      simpa [exceptionalWord,e,Ne.symm e] using same.symm
  · refine ⟨(v,none),?_⟩
    funext i
    have e : w i=v := by
      by_contra nd
      exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nd⟩⟩
    simpa [exceptionalWord] using e.symm

noncomputable def witnessBadWords (q : ℕ) : Finset (BitWord q) := by
  classical
  exact Finset.univ.filter (fun w => WitnessTypeBad w)

theorem witness_bad_count (q : ℕ) :
    (witnessBadWords q).card ≤ 2*(q+1) := by
  classical
  unfold witnessBadWords
  let S := (Finset.univ : Finset (Bool × Option (Fin q))).image exceptionalWord
  have hsub : (Finset.univ : Finset (BitWord q)).filter (fun w => WitnessTypeBad w) ⊆ S := by
    intro w hw
    obtain ⟨a,ha⟩ := witnessBad_has_exception_code (Finset.mem_filter.mp hw).2
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩
  calc
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ 2*(q+1) := by
      simpa [S] using (Finset.card_image_le (s := (Finset.univ : Finset (Bool × Option (Fin q)))) (f := exceptionalWord))

theorem bit_word_card (q : ℕ) : Fintype.card (BitWord q)=2^q := by
  simp [BitWord]

theorem descending_ratio (u N j : ℕ) (hu : u≤N) :
    u.descFactorial j * N^j ≤ N.descFactorial j * u^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hcross : (u-j)*N ≤ (N-j)*u := by
      by_cases h : j≤u
      · have hN : j≤N := h.trans hu
        have a : (u-j)*N+j*N = u*N := by rw [←Nat.add_mul,Nat.sub_add_cancel h]
        have b : (N-j)*u+j*u = N*u := by rw [←Nat.add_mul,Nat.sub_add_cancel hN]
        have c : j*u≤j*N := Nat.mul_le_mul_left j hu
        have d : u*N=N*u := Nat.mul_comm _ _
        omega
      · simp [Nat.sub_eq_zero_of_le (by omega : u≤j)]
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ,pow_succ]
    calc
      _ = (u.descFactorial j * N^j)*((u-j)*N) := by ac_rfl
      _ ≤ (N.descFactorial j * u^j)*((N-j)*u) := Nat.mul_le_mul ih hcross
      _ = _ := by ac_rfl

theorem choose_ratio (u N j : ℕ) (hu : u≤N) :
    u.choose j * N^j ≤ N.choose j * u^j := by
  have h := descending_ratio u N j hu
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_assoc,Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos j)

end DoubleCritical.FiniteAvoidance
end

