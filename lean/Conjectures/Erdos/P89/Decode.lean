import Mathlib
import Conjectures.Erdos.P89.Chart

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- Decode -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def combineRows (w : κ → ι → ℂ) (c : κ → ℂ) := ∑ j, c j • w j

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem combine_at (w : κ → ι → ℂ) (c : κ → ℂ) (i : ι) :
    combineRows w c i = ∑ j, c j * w j i := by simp [combineRows,Finset.sum_apply]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem combine_mem (hw : ∀ j, w j ∈ rows I) (c : κ → ℂ) : combineRows w c ∈ rows I :=
  (rows _).sum_mem fun j _ => (rows _).smul_mem _ (hw j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem combine_along (a : ι → Coordinate P) (w : κ → ι → ℂ) (c : κ → ℂ) (x : ℂ) :
    along a (combineRows w c) x = ∑ j, c j * along a (w j) x := by
  simp only [along,dotProduct,combine_at,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem combine_inj (hcard : Fintype.card κ = I.card)
    (he : ∀ b ∈ rows I, ∃ c, combineRows w c = b) :
    Function.Injective (combineRows w) := by
  let F : (κ → ℂ) →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun c i => combineRows w c i.val
      map_add' := by intros;ext1;simp [combine_at,add_mul,sum_add_distrib]
      map_smul' := by intros;ext1;simp [combine_at,mul_assoc,mul_sum] }
  have hf : Function.Surjective F := by
    intro b
    let t (i : ι) := if hi : i ∈ I then b ⟨i,hi⟩ else 0
    have ht : t ∈ rows I := fun _ hi => dif_neg hi
    obtain ⟨c,hc⟩ := he _ ht
    refine ⟨c,funext fun i => ?_⟩
    change combineRows w c i.val = b i
    rw [hc]
    simp [t]
  have hd : Module.finrank ℂ (κ → ℂ) = Module.finrank ℂ (I → ℂ) := by
    simp [hcard]
  intro u v huv
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hf
    (show F u = F v from funext fun i => congrFun huv i.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def RealRow (a : ι → Coordinate P) (b : ι → ℂ) :=
  ∀ x y, conj (along a b x - along a b y) = along a b x - along a b y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def realMap (a : ι → Coordinate P) (w : κ → ι → ℂ) (x : ℂ) (j : κ) :=
  (along a (w j) x).re

omit [Fintype κ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem realMap_diff (hw : ∀ j, RealRow a (w j)) (x y : ℂ) (j : κ) :
    ((realMap a w x - realMap a w y) j : ℂ) = along a (w j) x - along a (w j) y := by
  rw [← Complex.conj_eq_iff_re.mp (hw j x y)]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def readings (c : κ → ℂ) : (κ → ℝ) →ₗ[ℝ] ℂ where
  toFun x := ∑ j, c j * (x j : ℂ)
  map_add' := by intros;simp [mul_add,sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply,
      Complex.real_smul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem readings_apply (c : κ → ℂ) (x : κ → ℝ) :
    readings c x = ∑ j, c j * (x j : ℂ) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem readings_row (hw : ∀ j, RealRow a (w j)) (c : κ → ℂ) (x y : ℂ) :
    readings c (realMap a w x-realMap a w y) =
    along a (combineRows w c) x - along a (combineRows w c) y := by
  simp only [readings_apply,realMap_diff hw,mul_sub,sum_sub_distrib,combine_along]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem readings_all (l : (κ → ℝ) →ₗ[ℝ] ℂ) :
    ∃ c, ∀ x, l x = readings c x := by
  let B := Pi.basisFun ℝ κ
  refine ⟨fun j => l (B j),fun x => ?_⟩
  conv_lhs => rw [← B.sum_repr x,map_sum]
  rw [readings_apply]
  exact sum_congr rfl fun i _ => by
    rw [map_smul,Complex.real_smul,mul_comm]
    rfl

structure RealBasis (a : ι → Coordinate P) (I : Finset ι)
    (w : κ → ι → ℂ) : Prop where
  card : Fintype.card κ = I.card
  sub : ∀ j, w j ∈ rows I
  real : ∀ j, RealRow a (w j)
  expand : ∀ b ∈ rows I, ∃ c, combineRows w c = b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RealBasis.ext (h : RealBasis a I w) (hs : Faithful a S I)
    (l l' : (κ → ℝ) →ₗ[ℝ] ℂ)
    (he : ∀ x ∈ S, ∀ y ∈ S, l (realMap a w x-realMap a w y) =
      l' (realMap a w x-realMap a w y)) : l = l' := by
  obtain ⟨c,hc⟩ := readings_all (l-l')
  have hb : osc a S (combineRows w c) = 0 := by
    apply le_antisymm _ (osc_nonneg ..)
    apply osc_le le_rfl
    intro x hx y hy
    rw [← readings_row h.real,← hc,LinearMap.sub_apply,he _ hx _ hy,sub_self,norm_zero]
  have hz : c = 0 := by
    apply combine_inj h.card h.expand
    rw [hs _ (combine_mem h.sub _) hb]
    simp [combineRows]
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro x
  rw [hc,hz]
  simp [readings_apply]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RealBasis.lift (h : RealBasis a I w) :
    ∃ e : ι → (κ → ℝ) →ₗ[ℝ] ℂ, ∀ i ∈ I, ∀ x y,
      e i (realMap a w x-realMap a w y) = (a i).val x - (a i).val y := by
  have hs (i) (hi : i ∈ I) : Pi.single i (1:ℂ) ∈ rows I := by
    intro j hj
    simp [show j ≠ i by rintro rfl; contradiction]
  choose! t ht using fun i hi => h.expand _ (hs i hi)
  refine ⟨fun i => readings (t i),fun i hi x y => ?_⟩
  rw [readings_row h.real,ht _ hi]
  simp [along]

end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def readMap (e : ι → (κ → ℝ) →ₗ[ℝ] ℂ) (b : ι → ℂ) : (κ → ℝ) →ₗ[ℝ] ℂ where
  toFun := readRow e b
  map_add' := by intros;simp [readRow,dotProduct,mul_add,sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [readRow,dotProduct,map_smul,Complex.real_smul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.domain_faithful (hs : State a univ q S G v) (hg : G g) (I : Finset ι) :
    Faithful a (domain S g) I := by
  apply Faithful.mono _ (subset_univ I)
  intro b hb he
  apply hs.faithful _ hb
  have ht := hs.detect (domain S g) (filter_subset _ _) ((hs.visible _ hg).domain_probe hg Subset.rfl) b hb
  rw [he,mul_zero] at ht
  exact le_antisymm ht (osc_nonneg ..)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def MatchAction (S : Finset ℂ) (G : Motion → Prop) (z : ℂ → κ → ℝ)
    (M : Motion → Module.End ℝ (κ → ℝ)) :=
  ∀ g, G g → ∀ x ∈ domain S g, ∀ y ∈ domain S g, z (g.act x) - z (g.act y) = M g (z x-z y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RealBasis.encoding (hw : RealBasis a I w) (hs : State a univ q S G v)
    (hm : MatchAction S G (realMap a w) M) :
    ∃ e, Encoding a I (realMap a w) M e G := by
  obtain ⟨e,he⟩ := hw.lift
  refine ⟨e,?_,he,?_⟩
  · intro l
    let L := Complex.ofRealCLM.toLinearMap.comp l
    obtain ⟨c,hc⟩ := readings_all L
    have hb := combine_mem hw.sub c
    refine ⟨_,hb,?_⟩
    have hh : readMap e (combineRows w c) = L := by
      apply hw.ext (hs.faithful.mono (subset_univ I))
      intro x _ y _
      rw [hc,readings_row hw.real,along,along,← dotProduct_sub]
      apply sum_congr rfl
      intro i _
      dsimp only [Pi.sub_apply]
      by_cases hi : i ∈ I
      · rw [he _ hi]
      rw [hb i hi,zero_mul,zero_mul]
    exact fun x => DFunLike.congr_fun hh x
  intro g hg i hi
  have hh : (e i).comp (M g) = (a i).slope g • e i := by
    apply hw.ext (hs.domain_faithful hg I)
    intro x hx y hy
    have ht (x) (hx : x ∈ domain S g) : (x,g.act x) ∈ matchesOf (P ×ˢ P) g :=
      mem_matchesOf.mpr ⟨mem_product.mpr
        ⟨hs.family.sub (mem_domain.mp hx).1,hs.family.sub (mem_domain.mp hx).2⟩,rfl⟩
    rw [LinearMap.comp_apply,← hm _ hg _ hx _ hy,he _ hi,LinearMap.smul_apply,he _ hi]
    exact (a i).rel _ _ (ht _ hx) _ (ht _ hy)
  exact fun x => DFunLike.congr_fun hh x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem readings_bound (c : κ → ℂ) (x : κ → ℝ) :
    ‖readings c x‖ ≤ Fintype.card κ * ‖c‖ * ‖x‖ := by
  rw [readings_apply,mul_assoc]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ (‖c‖*‖x‖) ?_).trans_eq
  · rw [card_univ,nsmul_eq_mul]
  intro j _
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul (norm_le_pi_norm c j) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RealBasis.diameter (hw : RealBasis a I w) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ j, osc a S (w j) ≤ B)
    (x : ℂ) (hx : x ∈ S) (y : ℂ) (hy : y ∈ S) :
    ‖realMap a w x-realMap a w y‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro j
  rw [← Complex.norm_real,realMap_diff hw.real]
  exact (le_osc _ _ hx hy).trans (hb _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RealBasis.thick (hw : RealBasis a I w)
    (hc : ∀ b ∈ rows I, ∃ c, combineRows w c = b ∧ ‖c‖ ≤ osc a S b)
    (hd : Size q κ) (h : Large P.card q C)
    (l : (κ → ℝ) →L[ℝ] ℝ) (hl : ‖l‖ = 1) :
    ∃ x ∈ S, ∃ y ∈ S, exp (-level q 170) ≤ |l (realMap a w x - realMap a w y)| := by
  obtain ⟨c,hc'⟩ := readings_all (Complex.ofRealCLM.toLinearMap.comp l.toLinearMap)
  have ht (x) : |l x| = ‖readings c x‖ := by
    rw [← hc']
    exact (Complex.norm_real _).symm
  have h₁ : 1 ≤ Fintype.card κ * ‖c‖ := by
    rw [← hl]
    apply l.opNorm_le_bound (by positivity)
    intro x
    rw [Real.norm_eq_abs,ht]
    exact readings_bound _ _
  have h₂ : ‖c‖ ≤ osc a S (combineRows w c) := by
    obtain ⟨b,hb,hb'⟩ := hc _ (combine_mem hw.sub c)
    rw [combine_inj hw.card hw.expand hb] at hb'
    exact hb'
  by_contra! hn
  have h₃ : osc a S (combineRows w c) ≤ exp (-level q 170) := by
    apply osc_le (exp_pos _).le
    intro x hx y hy
    rw [← readings_row hw.real,← ht]
    exact (hn x hx y hy).le
  have h₄ : Fintype.card κ * exp (-level q 170) < 1 := by
    rw [← exp_zero]
    unfold Size at hd
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.level_ge (show (1:ℝ) ≤ 170 by norm_num),h.size]
  exact h₄.not_ge (h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans h₃) (Nat.cast_nonneg _)))

end Erdos89.Scale

end
end


/- LayerChart -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

structure Layer (a : ι → Coordinate P) (S : Finset ℂ) (G : Motion → Prop)
    (J I : Finset ι) (L : ℝ) (u : β → ι → ℂ) (b : Motion → β → β → ℂ) : Prop where
  card : Fintype.card β = I.card
  sub : ∀ j, u j ∈ rows (J ∪ I)
  real : ∀ j, RealRow a (u j)
  size : ∀ j, osc a S (u j) ≤ L
  expand : ∀ f ∈ rows (J ∪ I), ∃ c, f - combineRows u c ∈ rows J ∧ ‖c‖ ≤ osc a S f
  action : ∀ g, G g → ∀ j, moved a g (u j) - combineRows u (b g j) ∈ rows J
  coeff : ∀ g, G g → ∀ j, ‖b g j‖ ≤ L

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def past (t : γ → ℕ) (R : γ → Finset ι) (m : ℕ) := (univ.filter fun i => t i < m).biUnion R

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem in_past {j : ι} : j ∈ past t R m ↔ ∃ i, t i < m ∧ j ∈ R i := by
  simp [past]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem past_mono {n : ℕ} (h : m ≤ n) : past t R m ⊆ past t R n := by
  intro j hj
  obtain ⟨i,hi,hj⟩ := in_past.mp hj
  exact in_past.mpr ⟨i,hi.trans_le h,hj⟩

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem past_succ (ht : Function.Injective t) (R : γ → Finset ι) (i : γ) :
    past t R (t i + 1) = past t R (t i) ∪ R i := by
  ext j
  rw [mem_union,in_past,in_past]
  constructor
  · rintro ⟨b,hb,hj⟩
    rcases (Nat.lt_succ_iff.mp hb).eq_or_lt with h|h
    · exact Or.inr (ht h ▸ hj)
    exact Or.inl ⟨b,h,hj⟩
  rintro (⟨b,hb,hj⟩|hj)
  · exact ⟨b,by omega,hj⟩
  exact ⟨i,by omega,hj⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def stretch (W : γ → β → ι → ℂ) (t : γ → ℕ) (D : ℝ) (i : γ × β) :=
  ((D^(Fintype.card γ-t i.1):ℝ):ℂ) • W i.1 i.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Earlier (t : γ → ℕ) (m : ℕ) (c : γ × β → ℂ) :=
  ∀ i, m ≤ t i.1 → c i = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def place (i : γ) (u : β → ℂ) (b : γ × β) : ℂ := if b.1 = i then u b.2 else 0

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem place_combine (u : β → ℂ) (i : γ) :
    combineRows (stretch W t D) (place i u) =
      ((D^(Fintype.card γ-t i):ℝ):ℂ) • combineRows (W i) u := by
  ext1 x
  simp only [combine_at,Fintype.sum_prod_type,place,stretch,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp only [if_true,mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm ..
  intro j _ hj
  simp [hj]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem combine_size (w : β → ι → ℂ) {c : β → ℂ} (h : ∀ i, osc a S (w i) ≤ L) :
    osc a S (combineRows w c) ≤ Fintype.card β * ‖c‖ * L := by
  rw [mul_assoc,← card_univ,← nsmul_eq_mul]
  unfold osc combineRows
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_card_nsmul
  intro i _
  rw [map_smul,norm_smul]
  exact mul_le_mul (norm_le_pi_norm c i) (h _) (norm_nonneg _) (norm_nonneg _)

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem combine_add (w : κ → ι → ℂ) (u c : κ → ℂ) :
    combineRows w (u+c) = combineRows w u + combineRows w c := by
  simp only [combineRows,Pi.add_apply,add_smul,sum_add_distrib]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem combine_smul (w : κ → ι → ℂ) (u : κ → ℂ) (r : ℂ) :
    combineRows w (r • u) = r • combineRows w u := by
  simp only [combineRows,Pi.smul_apply,smul_eq_mul,smul_smul,smul_sum]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem RealRow.scale {r : ℝ} (h : RealRow a b) : RealRow a ((r:ℂ) • b) := by
  intro x y
  rw [along_smul,along_smul,← mul_sub,map_mul,Complex.conj_ofReal,h]

structure ListData (a : ι → Coordinate P) (S : Finset ℂ) (G : Motion → Prop)
    (t : γ → ℕ) (R : γ → Finset ι) (W : γ → β → ι → ℂ)
    (B : γ → Motion → β → β → ℂ) (L D : ℝ) : Prop where
  inj : Function.Injective t
  lt : ∀ i, t i < Fintype.card γ
  disjoint : ∀ i j, i ≠ j → Disjoint (R i) (R j)
  layers : ∀ i, Layer a S G (past t R (t i)) (R i) L (W i) (B i)
  large : 1 ≤ L
  room : 1 + Fintype.card β * L ≤ D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ListData.card (h : ListData a S G t R W B L D) :
    Fintype.card (γ × β) = (past t R (Fintype.card γ)).card := by
  have he : univ.filter (fun i => t i < Fintype.card γ) = univ :=
    filter_true_of_mem fun i _ => h.lt i
  rw [past,he,card_biUnion (fun i _ j _ hij => h.disjoint i j hij)]
  simp only [← fun i => (h.layers i).card,Fintype.card_prod,sum_const,card_univ,smul_eq_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ListData.sub (h : ListData a S G t R W B L D) (j : γ × β) :
    stretch W t D j ∈ rows (past t R (Fintype.card γ)) := by
  have hs := (h.layers j.1).sub j.2
  rw [← past_succ h.inj] at hs
  exact (rows _).smul_mem _ (rows_mono (past_mono (h.lt j.1)) hs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ListData.one (h : ListData a S G t R W B L D) : 1 ≤ D := by
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans h.large))) h.room

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ListData.index (h : ListData a S G t R W B L D)
    (hm : m < Fintype.card γ) : ∃ i, t i = m := by
  let u : γ → Fin (Fintype.card γ) := fun i => ⟨t i,h.lt i⟩
  have hu : Function.Bijective u := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ he => h.inj (congrArg Fin.val he),by simp⟩
  obtain ⟨i,hi⟩ := hu.surjective ⟨m,hm⟩
  exact ⟨i,congrArg Fin.val hi⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ListData.expansion (h : ListData a S G t R W B L D)
    (hm : m ≤ Fintype.card γ) (hf : f ∈ rows (past t R m)) :
    ∃ c, combineRows (stretch W t D) c = f ∧ Earlier t m c ∧
      D^(Fintype.card γ+1-m) * ‖c‖ ≤ osc a S f := by
  induction m generalizing f with
  | zero =>
    have he : f = 0 := by
      ext1 i
      exact hf i (by simp [in_past])
    subst f
    exact ⟨0,by simp [combineRows],fun _ _ => rfl,by simp [osc]⟩
  | succ m ih =>
    obtain ⟨i,rfl⟩ := h.index hm
    rw [past_succ h.inj] at hf
    obtain ⟨u,hu,hb⟩ := (h.layers i).expand f hf
    obtain ⟨c,hc,hc',hcost⟩ := ih (Nat.le_of_succ_le hm) hu
    let r := D^(Fintype.card γ-t i)
    have hp : 0 < D := zero_lt_one.trans_le h.one
    have hr : 0 < r := by unfold r;positivity
    have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    let e := (r:ℂ)⁻¹ • place i u
    have he : combineRows (stretch W t D) e = combineRows (W i) u := by
      rw [show e = (r:ℂ)⁻¹ • place i u from rfl,combine_smul,place_combine]
      exact inv_smul_smul₀ hr' _
    have hw : r * ‖c‖ ≤ osc a S f := by
      have hc₁ : osc a S (f - combineRows (W i) u) ≤ D*osc a S f := by
        apply (osc_sub ..).trans
        apply (add_le_add le_rfl (combine_size _ (h.layers i).size)).trans
        apply le_trans _ (mul_le_mul_of_nonneg_right h.room (osc_nonneg ..))
        rw [add_mul,one_mul]
        have hh := mul_le_mul_of_nonneg_left hb
          (show (0:ℝ) ≤ Fintype.card β * L from
            mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans h.large))
        linarith only [hh]
      rw [show Fintype.card γ+1 - t i = Fintype.card γ-t i + 1 by omega,
        pow_succ',mul_assoc] at hcost
      exact le_of_mul_le_mul_left (hcost.trans hc₁) hp
    refine ⟨c+e,by rw [combine_add,hc,he,sub_add_cancel],?_,?_⟩
    · intro j hj
      have hne : j.1 ≠ i := fun eq => by rw [eq] at hj; omega
      simp [Pi.add_apply,hc' j (by omega),e,place,hne]
    rw [Nat.add_sub_add_right]
    apply (le_div_iff₀' hr).mp
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (osc_nonneg ..) hr.le)).mpr
    intro j
    rw [Pi.add_apply]
    by_cases hj : j.1 = i
    · rw [hc' j (by rw [hj]),zero_add]
      simp only [e,place,Pi.smul_apply,if_pos hj,norm_smul,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg hr.le,div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans hb) (by positivity)
    simp only [e,place,Pi.smul_apply,if_neg hj,smul_zero,add_zero]
    exact (norm_le_pi_norm c j).trans ((le_div_iff₀' hr).mpr hw)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ListData.bounded (h : ListData a S G t R W B L D)
    (hf : f ∈ rows (past t R (Fintype.card γ))) :
    ∃ c, combineRows (stretch W t D) c = f ∧ ‖c‖ ≤ osc a S f := by
  obtain ⟨c,hc,_,hb⟩ := h.expansion le_rfl hf
  exact ⟨c,hc,(le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h.one)).trans hb⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ListData.basis (h : ListData a S G t R W B L D) :
    RealBasis a (past t R (Fintype.card γ)) (stretch W t D) := by
  refine ⟨h.card,h.sub,fun j => RealRow.scale ((h.layers j.1).real j.2),fun b hb => ?_⟩
  obtain ⟨c,hc,_⟩ := h.bounded hb
  exact ⟨c,hc⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ListData.size (h : ListData a S G t R W B L D) (j : γ × β) :
    osc a S (stretch W t D j) ≤ D^(Fintype.card γ)*L := by
  have hn : 0 ≤ D := zero_le_one.trans h.one
  rw [stretch,osc_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_pow_right₀ h.one (Nat.sub_le ..)) ((h.layers j.1).size _)
    (osc_nonneg ..) (by positivity)

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def matrix (b : κ → κ → ℂ) : Module.End ℝ (κ → ℝ) :=
  LinearMap.pi (fun i => Complex.reLm.comp (readings (b i)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem matrix_apply (b : κ → κ → ℂ) (x : κ → ℝ) (i : κ) :
    matrix b x i = (readings (b i) x).re := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def part (x : γ × β → ℝ) (i : γ) (j : β) := x (i,j)

omit [Fintype γ] [Fintype β] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem part_apply (x : γ × β → ℝ) (i : γ) (j : β) : part x i j = x (i,j) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem part_norm (x : γ × β → ℝ) (i : γ) : ‖part x i‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => norm_le_pi_norm x (i,j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem read_place (i : γ) (u : β → ℂ) (x : γ × β → ℝ) :
    readings (place i u) x = readings u (part x i) := by
  rw [readings_apply,readings_apply,Fintype.sum_prod_type]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [place,part]
  intro j _ hj
  simp [place,hj]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem read_add (u v : κ → ℂ) (x : κ → ℝ) :
    readings (u+v) x = readings u x + readings v x := by
  simp only [readings_apply,Pi.add_apply,add_mul,sum_add_distrib]

structure Stair (t : γ → ℕ) (G : Motion → Prop)
    (B : γ → Motion → β → β → ℂ) (M : Motion → Module.End ℝ (γ × β → ℝ)) (ε : ℝ) : Prop where
  close : ∀ g, G g → ∀ i x, ‖part (M g x) i - matrix (B i g) (part x i)‖ ≤ ε * ‖x‖
  lower : ∀ g, G g → ∀ i x, (∀ j, t j < t i → part x j = 0) →
    part (M g x) i = matrix (B i g) (part x i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def assembled (B : γ → Motion → β → β → ℂ) (Q : Motion → γ × β → γ × β → ℂ)
    (g : Motion) : Module.End ℝ (γ × β → ℝ) :=
  matrix (fun r => place r.1 (B r.1 g r.2) + Q g r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem assemble_stair {Q : Motion → γ × β → γ × β → ℂ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hq : ∀ g, G g → ∀ r, Earlier t (t r.1) (Q g r) ∧
      Fintype.card (γ × β) * ‖Q g r‖ ≤ ε) (B : γ → Motion → β → β → ℂ) :
    Stair t G B (assembled B Q) ε := by
  have he (g : Motion) (i) (x) (j) :
      part (assembled B Q g x) i j = matrix (B i g) (part x i) j + (readings (Q g (i,j)) x).re := by
    rw [part_apply,assembled,matrix_apply,read_add,read_place,Complex.add_re]
    rfl
  constructor
  · intro g hg i x
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hε (norm_nonneg _))).mpr
    intro j
    rw [Pi.sub_apply,he,add_sub_cancel_left,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((readings_bound _ _).trans
      (mul_le_mul_of_nonneg_right (hq g hg (i,j)).2 (norm_nonneg _)))
  intro g hg i x hx
  ext1 j
  have hz : readings (Q g (i,j)) x = 0 := by
    rw [readings_apply]
    apply sum_eq_zero
    rintro ⟨k,l⟩ _
    by_cases hh : t k < t i
    · have h₁ : x (k,l) = 0 := congrFun (hx k hh) l
      rw [h₁,Complex.ofReal_zero,mul_zero]
    rw [(hq g hg (i,j)).1 (k,l) (le_of_not_gt hh),zero_mul]
  rw [he,hz,Complex.zero_re,add_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem matrix_action {u : Motion → κ → κ → ℂ} (hw : ∀ j, RealRow a (w j))
    (hp : S ⊆ P) (hu : ∀ g, G g → ∀ j, combineRows w (u g j) = moved a g (w j)) :
    MatchAction S G (realMap a w) (fun g => matrix (u g)) := by
  intro g hg x hx y hy
  have ht (x) (hx : x ∈ domain S g) : (x,g.act x) ∈ matchesOf (P ×ˢ P) g :=
    mem_matchesOf.mpr ⟨mem_product.mpr
      ⟨hp (mem_domain.mp hx).1,hp (mem_domain.mp hx).2⟩,rfl⟩
  ext1 i
  rw [matrix_apply,readings_row hw,hu _ hg,← along_moved (ht _ hx) (ht _ hy)]
  rfl

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem move_smul (a : ι → Coordinate P) (g : Motion) (r : ℂ) (f : ι → ℂ) :
    moved a g (r • f) = r • moved a g f := by
  ext1 i
  simp only [moved,Pi.smul_apply,smul_eq_mul,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ListData.row (h : ListData a S G t R W B L D) (hs : State a univ q S G v)
    (hN : Large P.card q C) (hg : G g) (r : γ × β) :
    ∃ c : γ × β → ℂ, Earlier t (t r.1) c ∧
      D * ‖c‖ ≤ exp (level q 17)*L + Fintype.card β*L*L ∧
      combineRows (stretch W t D) (place r.1 (B r.1 g r.2) + c) =
        moved a g (stretch W t D r) := by
  let i := r.1
  let j := r.2
  have hl := h.layers i
  let y := moved a g (W i j) - combineRows (W i) (B i g j)
  have hy : y ∈ rows (past t R (t i)) := hl.action g hg j
  obtain ⟨c,hc,hc',he⟩ := h.expansion (h.lt i).le hy
  let l := D^(Fintype.card γ - t i)
  have hp : 0 ≤ l := pow_nonneg (zero_le_one.trans h.one) _
  refine ⟨(l:ℂ) • c,fun b hb => by rw [Pi.smul_apply,hc' b hb,smul_zero],?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hp,← mul_assoc]
    have hh := h.lt i
    rw [show Fintype.card γ + 1 - t i = Fintype.card γ - t i + 1 by omega,pow_succ'] at he
    apply he.trans
    apply (osc_sub ..).trans
    have hb := (hs.action hN).bound hN (hs.family.band _ hg) hg
      (rows_mono (subset_univ _) (hl.sub j))
    apply add_le_add (hb.trans (mul_le_mul_of_nonneg_left (hl.size _) (exp_pos _).le))
    apply (combine_size _ hl.size).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hl.coeff _ hg _) (Nat.cast_nonneg _))
      (zero_le_one.trans h.large)
  rw [combine_add,place_combine,combine_smul,hc,stretch,move_smul]
  change (l:ℂ) • combineRows (W i) (B i g j) + (l:ℂ) • y = (l:ℂ) • moved a g (W i j)
  rw [← smul_add]
  unfold y
  rw [add_sub_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ListData.action (h : ListData a S G t R W B L D) (hs : State a univ q S G v)
    (hN : Large P.card q C) {ε : ℝ} (hε : 0 ≤ ε)
    (hk : Fintype.card (γ × β) * (exp (level q 17)*L + Fintype.card β*L*L) ≤ D * ε) :
    ∃ M, MatchAction S G (realMap a (stretch W t D)) M ∧ Stair t G B M ε := by
  choose! Q hQ hb hu using fun g hg => h.row hs hN (g:=g) hg
  refine ⟨assembled B Q,matrix_action h.basis.real hs.family.sub hu,
    assemble_stair hε (fun g hg r => ⟨hQ g hg r,?_⟩) _⟩
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h.one)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hb g hg r) (Nat.cast_nonneg _)).trans hk

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

structure LocalBounds (a : ι → Coordinate P) (G : Motion → Prop)
    (q : ℝ) (I : Finset ι) (H : Motion → β → β → ℂ) : Prop where
  upper : ∀ g, G g → ∀ x, ‖matrix (H g) x‖ ≤ 3 * exp (level q 1) * ‖x‖
  lower : ∀ g, G g → ∀ x, ‖x‖ ≤ 3 * exp (level q 1) * ‖matrix (H g) x‖
  close : ∀ g, G g → ∀ h, G h →
    (∀ i ∈ I, ‖(a i).slope g - (a i).slope h‖ ≤ exp (-level q 90)) →
    ∀ x, ‖matrix (H g) x - matrix (H h) x‖ ≤ exp (-level q 89) / 2 * ‖x‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem all_parts {x : γ × β → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ i, ‖part x i‖ ≤ r) : ‖x‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  rintro ⟨i,j⟩
  exact (norm_le_pi_norm (part x i) j).trans (hp i)

variable {A : Motion → Module.End ℝ (γ × β → ℝ)}
    {H : Motion → β → β → ℂ}

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Stair.upper (h : Stair t G B A (exp (-level q 140)))
    (hl : ∀ i, LocalBounds a G q (R i) (B i)) (hg : G g) (x : γ × β → ℝ) :
    ‖A g x‖ ≤ distortion q * ‖x‖ := by
  apply all_parts (mul_nonneg (distortion_pos _).le (norm_nonneg _))
  intro i
  have he := norm_le_norm_add_norm_sub (matrix (B i g) (part x i)) (part (A g x) i)
  rw [norm_sub_rev] at he
  apply he.trans
  apply (add_le_add (((hl i).upper _ hg _).trans
    (mul_le_mul_of_nonneg_left (part_norm x i) (by positivity))) (h.close _ hg i x)).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold distortion
  linarith [exp_le_exp.mpr (show -level q 140 ≤ level q 1 from
    (neg_nonpos.mpr (level_pos ..).le).trans (level_pos ..).le)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem absorb {N : ℕ} (hN : Large N q C) :
    3 * exp (level q 1) * exp (-level q 140) ≤ 1/4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  apply le_trans _ exp_zero.le
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [hN.step (show (1:ℝ)+1 ≤ 140 by norm_num),hN.tall (le_refl 1)]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Stair.bound_below (h : Stair t G B A (exp (-level q 140)))
    (hl : ∀ i, LocalBounds a G q (R i) (B i)) (hN : Large P.card q C)
    (hg : G g) (x : γ × β → ℝ) :
    ‖x‖ ≤ distortion q * ‖A g x‖ := by
  have hv : ‖x‖ ≤ 3 * exp (level q 1) * (‖A g x‖ + exp (-level q 140) * ‖x‖) := by
    apply all_parts (by positivity)
    intro i
    apply ((hl i).lower _ hg _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_le_norm_add_norm_sub _ _).trans
      (add_le_add (part_norm _ _) (h.close g hg i x))
  unfold distortion
  rw [mul_add,← mul_assoc] at hv
  linarith [mul_le_mul_of_nonneg_right (absorb hN) (norm_nonneg x)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem delta_room {N : ℕ} (hN : Large N q C) {r : ℝ} (hr : 90 ≤ r) :
    4 * exp (-level q r) ≤ exp (-level q 89) := by
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [hN.step (show (89:ℝ)+1 ≤ r by linarith),hN.tall (show (1:ℝ) ≤ 89 by norm_num)]

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Stair.bound_diff (h : Stair t G B A (exp (-level q 140)))
    (hl : ∀ i, LocalBounds a G q (R i) (B i)) (hN : Large P.card q C)
    (ht : ∀ i, t i < Fintype.card γ)
    {g' : Motion} (hg : G g) (hg' : G g')
    (hd : ∀ i ∈ past t R (Fintype.card γ),
      ‖(a i).slope g-(a i).slope g'‖ ≤ exp (-level q 90)) (x : γ × β → ℝ) :
    ‖(A g-A g') x‖ ≤ exp (-level q 89)*‖x‖ := by
  apply all_parts (by positivity)
  intro i
  have hm := (hl i).close _ hg _ hg' (fun j hj => hd j (in_past.mpr ⟨i,ht i,hj⟩)) (part x i)
  have hb := hm.trans (mul_le_mul_of_nonneg_left (part_norm _ _) (by positivity))
  let y := matrix (B i g) (part x i)
  let z := matrix (B i g') (part x i)
  have he : part ((A g - A g') x) i =
      (part (A g x) i - y) - (part (A g' x) i - z) + (y - z) := by
    change part (A g x) i - part (A g' x) i = _
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le_of_le (h.close _ hg _ x) (h.close _ hg' _ x)) hb).trans
  linarith [mul_le_mul_of_nonneg_right (delta_room hN (show (90:ℝ) ≤ 140 by norm_num))
    (norm_nonneg x)]

end Layers
end Erdos89.Scale

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Scale
open Motion

variable {P S E U : Finset ℂ} {G : Motion → Prop} {q C T v : ℝ}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → Coordinate P} {I J : Finset ι} {f b : ι → ℂ}
    {g : Motion} {w : κ → ι → ℂ} {u c : κ → ℂ}
    {z : ℂ → κ → ℝ} {M : Motion → Module.End ℝ (κ → ℝ)}

namespace Layers

variable {γ β : Type*} [Fintype γ] [Fintype β]
    {t : γ → ℕ} {R : γ → Finset ι} {i : γ} {j : β} {m : ℕ}
    {W : γ → β → ι → ℂ} {B : γ → Motion → β → β → ℂ}
    {p D F L : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem size_of_inj (hd : Size q ι) (f : κ → ι) (hf : Function.Injective f) : Size q κ :=
  ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr (Fintype.card_le_of_injective f hf)).trans hd.le⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Size_level (hd : Size q ι) : (Fintype.card ι:ℝ) ≤ level q 1 := by
  rw [level,one_mul]
  exact hd.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem q_le_one (q : ℝ) : q/10000 ≤ level q 1 := by
  rw [level,one_mul]
  linarith [add_one_le_exp (q/10000)]

variable {N : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_room (hN : Large N q C) (hp : 250 ≤ p) (hβ : Size q β) :
    1 + Fintype.card β * exp (level q (p-10)) ≤ exp (level q p) := by
  unfold Size at hβ
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [hN.step (show p-10+1 ≤ p by linarith),q_le_one q,
    hN.level_mono (show 1 ≤ p-10 by linarith),hN.tall (le_refl 1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem layer_error (hN : Large N q C) (hp : 250 ≤ p) (hβ : Size q β)
    (hk : Size q (γ × β)) :
    Fintype.card (γ × β) *
      (exp (level q 17) * exp (level q (p-10)) +
        Fintype.card β * exp (level q (p-10)) * exp (level q (p-10))) ≤
      exp (level q p) * exp (-level q 140) := by
  unfold Size at hβ hk
  rw [← exp_add (level q p)]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  have hup {k : ℝ} (hk : k ≤ 140) := hN.level_mono (show k ≤ p-10 by linarith)
  split <;> linarith [hN.step (show p-10+1 ≤ p by linarith),q_le_one q,hup (le_refl 140),
    hup (show (1:ℝ) ≤ 140 by norm_num),hup (show (17:ℝ) ≤ 140 by norm_num),
    hN.tall (le_refl 1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem layer_total (hN : Large N q C) (hd : Size q γ) (p : ℝ) :
    exp (level q p)^Fintype.card γ * exp (level q (p-10)) ≤
      exp (level q (p+200) / level q 100) := by
  rw [← exp_nat_mul,← exp_add,exp_le_exp,show p+200 = p+100+100 by ring,
    level_add q (p+100),mul_div_cancel_right₀ _ (level_pos ..).ne']
  have hm := mul_le_mul_of_nonneg_right (Size_level hd) (level_pos q p).le
  rw [mul_comm (level q 1),← level_add] at hm
  linarith [hN.step (show p+1+1 ≤ p+100 by linarith),
    hN.level_mono (show p-10 ≤ p+1 by linarith),level_pos q (p+1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem make_chart [Nonempty γ] [Nonempty β] (hN : Large P.card q C)
    (hd : Size q ι) (hs : State a univ q S G v) (hp : 250 ≤ p) (hp' : p ≤ 2100)
    (ht : Function.Injective t) (ht' : ∀ i, t i < Fintype.card γ)
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hw : ∀ i, Layer a S G (past t R (t i)) (R i) (exp (level q (p-10))) (W i) (B i))
    (hl : ∀ i, LocalBounds a G q (R i) (B i)) :
    ∃ z M e, Chart (κ:=γ × β) a (past t R (Fintype.card γ)) z M e G q (level q (p+200)) S ∧
      Stair t G B M (exp (-level q 140)) := by
  obtain ⟨i⟩ := ‹Nonempty γ›
  obtain ⟨j⟩ := ‹Nonempty β›
  have hb : Size q β := by
    unfold Size
    rw [(hw i).card]
    exact hd.sub _
  have h : ListData a S G t R W B (exp (level q (p-10))) (exp (level q p)) :=
    ⟨ht,ht',hr,hw,one_le_exp (level_pos ..).le,large_room hN hp hb⟩
  have hk : Size q (γ × β) := by
    unfold Size
    rw [h.card]
    exact hd.sub _
  have hγ := size_of_inj hk (fun b : γ => (b,j)) (fun _ _ h => (Prod.mk.inj h).1)
  obtain ⟨A,ha,hst⟩ := h.action hs hN (exp_pos _).le (layer_error hN hp hb hk)
  obtain ⟨e,he⟩ := h.basis.encoding hs ha
  refine ⟨_,A,e,⟨he,hk,?_,hN.level_mono (by linarith),hN.level_mono (by linarith),
    h.basis.diameter (exp_pos _).le (fun k => (h.size k).trans (layer_total hN hγ _)),
    h.basis.thick (fun _ hf => h.bounded hf) hk hN,
    fun _ hg => hst.upper hl hg,fun _ hg => hst.bound_below hl hN hg,
    fun _ hg _ hg' hh => hst.bound_diff hl hN ht' hg hg' hh⟩,hst⟩
  rw [← card_pos,← h.card]
  exact Fintype.card_pos

end Layers
end Erdos89.Scale

end
end
