import Mathlib
-- SPDX-License-Identifier: Apache-2.0

section
/-! A finite contraction inequality for random signs. The index may depend on
all signs. Replacing each coordinate by an expansion can only increase the
maximum obtainable average. -/

namespace HeckeShadow.Balance

open Finset

noncomputable section

def ε (S : Finset ℕ) (i : ℕ) : ℝ := if i ∈ S then 1 else -1

def signed (J S : Finset ℕ) (v : ℕ → ℝ) : ℝ := ∑ i ∈ J, ε S i * v i

theorem signed_skip {J S : Finset ℕ} {i : ℕ} (hi : i ∉ J) (hS : S ∈ J.powerset)
    (v : ℕ → ℝ) : signed (insert i J) S v = signed J S v - v i := by
  have h : i ∉ S := fun ht => hi (mem_powerset.mp hS ht)
  rw [signed,sum_insert hi,ε,ite_eq_right h]
  unfold signed; ring

theorem signed_add {J : Finset ℕ} {i : ℕ} (hi : i ∉ J) (S : Finset ℕ)
    (v : ℕ → ℝ) : signed (insert i J) (insert i S) v = signed J S v + v i := by
  rw [signed,sum_insert hi,ε,ite_eq_left (mem_insert_self _ _),one_mul,add_comm]
  congr 1
  exact sum_congr rfl fun j hj => by
    have hn : j ≠ i := fun he => hi (he ▸ hj)
    simp [ε,hn]

theorem signed_sq (J : Finset ℕ) (v : ℕ → ℝ) :
    ∑ S ∈ J.powerset, signed J S v ^ 2 = J.powerset.card * ∑ j ∈ J, v j ^ 2 := by
  induction J using Finset.induction_on with
  | empty => simp [signed]
  | @insert i J hi ih =>
    have he : ((insert i J).powerset.card:ℝ) = 2*J.powerset.card := by
      rw [card_powerset,card_insert_of_notMem hi,card_powerset,pow_succ]
      push_cast
      ring
    rw [sum_powerset_insert hi,← sum_add_distrib,he,sum_insert hi]
    calc
      _ = ∑ S ∈ J.powerset, (2*signed J S v^2 + 2*v i^2) := by
        refine sum_congr rfl fun S hS => ?_
        rw [signed_skip hi hS,signed_add hi]
        ring
      _ = _ := by rw [sum_add_distrib,← mul_sum,ih,sum_const,nsmul_eq_mul]; ring

variable {α : Type*}

theorem swap (x y : α) {f g : α → ℝ} (h : |f x - f y| ≤ |g x - g y|) :
    ∃ u v : α, ∀ A : α → ℝ,
      A x - f x + (A y + f y) ≤ A u - g u + (A v + g v) := by
  rcases le_total (g x) (g y) with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
    exact ⟨x,y,fun A => by linarith [(abs_le.mp h).1]⟩
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
  exact ⟨y,x,fun A => by linarith [(abs_le.mp h).1]⟩

def score (J : Finset ℕ) (A : α → ℝ) (f : α → ℕ → ℝ) (z : Finset ℕ → α) :=
  ∑ S ∈ J.powerset, (A (z S) + signed J S (f (z S)))

theorem contract (J : Finset ℕ) (f g : α → ℕ → ℝ)
    (h : ∀ i ∈ J, ∀ x y, |f x i - f y i| ≤ |g x i - g y i|)
    (A : α → ℝ) (z : Finset ℕ → α) :
    ∃ w : Finset ℕ → α, score J A f z ≤ score J A g w := by
  classical
  induction J using Finset.induction_on generalizing A z with
  | empty => exact ⟨z,by simp [score,signed]⟩
  | @insert i J hi ih =>
    choose u v huv using fun S => swap (z S) (z (insert i S))
      (f := fun x => f x i) (g := fun x => g x i) (h i (mem_insert_self _ _) _ _)
    have h' := fun j (hj : j ∈ J) => h j (mem_insert_of_mem hj)
    obtain ⟨a,ha⟩ := ih h' (fun x => A x - g x i) u
    obtain ⟨b,hb⟩ := ih h' (fun x => A x + g x i) v
    let w := fun S : Finset ℕ => if i ∈ S then b (S.erase i) else a S
    refine ⟨w,?_⟩
    apply le_trans _ ((add_le_add ha hb).trans ?_)
    · unfold score
      rw [sum_powerset_insert hi,← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum fun S hS => ?_
      rw [signed_skip hi hS,signed_add hi]
      have ht := huv S (fun x => A x + signed J S (f x))
      linarith only [ht]
    unfold score
    rw [sum_powerset_insert hi,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun S hS => ?_
    have hn : i ∉ S := fun ht => hi (mem_powerset.mp hS ht)
    rw [signed_skip hi hS,signed_add hi]
    simp only [w,mem_insert_self,erase_insert hn,hn,↓reduceIte]
    exact le_of_eq (by ring)

end

end HeckeShadow.Balance
end

section
/-! Squared norm of the projection of a sign vector averaged over the cube. -/

namespace HeckeShadow.Balance

open Finset Module

noncomputable section

variable {J : Finset ℕ}

abbrev Vec (J : Finset ℕ) := EuclideanSpace ℝ J

def dot (J S : Finset ℕ) : Vec J →ₗ[ℝ] ℝ where
  toFun v := ∑ j : J, ε S j * v j
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' a x := by simp [mul_sum,mul_left_comm]

theorem dot_eq (S : Finset ℕ) (v : Vec J) (f : ℕ → ℝ) (h : ∀ j : J, v j = f j) :
    dot J S v = signed J S f := by
  rw [signed,← sum_finset_coe]
  exact sum_congr rfl fun j _ => by rw [h]

theorem dot_sq (v : Vec J) :
    ∑ S ∈ J.powerset, dot J S v ^ 2 = J.powerset.card * ‖v‖ ^ 2 := by
  let f := fun j => if h : j ∈ J then v ⟨j,h⟩ else 0
  have hv (j : J) : v j = f j := by simp [f,j.property]
  simp_rw [fun S => dot_eq S v f hv]
  rw [signed_sq,EuclideanSpace.real_norm_sq_eq,← sum_finset_coe]
  exact congrArg ((J.powerset.card:ℝ) * ·) (sum_congr rfl fun j _ => by rw [hv])

def energy (W : Submodule ℝ (Vec J)) (S : Finset ℕ) : ℝ :=
  ∑ i, (dot J S ((stdOrthonormalBasis ℝ W i : W) : Vec J)) ^ 2

theorem total_energy (W : Submodule ℝ (Vec J)) :
    ∑ S ∈ J.powerset, energy W S = J.powerset.card * (finrank ℝ W:ℝ) := by
  unfold energy
  rw [sum_comm]
  simp_rw [dot_sq]
  have hn (i : Fin (finrank ℝ W)) :
      ‖((stdOrthonormalBasis ℝ W i : W) : Vec J)‖ = 1 :=
    (stdOrthonormalBasis ℝ W).orthonormal.norm_eq_one i
  simp [hn,mul_comm]

theorem energy_sq (W : Submodule ℝ (Vec J)) (S : Finset ℕ) (z : W) :
    (dot J S z)^2 ≤ ‖z‖^2 * energy W S := by
  let b := stdOrthonormalBasis ℝ W
  let f := (dot J S).comp W.subtype
  have h : f z = ∑ i, (b.repr z) i * f (b i) := by
    calc
      _ = f (∑ i, (b.repr z) i • b i) := by rw [b.sum_repr]
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]
  change (f z)^2 ≤ _
  rw [h]
  have he : (∑ i, (b.repr z) i ^ 2) = ‖z‖ ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq,LinearIsometryEquiv.norm_map]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun i => (b.repr z) i) (fun i => f (b i))).trans_eq
    (by rw [he]; rfl)

theorem mean_bound {K : ℝ} (hK : 0 < K) (W : Submodule ℝ (Vec J))
    (hr : 64 * (finrank ℝ W:ℝ) ≤ K)
    (z : Finset ℕ → W) (hz : ∀ S, K * ‖z S‖ ^ 2 ≤ 1) :
    (∑ S ∈ J.powerset, dot J S (z S)) ≤ J.powerset.card / (8:ℝ) := by
  have ht (S : Finset ℕ) :
      16*K*dot J S (z S) ≤ 64*energy W S + K := by
    have he : 0 ≤ energy W S := by unfold energy; positivity
    have hb := mul_le_mul_of_nonneg_left (energy_sq W S (z S)) hK.le
    have hs := mul_le_mul_of_nonneg_right (hz S) he
    linarith only [hb,hs,mul_nonneg hK.le (sq_nonneg (8*dot J S (z S)-1))]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 16*K)
  rw [mul_sum]
  refine (sum_le_sum (s := J.powerset) (fun S _ => ht S)).trans ?_
  rw [sum_add_distrib,← mul_sum,total_energy,sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg J.powerset.card)]

end

end HeckeShadow.Balance
end

section
namespace HeckeShadow.Balance

open Module Finset

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {J : Finset ℕ} {K : ℝ}

def sample (J : Finset ℕ) (v : ℕ → V) : Dual ℝ V →ₗ[ℝ] Vec J where
  toFun f := WithLp.toLp 2 (fun i : J => f (v i))
  map_add' a b := by ext; simp
  map_smul' a b := by ext; simp

theorem linear_mean (hK : 0 < K) (hr : 64 * (finrank ℝ V:ℝ) ≤ K) (v : ℕ → V)
    (f : Finset ℕ → Dual ℝ V) (h : ∀ S, K * ∑ i ∈ J, f S (v i)^2 ≤ 1) :
    (∑ S ∈ J.powerset, signed J S (fun i => f S (v i))) ≤ J.powerset.card/(8:ℝ) := by
  let T := sample J v
  have hu : finrank ℝ T.range ≤ finrank ℝ V :=
    T.finrank_range_le.trans_eq Subspace.dual_finrank_eq
  have hw : 64*(finrank ℝ T.range:ℝ) ≤ K :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by norm_num : (0:ℝ) ≤ 64)).trans hr
  have hf (S) : K * ‖T.rangeRestrict (f S)‖ ^ 2 ≤ 1 := by
    change K * ‖T (f S)‖^2 ≤ 1
    rw [EuclideanSpace.real_norm_sq_eq]
    have hu := h S
    rw [← sum_finset_coe] at hu
    exact hu
  have he (S) : dot J S (T.rangeRestrict (f S)) = signed J S (fun i => f S (v i)) :=
    dot_eq S _ _ (fun _ => rfl)
  simpa only [he] using mean_bound hK T.range hw (fun S => T.rangeRestrict (f S)) hf

variable {α : Type*}

theorem contracted_mean (hK : 0 < K) (hr : 64 * (finrank ℝ V:ℝ) ≤ K)
    (v : ℕ → V) (f : α → Dual ℝ V)
    (h : ∀ u, K * ∑ i ∈ J, f u (v i)^2 ≤ 1)
    (G : ℝ → ℝ) (hG : ∀ a b, |G a - G b| ≤ |a - b|) (z : Finset ℕ → α) :
    (∑ S ∈ J.powerset, signed J S (fun i => G (f (z S) (v i)))) ≤
      J.powerset.card / (8:ℝ) := by
  obtain ⟨w,hw⟩ := contract J (fun u i => G (f u (v i))) (fun u i => f u (v i))
    (fun _ _ _ _ => hG _ _) (fun _ => 0) z
  simp only [score,zero_add] at hw
  exact hw.trans (linear_mean hK hr v (fun S => f (w S)) fun S => h _)

theorem sign_choice (hK : 0 < K) (hr : 64 * (finrank ℝ V:ℝ) ≤ K)
    (v w : ℕ → V) (f : α → Dual ℝ V)
    (hv : ∀ u, K * ∑ i ∈ J, f u (v i)^2 ≤ 1)
    (hw : ∀ u, K * ∑ i ∈ J, f u (w i)^2 ≤ 1) :
    ∃ S : Finset ℕ, ∀ u,
      signed J S (fun i => max (f u (v i)) 0) +
      signed J S (fun i => -max (f u (w i)) 0) ≤ 1/4 := by
  by_contra! he
  choose z hz using he
  have ha := contracted_mean hK hr v f hv (fun x => max x 0)
    (fun x y => abs_max_sub_max_le_abs x y 0) z
  have hb := contracted_mean hK hr w f hw (fun x => -max x 0)
    (fun x y => by
      rw [neg_sub_neg]
      exact (abs_max_sub_max_le_abs y x 0).trans_eq (abs_sub_comm y x)) z
  have ht := sum_lt_sum_of_nonempty (powerset_nonempty J) fun S _ => hz S
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at ht
  linarith only [ha,hb,ht]

end

end HeckeShadow.Balance
end

section
/-!
Finite-dimensional bounded representations. We use the determinant in
the actual span, including the zero-dimensional case. This makes the
argument work even with repeated observations or zero coefficients.
-/

namespace HeckeShadow

open Module Finset

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Bounded generators for the observed vectors, selected from the data. -/
theorem bounded_basis [FiniteDimensional ℝ V] (P : Finset ℕ) (v : ℕ → V) :
    ∃ T ⊆ P, T.card ≤ finrank ℝ V ∧
      ∀ i ∈ P, ∃ c : ℕ → ℝ, (∀ p ∈ T, |c p| ≤ 1) ∧ (∑ p ∈ T, c p • v p) = v i := by
  classical
  let w : P → V := fun i => v i
  obtain ⟨ι, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ w
  let := Fintype.ofInjective a ha
  let W := Submodule.span ℝ (Set.range (w ∘ a))
  let e : Basis ι ℝ W := Basis.span hli
  let u : P → W := fun p => ⟨w p, by
    unfold W
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self _)⟩
  have heu : u ∘ a = ⇑e := by
    funext i
    apply Subtype.ext
    rw [show e i = _ from Basis.span_apply hli i]
    rfl
  obtain ⟨f, _, hmax⟩ := exists_max_image (univ : Finset (ι → P))
    (fun g => |e.det (u ∘ g)|) ⟨a, mem_univ _⟩
  have hpos : 0 < |e.det (u ∘ f)| := by
    have h := hmax a (mem_univ _)
    rw [heu, e.det_self, abs_one] at h
    exact zero_lt_one.trans_le h
  obtain ⟨hlin,hfull⟩ := (e.is_basis_iff_det (v := u ∘ f)).mpr
    (isUnit_iff_ne_zero.mpr (abs_pos.mp hpos))
  let b := Basis.mk hlin hfull.ge
  have bound (p : P) (j : ι) : |b.repr (u p) j| ≤ 1 := by
    have h := hmax (Function.update f j p) (mem_univ _)
    rw [Function.comp_update] at h
    have hid : e.det (u ∘ f) * b.repr (u p) j =
        e.det (Function.update (u ∘ f) j (u p)) := by
      have h' := DFunLike.congr_fun
        (e.det_smul_mk_coord_eq_det_update hlin hfull.ge j) (u p)
      rw [LinearMap.smul_apply, smul_eq_mul, Basis.coord_apply,
        MultilinearMap.toLinearMap_apply] at h'
      exact h'
    apply le_of_mul_le_mul_left _ hpos
    rw [← abs_mul, hid, mul_one]
    exact h
  let g : ι → ℕ := fun j => f j
  have hg : Function.Injective g := by
    intro i j h
    apply hlin.injective
    exact congrArg u (Subtype.ext h)
  refine ⟨univ.image g, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact (f j).property
  · exact card_image_le.trans hli.fintype_card_le_finrank
  intro i hi
  let p : P := ⟨i,hi⟩
  let c : ι → ℝ := fun j => b.repr (u p) j
  refine ⟨Function.extend g c 0, ?_, ?_⟩
  · intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    rw [hg.extend_apply]
    exact bound p k
  rw [sum_image hg.injOn]
  have h := congrArg W.subtype (b.sum_repr (u p))
  rw [map_sum] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun j _ => ?_
  rw [hg.extend_apply, map_smul]
  rw [show b j = u (f j) by simp only [b, Basis.coe_mk, Function.comp_apply]]
  rfl

/-- Each outside vector can be represented by the selected vectors
with coefficients of absolute value at most 1/K, after division by K. -/
def Covers (v : ℕ → V) (P T : Finset ℕ) (K : ℕ) : Prop :=
  ∀ i ∈ P \ T, ∃ c : ℕ → ℝ, (∀ p ∈ T, |c p| ≤ 1) ∧
    (∑ p ∈ T, c p • v p) = (K:ℝ) • v i

theorem many_bases [FiniteDimensional ℝ V] (P : Finset ℕ) (v : ℕ → V) (K : ℕ) :
    ∃ T ⊆ P, T.card ≤ K * finrank ℝ V ∧ Covers v P T K := by
  induction K generalizing P with
  | zero =>
    refine ⟨∅,empty_subset _, by simp, fun i _ => ⟨fun _ => 0, by simp⟩⟩
  | succ K ih =>
    obtain ⟨T,hT,ht,hb⟩ := bounded_basis P v
    obtain ⟨R,hR,hr,hc⟩ := ih (P \ T)
    have hr' (p : ℕ) (hp : p ∈ R) := mem_sdiff.mp (hR hp)
    have hd : Disjoint T R := disjoint_left.mpr (fun _ hm hn => (hr' _ hn).2 hm)
    refine ⟨T ∪ R, union_subset hT (hR.trans sdiff_subset), ?_, ?_⟩
    · rw [card_union_of_disjoint hd, Nat.succ_mul]
      omega
    intro i hi
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hi
    rw [mem_union, not_or] at hn
    obtain ⟨c,hc₁,hc₂⟩ := hb i hp
    obtain ⟨d,hd₁,hd₂⟩ := hc i (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hp,hn.1⟩, hn.2⟩)
    let e := fun i => if i ∈ T then c i else d i
    have he₁ (p) (h : p ∈ T) : e p = c p := ite_eq_left h
    have he₂ (p) (h : p ∈ R) : e p = d p := ite_eq_right (hr' p h).2
    refine ⟨e, ?_, ?_⟩
    · intro p h
      rcases mem_union.mp h with h | h
      · rw [he₁ p h]; exact hc₁ p h
      rw [he₂ p h]; exact hd₁ p h
    rw [sum_union hd]
    have h₁ : (∑ p ∈ T, e p • v p) = v i :=
      Eq.trans (sum_congr rfl fun p h => by rw [he₁ p h]) hc₂
    have h₂ : (∑ p ∈ R, e p • v p) = (K:ℝ) • v i :=
      Eq.trans (sum_congr rfl fun p h => by rw [he₂ p h]) hd₂
    rw [h₁, h₂, Nat.cast_succ, add_smul, one_smul, add_comm]

end

end HeckeShadow
end

section
namespace HeckeShadow

open Module Finset

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def moment (P : Finset ℕ) (v : ℕ → V) (w : ℕ → ℝ) := ∑ i ∈ P, w i • v i

theorem moment_sum {P : Finset ℕ} {v : ℕ → V} (a b : ℕ → ℝ) :
    moment P v (fun i => a i + b i) = moment P v a + moment P v b := by
  simp only [moment, add_smul, sum_add_distrib]

theorem moment_diff {P : Finset ℕ} {v : ℕ → V} (a b : ℕ → ℝ) :
    moment P v (fun i => a i - b i) = moment P v a - moment P v b := by
  simp only [moment, sub_smul, sum_sub_distrib]

theorem moment_support {P T : Finset ℕ} {v : ℕ → V} {a : ℕ → ℝ}
    (h : T ⊆ P) (hz : ∀ i ∈ P, i ∉ T → a i = 0) :
    moment P v a = moment T v a := by
  symm
  exact sum_subset h (fun i hi hn => by rw [hz i hi hn, zero_smul])

/-- Transfer any combination of small total mass onto the selected generators. -/
theorem Covers.transfer {P T D : Finset ℕ} {v : ℕ → V} {K : ℕ} {δ : ℝ} {a : ℕ → ℝ}
    (hc : Covers v P T K) (hK : 0 < K) (hδ : 0 ≤ δ) (hD : D ⊆ P \ T)
    (ha : ∑ i ∈ D, |a i| ≤ (K:ℝ) * δ) :
    ∃ b : ℕ → ℝ, (∀ p, |b p| ≤ δ) ∧ (∀ p, p ∉ T → b p = 0) ∧
      moment T v b = moment D v a := by
  have hh (i) (hi : i ∈ D) := hc i (hD hi)
  choose! c hb he using hh
  let d (p : ℕ) := ∑ i ∈ D, a i * c i p
  let b (p : ℕ) := if p ∈ T then d p / (K:ℝ) else 0
  have hkp : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨b, ?_, fun p hp => ite_eq_right hp, ?_⟩
  · intro p
    unfold b
    split_ifs with hp
    · rw [abs_div, abs_of_pos hkp, div_le_iff₀ hkp, mul_comm δ]
      refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum ?_) ha)
      intro i hi
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb i hi p hp)
    exact (abs_zero.le.trans hδ)
  have heq : (K:ℝ) • moment T v b = (K:ℝ) • moment D v a := by
    unfold moment
    rw [smul_sum, smul_sum]
    calc
      _ = ∑ p ∈ T, ∑ i ∈ D, (a i * c i p) • v p := by
        refine sum_congr rfl fun p hp => ?_
        rw [smul_smul, show b p = d p / K by exact ite_eq_left hp,
          mul_div_cancel₀ _ hkp.ne', ← Finset.sum_smul]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i hi => ?_
        simp only [mul_smul, ← smul_sum, he i hi]
        exact smul_comm _ _ _
  exact (smul_right_injective V hkp.ne') heq

end

end HeckeShadow
end

section
/-! A sample is influential if one test puts more than 1/K of its total
absolute mass at that point. -/

namespace HeckeShadow.Balance

open Finset Module

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def mass (P : Finset ℕ) (v : ℕ → V) (f : Dual ℝ V) : ℝ :=
  ∑ i ∈ P, |f (v i)|

open scoped Classical in
def influential (P : Finset ℕ) (v : ℕ → V) (K : ℕ) :=
  P.filter fun i => ∃ f : Dual ℝ V, mass P v f < K * |f (v i)|

variable {P S : Finset ℕ} {v : ℕ → V} {K L i : ℕ}

theorem mem_influential :
    i ∈ influential P v K ↔ i ∈ P ∧ ∃ f : Dual ℝ V, mass P v f < K * |f (v i)| := by
  classical
  exact mem_filter

theorem inf_sub : influential P v K ⊆ P := fun _ h => (mem_influential.mp h).1

theorem mass_le (hs : S ⊆ P) (v : ℕ → V) (f : Dual ℝ V) : mass S v f ≤ mass P v f :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _

theorem inf_mono (hi : i ∈ influential P v K) (hs : S ⊆ P) (hj : i ∈ S) :
    i ∈ influential S v K := by
  obtain ⟨_,f,hf⟩ := mem_influential.mp hi
  exact mem_influential.mpr ⟨hj,f,(mass_le hs v f).trans_lt hf⟩

theorem inf_grow (h : K ≤ L) : influential P v K ⊆ influential P v L := by
  intro i hi
  obtain ⟨hi,f,hf⟩ := mem_influential.mp hi
  exact mem_influential.mpr ⟨hi,f,hf.trans_le (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) (abs_nonneg _))⟩

theorem inf_bound (hi : i ∈ P) (h : i ∉ influential P v K) (f : Dual ℝ V) :
    K*|f (v i)| ≤ mass P v f :=
  le_of_not_gt fun he => h (mem_influential.mpr ⟨hi,f,he⟩)

theorem inf_covered (hs : S ⊆ P) (hc : Covers v P S K) : influential P v K ⊆ S := by
  intro i hi
  obtain ⟨hi,f,hf⟩ := mem_influential.mp hi
  by_contra h
  obtain ⟨c,hc,he⟩ := hc i (mem_sdiff.mpr ⟨hi,h⟩)
  apply hf.not_ge
  calc
    _ = |f ((K:ℝ) • v i)| := by rw [map_smul,smul_eq_mul,abs_mul,Nat.abs_cast]
    _ = |∑ j ∈ S, c j * f (v j)| := by rw [← he,map_sum]; simp
    _ ≤ mass S v f := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hc j hj))
    _ ≤ _ := mass_le hs v f

theorem inf_card [FiniteDimensional ℝ V] (P : Finset ℕ) (v : ℕ → V) (K : ℕ) :
    (influential P v K).card ≤ K * finrank ℝ V := by
  obtain ⟨S,hs,ht,hc⟩ := many_bases P v K
  exact (card_le_card (inf_covered hs hc)).trans ht

theorem low_sq (hs : S ⊆ P) (hl : ∀ i ∈ S, i ∉ influential P v K)
    {f : Dual ℝ V} (hf : mass P v f = 1) :
    K * ∑ i ∈ S, f (v i)^2 ≤ (1:ℝ) := by
  apply le_trans _ ((mass_le hs v f).trans_eq hf)
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    have h := (inf_bound (hs hi) (hl i hi) f).trans_eq hf
    rw [← sq_abs, sq,← mul_assoc]
    exact mul_le_of_le_one_left (abs_nonneg _) h

theorem low_total (hs : S ⊆ P) (hl : ∀ i ∈ S, i ∉ influential P v K)
    {f : Dual ℝ V} (hf : mass P v f = 1) :
    K * mass S v f ≤ S.card := by
  rw [mass,mul_sum]
  simpa using (sum_le_sum (s := S) fun i hi => (inf_bound (hs hi) (hl i hi) f).trans_eq hf)

end

end HeckeShadow.Balance
end

section
namespace HeckeShadow.Balance

open Module Finset

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {P F : Finset ℕ} {n K : ℕ} {v : ℕ → V}

def lowerData (n : ℕ) (F : Finset ℕ) (v : ℕ → V) (j : ℕ) :=
  if j ∈ F ∧ j < n-j then v j else 0

def upperData (n : ℕ) (F : Finset ℕ) (v : ℕ → V) (j : ℕ) :=
  if n-j ∈ F ∧ j < n-j then v (n-j) else 0

def pick (n : ℕ) (S : Finset ℕ) (i : ℕ) :=
  if i < n-i then ε S i else -ε S (n-i)

theorem pick_opp {i : ℕ} (hi : i ≤ n) (hne : i ≠ n-i) (S : Finset ℕ) :
    pick n S (n-i) = -pick n S i := by
  unfold pick
  rw [Nat.sub_sub_self hi]
  split_ifs <;> first | omega | simp

omit [Module ℝ V] in
theorem on_edges (hp : ∀ i ∈ F, i ≤ n) (hne : ∀ i ∈ F, i ≠ n-i) (v : ℕ → V)
    (l r : ℕ → V → ℝ) (hl : ∀ i, l i 0 = 0) (hr : ∀ i, r i 0 = 0) :
    (∑ i ∈ range (n+1), l i (lowerData n F v i)) +
    (∑ i ∈ range (n+1), r i (upperData n F v i)) =
    ∑ i ∈ F, (if i < n-i then l i (v i) else r (n-i) (v i)) := by
  have hs : F ⊆ range (n+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (hp i hi))
  rw [← sum_range_reflect (fun i => r i (upperData n F v i)),Nat.add_sub_cancel,
    ← sum_add_distrib]
  have hz (i) (hi : i ∈ range (n+1)) (hi' : i ∉ F) :
      l i (lowerData n F v i) + r (n-i) (upperData n F v (n-i)) = 0 := by
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    simp [lowerData,upperData,hi',Nat.sub_sub_self h,hl,hr]
  rw [← sum_subset hs hz]
  refine sum_congr rfl fun i hi => ?_
  simp only [lowerData,upperData,Nat.sub_sub_self (hp i hi),hi,true_and]
  rcases lt_or_gt_of_ne (hne i hi) with h|h
  · simp [h,h.not_gt,hr]
  simp [h,h.not_gt,hl]

theorem edges_sq (hp : ∀ i ∈ F, i ≤ n) (hne : ∀ i ∈ F, i ≠ n-i)
    (hs : F ⊆ P) (hl : ∀ i ∈ F, i ∉ influential P v K)
    {f : Dual ℝ V} (hf : mass P v f = 1) :
    (K * ∑ j ∈ range (n+1), f (lowerData n F v j)^2 ≤ (1:ℝ)) ∧
    (K * ∑ j ∈ range (n+1), f (upperData n F v j)^2 ≤ (1:ℝ)) := by
  have he := on_edges hp hne v (fun _ z => f z^2) (fun _ z => f z^2)
    (fun _ => by simp) (fun _ => by simp)
  simp only [ite_self] at he
  have hb := low_sq hs hl hf
  rw [← he,mul_add] at hb
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans hb,
    (le_add_of_nonneg_left (by positivity)).trans hb⟩

theorem signed_edges (hp : ∀ i ∈ F, i ≤ n) (hne : ∀ i ∈ F, i ≠ n-i)
    (S : Finset ℕ) (v : ℕ → V) (f : Dual ℝ V) :
    signed (range (n+1)) S (fun i => max (f (lowerData n F v i)) 0) +
    signed (range (n+1)) S (fun i => -max (f (upperData n F v i)) 0) =
      ∑ i ∈ F, pick n S i * max (f (v i)) 0 := by
  unfold signed
  rw [on_edges hp hne v (fun i z => ε S i * max (f z) 0) (fun i z => ε S i * -max (f z) 0)
    (fun _ => by simp) (fun _ => by simp)]
  exact sum_congr rfl fun i _ => by rw [pick,ite_mul,neg_mul,mul_neg]

theorem select [FiniteDimensional ℝ V] (hK : 0 < K) (hr : 64 * finrank ℝ V ≤ K)
    (hp : ∀ i ∈ F, i ≤ n) (hne : ∀ i ∈ F, i ≠ n-i)
    (hs : F ⊆ P) (hl : ∀ i ∈ F, i ∉ influential P v K) :
    ∃ S : Finset ℕ, ∀ f : Dual ℝ V, mass P v f = 1 →
      ∑ i ∈ F, pick n S i * max (f (v i)) 0 ≤ 1/4 := by
  let X := {f : Dual ℝ V // mass P v f = 1}
  obtain ⟨S,hS⟩ := sign_choice (J := range (n+1)) (Nat.cast_pos.mpr hK)
    (V := V) (by exact_mod_cast hr) (lowerData n F v) (upperData n F v) (fun f : X => f.val)
    (fun f => (edges_sq hp hne hs hl f.2).1) (fun f => (edges_sq hp hne hs hl f.2).2)
  refine ⟨S,fun f hf => ?_⟩
  rw [← signed_edges hp hne]
  exact hS ⟨f,hf⟩

end

end HeckeShadow.Balance
end
