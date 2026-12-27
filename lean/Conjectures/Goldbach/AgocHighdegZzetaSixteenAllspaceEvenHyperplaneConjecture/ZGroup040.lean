import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup022
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup039

-- SPDX-License-Identifier: Apache-2.0

section
-- RareCount
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

/- The product-of-ideals argument follows mask_ideal_count in
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture/Bound.lean,
   community proof at d6fe13e96, Apache-2.0. -/
open Sieve CMGold
variable {A J : Row} {n H B D N k M s q : ℕ} [Fintype (Γ n)]
  {L ε m R : ℝ} {g : Row → ℝ}
  {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Matrix E E ℂ} {Q : Matrix V V ℂ} {u r δ t : ℝ} {d : V × E → O}
variable {A' : Row} {a : Row → ℝ} {c : O} {j : ℕ}
variable {Y : ℕ} {v : O}

lemma coprime {p q : Ideal O} (hp : Prime p) (hq : Prime q) (he : p ≠ q) : IsCoprime p q := by
  let _ := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  let _ := (Ideal.isPrime_of_prime hq).isMaximal hq.ne_zero
  exact Ideal.isCoprime_of_isMaximal he

lemma divides_norm (hp : ∀ p ∈ A, Prime p) (hv : ∀ p ∈ A, v ∈ p) :
    normD A ∣ nrm v := by
  have hm : v ∈ ∏ p ∈ A, p := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun p hp' q hq => coprime (hp p hp') (hp q hq))]
    exact Ideal.mem_iInf.mpr fun p => Ideal.mem_iInf.mpr (hv p)
  rw [normD,← map_prod]
  exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem hm))

lemma power_bound (hp : ∀ p ∈ A, Prime p) (hy : ∀ p ∈ A, Y ≤ Ideal.absNorm p) (hv : v ≠ 0) :
    Y^(divisors A v).card ≤ nrm v := by
  have hd := divides_norm (A:=divisors A v) (fun _ h => hp _ (mem_filter.mp h).1)
    (v:=v) (fun _ h => (mem_filter.mp h).2)
  refine le_trans ?_ (Nat.le_of_dvd (Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hv)) hd)
  rw [normD,← prod_const]
  exact prod_le_prod fun p h => hy p (mem_filter.mp h).1

lemma few_of_norm (hp : ∀ p ∈ A, Prime p) (hy : ∀ p ∈ A, Y ≤ Ideal.absNorm p)
    (hY : 1 < Y) (hv : ∀ x : Γ n, lift x + c ≠ 0)
    (hh : ∀ x : Γ n, nrm (lift x+c) ≤ Y^j) : Few A n c j :=
  fun x => (Nat.pow_le_pow_iff_right hY).mp ((power_bound hp hy (hv x)).trans (hh x))

def collisions (A : Row) (d : V × E → O) : Row :=
  univ.biUnion fun x => univ.biUnion fun y =>
    if x = y then ∅ else divisors A (d y - d x)

def screened (A : Row) (d : V × E → O) := A \ collisions A d

lemma screened_sub (A : Row) (d : V × E → O) : screened A d ⊆ A := sdiff_subset

lemma screened_clear (hp : ∀ p ∈ A, Prime p) (d : V × E → O) : Clear (screened A d) d := by
  intro p h x y he
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  by_contra he'
  apply h₂
  refine mem_biUnion.mpr ⟨x,mem_univ _,mem_biUnion.mpr ⟨y,mem_univ _,?_⟩⟩
  rw [ite_eq_right he']
  refine mem_filter.mpr ⟨h₁,?_⟩
  change resMap p (-d x) = resMap p (-d y) at he
  rw [resMap_eq (hp p h₁),neg_sub_neg] at he
  exact he

lemma screened_cost (hp : ∀ p ∈ A, Prime p) (hi : Function.Injective d)
    (hd : ∀ x y, nrm (d y - d x) ≤ 2^j) :
    (A \ screened A d).card ≤ (Fintype.card (V × E))^2 * j := by
  have hs : A \ screened A d ⊆ collisions A d := by
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    exact of_not_not (fun he => h₂ (mem_sdiff.mpr ⟨h₁,he⟩))
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  rw [sq,mul_assoc,← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => ?_
  split
  · simp
  rename_i h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((power_bound hp (fun p h => two_le_absNorm_of_prime (hp p h))
      (sub_ne_zero.mpr (hi.ne (Ne.symm h)))).trans (hd x y))

end
end Sixteen.Front.Project

end

section
-- Pruned
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open Sieve CMGold
variable {A J : Row} {n H B D N k M s q : ℕ} [Fintype (Γ n)]
  {L ε m R : ℝ} {g : Row → ℝ}
  {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Matrix E E ℂ} {Q : Matrix V V ℂ} {u r δ t : ℝ} {d : V × E → O}
variable {α : V → O} {β : E → O} {c : O} {W : ℕ}
  {D' C Z η R₁ R₂ : ℝ} {f h : Γ n → ℂ}
variable {a : Row → ℝ} {A' : Row} {j l : ℕ}

lemma Regime.subset (hr : Regime n A J D N k H B M L ε m)
    (hb : A' ⊆ A) : Regime n A' J D N k H B M L ε m :=
  ⟨hr.large.subset hb,hr.small,hr.apart.mono_left hb,hr.top,fun p h => hr.floor p (hb h),
    hr.positive,hr.age,hr.error,hr.half,hr.budget,hr.height,hr.slack⟩

def discarded (V E : Type) [Fintype V] [Fintype E] (l : ℕ) (m : ℝ) :=
  48*(Fintype.card (V × E):ℝ)^2*l*m

def fracError (V E : Type) [Fintype V] [Fintype E] (n W : ℕ)
    (r L : ℝ) (s k q : ℕ) (ε m t : ℝ) (l : ℕ) :=
  64*W/n + ratio (Fintype.card V) (Fintype.card E) r L s k q ε m t + discarded V E l m

theorem Regime.pruned [Nonempty V] [Nonempty E]
    (hr : Regime n A J D (2*(s+1)) k H B M L ε m)
    (hq : 1 ≤ q) (hd : Function.Injective (offsets α β c))
    (hx : ∀ x y, nrm (offsets α β c y - offsets α β c x) ≤ 2^l)
    (hc' : Band A D (L^32) a) (hg : Centered A D L (blend A a ram))
    (hp : Compression P u) (hh : Compression Q r)
    (hδ : 0 ≤ δ) (ht : 0 < t) (hc : (Fintype.card E:ℝ)*t + u*L^67 ≤ δ^2)
    (hw : ∀ v i, CMGold.ht (α v+β i) ≤ W)
    (hsize : ∀ p ∈ A, Ideal.absNorm p < H^8) (hj : Few A n c j)
    (hf : Bounded f Z) (hh' : Bounded h Z)
    (hC : 0 ≤ C) (hD : 0 < D') (hR : (L^64 * 17^j)^2 ≤ C*D')
    (hf' : Captured P (onGrid n β) f η R₁) (h₁ : Captured Q (onGrid n α) h η R₂) :
    ‖form (tiled A J (blend A a ram) c) f h‖ ≤
      (δ/2+D'+C*η)*(sqVol f+sqVol h)+C*(R₁+R₂) +
      Fintype.card (Γ n) * fracError V E n W r L s k q ε m t l * (Z^2 * (L^64 * 17^j)) := by
  let b := offsets α β c
  have hs := screened_sub A b
  have hq' := hr.subset hs
  have hg' := hg.subset hr.large hc' hs
  have h₂ := (hr.rare hsize c).form_bound hr.large hj hr.floor hc' hs J hf hh'
  have h₃ := hq'.control hq (screened_clear hr.large.prime b) hg' hp hh hδ ht hc hw
    ((hj.subset hs).bound hg' J) hf hh' hC hD hR hf' h₁
  have h₄ : 48 * (↑(A \ screened A b).card:ℝ) * m ≤ discarded V E l m := by
    rw [discarded,mul_assoc 48 _ (l:ℝ)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hr.age
    exact_mod_cast screened_cost hr.large.prime hd hx
  refine h₂.trans ((add_le_add_left h₃ _).trans ?_)
  refine (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄
      (Nat.cast_nonneg (Fintype.card (Γ n)))) (by positivity : 0 ≤ L^64 * 17^j)) (sq_nonneg Z)) _).trans_eq ?_
  unfold fracError
  ring

end
end Sixteen.Front.Project

end

section
-- EmbeddingSize
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open CMGold NumberField
variable {u v : Oˣ} {x y z c : O} {R B D : ℝ} {n k : ℕ} [Fintype (Γ n)] [Fintype (Γ k)]

def chosen : InfinitePlace K :=
  InfinitePlace.mk (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom

lemma chosen_norm (x : O) : ‖emb x chosen‖ = ‖embedO x‖ := by
  rw [emb,InfinitePlace.norm_embedding_eq]
  rfl

lemma embedO_bound (hx : ht x ≤ B) (hb : geoConst K * B ≤ R) :
    ‖embedO x‖ ≤ R := by
  rw [← chosen_norm]
  exact (norm_emb_apply_le x _).trans
    ((mul_le_mul_of_nonneg_left hx (geoConst_pos K).le).trans hb)

lemma embedO_min (hx : ht x ≤ B) (hb : geoConst K * B ≤ R)
    (hr : 1 ≤ R) (he : x ≠ 0) : 1 ≤ ‖embedO x‖ * R^8 := by
  have hh : 0 < R := zero_lt_one.trans_le hr
  have hs (v : InfinitePlace K) : ‖emb x v‖ ≤ R :=
    (norm_emb_apply_le x _).trans
      ((mul_le_mul_of_nonneg_left hx (geoConst_pos K).le).trans hb)
  rw [← chosen_norm]
  rcases le_total 1 ‖emb x chosen‖ with h|h
  · exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ hr)
  have ht : 1 ≤ (nrm x:ℝ) := Nat.one_le_cast.mpr
    (Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr he))
  refine ht.trans ?_
  rw [← prod_norm_emb,← mul_prod_erase _ _ (mem_univ chosen)]
  apply mul_le_mul _ _ (prod_nonneg fun _ _ => by positivity) (norm_nonneg _)
  · exact pow_le_of_le_one (norm_nonneg _) h InfinitePlace.mult_ne_zero
  have hd : (8:ℕ) = ∑ v : InfinitePlace K, v.mult :=
    cone_degree.symm.trans InfinitePlace.sum_mult_eq.symm
  rw [hd,← prod_pow_eq_pow_sum]
  exact (prod_le_prod₀ (fun _ _ => by positivity)
    (fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hs v) v.mult)).trans
    (prod_le_prod_of_subset_of_one_le₀ (erase_subset _ _)
      (fun _ _ => by positivity) (fun _ _ _ => one_le_pow₀ hr))

lemma unequal_scale (hx : ht x ≤ B) (hy : ht y ≤ B) (hb : geoConst K * B ≤ R)
    (hr : 1 ≤ R) (he : x ≠ 0) (heq : (u:O)*x = (v:O)*y) :
    ‖embedO (u:O)‖ ≤ ‖embedO (v:O)‖ * R^9 := by
  have hh : 0 < R := zero_lt_one.trans_le hr
  have hu := le_mul_of_one_le_right (norm_nonneg (embedO (u:O))) (embedO_min hx hb hr he)
  rw [← mul_assoc,← norm_mul,← map_mul,heq,map_mul,norm_mul] at hu
  refine hu.trans ?_
  rw [mul_assoc,pow_succ' R 8]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (embedO_bound hy hb) (by positivity)) (norm_nonneg _)

end
end Sixteen.Front.Project

end

section
-- FarAxes
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open CMGold NumberField
variable {u v : Oˣ} {x y z c : O} {R B D : ℝ} {n k : ℕ} [Fintype (Γ n)] [Fintype (Γ k)]

lemma unit_log_bound (hx : ht x ≤ B) (hy : ht y ≤ B) (hb : geoConst K * B ≤ R)
    (hr : 1 ≤ R) (he : x ≠ 0) (heq : (u:O)*x = (v:O)*y) :
    unitLog embedO u - unitLog embedO v ≤ 9 * log R := by
  have hp (w : Oˣ) : 0 < ‖embedO (w:O)‖ :=
    norm_pos_iff.mpr (w.isUnit.map embedO).ne_zero
  have h := log_le_log (hp u) (unequal_scale hx hy hb hr he heq)
  rw [log_mul (hp v).ne' (pow_ne_zero _ (zero_lt_one.trans_le hr).ne'),log_pow] at h
  norm_num at h
  unfold unitLog
  linarith only [h]

lemma shift_separate (hx : ht x ≤ B) (hy : ht y ≤ B) (hb : geoConst K * B ≤ R)
    (hr : 1 ≤ R) (hs : 9 * log R < |unitLog embedO u - unitLog embedO v|)
    (heq : (u:O)*x = (v:O)*y) : x = 0 ∧ y = 0 := by
  by_cases he : x = 0
  · exact ⟨he,(mul_eq_zero.mp (heq.symm.trans (by rw [he,mul_zero]))).resolve_left v.ne_zero⟩
  have hy' : y ≠ 0 := fun h =>
    mul_ne_zero u.ne_zero he (heq.trans (by rw [h,mul_zero]))
  have h₁ := unit_log_bound hx hy hb hr he heq
  have h₂ := unit_log_bound hy hx hb hr hy' heq.symm
  exact (hs.not_ge (abs_le.mpr ⟨by linarith,h₁⟩)).elim

def ray (n : ℕ) [Fintype (Γ n)] (z : O) (u : Oˣ) (v : Γ n) :=
  z * (u:O) * lift v

def Apart (n k : ℕ) (u v : Oˣ) :=
  9 * log (1+geoConst K*((n:ℝ)+k)) < |unitLog embedO u - unitLog embedO v|

lemma ray_injective (hz : z ≠ 0) (hs : Apart n k u v) (c : O) :
    Function.Injective (offsets (ray n z u) (ray k z v) c) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  have h₁ : z*(u:O)*lift p+z*(v:O)*lift i = z*(u:O)*lift q+z*(v:O)*lift j := add_right_cancel h
  have he : (u:O)*(lift p-lift q)=(v:O)*(lift j-lift i) := by
    apply mul_left_cancel₀ hz
    linear_combination h₁
  have hh := geoConst_pos K
  have hx := (coneCell_ht (lift_mem p) (lift_mem q)).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) k))
  have hy := (coneCell_ht (lift_mem j) (lift_mem i)).trans
    (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) n))
  obtain ⟨hp,hi⟩ := shift_separate hx hy (le_add_of_nonneg_left zero_le_one)
    (le_add_of_nonneg_right (by positivity)) hs he
  exact Prod.ext (lift_inj n (sub_eq_zero.mp hp)) (lift_inj k (sub_eq_zero.mp hi).symm)

lemma apart_one {w : Oˣ} (hs :
    18*log (1+geoConst K*((n:ℝ)+k)) < |unitLog embedO u - unitLog embedO v|) :
    Apart n k u w ∨ Apart n k v w := by
  unfold Apart
  by_contra! h
  linarith only [hs,h.1,h.2,abs_sub_le (unitLog embedO u) (unitLog embedO w)
    (unitLog embedO v),abs_sub_comm (unitLog embedO v) (unitLog embedO w)]

end
end Sixteen.Front.Project

end

section
-- SpacePower
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open CMGold NumberField
variable {u v : Oˣ} {x y z c : O} {R B D : ℝ} {n k : ℕ}
variable {m N : ℕ} [NeZero N] {T : ℝ}

def Spaced (U : Batch) (B : ℝ) := ∀ i j : U.I, i ≠ j →
  B < |unitLog embedO (U.u i) - unitLog embedO (U.u j)|

def powers (u : Oˣ) (k N : ℕ) [NeZero N] : Batch where
  I := Fin N
  u i := u^(i.val*k)

lemma emb_power (u : Oˣ) (n : ℕ) :
    ‖emb ((u^n:Oˣ):O)‖ ≤ exp (n * ‖emb (u:O)‖) := by
  induction n with
  | zero => simp [emb_one]
  | succ n ih =>
    rw [pow_succ,Units.val_mul,emb_mul,Nat.cast_succ,add_mul,one_mul,exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul ih
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      (norm_nonneg _) (exp_pos _).le)

lemma powers_safe (hu : u ∈ coneE (frozenLevel m)) (k N : ℕ) [NeZero N] :
    (powers u k N).safe m (N*k*‖emb (u:O)‖) := by
  intro i
  refine ⟨Subgroup.pow_mem _ hu _, (emb_power u (i.val*k)).trans ?_⟩
  apply exp_le_exp.mpr
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) (by positivity)) (norm_nonneg _)

lemma powers_spaced (h : B < k * |unitLog embedO u|) (N : ℕ) [NeZero N] :
    Spaced (powers u k N) B := by
  intro i j he
  change B < |unitLog embedO (u^(i.val*k))-unitLog embedO (u^(j.val*k))|
  rw [← zpow_natCast,← zpow_natCast u (j.val*k),unitLog_zpow,unitLog_zpow,
    Int.cast_natCast,Int.cast_natCast,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,
    ← sub_mul,abs_mul,abs_mul,Nat.abs_cast]
  have h₁ : (1:ℝ) ≤ |(i.val:ℝ) - j.val| := by
    have ht : i.val ≠ j.val := fun h => he (Fin.ext h)
    rcases lt_or_gt_of_ne ht with hl|hl
    · rw [abs_of_nonpos (by exact sub_nonpos.mpr (Nat.cast_le.mpr hl.le))]
      have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hl
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hl.le))]
    exact le_sub_iff_add_le'.mpr (by exact_mod_cast hl)
  exact h.trans_le (le_mul_of_one_le_left (by positivity) h₁)

lemma seed (hm : 0 < m) :
    ∃ u ∈ coneE (frozenLevel m), 0 < |unitLog embedO u| := by
  refine ⟨unitScale m (1,0),unitScale_frozen _ _,?_⟩
  change 0 < |uLog₁ m (1,0)|
  rw [uLog₁_eq,abs_pos]
  simp [hm.ne',logAlpha_ne_zero]

end
end Sixteen.Front.Project

end

section
-- SpacedBatch
open Real Finset Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator ComplexConjugate
namespace Sixteen.Front.Project
noncomputable section

open CMGold NumberField
variable {u v : Oˣ} {x y z c : O} {R B D : ℝ} {n k : ℕ}
variable {m N : ℕ} {T L : ℝ} {U V W S : Batch}

theorem spaced_exists (hm : 0 < m) (N : ℕ) [NeZero N] :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ∃ U : Batch, U.safe m (C*T) ∧ Spaced U T ∧ Fintype.card U.I = N := by
  obtain ⟨u,hu,h⟩ := seed hm
  let a := |unitLog embedO u|
  let b := ‖emb (u:O)‖
  have ha : 0 < a := h
  have hb : 0 ≤ b := norm_nonneg _
  refine ⟨N*(1/a+1)*b+1,by positivity,?_⟩
  intro T hT
  let k := ⌊T/a⌋₊+1
  have ht : 0 < T := by linarith
  have hl : T < (k:ℝ)*a := (div_lt_iff₀ ha).mp (by
    simpa [k] using Nat.lt_floor_add_one (T/a))
  have hk : (k:ℝ) ≤ (1/a+1)*T := by
    rw [show (k:ℝ) = ↑⌊T/a⌋₊ + (1:ℝ) by simp [k]]
    have he := add_le_add (Nat.floor_le (show 0 ≤ T/a by positivity)) hT
    exact he.trans_eq (by ring)
  refine ⟨powers u k N,(powers_safe hu k N).mono ?_,powers_spaced hl _,Fintype.card_fin _⟩
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg N)) hb
  change (N:ℝ)*k*b ≤ _
  linarith only [h₁,ht]

lemma Spaced.mul (h : Spaced U T) (u : Oˣ) {i j : U.I} (he : i ≠ j) :
    T < |unitLog embedO (u*U.u i) - unitLog embedO (u*U.u j)| := by
  rw [unitLog_mul,unitLog_mul,add_sub_add_left_eq_sub]
  exact h i j he

def Samples (U V W S : Batch) :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] (φ : O →+ G) (z : O) (ξ : AddChar G ℂ),
    U.intensity φ z ξ ≤ 𝔼 i : W.I, 𝔼 j : S.I,
      V.intensity φ (z * W.raw i * S.raw j) ξ

lemma samples_pair (hc : U.Covers V m L) (S : Batch) :
    ∃ W : Batch, W.safe m L ∧ Samples (U.pair S) V W S := by
  obtain ⟨W,hw,h⟩ := hc
  refine ⟨W,hw,?_⟩
  intro G hG tG φ z ξ
  refine (Batch.score_pair U S φ z ξ).trans ?_
  rw [expect_comm]
  refine expect_le_expect fun j _ => ?_
  have he (i : W.I) : z * W.raw i * S.raw j = z * S.raw j * W.raw i := mul_right_comm _ _ _
  simp_rw [he]
  exact h _ _ _

end
end Sixteen.Front.Project

end

section
-- WedgeGeometry
open Seven (fiberFourier)

-- WedgeGrid
section
open NumberField CMGold Filter
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section

variable {m k N : ℕ} {η C : ℝ}

variable [NeZero k]
namespace WedgeGrid
variable (G : WedgeGrid m k N η C)

abbrev Column := WedgeMode (CartSlots N) × G.U

def E (a : ℝ) : G.V → G.Column → ℝ :=
  wedgeBasis G.V G.U (wedgeKeep (wedgePoints m G.h) a)

theorem E_nonneg (a : ℝ) (v : G.V) (p : G.Column) : 0 ≤ G.E a v p :=
  wedgeBasis_nonneg _ _ _

theorem row_bound (a : ℝ) (v : G.V) :
    ∑ p, G.E a v p ^ 2 ≤ (G.V.card:ℝ)^(-a) := by
  rw [G.rows, Nat.cast_pow]
  have hh := wedge_row_bound (U := G.U) G.inj a v
  rw [card_cartSlots] at hh
  unfold E
  convert hh using 1
  congr! 14

theorem contract (a : ℝ) (h : G.Column → ℂ) :
    ∑ v, ‖∑ p, (G.E a v p : ℂ) * h p‖ ^ 2 ≤ ∑ p, ‖h p‖ ^ 2 :=
  wedgeBasis_contract _ _

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def localCost (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (ξ : AddChar Γ ℂ) : ℝ :=
  squareCost (fun i j => 𝔼 l, wedgeLayer π z (unitScale m g : O) (positions root16)
    (wedgeUnits m G.h) ξ l i j)

def slotCost (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (ξ : AddChar Γ ℂ) (l : CartSlots N) : ℝ :=
  ‖wedgeLayer π z (unitScale m g : O) (positions root16)
    (wedgeUnits m G.h) ξ l.2 0 (if l.1 then 2 else 1)‖

lemma slotCost_eq (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (ξ : AddChar Γ ℂ) (l : CartSlots N)
    (i j : Fin 4) : G.slotCost π z g ξ l =
      ‖𝔼 a, ξ (wedgeAxis π z (unitScale m g : O) (wedgePoints m G.h l i j a))‖ := by
  rw [slotCost,wedge_layer_norm]
  rcases l with ⟨b,l⟩
  cases b <;> simp [wedgeLabel,wedgePoints,positions]

lemma slotCost_le (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (ξ : AddChar Γ ℂ) (l : CartSlots N) :
    G.slotCost π z g ξ l ≤ 1 := by
  unfold slotCost wedgeLayer
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Finset.univ_nonempty fun _ _ => (ξ.norm_apply _).le)

omit [Fintype Γ] in
lemma localCost_slots (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (ξ : AddChar Γ ℂ) :
    G.localCost π z g ξ ≤ 𝔼 l, G.slotCost π z g ξ l := by
  refine (squareCost_avg Finset.univ (wedgeLayer π z (unitScale m g : O)
    (positions root16) (wedgeUnits m G.h) ξ)).trans_eq ?_
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    Fintype.sum_prod_type,Fintype.sum_bool,Fintype.card_prod,Fintype.card_bool]
  simp only [squareCost,slotCost,Bool.false_eq_true,ite_false,ite_true,
    ← Finset.sum_div,Finset.sum_add_distrib,Nat.cast_mul,Nat.cast_ofNat]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem factor [NeZero N] (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    {γ t : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (f : Γ → ℂ) (hf : ∀ ξ, fiberFourier f ξ ≠ 0 → t ≤ G.localCost π z g ξ) :
    ∃ H : Γ → G.Column → ℂ,
      (∀ y, ∀ v : G.V, f (y + π (z * (unitScale m g : O) * v.val)) =
        ∑ p, (G.E (t-5*γ) v p : ℂ) * H y p) ∧
      (∑ y, ∑ p, ‖H y p‖ ^ 2) ≤
        (36/γ^2)^(8*N) * G.U.card * (∑ y, ‖f y‖ ^ 2) := by
  have hh := cart_patch (wedgeAxis π z (unitScale m g : O)) G.inj (G.slotCost π z g)
    (fun ξ l i j _ => G.slotCost_eq π z g ξ l i j)
    (G.slotCost_le π z g) hγ hγ' G.domain f
    (fun ξ he => (hf ξ he).trans (G.localCost_slots π z g ξ))
  rw [card_cartSlots] at hh
  have ha (x : O) : wedgeAxis π z (unitScale m g : O) x = π (z * (unitScale m g : O) * x) := rfl
  simp only [ha] at hh
  unfold E
  convert hh using 1
  congr! 14

end WedgeGrid

private lemma wedge_sum_diff {α : Type*} (f : α → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    {K I : Finset α} (h : K ⊆ I) :
    ‖(∑ i ∈ I, f i) - ∑ i ∈ K, f i‖ ≤ (I.card : ℝ) - K.card := by
  rw [← Finset.sum_sdiff_eq_sub h]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hf i)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset h,
    Nat.cast_sub (Finset.card_le_card h)]

private lemma wedge_inner {H B : ℕ} (h : ℤ × ℤ)
    (h₁ : |h.1| ≤ (B:ℤ)) (h₂ : |h.2| ≤ (B:ℤ)) :
    ∃ K : Finset (ℤ × ℤ), K ⊆ unitIndices H ∧ K ⊆ (unitIndices H).image (· + h) ∧
      ((unitIndices H).card:ℝ) - K.card ≤ 4 * B * ((H:ℝ) + 1) := by
  rw [abs_le] at h₁ h₂
  by_cases hr : 2*B ≤ H
  · let a := ((B:ℤ),(B:ℤ))
    refine ⟨(unitIndices (H-2*B)).image (· + a), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      rw [mem_unitIndices] at hy ⊢
      simp only [Prod.fst_add, Prod.snd_add, a]
      omega
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨y+a-h,?_,sub_add_cancel _ _⟩
      rw [mem_unitIndices] at hy ⊢
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, a]
      omega
    rw [Finset.card_image_of_injective _ (add_left_injective a), unitIndices_card,
      unitIndices_card]
    push_cast [Nat.cast_sub hr]
    nlinarith [sq_nonneg (B:ℝ)]
  · refine ⟨∅,Finset.empty_subset _,Finset.empty_subset _,?_⟩
    have hr' : (H:ℝ) + 1 ≤ 2 * B := by exact_mod_cast (by omega : H+1 ≤ 2*B)
    rw [unitIndices_card, Finset.card_empty, Nat.cast_zero, sub_zero, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one, sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem unitIndices_shift {H : ℕ} (h : ℤ × ℤ) {r : ℝ}
    (h₁ : |(h.1:ℝ)| ≤ r) (h₂ : |(h.2:ℝ)| ≤ r)
    (f : ℤ × ℤ → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖(𝔼 i ∈ unitIndices H, f i) - 𝔼 i ∈ unitIndices H, f (i+h)‖ ≤
      8*r/((H:ℝ)+1) := by
  let B := max h.1.natAbs h.2.natAbs
  have hr : (B:ℝ) ≤ r := by
    simp only [B, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    exact max_le h₁ h₂
  obtain ⟨S,hI,hJ,hs⟩ := wedge_inner (H := H) (B := B) h
    (by rw [← Int.natCast_natAbs]; unfold B; omega) (by rw [← Int.natCast_natAbs]; unfold B; omega)
  have hu := norm_sub_le_norm_sub_add_norm_sub
    (∑ i ∈ unitIndices H, f i) (∑ i ∈ S, f i)
    (∑ i ∈ (unitIndices H).image (· + h), f i)
  rw [norm_sub_rev (∑ i ∈ S, f i)] at hu
  have hv := hu.trans (add_le_add (wedge_sum_diff f hf hI) (wedge_sum_diff f hf hJ))
  have hi : Function.Injective (· + h) := fun _ _ => add_right_cancel
  rw [Finset.sum_image hi.injOn, Finset.card_image_of_injective _ hi] at hv
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← sub_div,
    norm_div, Complex.norm_natCast, unitIndices_card, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [sq, ← mul_assoc (8*r)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (H:ℝ)+1 by positivity)]

section Shift
variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

private lemma wedge_avg_norm {A : Type*} [Fintype A] [Nonempty A]
    (z : ℂ) (f : A → ℂ) (r : ℝ) (hr : ∀ i, ‖z - f i‖ ≤ r) :
    ‖z - 𝔼 i, f i‖ ≤ r := by
  have he : z - (𝔼 i, f i) = (𝔼 i, (z - f i)) := by
    rw [Finset.expect_sub_distrib, Fintype.expect_const]
  rw [he]
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Finset.univ_nonempty fun i _ => hr i)

namespace WedgeGrid

variable [NeZero N] (G : WedgeGrid m k N η C)

theorem shift (hm : 0 < m) (ht : 1 ≤ C) (T : ℕ)
    (π : O →+ Γ) (z : O) (ξ : AddChar Γ ℂ) :
    squareCost (edgeSymbol π z (positions root16) (unitPool m T) ξ) ≤
      (𝔼 g ∈ unitSquare m T, G.localCost π z g ξ) + 40 * (C*N) / (unitRadius m T + (1:ℝ)) := by
  have hc : 0 < C := zero_lt_one.trans_le ht
  let A (g : ℤ × ℤ) : SixArray := fun i j =>
    𝔼 l, wedgeLayer π z (unitScale m g : O) (positions root16) (wedgeUnits m G.h) ξ l i j
  let B := edgeSymbol π z (positions root16) (unitPool m T) ξ
  have hb (i j : Fin 4) (_ : i ≠ j) :
      ‖B i j - 𝔼 g ∈ unitSquare m T, A g i j‖ ≤ 8 * (C*N) / (unitRadius m T + (1:ℝ)) := by
    let F (g : ℤ × ℤ) :=
      ξ (π (displacement z (positions root16) i j (unitScale m g : O)))
    have he : B i j = 𝔼 g ∈ unitSquare m T, F g := by
      have hi : Function.Injective (fun g => (unitScale m g : O)) :=
        fun _ _ h => unitScale_injective hm (Units.ext h)
      unfold B edgeSymbol unitPool F
      rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
        Finset.sum_image hi.injOn, Finset.card_image_of_injective _ hi]
    rw [he]
    unfold A
    rw [Finset.expect_comm]
    refine wedge_avg_norm _ _ _ fun l => ?_
    unfold wedgeLayer
    rw [Finset.expect_comm]
    refine wedge_avg_norm _ _ _ fun x => ?_
    have ha := unitIndices_shift (H := unitRadius m T) (G.h l x)
      (G.coord l x).1 (G.coord l x).2 F (fun i => (ξ.norm_apply _).le)
    simp only [F, unitScale_mul, Units.val_mul] at ha
    exact ha
  have he := squareCost_sub_le B (fun i j => 𝔼 g ∈ unitSquare m T, A g i j) (by positivity) hb
  have he' := squareCost_avg (unitSquare m T) A
  change squareCost B ≤ (𝔼 g ∈ unitSquare m T, squareCost (A g)) + _
  rw [mul_div_assoc', ← mul_assoc (5:ℝ), show (5:ℝ)*8=40 by norm_num] at he
  linarith only [he,he']

end WedgeGrid
end Shift

namespace WedgeGrid
variable (G : WedgeGrid m k N η C)

theorem scale_energy {γ : ℝ} (hk : 36/γ^2 ≤ (k:ℝ)^η) :
    (36/γ^2)^(8*N) * (G.U.card:ℝ) ≤ (G.V.card:ℝ)^(1+2*η) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hk (8*N))
    G.cols (by positivity) (by positivity)).trans_eq ?_
  rw [G.rows, Nat.cast_pow, ← Real.rpow_mul_natCast hk'.le,
    ← Real.rpow_natCast_mul hk'.le, ← Real.rpow_add hk']
  congr 1
  push_cast
  ring

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

theorem localCost_bounds [NeZero N] (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (ξ : AddChar Γ ℂ) : 0 ≤ G.localCost π z g ξ ∧ G.localCost π z g ξ ≤ 1 := by
  exact ⟨squareCost_nonneg _, (G.localCost_slots π z g ξ).trans
    (Finset.expect_le Finset.univ_nonempty fun l _ => G.slotCost_le π z g ξ l)⟩

end WedgeGrid

end
end Sixteen
end

-- WedgeOperator
section
open scoped Matrix.Norms.L2Operator ComplexOrder Classical BigOperators
open Matrix Finset
namespace Sixteen
noncomputable section
namespace WedgeGrid
open WedgeWalk

variable {m k N : ℕ} [NeZero k] {η C : ℝ} (G : WedgeGrid m k N η C)

lemma rows_pos : 0 < G.V.card := by
  rw [G.rows]
  exact pow_pos (Nat.pos_of_ne_zero (NeZero.ne k)) _

lemma row_nonempty : Nonempty G.V := by
  obtain ⟨v,hv⟩ := card_pos.mp G.rows_pos
  exact ⟨v,hv⟩

lemma column_nonempty : Nonempty G.Column := by
  let d : WedgeMode (CartSlots N) := fun _ => (0,1)
  obtain ⟨v,hv⟩ := card_pos.mp G.rows_pos
  have hw : 0 < (wedgeWords (wedgePoints m G.h) d).card := by
    rw [wedge_card G.inj]
    exact pow_pos (Nat.pos_of_ne_zero (NeZero.ne k)) _
  obtain ⟨w,hw⟩ := card_pos.mp hw
  exact ⟨d,v-w,G.domain _ hv d w hw⟩

def mat (a : ℝ) : Matrix G.V G.Column ℂ := Matrix.of fun v p => (G.E a v p : ℂ)

lemma mat_contract (a : ℝ) : ‖G.mat a‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact G.contract a (fun p => x p)

def kernel (a : ℝ) (ha : 0 ≤ a) : WalkKernel G.V where
  K v w := ∑ p, G.E a v p * G.E a w p
  r := (G.V.card:ℝ)^(-a)
  pos := Real.rpow_pos_of_pos (Nat.cast_pos.mpr G.rows_pos) _
  small := Real.rpow_le_one_of_one_le_of_nonpos
    (Nat.one_le_cast.mpr G.rows_pos) (neg_nonpos.mpr ha)
  nn v w := sum_nonneg fun p _ => mul_nonneg (G.E_nonneg _ _ _) (G.E_nonneg _ _ _)
  sym v w := sum_congr rfl fun p _ => mul_comm _ _
  cap v w := by
    have h : (∑ p, G.E a v p * G.E a w p) ^ 2 ≤
        ((G.V.card:ℝ)^(-a)) ^ 2 := by
      refine (sum_mul_sq_le_sq_mul_sq univ (G.E a v) (G.E a w)).trans ?_
      rw [sq]
      exact mul_le_mul (G.row_bound _ _) (G.row_bound _ _)
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    exact le_of_sq_le_sq h (by positivity)
  row v := by
    let c := Real.sqrt (Fintype.card (WedgeMode (CartSlots N)))
    have hc : 0 < c := by unfold c; positivity
    have hr : ∑ p, G.E a v p ≤ c := wedgeBasis_row _ _
    have hs (p : G.Column) : ∑ w, G.E a w p ≤ c⁻¹ := wedgeBasis_col _ _
    rw [sum_comm]
    simp_rw [← mul_sum]
    refine (sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_left (hs p) (G.E_nonneg a v p)).trans ?_
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right hr (inv_nonneg.mpr hc.le)).trans_eq
      (mul_inv_cancel₀ hc.ne')

lemma gram_eq (a : ℝ) (ha : 0 ≤ a) :
    G.mat a * (G.mat a)ᴴ = km (G.kernel a ha) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,mat,km,kernel,Matrix.of_apply,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.star_def,Complex.conj_ofReal]

def radiusCost (a : ℝ) := (G.V.card:ℝ)^(-a)

theorem radius_anti {a b : ℝ} (hab : a ≤ b) : G.radiusCost b ≤ G.radiusCost a :=
  Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr G.rows_pos) (neg_le_neg hab)

variable {Ω : Type*} {s : ℕ} [NeZero s] {δ M ε B a b : ℝ}

theorem direct_bound (ha : 0 ≤ a) (hab : a ≤ b)
    (S : Finset Ω) (β : Ω → ℝ) (X Y : Ω → G.V → ℝ)
    (hb : ∀ x ∈ S, 0 ≤ β x)
    (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hm : ∀ f : Slot s → G.V, regular false f → models false S β X Y f ≤ M)
    (he' : ∀ f : Slot s → G.V, ¬regular false f → models false S β X Y f ≤ ε)
    (hd : 0 ≤ δ) :
    (∑ x ∈ S.filter (fun x => δ ≤ ‖patchOp (G.mat a) (G.mat b) (X x)‖), β x) * δ^(2*s) ≤
      M * (costFactor s * (G.V.card * G.radiusCost b * G.radiusCost a ^ s)) +
      ε * (G.V.card * G.radiusCost b) := by
  let : Nonempty G.V := G.row_nonempty
  let : Nonempty G.Column := G.column_nonempty
  have h := direct_tail (I := G.kernel a ha) (J := G.kernel b (ha.trans hab))
    (G.radius_anti hab) (G.gram_eq a ha) (G.gram_eq b (ha.trans hab)) S β X Y hb hM he hm he' hd
  rw [Fintype.card_coe] at h
  exact h

theorem centered_bound (ha : 0 ≤ a) (hab : a ≤ b)
    (S : Finset Ω) (β : Ω → ℝ) (X Y : Ω → G.V → ℝ)
    (hb : ∀ x ∈ S, 0 ≤ β x)
    (hM : 0 ≤ M) (he : 0 ≤ ε) (hB : 0 ≤ B) (hY : ∀ x ∈ S, ∀ v, |Y x v| ≤ B)
    (hm : ∀ f : Slot (2*s) → G.V, regular true f → models true S β X Y f ≤ M)
    (he' : ∀ f : Slot (2*s) → G.V, ¬regular true f → models true S β X Y f ≤ ε)
    (hd : 0 ≤ δ) (hd' : G.radiusCost a * B ≤ δ^2) :
    (∑ x ∈ S.filter (fun x => δ ≤ ‖patchOp (G.mat a) (G.mat b) (X x)‖), β x) *
      (δ^2 - G.radiusCost a * B)^(2*s) ≤
      M * (costFactor (2*s) * (G.V.card * G.radiusCost b * (G.radiusCost a * G.radiusCost b)^s)) +
      ε * (G.V.card * G.radiusCost b) := by
  let : Nonempty G.V := G.row_nonempty
  let : Nonempty G.Column := G.column_nonempty
  have h := square_tail (I := G.kernel a ha) (J := G.kernel b (ha.trans hab))
    (G.radius_anti hab) (G.gram_eq a ha) (G.gram_eq b (ha.trans hab)) (G.mat_contract b)
    S β X Y hb hM he hB hY hm he' hd hd'
  rw [Fintype.card_coe] at h
  exact h

theorem patch_bound (X : G.V → ℝ) (h g : G.Column → ℂ)
    (hδ : ‖patchOp (G.mat a) (G.mat b) X‖ ≤ δ) :
    ‖∑ v, star ((G.mat a *ᵥ h) v) * ((X v:ℂ) * (G.mat b *ᵥ g) v)‖ ≤
      δ / 2 * ((∑ p, ‖h p‖^2) + ∑ p, ‖g p‖^2) := by
  let P := patchOp (G.mat a) (G.mat b) X
  let H : EuclideanSpace ℂ G.Column := (EuclideanSpace.equiv _ _).symm h
  let F : EuclideanSpace ℂ G.Column := (EuclideanSpace.equiv _ _).symm g
  let Z : EuclideanSpace ℂ G.Column := (EuclideanSpace.equiv _ _).symm (P *ᵥ g)
  have hZ : ‖Z‖ ≤ δ * ‖F‖ := (P.l2_opNorm_mulVec F).trans
    (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
  have hpair : inner ℂ H Z =
      ∑ v, star ((G.mat a *ᵥ h) v) * ((X v:ℂ) * (G.mat b *ᵥ g) v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star h ⬝ᵥ (P *ᵥ g) = _
    rw [show P = (G.mat a)ᴴ * diagX X * G.mat b from rfl,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec]
    simp only [diagX,dotProduct,Pi.star_apply,Matrix.mulVec_diagonal]
  rw [← hpair]
  refine (norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hZ (norm_nonneg H)).trans ?_)
  have hd : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hh : ‖H‖^2 = ∑ p, ‖h p‖^2 := H.norm_sq_eq
  have hg : ‖F‖^2 = ∑ p, ‖g p‖^2 := F.norm_sq_eq
  rw [← hh, ← hg]
  nlinarith [mul_nonneg hd (sq_nonneg (‖H‖ - ‖F‖))]

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] {γ : ℝ}

def axis (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (v : G.V) : Γ :=
  π (z * (unitScale m g : O) * (v : O))

theorem good_sum [NeZero N] (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36/γ^2 ≤ (k:ℝ)^η)
    (P Q : Γ → ℂ) (hP : ∀ ξ, fiberFourier P ξ ≠ 0 → a ≤ G.localCost π z g ξ)
    (hQ : ∀ ξ, fiberFourier Q ξ ≠ 0 → b ≤ G.localCost π z g ξ)
    (X : Γ → G.V → ℝ) (S : Finset Γ) (hd : 0 ≤ δ)
    (hδ : ∀ x ∈ S,
      ‖patchOp (G.mat (a-5*γ)) (G.mat (b-5*γ)) (X x)‖ ≤ δ) :
    ‖∑ x ∈ S, ∑ v, star (P (x + G.axis π z g v)) *
       ((X x v : ℂ) * Q (x + G.axis π z g v))‖ ≤
      δ / 2 * ((G.V.card:ℝ)^(1+2*η) * ((∑ x, ‖P x‖^2) + ∑ x, ‖Q x‖^2)) := by
  obtain ⟨F,hF,heF⟩ := G.factor π z g hγ hγ' P hP
  obtain ⟨H,hH,heH⟩ := G.factor π z g hγ hγ' Q hQ
  have hp (x : Γ) (v : G.V) :
      P (x + G.axis π z g v) = (G.mat (a-5*γ) *ᵥ F x) v := hF x v
  have hq (x : Γ) (v : G.V) :
      Q (x + G.axis π z g v) = (G.mat (b-5*γ) *ᵥ H x) v := hH x v
  simp_rw [hp,hq]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun x hx => G.patch_bound (X x) (F x) (H x) (hδ x hx))).trans ?_)
  rw [← mul_sum, sum_add_distrib, mul_add ((G.V.card:ℝ)^(1+2*η))]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun x _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).trans
      (heF.trans (mul_le_mul_of_nonneg_right (G.scale_energy hk)
        (sum_nonneg (fun _ _ => sq_nonneg _))))
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun x _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).trans
      (heH.trans (mul_le_mul_of_nonneg_right (G.scale_energy hk)
        (sum_nonneg (fun _ _ => sq_nonneg _))))

end WedgeGrid
end
end Sixteen
end

-- WedgeCauchy
section
open scoped Matrix.Norms.L2Operator Classical BigOperators ComplexConjugate
open Finset
namespace Sixteen
noncomputable section
namespace WedgeGrid
open WedgeWalk

variable {ι : Type*} [Fintype ι] {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

def gramValue (b : ι → ι → ℝ) (f : ι → ℂ) : ℝ :=
  ∑ i, ∑ j, b i j * (star (f i) * f j).re

lemma gram_square (u : ι → ℝ) (f : ι → ℂ) :
    gramValue (fun i j => u i * u j) f = ‖∑ i, (u i:ℂ) * f i‖ ^ 2 := by
  rw [← norm_sq_real, mul_comm]
  simp only [gramValue, map_sum, sum_mul, mul_sum, Complex.re_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [map_mul,Complex.conj_ofReal,Complex.star_def,
    show (u i : ℂ) * conj (f i) * ((u j:ℂ) * f j) =
      ((u i * u j : ℝ):ℂ) * (conj (f i) * f j) by push_cast; ring]
  rw [Complex.mul_re ((u i * u j : ℝ):ℂ), Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma gram_expand (u : ι → ℝ) (f : ι → ℂ) (w : ℝ) (b : ι → ι → ℝ) :
    w * ‖∑ i, (u i:ℂ) * f i‖ ^ 2 = w * gramValue b f +
      ∑ i, ∑ j, (star (f i) * (((w * (u i * u j - b i j):ℝ):ℂ) * f j)).re := by
  rw [← gram_square]
  simp only [gramValue,mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (star (f i)), Complex.mul_re ((w * (u i * u j - b i j):ℝ):ℂ),Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

private lemma young_real (t : ℝ) (z : ℂ) : 2*t*z.re ≤ t^2 + ‖z‖^2 := by
  have h : z.re^2 ≤ ‖z‖^2 := sq_le_sq.mpr ((Complex.abs_re_le_norm z).trans (le_abs_self _))
  nlinarith [sq_nonneg (t-z.re)]

lemma prime_gram (t P : ℝ) (f : ι → ℂ) (b : ι → ι → ℝ)
    {w : ℝ} (hw : 0 ≤ w) {u : ι → ℝ} (hp : P ≠ 0 → w = 1 ∧ ∀ i, u i = 1) :
    2*t*(P*(∑ i, f i).re) ≤ t^2 * P^2 + w * gramValue b f +
      ∑ i, ∑ j, (star (f i) * (((w * (u i * u j - b i j):ℝ):ℂ) * f j)).re := by
  rw [add_assoc, ← gram_expand]
  by_cases he : P = 0
  · subst P
    simpa using mul_nonneg hw (sq_nonneg ‖∑ i, (u i:ℂ) * f i‖)
  obtain ⟨hw',hu⟩ := hp he
  simp only [hw',hu,Complex.ofReal_one,one_mul]
  linarith [young_real (t*P) (∑ i, f i)]

private lemma prime_bad {r P : ℝ} (hr : 0 < r) (hp : P^2 ≤ 1) (t : ℝ) (z : ℂ) :
    2*t*(P*z.re) ≤ t^2/r + r*‖z‖^2 := by
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add, mul_div_cancel₀ _ hr.ne']
  have h : z.re^2 ≤ ‖z‖^2 := sq_le_sq.mpr ((Complex.abs_re_le_norm z).trans (le_abs_self _))
  linarith [sq_nonneg (t*P-r*z.re), mul_le_mul_of_nonneg_left hp (sq_nonneg t),
    mul_le_mul_of_nonneg_left h (sq_nonneg r)]

lemma scan (V : Type*) [Fintype V] (y : V → Γ) (f : Γ → ℝ) :
    ∑ x, ∑ v, f (x+y v) = (Fintype.card V:ℝ) * ∑ x, f x := by
  rw [sum_comm]
  have h (v : V) : ∑ x, f (x+y v) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight _) _
  simp_rw [h, sum_const, card_univ,nsmul_eq_mul]

lemma scan_bound {V : Type*} [Fintype V] (y : V → Γ)
    (P : Γ → ℝ) (Q : Γ → ℂ) (A : Γ → ℝ) (E : Γ → V → ℝ)
    (S T : Finset Γ) (t : ℝ) {r : ℝ} (hr : 0 < r)
    (hp : ∀ x, (P x)^2 ≤ 1) (ha : ∀ x, 0 ≤ A x)
    (hG : ∀ x ∈ S, ∀ v, 2*t*(P (x+y v)*(Q (x+y v)).re) ≤
      t^2 * P (x+y v)^2 + A (x+y v) + E x v)
    (hS : ∀ x ∉ S, x ∉ T → ∀ v, P (x+y v) = 0) :
    (Fintype.card V:ℝ) * (2*t*∑ x, P x*(Q x).re) ≤
      (Fintype.card V:ℝ) * (t^2 * (∑ x, P x^2) + (∑ x, A x) +
        (t^2/r)*T.card + r*(∑ x, ‖Q x‖^2)) + ∑ x ∈ S, ∑ v, E x v := by
  have ht (x : Γ) (v : V) :
      2*t*(P (x+y v)*(Q (x+y v)).re) ≤
       (t^2 * P (x+y v)^2 + A (x+y v) + r*‖Q (x+y v)‖^2) +
         (if x ∈ T then t^2/r else 0) + if x ∈ S then E x v else 0 := by
    have he : 0 ≤ if x ∈ T then t^2/r else 0 := by split <;> positivity
    have hh := ha (x+y v)
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx]
      linarith [hG x hx v,mul_nonneg hr.le (sq_nonneg ‖Q (x+y v)‖)]
    rw [ite_eq_right hx, add_zero]
    by_cases hb : x ∈ T
    · rw [ite_eq_left hb]
      linarith [prime_bad hr (hp (x+y v)) t (Q (x+y v)),
        mul_nonneg (sq_nonneg t) (sq_nonneg (P (x+y v)))]
    rw [hS _ hx hb v]
    simp only [zero_mul,mul_zero]
    positivity
  have hs := sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := univ) (fun v _ => ht x v))
  have he (x : Γ) : (∑ v, if x ∈ S then E x v else 0) =
      if x ∈ S then ∑ v, E x v else 0 := by
    by_cases h : x ∈ S <;> simp [h]
  simp only [sum_add_distrib,he,← mul_sum, sum_const,card_univ,nsmul_eq_mul,
    ← sum_filter,filter_mem_eq_inter,univ_inter] at hs
  rw [scan V y (fun x => P x * (Q x).re), scan V y (fun x => P x^2),scan V y A,
    scan V y (fun x => ‖Q x‖^2)] at hs
  linarith

variable {m k N : ℕ} [NeZero k] [NeZero N] {η C : ℝ} (G : WedgeGrid m k N η C)
  {γ δ : ℝ}

theorem pair_bounds (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36/γ^2 ≤ (k:ℝ)^η)
    (a : ι → ℝ) (f : ι → Γ → ℂ)
    (hf : ∀ i ξ, fiberFourier (f i) ξ ≠ 0 → a i ≤ G.localCost π z g ξ)
    (X : ι → ι → Γ → G.V → ℝ) (S : Finset Γ) (hd : 0 ≤ δ)
    (hδ : ∀ i j, ∀ x ∈ S,
      ‖patchOp (G.mat (a i-5*γ)) (G.mat (a j-5*γ)) (X i j x)‖ ≤ δ) :
    (∑ x ∈ S, ∑ v, ∑ i, ∑ j, (star (f i (x + G.axis π z g v)) *
       ((X i j x v : ℂ) * f j (x + G.axis π z g v))).re) ≤
      δ * (G.V.card:ℝ)^(1+2*η) * Fintype.card ι * ∑ i, ∑ x, ‖f i x‖^2 := by
  have hp (i j : ι) := G.good_sum π z g hγ hγ' hk (f i) (f j) (hf i) (hf j)
    (X i j) S hd (hδ i j)
  have hp' (i j : ι) := (Complex.re_le_norm _).trans (hp i j)
  simp only [Complex.re_sum] at hp'
  rw [sum_comm_cycle]
  refine le_trans ?_ (le_of_eq (a := ∑ i, ∑ j, δ / 2 * ((G.V.card:ℝ)^(1+2*η) *
    ((∑ x, ‖f i x‖^2) + ∑ x, ‖f j x‖^2))) ?_)
  · refine sum_le_sum fun i _ => ?_
    rw [sum_comm_cycle]
    exact sum_le_sum fun j _ => hp' i j
  · simp only [← mul_sum, sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    ring

def diffWeight (π : O →+ Γ) (z : O) (g : ℤ × ℤ) (w : Γ → ℝ)
    (u : Γ → G.V → ι → ℝ) (b : ι → ι → ℝ) (i j : ι) (x : Γ) (v : G.V) : ℝ :=
  w (x + G.axis π z g v) * (u x v i * u x v j - b i j)

theorem sieve_cauchy (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36/γ^2 ≤ (k:ℝ)^η)
    (a : ι → ℝ) (f : ι → Γ → ℂ)
    (hf : ∀ i ξ, fiberFourier (f i) ξ ≠ 0 → a i ≤ G.localCost π z g ξ)
    (P w : Γ → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, (P x)^2 ≤ 1)
    (u : Γ → G.V → ι → ℝ) (b : ι → ι → ℝ) (hb : ∀ y, 0 ≤ gramValue b y)
    (S T : Finset Γ)
    (hS : ∀ x ∉ S, x ∉ T → ∀ v, P (x + G.axis π z g v) = 0)
    (hU : ∀ x ∈ S, ∀ v, P (x + G.axis π z g v) ≠ 0 →
      w (x + G.axis π z g v) = 1 ∧ ∀ i, u x v i = 1)
    (hd : 0 ≤ δ) (hδ : ∀ i j, ∀ x ∈ S,
      ‖patchOp (G.mat (a i-5*γ)) (G.mat (a j-5*γ))
        (G.diffWeight π z g w u b i j x)‖ ≤ δ)
    (t : ℝ) {r : ℝ} (hr : 0 < r) :
    2*t*(∑ x, P x * (∑ i, f i x).re) ≤
      t^2 * (∑ x, P x^2) + (∑ x, w x * gramValue b (fun i => f i x)) +
      (t^2/r)*T.card + r*(∑ x, ‖∑ i, f i x‖^2) +
      δ * (G.V.card:ℝ)^(2*η) * Fintype.card ι * ∑ i, ∑ x, ‖f i x‖^2 := by
  let X := G.diffWeight π z g w u b
  let E (x : Γ) (v : G.V) := ∑ i, ∑ j, (star (f i (x + G.axis π z g v)) *
    ((X i j x v : ℂ) * f j (x + G.axis π z g v))).re
  have hs := scan_bound (G.axis π z g) P (fun x => ∑ i, f i x)
    (fun x => w x * gramValue b (fun i => f i x)) E S T t hr hp
    (fun x => mul_nonneg (hw x) (hb _))
    (fun x hx v => prime_gram t _ (fun i => f i (x + G.axis π z g v)) b
      (hw _) (hU x hx v)) hS
  have he := G.pair_bounds π z g hγ hγ' hk a f hf X S hd hδ
  rw [Fintype.card_coe] at hs
  have hn := Nat.cast_pos (α := ℝ) |>.mpr G.rows_pos
  apply le_of_mul_le_mul_left _ hn
  refine hs.trans ?_
  rw [mul_add ((G.V.card):ℝ) (_ + _ + _ + _)]
  apply add_le_add le_rfl
  refine he.trans_eq ?_
  rw [Real.rpow_add hn,Real.rpow_one]
  ring

omit [NeZero N] in
lemma op_flip (a b : ℝ) (X : G.V → ℝ) :
    ‖patchOp (G.mat a) (G.mat b) X‖ = ‖patchOp (G.mat b) (G.mat a) X‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose, patchOp, patchOp]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    diagX_star, Matrix.mul_assoc]

omit [AddCommGroup Γ] [Fintype Γ] in
lemma weighted_to_count {S : Finset Γ} (β : Γ → ℝ)
    {b B : ℝ} (hb : 0 < b) (hβ : ∀ x ∈ S, b ≤ β x)
    (h : ∑ x ∈ S, β x ≤ B) :
    (S.card:ℝ) ≤ B / b := by
  rw [le_div_iff₀ hb]
  simpa using (sum_le_sum hβ).trans h

omit [Fintype Γ] [AddCommGroup Γ] [NeZero N] in
theorem choose_good (a : ι → ℝ) (X : ι → ι → Γ → G.V → ℝ)
    (hX : ∀ i j, X i j = X j i) (S : Finset Γ)
    {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ i j, a i ≤ a j →
      ((S.filter (fun x => δ ≤ ‖patchOp (G.mat (a i)) (G.mat (a j)) (X i j x)‖)).card:ℝ)
      ≤ B) :
    ∃ T : Finset Γ, (T.card:ℝ) ≤ (Fintype.card ι:ℝ)^2 * B ∧
      ∀ i j, ∀ x ∈ S \ T, ‖patchOp (G.mat (a i)) (G.mat (a j)) (X i j x)‖ ≤ δ := by
  let U (p : ι × ι) : Finset Γ :=
    if a p.1 ≤ a p.2 then S.filter (fun x =>
      δ ≤ ‖patchOp (G.mat (a p.1)) (G.mat (a p.2)) (X p.1 p.2 x)‖) else ∅
  let T := univ.biUnion U
  have hu (p : ι × ι) : ((U p).card:ℝ) ≤ B := by
    unfold U
    split
    · exact ht _ _ ‹_›
    · simpa using hB
  have he (i j : ι) (h : a i ≤ a j) (x : Γ) (hx : x ∈ S \ T) :
      ‖patchOp (G.mat (a i)) (G.mat (a j)) (X i j x)‖ ≤ δ := by
    by_contra! hh
    apply (mem_sdiff.mp hx).2
    refine mem_biUnion.mpr ⟨(i,j),mem_univ _,?_⟩
    simpa only [U,ite_eq_left h] using
      (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hh.le⟩ :
        x ∈ S.filter (fun x => δ ≤ ‖patchOp (G.mat (a i)) (G.mat (a j)) (X i j x)‖))
  refine ⟨T,?_,fun i j x hx => ?_⟩
  · have hs : (T.card:ℝ) ≤ ∑ p, ((U p).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s := univ) (t := U))
    refine hs.trans ((sum_le_sum (fun p _ => hu p)).trans_eq ?_)
    rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,sq]
  rcases le_total (a i) (a j) with h|h
  · exact he i j h x hx
  rw [G.op_flip, hX i j]
  exact he j i h x hx

omit [AddCommGroup Γ] in
lemma square_sum_bound (f : ι → Γ → ℂ) :
    ∑ x, ‖∑ i, f i x‖^2 ≤ (Fintype.card ι:ℝ) * ∑ i, ∑ x, ‖f i x‖^2 := by
  rw [sum_comm (s := (univ : Finset ι)),mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun i => ‖f i x‖)

theorem selected_cauchy (π : O →+ Γ) (z : O) (g : ℤ × ℤ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hk : 36/γ^2 ≤ (k:ℝ)^η)
    (a : ι → ℝ) (f : ι → Γ → ℂ)
    (hf : ∀ i ξ, fiberFourier (f i) ξ ≠ 0 → a i ≤ G.localCost π z g ξ)
    (P w : Γ → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, (P x)^2 ≤ 1)
    (u : Γ → G.V → ι → ℝ) (b : ι → ι → ℝ) (hb : ∀ y, 0 ≤ gramValue b y)
    (hsym : ∀ i j, b i j = b j i)
    (S : Finset Γ) (hS : ∀ x ∉ S, ∀ v, P (x + G.axis π z g v) = 0)
    (hU : ∀ x ∈ S, ∀ v, P (x + G.axis π z g v) ≠ 0 →
      w (x + G.axis π z g v) = 1 ∧ ∀ i, u x v i = 1)
    (hd : 0 ≤ δ) {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ i j, a i ≤ a j →
      ((S.filter (fun x => δ ≤ ‖patchOp (G.mat (a i-5*γ)) (G.mat (a j-5*γ))
        (G.diffWeight π z g w u b i j x)‖)).card:ℝ) ≤ B)
    (t : ℝ) {r : ℝ} (hr : 0 < r) :
    2*t*(∑ x, P x * (∑ i, f i x).re) ≤
      t^2 * (∑ x, P x^2) + (∑ x, w x * gramValue b (fun i => f i x)) +
      (t^2/r)*(Fintype.card ι:ℝ)^2*B +
      (r + δ * (G.V.card:ℝ)^(2*η)) * Fintype.card ι * ∑ i, ∑ x, ‖f i x‖^2 := by
  have hX (i j : ι) : G.diffWeight π z g w u b i j = G.diffWeight π z g w u b j i := by
    funext x v
    rw [diffWeight, diffWeight, hsym i j,mul_comm (u x v i)]
  obtain ⟨T,hT,hδ⟩ := G.choose_good (fun i => a i - 5*γ)
    (G.diffWeight π z g w u b) hX S hB
    (δ := δ) (fun i j h => ht i j (by linarith))
  have hs (x : Γ) (hx : x ∉ S \ T) (ht : x ∉ T) : ∀ v, P (x + G.axis π z g v) = 0 :=
    hS x (fun hh => hx (mem_sdiff.mpr ⟨hh,ht⟩))
  have he := G.sieve_cauchy π z g hγ hγ' hk a f hf P w hw hp u b hb (S \ T) T hs
    (fun x hx => hU x (mem_sdiff.mp hx).1) hd hδ t hr
  have he' := mul_le_mul_of_nonneg_left hT (show 0 ≤ t^2/r by positivity)
  have hq := mul_le_mul_of_nonneg_left (square_sum_bound f) hr.le
  linarith only [he, he', hq]

end WedgeGrid
end
end Sixteen
end

end
