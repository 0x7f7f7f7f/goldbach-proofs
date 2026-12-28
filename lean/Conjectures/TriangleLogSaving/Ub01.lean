import Mathlib

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

abbrev F := ZMod 2

def den (V : Type) [Fintype V] : ℝ := Fintype.card V

lemma den_pos (V : Type) [Fintype V] [Nonempty V] : 0 < den V := by
  unfold den
  positivity

lemma av_trans {D : Type} [Fintype D] (f : D → ℝ) (g : V → D → D)
    (hg : ∀ t, Function.Bijective (g t)) :
    ∑ x, f x = (∑ x, ∑ t, f (g t x)) / den V := by
  rw [sum_comm]
  have he (t : V) : ∑ x, f (g t x) = ∑ x, f x := Equiv.sum_comp (Equiv.ofBijective _ (hg t)) f
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_div_cancel_left₀ _ (den_pos V).ne').symm

lemma trans_row (i : I) (t : V) : Function.Bijective (fun r : I → V =>
    fun j => r j + if j=i then t else 0) := by
  simpa [Pi.add_def] using (Equiv.addRight (fun j => if j=i then t else (0:V))).bijective
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

lemma row_bound (A : I → V → ℝ) (ha : ∀ i v, 0 ≤ A i v) (U : Finset I)
    (S : Finset V) (i : I) (hi : i ∈ U) (C : ℝ)
    (hc : ∀ v : V, (∑ t : V, if v+t ∈ S then A i t else 0) ≤ C) :
    (∑ r : I → V, if (∑ j ∈ U, r j) ∈ S then ∏ j, A j (r j) else 0) ≤
      C * (∏ j ∈ univ.erase i, ∑ a, A j a) := by
  let B (j : I) (a : V) := if j=i then (1:ℝ) else A j a
  have e : ∑ r : I → V, ∏ j ∈ univ.erase i, A j (r j) =
      den V * (∏ j ∈ univ.erase i, ∑ a, A j a) := by
    have f (r : I → V) : ∏ j, B j (r j) = ∏ j ∈ univ.erase i, A j (r j) := by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      simp only [B, ite_true, one_mul]
      exact prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
    simp_rw [← f]
    rw [← Fintype.prod_sum B, ← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [B,den]
    · exact prod_congr rfl fun j hj => by simp [B,(mem_erase.mp hj).1]
  rw [av_trans _ _ (trans_row i), div_le_iff₀ (den_pos V)]
  refine le_trans ?_ (show C * (∑ r : I → V, ∏ j ∈ univ.erase i, A j (r j)) ≤ _ by rw [e];exact le_of_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc ((∑ j ∈ U, r j)-r i)) (prod_nonneg fun j _ => ha j (r j)))
  rw [sum_mul, ← Equiv.sum_comp (Equiv.addLeft (r i)) (fun t : V =>
      (if (∑ j ∈ U,r j)-r i+t ∈ S then A i t else 0) * ∏ j ∈ univ.erase i, A j (r j))]
  apply le_of_eq
  apply sum_congr rfl
  intro t _
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left hi, show (Equiv.addLeft (r i)) t = r i+t from rfl, show (∑ j ∈ U,r j)-r i+(r i+t) = (∑ j ∈ U,r j)+t by abel, ite_mul, zero_mul]
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [ite_true]
  congr 1
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

lemma shift_card (S : Finset V) (v : V) :
    ∑ t : V, (if v+t ∈ S then (1:ℝ) else 0) = S.card := by
  have h := Equiv.sum_comp (Equiv.addLeft v) (fun x : V => if x ∈ S then (1:ℝ) else 0)
  exact h.trans (by simp)

lemma slice (A : V → ℝ) (ha : ∑ t, A t ^ 2 ≤ 1 / den V)
    (S : Finset V) (v : V) :
    (∑ t : V, if v+t ∈ S then A t else 0) ≤ Real.sqrt (S.card / den V) := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun t : V => if v+t ∈ S then (1:ℝ) else 0) A
  simp only [ite_mul,one_mul,zero_mul,ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0), shift_card] at h
  exact Real.le_sqrt_of_sq_le ((h.trans (mul_le_mul_of_nonneg_left ha (by positivity))).trans_eq (by ring))

def changeAt (A : I → V → ℝ) (i j : I) (k : I) (v : V) :=
  if k = i then (1:ℝ) else if k = j then (A k v)^2 else A k v

lemma pair_half (A : I → V → ℝ) (ha : ∀ i v, 0 ≤ A i v) (U : Finset I)
    (S : Finset V) (hs : ∀ k, ∑ v, A k v ≤ 1)
    (hq : ∀ k ∈ U, ∑ v, A k v ^ 2 ≤ 1 / den V)
    (i j : I) (hi : i ∈ U) (hj : j ∈ U) (hn : j ≠ i) :
    (∑ r : I → V, if (∑ k ∈ U, r k) ∈ S then ∏ k, changeAt A i j k (r k) else 0) ≤
      (S.card:ℝ) / den V := by
  have hn' : ∀ k v, 0 ≤ changeAt A i j k v := by
    intro k v
    unfold changeAt
    split_ifs <;> first | positivity | exact ha k v
  refine le_trans (row_bound _ hn' U S i hi S.card (fun v => by simp only [changeAt, ite_true, shift_card,le_refl])) ?_
  rw [← mul_prod_erase _ _ (mem_erase.mpr ⟨hn,mem_univ j⟩),div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_of_le_one_right (sum_nonneg fun t _ => hn' j t) ?_).trans ?_
  · refine prod_le_one₀ (fun k _ => sum_nonneg fun t _ => hn' k t) ?_
    intro k hk
    simpa [changeAt, (mem_erase.mp hk).1, (mem_erase.mp (mem_erase.mp hk).2).1] using hs k
  · simpa [changeAt,hn] using hq j hj
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

lemma pair_sum (A : I → V → ℝ) (ha : ∀ i v, 0 ≤ A i v) (U : Finset I)
    (S : Finset V) (hs : ∀ k, ∑ v, A k v ≤ 1)
    (hq : ∀ k ∈ U, ∑ v, A k v ^ 2 ≤ 1 / den V) (hu : U.Nonempty) :
    (∑ r : I → V, if (∑ k ∈ U, r k) ∈ S then ∏ k, A k (r k) else 0) ≤
      S.card / den V + if U.card=1 then Real.sqrt (S.card / den V) else 0 := by
  by_cases h : U.card=1
  · obtain ⟨i,hi⟩ := hu
    rw [ite_eq_left h]
    refine (row_bound A ha U S i hi _ (slice (A i) (hq i hi) S)).trans ?_
    refine le_trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (prod_le_one₀ (fun k _ =>
      sum_nonneg fun v _ => ha k v) fun k _ => hs k)) ?_
    exact le_add_of_nonneg_left (div_nonneg (by positivity) (den_pos V).le)
  rw [ite_eq_right h, add_zero]
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < U.card by have := hu.card_pos; omega)
  have hi' := pair_half A ha U S hs hq i j hi hj hij.symm
  have hj' := pair_half A ha U S hs hq j i hj hi hij
  refine le_of_mul_le_mul_left ?_ (two_pos (α:=ℝ))
  rw [two_mul,two_mul]
  refine le_trans ?_ (add_le_add hi' hj')
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  split_ifs
  · have he : ∀ f : I → ℝ, ∏ k, f k = f i * (f j * ∏ k ∈ (univ.erase i).erase j, f k) := by
      intro f
      rw [← mul_prod_erase _ f (mem_univ i),← mul_prod_erase _ f (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)]
    have h1 (a b : I) (ha' : a ∈ ({i,j} : Finset I)) (hb' : b ∈ ({i,j} : Finset I)) :
        ∏ k ∈ (univ.erase i).erase j, changeAt A a b k (r k) =
        ∏ k ∈ (univ.erase i).erase j, A k (r k) := by
      apply prod_congr rfl
      intro k hk
      have hu' : k ∉ ({i,j} : Finset I) := by simp_all only [mem_erase,mem_insert,mem_singleton]; tauto
      simp [changeAt, show k ≠ a from fun heq => hu' (heq ▸ ha'),
        show k ≠ b from fun heq => hu' (heq ▸ hb')]
    rw [he,he (fun k => changeAt A i j k (r k)),he (fun k => changeAt A j i k (r k)),
      h1 i j (by simp) (by simp),h1 j i (by simp) (by simp)]
    simp only [changeAt,ite_true, ite_eq_right hij, ite_eq_right hij.symm,one_mul]
    nlinarith [mul_nonneg (sq_nonneg (A i (r i) - A j (r j)))
      (prod_nonneg (s:=(univ.erase i).erase j) (f:=fun k => A k (r k)) fun k _ => ha k (r k))]
  · exact le_rfl
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

abbrev T := F × F
def sg (a : F) : ℝ := if a = 0 then 1 else -1

lemma sg_add (a b : F) : sg (a+b) = sg a * sg b := by
  have hf : ∀ x : F, x = 0 ∨ x = 1 := by decide
  rcases hf a with rfl|rfl <;> rcases hf b with rfl|rfl <;> norm_num [sg,show (1:F)+1=0 by decide]
  decide

lemma sg_abs (a : F) : |sg a| = 1 := by
  unfold sg
  split <;> norm_num

omit [Fintype I] in
lemma sg_sum (U : Finset I) (d : I → F) :
    sg (∑ i ∈ U, d i) = ∏ i ∈ U, sg (d i) := by
  induction U using Finset.induction_on with
  | empty => simp [sg]
  | @insert i U hi ih => rw [sum_insert hi,prod_insert hi,sg_add,ih]

def coef (U : Finset I) (A : (I → T) → ℝ) :=
  (∑ t : I → T, A t * sg (∑ i ∈ U,(t i).2)) / den (I → T)

lemma coef_bound (U : Finset I) (A : (I → T) → ℝ)
    (ha : ∀ t, |A t| ≤ 1/2) : |coef U A| ≤ 1/2 := by
  rw [coef,abs_div,abs_of_pos (den_pos _),div_le_iff₀ (den_pos _)]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans (sum_le_sum (g:=fun _ => (1/2:ℝ)) ?_) ?_
  · intro t _
    rw [abs_mul, sg_abs,mul_one]
    exact ha t
  · rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
    exact le_rfl

lemma add_sum (v : V) (f : V → ℝ) : ∑ t, f (t+v) = ∑ t, f t := Equiv.sum_comp (Equiv.addRight v) f

lemma coef_vanish (U : Finset I) (A : (I → T) → ℝ) (d : I → F)
    (ha : ∀ t, A (t + fun i => (0,d i)) = A t) (h : (∑ i ∈ U,d i) ≠ 0) :
    coef U A = 0 := by
  let f (t : I → T) := A t * sg (∑ i ∈ U,(t i).2)
  have he (t : I → T) : f (t + fun i => (0,d i)) = -f t := by
    simp only [f,ha,Pi.add_apply,Prod.snd_add,sum_add_distrib,sg_add]
    rw [show sg (∑ i ∈ U,d i) = -1 by simp [sg,h]]
    ring
  have hz := add_sum (V:=I → T) (fun i : I => ((0:F),d i)) f
  simp_rw [he,sum_neg_distrib] at hz
  exact div_eq_zero_iff.mpr (Or.inl (show ∑ t, f t = 0 by linarith))
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

variable [Module F V]

def Hidden (E : Finset I) (b : I → V) (A : (I → V) → (I → T) → ℝ) : Prop :=
  ∀ r (d : I → F), (∀ J : Finset I, (∑ i ∈ J, if i ∈ E then b i else r i) = 0 →
    (∑ i ∈ J, if i ∈ E then 0 else d i) = 0) → ∀ t, A r (t + fun i => (0,d i)) = A r t

omit [Module F V] [Fintype V] in
lemma fixed_zero (E : Finset I) (b : I → V) (A : (I → V) → (I → T) → ℝ)
    (ha : Hidden E b A) (r : I → V) (U : Finset I) (h : ¬ U ⊆ univ \ E) :
    coef U (A r) = 0 := by
  obtain ⟨i,hi,he⟩ := not_subset.mp h
  have he' : i ∈ E := by simpa using he
  apply coef_vanish U (A r) (fun j => if j=i then 1 else 0)
  · apply ha r
    intro J _
    apply sum_eq_zero
    intro j _
    by_cases hji : j=i
    · simp [hji,he']
    · simp [hji]
  · simp [sum_ite_eq',hi]

omit [Fintype V] in
lemma outside_zero (E : Finset I) (b : I → V) (A : (I → V) → (I → T) → ℝ)
    (ha : Hidden E b A) (r : I → V) (U : Finset I)
    (h : (∑ i ∈ U,r i) ∉ Submodule.span F (↑(E.image b) : Set V)) :
    coef U (A r) = 0 := by
  obtain ⟨φ,hφ,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  apply coef_vanish U (A r) (fun i => φ (r i))
  · apply ha r
    intro J hJ
    have he := congrArg φ hJ
    rw [map_sum,map_zero] at he
    refine Eq.trans (sum_congr rfl ?_) he
    intro i _
    split
    · rename_i hi
      symm
      apply Submodule.mem_bot F |>.mp
      rw [← hz]
      exact ⟨b i,Submodule.subset_span (mem_image_of_mem b hi),rfl⟩
    · rfl
  · rwa [← map_sum]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

def wAvg (P G : V → ℝ) (A : (I → V) → (I → T) → ℝ) :=
  ∑ r : I → V, (∑ t : I → T, A r t *
    ∏ i, (sg (t i).2 * G (r i) + P (r i))) / den (I → T)

def piece (P G : V → ℝ) (A : (I → V) → (I → T) → ℝ) (U : Finset I) :=
  ∑ r : I → V, coef U (A r) * ((∏ i ∈ U, G (r i)) * ∏ i ∈ univ \ U, P (r i))

omit [AddCommGroup V] in
lemma expand (P G : V → ℝ) (A : (I → V) → (I → T) → ℝ) :
    wAvg P G A - wAvg P 0 A = ∑ U ∈ univ.powerset.erase ∅, piece P G A U := by
  have h : wAvg P G A = ∑ U ∈ univ.powerset, piece P G A U := by
    unfold wAvg piece
    rw [sum_comm (s:=univ.powerset)]
    apply sum_congr rfl
    intro r _
    simp_rw [prod_add, mul_sum]
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro U _
    unfold coef
    rw [div_mul_eq_mul_div,sum_mul]
    simp_rw [prod_mul_distrib, ← sg_sum]
    congr 1
    apply sum_congr rfl
    intro t _
    ring
  rw [h,← add_sum_erase _ _ (show ∅ ∈ (univ : Finset I).powerset by simp)]
  have he : piece P G A ∅ = wAvg P 0 A := by
    simp only [piece,coef,wAvg,sum_empty,sg,ite_true,prod_empty,sdiff_empty,one_mul,
      Pi.zero_apply,mul_zero,zero_add,mul_one,div_mul_eq_mul_div,sum_mul]
  rw [he,add_sub_cancel_left]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

lemma piece_bound [Module F V] (P G : V → ℝ) (hp : ∀ v, 0 ≤ P v) (hs : ∑ v,P v ≤ 1)
    (hg : ∑ v, (3*|G v|)^2 ≤ 1 / den V)
    (E : Finset I) (b : I → V) (A : (I → V) → (I → T) → ℝ)
    (ha : Hidden E b A) (hb : ∀ r t, |A r t| ≤ 1/2) (U : Finset I) (hu : U.Nonempty)
    (S : Finset V) (hS : ∀ x : V, x ∈ Submodule.span F (↑(E.image b) : Set V) → x ∈ S) :
    |piece P G A U| ≤ ((1/3:ℝ)^U.card / 2) *
      (S.card / den V + if U.card = 1 then Real.sqrt (S.card / den V) else 0) := by
  let H (i : I) (v : V) := if i ∈ U then 3 * |G v| else P v
  have hh (i : I) (v : V) : 0 ≤ H i v := by
    unfold H
    split
    · positivity
    · exact hp v
  have ht (i : I) : ∑ v,H i v ≤ 1 := by
    by_cases hi : i ∈ U
    · have h := slice _ hg univ 0
      simpa [H,hi,← show den V = (Fintype.card V : ℝ) from rfl, (den_pos V).ne'] using h
    · simpa [H,hi] using hs
  have hq (i : I) (hi : i ∈ U) : ∑ v,H i v ^ 2 ≤ 1 / den V := by simpa [H,hi] using hg
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_sum H hh U S ht hq hu) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  split
  next =>
    have hprod : ∏ k, H k (r k) =
        (3:ℝ)^U.card * ((∏ i ∈ U, |G (r i)|) * ∏ i ∈ univ \ U, P (r i)) := by
      rw [← prod_sdiff (subset_univ U),← mul_assoc, ← prod_const, ← prod_mul_distrib]
      rw [mul_comm (∏ i ∈ univ \ U, H i (r i))]
      congr 1
      · exact prod_congr rfl fun i hi => ite_eq_left hi
      · exact prod_congr rfl fun i hi => ite_eq_right (mem_sdiff.mp hi).2
    rw [hprod,← mul_assoc ((1/3:ℝ)^U.card / 2),div_mul_eq_mul_div,← mul_pow]
    norm_num only [show (1/3:ℝ)*3=1 by norm_num,one_pow]
    rw [abs_mul,abs_mul,abs_prod,abs_prod]
    simp_rw [abs_of_nonneg (hp _)]
    exact mul_le_mul_of_nonneg_right (coef_bound U (A r) (hb r))
      (mul_nonneg (prod_nonneg fun _ _ => abs_nonneg _) (prod_nonneg fun _ _ => hp _))
  next h =>
    rw [outside_zero E b A ha r U (fun hh' => h (hS _ hh')),zero_mul,abs_zero,mul_zero]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

omit [Fintype I] in
lemma sum_cost (D : Finset I) (q : ℝ) :
    (∑ U ∈ D.powerset, ((1/3:ℝ)^U.card / 2) *
      (q + if U.card = 1 then Real.sqrt q else 0)) =
      (D.card:ℝ) * Real.sqrt q / 6 + (4/3:ℝ)^D.card * q / 2 := by
  have h : ∑ U ∈ D.powerset, (1/3:ℝ)^U.card = (4/3:ℝ)^D.card := by
    simpa only [prod_const,one_pow,mul_one,show (1/3:ℝ)+1 = 4/3 by norm_num] using
      (prod_add (fun _ => (1/3:ℝ)) (fun _ => 1) D).symm
  have hs : (D.powerset.filter (fun U => U.card = 1)).card = D.card := by
    have he : D.powerset.filter (fun U => U.card = 1) = powersetCard 1 D := by
      ext U
      simp
    rw [he,card_powersetCard,Nat.choose_one_right]
  simp_rw [mul_add,mul_ite,mul_zero]
  rw [sum_add_distrib,← sum_mul,← sum_div,h, ← sum_filter]
  rw [sum_congr (s₁:=D.powerset.filter (fun U => U.card=1)) rfl
    (g:=fun _ => (1/3:ℝ)^1 / 2 * Real.sqrt q)
    (fun U hU => by rw [(mem_filter.mp hU).2]),sum_const,hs,nsmul_eq_mul]
  ring

omit [Fintype I] in
lemma span_card [Module F V] (E : Finset I) (b : I → V) :
    ∃ S : Finset V, S.card ≤ 2^E.card ∧
      ∀ x : V, x ∈ Submodule.span F (↑(E.image b) : Set V) → x ∈ S := by
  let W := Submodule.span F (↑(E.image b) : Set V)
  refine ⟨(W : Set V).toFinset,?_,fun x hx => Set.mem_toFinset.mpr hx⟩
  rw [Set.toFinset_card,Module.card_eq_pow_finrank (K:=F),ZMod.card]
  apply Nat.pow_le_pow_right (by decide)
  exact (finrank_span_finset_le_card (R:=F) (E.image b)).trans card_image_le
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

lemma algebra_bound (s e m d : ℕ) (hm : m+1 = e+s) (hd : d ≤ 2^e)
    (_hs : 1 ≤ s) :
    s * Real.sqrt ((d:ℝ)/2^m) / 6 + (4/3:ℝ)^s*((d:ℝ)/2^m)/2 ≤
      (s:ℝ)*(2:ℝ)^(-((s:ℝ)-1)/2)/6 + (2/3:ℝ)^s := by
  have hq : (d:ℝ)/2^m ≤ (2:ℝ)/2^s := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hd' : (d:ℝ) ≤ (2:ℝ)^e := by exact_mod_cast hd
    refine (mul_le_mul_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ 2^s)).trans_eq ?_
    rw [← pow_add,← hm,pow_succ,mul_comm]
  have he : Real.sqrt ((2:ℝ)/2^s) = (2:ℝ)^(-((s:ℝ)-1)/2) := by
    rw [show -((s:ℝ)-1)/2 = (1-s)*(1/2) by ring,Real.rpow_mul (by norm_num),
      Real.rpow_sub (by norm_num),Real.rpow_one,Real.rpow_natCast, Real.sqrt_eq_rpow]
  refine add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hq).trans_eq he) (by positivity)) (by positivity)) ?_
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (4/3:ℝ)^s)) (by positivity)) ?_
  rw [show (2/3:ℝ)= (4/3:ℝ)/2 by norm_num,div_pow (4/3:ℝ)]
  exact le_of_eq (by ring)
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V : Type} [Fintype I] [Fintype V] [AddCommGroup V]

lemma abstract_bound [Module F V] (P G : V → ℝ) (hp : ∀ v, 0 ≤ P v) (hs : ∑ v,P v ≤ 1)
    (hg : ∑ v, (3*|G v|)^2 ≤ 1 / den V)
    (E : Finset I) (b : I → V) (A : (I → V) → (I → T) → ℝ)
    (ha : Hidden E b A) (hb : ∀ r t, |A r t| ≤ 1/2)
    (s : ℕ) (he : s = Fintype.card I - E.card) (h1 : 1 ≤ s)
    (hd : Fintype.card V = 2^(Fintype.card I-1)) :
    |wAvg P G A - wAvg P 0 A| ≤ (s:ℝ)*(2:ℝ)^(-((s:ℝ)-1)/2)/6 + (2/3:ℝ)^s := by
  obtain ⟨S,hS,hT⟩ := span_card E b
  let D := univ \ E
  have hD : D.card = s := by simp [D,card_sdiff_of_subset,he]
  let q : ℝ := S.card / den V
  let cost (U : Finset I) := ((1/3:ℝ)^U.card / 2) *
      (q + if U.card = 1 then Real.sqrt q else 0)
  have heq : ∑ U ∈ D.powerset.erase ∅, piece P G A U =
      ∑ U ∈ univ.powerset.erase ∅, piece P G A U := by
    apply sum_subset
    · intro U hU
      simp [(mem_erase.mp hU).1]
    · intro U hU hn
      have hnot : ¬ U ⊆ D := fun hu => hn (mem_erase.mpr ⟨(mem_erase.mp hU).1,mem_powerset.mpr hu⟩)
      exact sum_eq_zero fun r _ => by rw [fixed_zero E b A ha r U hnot,zero_mul]
  rw [expand,← heq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=cost) fun U hu =>
    piece_bound P G hp hs hg E b A ha hb U (nonempty_iff_ne_empty.mpr (mem_erase.mp hu).1) S hT).trans ?_)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset ∅ D.powerset) ?_) ?_
  · intro U _ _
    have hq : 0 ≤ q := div_nonneg (by positivity) (den_pos _).le
    unfold cost
    split <;> positivity
  unfold cost q den
  rw [sum_cost,hD,hd,Nat.cast_pow,Nat.cast_ofNat]
  exact algebra_bound _ _ _ _ (by omega) hS h1
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def mass (f : X → Y) (y : Y) := (∑ x, if f x = y then (1:ℝ) else 0) / den X

omit [Fintype Y] in
lemma mass_nonneg (f : X → Y) (y : Y) : 0 ≤ mass f y := by
  unfold mass den
  positivity

lemma mass_sum [Nonempty X] (f : X → Y) : ∑ y, mass f y = 1 := by
  unfold mass
  rw [← sum_div,sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact div_self (den_pos X).ne'

lemma push (f : X → Y) (A : (I → Y) → ℝ) :
    (∑ x : I → X, A (fun i => f (x i))) / den (I → X) =
      ∑ y : I → Y, A y * ∏ i, mass f (y i) := by
  have hm (y : I → Y) : (∏ i, mass f (y i)) =
      (∑ x : I → X, if (fun i => f (x i)) = y then (1:ℝ) else 0) / den (I → X) := by
    unfold mass
    rw [prod_div_distrib,prod_const,card_univ,Fintype.prod_sum]
    simp [prod_boole,funext_iff,den]
  simp_rw [hm,← mul_div_assoc,mul_sum,mul_ite,mul_one,mul_zero]
  rw [← sum_div,sum_comm (s:=univ) (t:=univ)]
  simp

lemma split_sum (f : (I → X) → (I → Y) → ℝ) :
    ∑ u : I → X × Y, f (fun i => (u i).1) (fun i => (u i).2) = ∑ x, ∑ y,f x y := by
  exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => Y))
    (fun p => f p.1 p.2)).trans (Fintype.sum_prod_type _)
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

lemma via_weight (r : X → V) (t : X → T) (P G : V → ℝ)
    (h : ∀ v z, mass (fun x => (r x,t x)) (v,z) = (sg z.2 * G v + P v) / den T)
    (A : (I → V) → (I → T) → ℝ) :
    (∑ x : I → X,A (fun i => r (x i)) (fun i => t (x i))) / den (I → X) = wAvg P G A := by
  have hp := push (fun x => (r x,t x)) (fun a : I → V × T =>
    A (fun i => (a i).1) (fun i => (a i).2))
  refine hp.trans ?_
  refine (split_sum (fun b y => A b y * ∏ i, mass (fun x => (r x,t x)) (b i,y i))).trans ?_
  unfold wAvg
  simp_rw [h,prod_div_distrib,prod_const,card_univ,← mul_div_assoc]
  simp [← sum_div,den]

lemma den_prod : den (I → X × Y) = den (I → X) * den (I → Y) := by
  simp [den,mul_pow]

lemma redraw (r : X → V) (A : (I → V) → (I → T) → ℝ) :
    (∑ x : I → X, ∑ y : I → T, A (fun i => r (x i)) y) / (den (I → X)*den (I → T)) =
      wAvg (mass r) 0 A := by
  have h (v : V) (z : T) :
      mass (fun x : X × T => (r x.1,x.2)) (v,z) = (sg z.2 * (0:V → ℝ) v + mass r v) / den T := by
    simp only [mass,Pi.zero_apply,mul_zero,zero_add]
    rw [Fintype.sum_prod_type, div_div]
    congr 1
    · apply sum_congr rfl
      intro x _
      by_cases hx : r x = v <;> simp [hx]
    · simp [den]
  rw [← den_prod, ← split_sum (fun x y => A (fun i => r (x i)) y)]
  exact via_weight (fun x : X × T => r x.1) Prod.snd _ _ h A
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

lemma sumF (f : F → ℝ) : ∑ z,f z = f 0 + f 1 := by
  have h : (univ : Finset F) = {0,1} := by decide
  rw [h,sum_insert (by decide : (0:F) ∉ ({1} : Finset F)),sum_singleton]

omit [Fintype V] in
lemma joint_weight (r : X → V) (t : X → T) (R : V → F → ℝ)
    (h : ∀ v z, mass (fun x => (r x,t x)) (v,z) = R v z.2 / 4) (v : V) (z : T) :
    mass (fun x => (r x,t x)) (v,z) =
      (sg z.2 * ((R v 0 - R v 1)/2) + mass r v) / den T := by
  have hm : mass r v = ∑ y : T, mass (fun x => (r x,t x)) (v,y) := by
    unfold mass
    rw [← sum_div,sum_comm]
    congr 1
    apply sum_congr rfl
    intro x _
    by_cases hx : r x = v <;> simp [hx]
  rw [hm,h]
  simp_rw [h]
  rw [Fintype.sum_prod_type,sumF,sumF]
  have hz : z.2 = 0 ∨ z.2 = 1 := (by decide : ∀ x : F, x=0 ∨ x=1) _
  rcases hz with hz|hz <;> norm_num [sg,hz,den] <;> ring

lemma center [Nonempty X] (a : X → ℝ) :
    (∑ x,(a x-1/2)) / den X = (∑ x,a x) / den X - 1/2 := by
  rw [sum_sub_distrib,sub_div,sum_const,card_univ,nsmul_eq_mul]
  exact congrArg (fun z => (∑ x,a x) / den X - z) (mul_div_cancel_left₀ _ (den_pos X).ne')
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

lemma sample_bound [Nonempty X] [AddCommGroup V] [Module F V]
    (r : X → V) (t : X → T) (R : V → F → ℝ)
    (h : ∀ v z, mass (fun x => (r x,t x)) (v,z) = R v z.2 / 4)
    (hg : ∑ v, (3*|(R v 0 - R v 1)/2|)^2 ≤ 1 / den V)
    (E : Finset I) (b : I → V) (A : (I → V) → (I → T) → ℝ)
    (ha : Hidden E b A) (hb : ∀ u y, |A u y-1/2| ≤ 1/2)
    (s : ℕ) (he : s = Fintype.card I - E.card) (h1 : 1 ≤ s)
    (hd : Fintype.card V = 2^(Fintype.card I-1)) :
    |(∑ x : I → X,A (fun i => r (x i)) (fun i => t (x i))) / den (I → X) -
    (∑ x : I → X, ∑ y : I → T, A (fun i => r (x i)) y) / (den (I → X)*den (I → T))| ≤
      (s:ℝ)*(2:ℝ)^(-((s:ℝ)-1)/2)/6 + (2/3:ℝ)^s := by
  let B (u : I → V) (y : I → T) := A u y - 1/2
  have hB : Hidden E b B := fun u d hu y => by simp only [B,ha u d hu y]
  have h' := abstract_bound (mass r) (fun v => (R v 0 - R v 1)/2)
    (mass_nonneg r) (mass_sum r).le hg E b B hB hb s he h1 hd
  rw [← via_weight r t _ _ (joint_weight r t R h) B, ← redraw r B] at h'
  have aux := center (fun u : (I → X) × (I → T) => A (fun i => r (u.1 i)) u.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun u : (I → X) × (I → T) =>
    A (fun i => r (u.1 i)) u.2),show den ((I → X) × (I → T)) =
    den (I → X) * den (I → T) by simp [den]] at aux
  unfold B at h'
  rw [center,aux,sub_sub_sub_cancel_right] at h'
  exact h'
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def mix (b : ℝ) (x : F) : ℝ := (1+sg x*b)/2

def law (b : I → ℝ) (r : I → F) := ∏ i, mix (b i) (r i)

lemma cross [DecidableEq I] (b c : I → ℝ) :
    den (I → F) * (∑ r, law b r * law c r) = ∏ i, (1 + b i * c i) := by
  have hd : den (I → F) = ∏ _ : I, (2:ℝ) := by simp [den,F,ZMod.card]
  unfold law
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => mix (b i) x * mix (c i) x),hd,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [sumF]
  norm_num [mix,sg]
  ring

omit [Fintype I] in
lemma prod_bound (b : I → ℝ) (D : Finset I) :
    (1 - ∑ i ∈ D,b i ^ 2) * (∏ i ∈ D, (1 + b i ^ 2)) ≤ 1 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    rw [sum_insert hi,prod_insert hi,← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg (fun k _ => by positivity))) ih
    have hh : 0 ≤ ∑ k ∈ D,b k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_nonneg hh (sq_nonneg (b i)),sq_nonneg (b i ^ 2)]

omit [Fintype I] in
lemma prod_diff (b c : I → ℝ) (D : Finset I) (hs : ∀ i,c i^2 = b i^2) :
    (∏ i ∈ D,(1+b i^2)) - (∏ i ∈ D,(1+b i*c i)) ≤
      (∑ i ∈ D,(b i^2 - b i*c i)) * (∏ i ∈ D,(1+b i^2)) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    rw [sum_insert hi,prod_insert hi, prod_insert hi]
    have he (k : I) : |1+b k*c k| ≤ 1+b k^2 := by
      rw [abs_le]
      constructor <;> nlinarith [hs k,sq_nonneg (b k-c k),sq_nonneg (b k+c k)]
    have hle : (∏ k ∈ D,(1+b k*c k)) ≤ ∏ k ∈ D,(1+b k^2) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_prod]
      exact prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => he k
    have hP : 0 ≤ ∏ k ∈ D,(1+b k^2) := prod_nonneg fun _ _ => by positivity
    have hq : 0 ≤ b i^2-b i*c i := by linarith [(abs_le.mp (he i)).2]
    linarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ 1+b i^2 by positivity),
      mul_le_mul_of_nonneg_left hle hq, mul_nonneg (mul_nonneg hq (sq_nonneg (b i))) hP]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

lemma law_bound [DecidableEq I] (b c : I → ℝ) (hs : ∀ i,c i^2 = b i^2)
    (h0 : ∑ i, b i^2 ≤ 1 / 4) (h1 : ∑ i,(b i^2 - b i*c i) ≤ 1 / 6) :
    ∑ r, (3*|(law b r - law c r)/2|)^2 ≤ 1 / den (I → F) := by
  have hp : 0 ≤ ∏ k, (1+b k^2) := prod_nonneg fun _ _ => by positivity
  have hu : (∏ i,(1+b i^2)) ≤ 4/3 := by
    linarith [prod_bound b univ,mul_le_mul_of_nonneg_right h0 hp]
  have hd : (∏ i,(1+b i^2)) - (∏ i,(1+b i*c i)) ≤ 2/9 := by
    linarith [prod_diff b c univ hs,mul_le_mul_of_nonneg_right h1 hp]
  have he (r : I → F) : (3*|(law b r - law c r)/2|)^2 =
      (9/4:ℝ) * (law b r * law b r + law c r * law c r - 2*(law b r * law c r)) := by
    rw [mul_pow,sq_abs]
    ring
  have hc := cross c c
  have hb := cross b b
  simp_rw [← sq,hs] at hc
  simp_rw [← sq] at hb
  simp_rw [he]
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,← mul_sum,le_div_iff₀ (den_pos _)]
  simp_rw [← sq]
  linarith only [hc,hb,hd,cross b c]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

lemma telescopic (S : Finset ℕ) (b : ℕ → ℝ) (h L : ℕ) (hh : 0 < h) (hL : 2+h < L)
    (hs : ∀ p ∈ S, L ≤ p)
    (hd : ∀ p ∈ S, ∀ q ∈ S, p < q → p + 2*h ≤ q)
    (hb : ∀ p ∈ S, |b p| ≤ 1/((p:ℝ)-2)) :
    ∑ p ∈ S,b p ^ 2 ≤ 1 / (2*(h:ℝ)*(L-2-(h:ℝ))) := by
  have aux (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
      (1/(a+t))^2 + 1/(2*t*(a+2*t)) ≤ 1/(2*t*a) := by
    field_simp
    linarith [pow_pos ht 3]
  induction S using Finset.induction_on_min generalizing L with
  | empty =>
    have hL' : (2:ℝ)+h < L := by exact_mod_cast hL
    have : (0:ℝ) < L-2-(h:ℝ) := by linarith
    rw [sum_empty]
    positivity
  | insert p S hp ih =>
    have hpl := hs p (mem_insert_self p S)
    have hpl' : (L:ℝ) ≤ p := by exact_mod_cast hpl
    have hL' : (2:ℝ)+h < L := by exact_mod_cast hL
    have hm : (0:ℝ) < L-2-(h:ℝ) := by linarith
    have hq : (0:ℝ) < p-2-(h:ℝ) := by linarith
    have hin : p ∉ S := fun h => (hp p h).false
    have hsub : S ⊆ insert p S := subset_insert _ _
    rw [sum_insert hin]
    refine (add_le_add (sq_le_sq.mpr (le_trans (hb p (mem_insert_self p S)) (le_abs_self _)))
      (ih (p+2*h) (by omega) (fun q hq' => hd p (mem_insert_self p S) q (hsub hq') (hp q hq'))
        (fun a ha c hc => hd a (hsub ha) c (hsub hc)) (fun a ha => hb a (hsub ha)))).trans ?_
    refine le_trans ?_ (one_div_le_one_div_of_le (by positivity : 0 < 2*(h:ℝ)*(L-2-(h:ℝ)))
      (mul_le_mul_of_nonneg_left (show (L:ℝ)-2-h ≤ (p:ℝ)-2-h by linarith) (by positivity)))
    push_cast
    convert aux _ (h:ℝ) hq (by positivity) using 1
    ring_nf
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def twist (b : ℕ → ℝ) (d : F) (p : ℕ) := if p % 4 = 3 then sg d * b p else b p

def distribution (S : Finset ℕ) (b : ℕ → ℝ) (v : S → F) (d : F) :=
  law (fun p : S => twist b d p) v

lemma dist_bound (S : Finset ℕ) (b : ℕ → ℝ) (h2 : b 2 = 0)
    (hp : ∀ p ∈ S, p ≠ 2 → 5 ≤ p ∧ p % 2 = 1 ∧ |b p| ≤ 1/((p:ℝ)-2)) :
    ∑ v, (3*|(distribution S b v 0 - distribution S b v 1)/2|)^2 ≤ 1 / den (S → F) := by
  have h := law_bound (I:=↥S) (fun p : S => twist b 0 p) (fun p : S => twist b 1 p)
  suffices h0 : ∀ i : S, twist b 1 i ^ 2 = twist b 0 i ^ 2 by
    suffices h1 : (∑ i : S, twist b 0 i ^ 2) ≤ 1/4 by
      suffices h2' : (∑ i : S,(twist b 0 i^2 - twist b 0 i*twist b 1 i)) ≤ 1/6 by
        simpa only [distribution] using h h0 h1 h2'
      rw [← sum_subtype S (fun _ => Iff.rfl)
        (fun p => twist b 0 p ^ 2 - twist b 0 p * twist b 1 p)]
      have ht := telescopic (S.filter (fun p => p % 4=3)) b 2 7 (by decide) (by decide)
        (fun p h => by
          obtain ⟨h,h'⟩ := mem_filter.mp h
          have := (hp p h (by omega)).1
          omega)
        (fun p h q g hlt => by
          have := (mem_filter.mp h).2
          have := (mem_filter.mp g).2
          omega)
        (fun p h => by
          obtain ⟨h,h'⟩ := mem_filter.mp h
          exact (hp p h (by omega)).2.2)
      norm_num at ht
      have he (p : ℕ) : twist b 0 p ^ 2 - twist b 0 p * twist b 1 p =
          2 * (if p % 4=3 then b p ^ 2 else 0) := by
        unfold twist
        split <;> norm_num [sg] <;> ring
      simp_rw [he,← mul_sum,← sum_filter]
      linarith
    rw [← sum_subtype S (fun _ => Iff.rfl) (fun p => twist b 0 p ^ 2)]
    have ht := telescopic (S.erase 2) b 1 5 (by decide) (by decide)
      (fun p h => (hp p (mem_erase.mp h).2 (mem_erase.mp h).1).1)
      (fun p h q g hlt => by
        have := (hp p (mem_erase.mp h).2 (mem_erase.mp h).1).2.1
        have := (hp q (mem_erase.mp g).2 (mem_erase.mp g).1).2.1
        omega)
      (fun p h => (hp p (mem_erase.mp h).2 (mem_erase.mp h).1).2.2)
    have he : ∑ p ∈ S.erase 2, b p ^ 2 = ∑ p ∈ S,b p ^ 2 := by
      apply sum_subset (erase_subset _ _)
      intro p h hn
      have : p=2 := by simpa [h] using hn
      simp [this,h2]
    rw [he] at ht
    norm_num at ht
    simpa [twist,sg] using ht
  · intro i
    unfold twist
    split <;> norm_num [sg]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def qb (a q : ℕ) :=
  if ∃ x : ℕ, x < q ∧ (x*x) % q = a % q then (0:ℕ) else 1

lemma qb_mod (x p : ℕ) : qb (x % p) p = qb x p := by simp [qb]

lemma qb_sign (p : ℕ) [Fact p.Prime] (x : ℕ) :
    (quadraticChar (ZMod p) (x : ZMod p) : ℝ) =
    if x % p = 0 then 0 else sg (qb x p) := by
  have hz : (x : ZMod p) = 0 ↔ x % p=0 := by
    rw [← ZMod.val_eq_zero, ZMod.val_natCast]
  by_cases hx : x % p=0
  · rw [ite_eq_left hx,hz.mpr hx,quadraticChar_zero,Int.cast_zero]
  rw [ite_eq_right hx]
  have he : (∃ y : ℕ,y<p ∧ (y*y) % p=x % p) ↔ IsSquare (x:ZMod p) := by
    constructor
    · rintro ⟨y,_,hy⟩
      refine ⟨(y:ZMod p),?_⟩
      rw [← Nat.cast_mul]
      apply ZMod.val_injective
      simpa only [ZMod.val_natCast] using hy.symm
    · rintro ⟨y,hy⟩
      refine ⟨y.val,y.val_lt,?_⟩
      rw [← ZMod.val_natCast,← ZMod.val_natCast, Nat.cast_mul,ZMod.natCast_zmod_val,hy]
  unfold qb
  simp only [he]
  split
  next h =>
    rw [(quadraticChar_one_iff_isSquare (hz.not.mpr hx)).mpr h]
    simp [sg]
  next h =>
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr h]
    simp [sg]

lemma qb_balanced (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∑ x ∈ range p, (if x = 0 then (0:ℝ) else sg (qb x p)) = 0 := by
  have hz := quadraticChar_sum_zero (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
  have he : ∑ y : ZMod p, (quadraticChar (ZMod p) y : ℝ) = 0 := by exact_mod_cast hz
  refine Eq.trans ?_ he
  apply sum_bij (fun (x : ℕ) _ => (x : ZMod p))
  · simp
  · intro i hi j hj he'
    have hh := congrArg ZMod.val he'
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using hh
  · exact fun y _ => ⟨y.val,mem_range.mpr y.val_lt,ZMod.natCast_zmod_val y⟩
  · intro i hi
    rw [qb_sign,Nat.mod_eq_of_lt (mem_range.mp hi)]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def allowed (n p : ℕ) := ((range p).erase 0).erase (n % p)

def bias (n p : ℕ) : ℝ :=
  if p=2 then 0 else (∑ x ∈ allowed n p,sg (qb x p)) / (allowed n p).card

lemma allowed_card (n p : ℕ) : p ≤ (allowed n p).card + 2 := by
  unfold allowed
  rw [card_erase_eq_ite,card_erase_eq_ite,card_range]
  split_ifs <;> omega

lemma allowed_pos (n p : ℕ) (hp : 5 ≤ p) : 0 < ((allowed n p).card:ℝ) := by
  have : 0 < (allowed n p).card := by have := allowed_card n p;omega
  exact_mod_cast this

lemma bias_bound (n p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : |bias n p| ≤ 1 / ((p:ℝ)-2) := by
  have hz : ∑ x ∈ (range p).erase 0, sg (qb x p) = 0 := by
    have he := qb_balanced p hp
    rw [← add_sum_erase _ _ (mem_range.mpr (show 0 < p by omega)),ite_eq_left rfl,zero_add] at he
    refine Eq.trans (sum_congr rfl ?_) he
    intro x hx
    rw [ite_eq_right (mem_erase.mp hx).1]
  have he : |∑ x ∈ allowed n p,sg (qb x p)| ≤ 1 := by
    unfold allowed
    by_cases hn : n % p ∈ (range p).erase 0
    · rw [← sum_erase_add _ _ hn] at hz
      rw [eq_neg_of_add_eq_zero_left hz,abs_neg,sg_abs]
    · rw [erase_eq_of_notMem hn,hz,abs_zero]
      norm_num
  rw [bias,ite_eq_right (by omega : p ≠ 2),abs_div,abs_of_pos (allowed_pos n p hp)]
  have h : (p:ℝ) ≤ (allowed n p).card+2 := by exact_mod_cast allowed_card n p
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast hp
  exact (div_le_div_of_nonneg_right he (allowed_pos n p hp).le).trans (one_div_le_one_div_of_le (by linarith) (by linarith))
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def firstBit (x : ℕ) : F := if x % 8=3 ∨ x % 8=5 then 1 else 0
def tag (x : ℕ) : T := ((qb x 3 + if x % 4=3 then 1 else 0 : ℕ),qb x 3)
def raw (d : F) (p x : ℕ) : F := (qb x p : F) + if p % 4=3 then d else 0

lemma two_cases (a : F) : a=0 ∨ a=1 := (by decide : ∀ a : F, a=0 ∨ a=1) a

lemma sg_pair (a b : F) :
    (if a=b then (1:ℝ) else 0) = (1+sg b*sg a)/2 := by
  rcases two_cases a with rfl|rfl <;> rcases two_cases b with rfl|rfl <;> norm_num [sg]

lemma odd_local (n p : ℕ) (hp : 5 ≤ p) (v d : F) :
    (∑ x ∈ allowed n p, if raw d p x = v then (1:ℝ) else 0) =
      (allowed n p).card * mix (twist (bias n) d p) v := by
  have he (x : ℕ) : sg (raw d p x) =
      (if p % 4=3 then sg d else 1) * sg (qb x p) := by
    rw [raw,sg_add]
    split <;> simp [sg,mul_comm]
  simp_rw [sg_pair, he,← sum_div,sum_add_distrib, ← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  have hpos := allowed_pos n p hp
  unfold mix twist bias
  rw [ite_eq_right (by omega : p ≠ 2)]
  split <;> field_simp
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

def small : Finset ℕ := {1,5,7,11,13,17,19,23}
def md (p : ℕ) : ℕ := if p=2 then 24 else p
def localSet (n p : ℕ) := if p=2 then small else allowed n p
def fits (p : ℕ) (v : F) (z : T) (x : ℕ) : Prop :=
  if p=2 then firstBit x=v ∧ tag x=z else raw z.2 p x = v

lemma small_iff (x : ℕ) (h : x < 24) :
    x ∈ small ↔ x % 2 ≠ 0 ∧ x % 3 ≠ 0 := by
  simp [small]
  omega

lemma small_count (v : F) (z : T) :
    (∑ x ∈ small, if fits 2 v z x then (1:ℝ) else 0) = 1 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have h : ∀ a b c : F,
      (small.filter (fun x => firstBit x = a ∧ tag x = (b,c))).card = 1 := by decide
  simp only [fits,ite_true]
  exact_mod_cast h v z.1 z.2

lemma local_count (n p : ℕ) (hp : p=2 ∨ 5 ≤ p) (v : F) (z : T) :
    (∑ x ∈ localSet n p, if fits p v z x then (1:ℝ) else 0) =
      (localSet n p).card * mix (twist (bias n) z.2 p) v / (if p=2 then 4 else 1) := by
  rcases hp with rfl|hp
  · rw [localSet,ite_eq_left rfl,small_count]
    norm_num [show small.card=8 by decide,mix,twist,bias]
  · have hn : p ≠ 2 := by omega
    simpa [localSet,fits,hn] using odd_local n p hp v z.2
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {I V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

structure Shape (S : Finset ℕ) (M : ℕ) : Prop where
  has : 2 ∈ S
  prime : ∀ p ∈ S, p.Prime
  size : ∀ p ∈ S, p ≠ 2 → 5 ≤ p
  product : M = ∏ p ∈ S, md p

variable {S : Finset ℕ} {M n : ℕ}
lemma Shape.pos (h : Shape S M) (p : ℕ) (hp : p ∈ S) : 0 < md p := by
  unfold md
  split
  · decide
  · exact (h.prime p hp).pos

lemma Shape.pair (h : Shape S M) : (↑S : Set ℕ).Pairwise (Function.onFun Nat.Coprime md) := by
  have aux (p : ℕ) (hp : p ∈ S) (hn : p ≠ 2) : Nat.Coprime 24 p := by
    rw [show (24:ℕ)=2^3*3 by decide, Nat.coprime_mul_iff_left,Nat.coprime_comm,
      Nat.coprime_pow_right_iff (by decide), Nat.coprime_primes (h.prime p hp) Nat.prime_two,
      Nat.coprime_primes Nat.prime_three (h.prime p hp)]
    exact ⟨hn,by have := h.size p hp hn;omega⟩
  intro p hp q hq hn
  change (md p).Coprime (md q)
  unfold md
  split_ifs with a b
  · exact False.elim (hn (a.trans b.symm))
  · exact aux q hq b
  · exact (aux p hp a).symm
  · exact (Nat.coprime_primes (h.prime p hp) (h.prime q hq)).mpr hn

lemma prime_valid (p : ℕ) (hp : p.Prime) (hd : p ∣ M) (x : ℕ) (hx : x < M) :
    (x*(n+M-x)).Coprime p ↔ x % p≠0 ∧ x % p≠n % p := by
  have hm : (n+M) % p = n % p := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_mod]
  rw [Nat.coprime_mul_iff_left,Nat.coprime_comm,hp.coprime_iff_not_dvd,
    Nat.coprime_comm,hp.coprime_iff_not_dvd,
    ← Nat.modEq_iff_dvd' (show x ≤ n+M by omega),← Nat.modEq_zero_iff_dvd]
  simp only [Nat.ModEq,Nat.zero_mod,hm]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ}

def space (n M : ℕ) := (range M).filter fun x => Nat.gcd (x*(n+M-x)) M = 1

lemma Shape.valid (h : Shape S M) (hn : n % 24=18) (x : ℕ) (hx : x < M) :
    x ∈ space n M ↔ ∀ p ∈ S,x % md p ∈ localSet n p := by
  rw [space,mem_filter,mem_range,and_iff_right hx,← Nat.coprime_iff_gcd_eq_one]
  have hprod : (x*(n+M-x)).Coprime M ↔ ∀ p ∈ S, (x*(n+M-x)).Coprime (md p) := by
    exact (congrArg (Nat.Coprime (x*(n+M-x))) h.product).to_iff.trans Nat.coprime_prod_right_iff
  rw [hprod]
  refine forall_congr' fun p => forall_congr' fun hp => ?_
  have hd : md p ∣ M := h.product.symm ▸ dvd_prod_of_mem md hp
  by_cases he : p=2
  · subst p
    change 24 ∣ M at hd
    change (x*(n+M-x)).Coprime 24 ↔ x % 24 ∈ small
    rw [small_iff _ (Nat.mod_lt _ (by decide)),show (24:ℕ) = 2^3*3 by decide,
      Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (by decide),
      prime_valid _ Nat.prime_two (dvd_trans (by decide : 2 ∣ 24) hd) x hx,
      prime_valid _ Nat.prime_three (dvd_trans (by decide : 3 ∣ 24) hd) x hx]
    omega
  · simp only [md,localSet,ite_eq_right he] at hd ⊢
    rw [prime_valid p (h.prime p hp) hd x hx,allowed,mem_erase,mem_erase,mem_range,
      and_iff_left (Nat.mod_lt _ (h.prime p hp).pos),and_comm]

lemma local_lt (p x : ℕ) (hx : x ∈ localSet n p) : x < md p := by
  unfold localSet at hx
  unfold md
  split_ifs at hx ⊢
  · simp [small] at hx
    omega
  · exact mem_range.mp (mem_erase.mp (mem_erase.mp hx).2).2
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ}

def Shape.vec (h : Shape S M) (x : Fin M) (p : S) : Fin (md p) :=
  ⟨x.val % md p,Nat.mod_lt _ (h.pos _ p.property)⟩

lemma Shape.crt (h : Shape S M) : Function.Bijective h.vec := by
  rw [Fintype.bijective_iff_surjective_and_card,Fintype.card_pi,Fintype.card_fin]
  constructor
  · intro y
    let a (p : ℕ) := if hp : p ∈ S then (y ⟨p,hp⟩).val else 0
    have hpos : ∀ p ∈ S, md p ≠ 0 := fun p hp => (h.pos p hp).ne'
    let k := Nat.chineseRemainderOfFinset a md S hpos h.pair
    have hlt : k.val < M := (Nat.chineseRemainderOfFinset_lt_prod a md hpos h.pair).trans_eq h.product.symm
    refine ⟨⟨k.val,hlt⟩,?_⟩
    funext p
    apply Fin.ext
    change k.val % md p = _
    refine (show k.val % md p = a p % md p from k.property _ p.property).trans ?_
    have he : a p = (y p).val := dite_eq_left p.property
    rw [he,Nat.mod_eq_of_lt (y p).isLt]
  · simp only [Fintype.card_fin]
    exact h.product.trans (prod_attach S md).symm

abbrev Residues (S : Finset ℕ) (n : ℕ) := (p : S) → ↥(localSet n p)
def Shape.decode (h : Shape S M) (hn : n % 24=18) (x : space n M) : Residues S n :=
  fun p => ⟨x.val % md p, (h.valid hn _ (mem_range.mp (mem_filter.mp x.property).1)).mp x.property
    _ p.property⟩

lemma Shape.bij (h : Shape S M) (hn : n % 24=18) : Function.Bijective (h.decode hn) := by
  constructor
  · intro x y he
    have hx := mem_range.mp (mem_filter.mp x.property).1
    have hy := mem_range.mp (mem_filter.mp y.property).1
    have hv : h.vec ⟨x.val,hx⟩ = h.vec ⟨y.val,hy⟩ := by
      funext p
      exact Fin.ext (congrArg Subtype.val (congrFun he p))
    exact Subtype.ext (congrArg Fin.val (h.crt.injective hv))
  · intro y
    obtain ⟨x,hx⟩ := h.crt.surjective fun p => ⟨(y p).val,local_lt _ _ (y p).property⟩
    have he (p : S) : x.val % md p = (y p).val := congrArg Fin.val (congrFun hx p)
    have hm : x.val ∈ space n M := by
      apply (h.valid hn _ x.isLt).mpr
      intro p hp
      rw [he ⟨p,hp⟩]
      exact (y ⟨p,hp⟩).property
    exact ⟨⟨x.val,hm⟩,funext fun p => Subtype.ext (he p)⟩
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ}

lemma Shape.nonempty (h : Shape S M) (hn : n % 24=18) : (space n M).Nonempty := by
  have he (p : S) : (localSet n p).Nonempty := by
    unfold localSet
    split
    · exact ⟨1,by decide⟩
    next hp =>
      have := h.size _ p.property hp
      have := allowed_card n p
      apply card_pos.mp
      omega
  let y : Residues S n := fun p => ⟨(he p).choose,(he p).choose_spec⟩
  obtain ⟨x,_⟩ := (h.bij hn).surjective y
  exact ⟨x,x.property⟩

def row (S : Finset ℕ) (x : ℕ) (p : S) : F :=
  if p.val=2 then firstBit x else raw (tag x).2 p x

lemma fits_mod (p x : ℕ) (a : F) (z : T) :
    fits p a z (x % md p) ↔ fits p a z x := by
  by_cases hp : p=2
  · subst p
    have he : qb (x % 24) 3 = qb x 3 := by
      unfold qb
      rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 24)]
    simp [fits,md,tag,firstBit,he,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 24),
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 24)]
  · simp [fits,md,hp,raw,qb_mod]

lemma Shape.iff_fits (h : Shape S M) (hn : n % 24=18) (x : space n M) (v : S → F) (z : T) :
    (row S x,tag x) = (v,z) ↔ ∀ p : S, fits p (v p) z ((h.decode hn x) p) := by
  simp only [Shape.decode,fits_mod,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩ p
    unfold fits row
    split <;> simp
  · intro ha
    have hz : tag x = z := by
      have hs := ha ⟨2,h.has⟩
      simpa only [fits,ite_true] using (show firstBit x = v ⟨2,h.has⟩ ∧ tag x = z from hs) |>.2
    subst z
    refine ⟨?_,rfl⟩
    funext p
    have hp := ha p
    unfold fits at hp
    unfold row
    split_ifs at hp ⊢
    · exact hp.1
    · exact hp
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ}

lemma Shape.count (h : Shape S M) (hn : n % 24=18) (v : S → F) (z : T) :
    (∑ x : space n M, if (row S x,tag x) = (v,z) then (1:ℝ) else 0) =
    ∏ p : S, ((localSet n p).card * mix (twist (bias n) z.2 p) (v p) /
      if p.val=2 then 4 else 1) := by
  let f (p : S) (x : localSet n p) := if fits p (v p) z x then (1:ℝ) else 0
  have he (p : S) : (∑ x : localSet n p, f p x) =
      (localSet n p).card * mix (twist (bias n) z.2 p) (v p) /
      (if p.val=2 then 4 else 1) := by
    refine Eq.trans ?_ (local_count n p (or_iff_not_imp_left.mpr (h.size _ p.property)) (v p) z)
    exact (sum_subtype (localSet n p) (fun _ => Iff.rfl)
      (fun x => if fits p (v p) z x then (1:ℝ) else 0)).symm
  simp_rw [← he]
  rw [Fintype.prod_sum f]
  refine Fintype.sum_equiv (Equiv.ofBijective _ (h.bij hn)) _ _ ?_
  intro x
  simp only [Equiv.ofBijective_apply,f,prod_boole,mem_univ,forall_const,h.iff_fits hn]

lemma Shape.joint (h : Shape S M) (hn : n % 24=18) (v : S → F) (z : T) :
    mass (fun x : space n M => (row S x,tag x)) (v,z) = distribution S (bias n) v z.2 / 4 := by
  have hd : den (↥(space n M)) = ∏ p : S, ((localSet n p).card : ℝ) := by
    rw [den,Fintype.card_congr (Equiv.ofBijective _ (h.bij hn))]
    unfold Residues
    rw [Fintype.card_pi,Nat.cast_prod]
    simp
  have hv : ∏ p : S, (if p.val=2 then (4:ℝ) else 1) = 4 := by
    rw [prod_eq_single_of_mem (⟨2,h.has⟩ : S) (mem_univ _)]
    · simp
    · intro p _ hn'
      exact ite_eq_right (fun he => hn' (Subtype.ext he))
  have : Nonempty (↥(space n M)) := (h.nonempty hn).to_subtype
  have hpos := den_pos (↥(space n M))
  unfold mass
  refine Eq.trans (congrArg (fun a : ℝ => a / den (↥(space n M))) (Eq.trans ?_ (h.count hn v z))) ?_
  · apply sum_congr rfl
    intro x _
    by_cases he : (row S x,tag x) = (v,z) <;> simp [he]
  rw [prod_div_distrib,prod_mul_distrib,hv,← hd]
  unfold distribution law
  field_simp
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ}

def bits (v : S → F) := S.filter fun p => ∃ hp : p ∈ S, v ⟨p,hp⟩ = 1
def encode (S R : Finset ℕ) (p : S) : F := if p.val ∈ R then 1 else 0
def toBool (a : F) := decide (a=1)
def outTag (z : T) := (toBool z.1,toBool z.2)

def tagEquiv : T ≃ Bool × Bool where
  toFun := outTag
  invFun := fun t => (if t.1 then 1 else 0,if t.2 then 1 else 0)
  left_inv := by decide
  right_inv := by decide

lemma cast_bit (x : ℕ) : ((x:F) = 1) ↔ x % 2=1 := by
  rw [← (ZMod.val_injective 2).eq_iff, ZMod.val_natCast]
  rfl

lemma tag_eq (x : ℕ) : outTag (tag x) =
    (decide ((qb x 3 + if x % 4=3 then 1 else 0) % 2=1),decide (qb x 3=1)) := by
  unfold outTag toBool tag
  simp only [cast_bit]
  have he : qb x 3 % 2 = qb x 3 := by unfold qb;split <;> decide
  rw [he]

lemma row_eq (S : Finset ℕ) (x : ℕ) : bits (row S x) = S.filter (fun p =>
    if p=2 then x % 8=3 ∨ x % 8=5 else (qb x p + if p % 4=3 then qb x 3 else 0) % 2=1) := by
  ext p
  simp only [bits,mem_filter]
  refine and_congr_right fun hp => ?_
  rw [show (∃ h : p ∈ S,row S x ⟨p,h⟩ = 1) ↔ row S x ⟨p,hp⟩ = 1 from
    ⟨fun ⟨_,h⟩ => h,fun h => ⟨hp,h⟩⟩]
  unfold row
  split
  · simp [firstBit]; tauto
  · simp only [raw,tag, ← cast_bit]
    split <;> simp

lemma encode_bits (v : S → F) : encode S (bits v) = v := by
  funext p
  have he : p.val ∈ bits v ↔ v p = 1 := by
    rw [bits,mem_filter,and_iff_right p.property]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨p.property,h⟩⟩
  unfold encode
  rcases two_cases (v p) with h|h <;> simp [he,h]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}

abbrev L := Bool × Bool
abbrev Pattern (m : ℕ) := Finset (Finset (Fin m) × ℕ × ℕ)
def paint (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (r : Fin m → S → F) (i : Fin m) :=
  if i ∈ E then b i else bits (r i)
def give (E : Finset (Fin m)) (u t : Fin m → L) (i : Fin m) :=
  if i ∈ E then u i else t i
def report (S : Finset ℕ) (b : Fin m → Finset ℕ) (t : Fin m → L) : Pattern m :=
  let W := (univ : Finset (Fin m)).powerset.filter fun U =>
    ∀ p ∈ S, (U.filter fun i => p ∈ b i).card % 2 = 0
  W.image fun U => (U, (U.filter fun i => (t i).1=true).card % 2,
    (U.filter fun i => (t i).2=true).card % 2)

lemma parity_count (J : Finset (Fin m)) (p : Fin m → Prop) [DecidablePred p] :
    ((J.filter p).card: F) = ∑ i ∈ J, if p i then (1:F) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma vanish (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (r : Fin m → S → F)
    (J : Finset (Fin m)) (h : ∀ p ∈ S, (J.filter fun i => p ∈ paint E b r i).card % 2=0) :
    (∑ i ∈ J, if i ∈ E then encode S (b i) else r i) = 0 := by
  funext p
  have he : ((J.filter fun i => p.val ∈ paint E b r i).card:F)=0 := by
    rw [← ZMod.val_eq_zero,ZMod.val_natCast]
    exact h _ p.property
  rw [parity_count] at he
  simp only [Finset.sum_apply,Pi.zero_apply]
  refine Eq.trans (sum_congr rfl ?_) he
  intro i _
  change _ = encode S (paint E b r i) p
  unfold paint
  split_ifs <;> simp [encode_bits]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}

def putTag (E : Finset (Fin m)) (u : Fin m → L) (t : Fin m → T) :=
  give E u (fun i => outTag (t i))

lemma flip_count (E J : Finset (Fin m)) (u : Fin m → L) (t : Fin m → T) (d : Fin m → F)
    (h : (∑ i ∈ J,if i ∈ E then 0 else d i) = 0) :
    (J.filter fun i => (putTag E u (t + fun j => (0,d j)) i).2 = true).card % 2 =
    (J.filter fun i => (putTag E u t i).2 = true).card % 2 := by
  rw [← ZMod.val_natCast,← ZMod.val_natCast,parity_count,parity_count]
  congr 1
  have aux (x : F) : (if toBool x=true then (1:F) else 0) = x := by
    rcases two_cases x with rfl|rfl <;> simp [toBool]
  refine Eq.trans ?_ (congrArg (fun a : F =>
    (∑ i ∈ J, if (putTag E u t i).2=true then (1:F) else 0) + a) h |>.trans (add_zero _))
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ E
  · simp [putTag,give,hi]
  · simp only [putTag,give,ite_eq_right hi, Pi.add_apply,outTag,Prod.snd_add,aux]

lemma report_eq (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (r : Fin m → S → F)
    (u : Fin m → L) (t : Fin m → T) (d : Fin m → F)
    (h : ∀ J : Finset (Fin m), (∑ i ∈ J, if i ∈ E then encode S (b i) else r i) = 0 →
      (∑ i ∈ J,if i ∈ E then 0 else d i) = 0) :
    report S (paint E b r) (putTag E u (t + fun i => (0,d i))) =
    report S (paint E b r) (putTag E u t) := by
  unfold report
  apply image_congr
  intro J hJ
  simp only [flip_count E J u t d (h J (vanish E b r J (mem_filter.mp hJ).2))]
  have he (i : Fin m) : (putTag E u (t + fun j => (0,d j)) i).1 =
      (putTag E u t i).1 := by
    by_cases hi : i ∈ E <;> simp [putTag,give,hi,outTag]
  simp_rw [he]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}

def obs (S : Finset ℕ) (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (u : Fin m → L)
    (A : (Fin m → Finset ℕ) → Pattern m → Prop) (r : Fin m → S → F) (t : Fin m → T) :=
  if A (paint E b r) (report S (paint E b r) (putTag E u t)) then (1:ℝ) else 0

lemma hidden_obs (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (u : Fin m → L)
    (A : (Fin m → Finset ℕ) → Pattern m → Prop) :
    Hidden E (fun i => encode S (b i)) (obs S E b u A) := by
  intro r d h t
  have eqd : (fun a b : Fin m => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
  rw [eqd] at h
  have h' : ∀ J : Finset (Fin m), (∑ i ∈ J,if i ∈ E then encode S (b i) else r i) = 0 →
      (∑ i ∈ J,if i ∈ E then 0 else d i) = 0 := h
  simp only [obs,report_eq E b r u t d h']

lemma Shape.probability (h : Shape S M) (hn : n % 24=18) (hc : S.card = m - 1)
    (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (u : Fin m → L)
    (A : (Fin m → Finset ℕ) → Pattern m → Prop)
    (s : ℕ) (he : s = m - E.card) (h1 : 1 ≤ s) :
    |(∑ x : Fin m → space n M,obs S E b u A (fun i => row S (x i)) (fun i => tag (x i))) /
      den (Fin m → space n M) -
    (∑ x : Fin m → space n M, ∑ t : Fin m → T, obs S E b u A (fun i => row S (x i)) t) /
      (den (Fin m → space n M)*den (Fin m → T))| ≤
    (s:ℝ)*(2:ℝ)^(-((s:ℝ)-1)/2)/6 + (2/3:ℝ)^s := by
  have : Nonempty (↥(space n M)) := (h.nonempty hn).to_subtype
  have hb (p : ℕ) (hp : p ∈ S) (hne : p ≠ 2) :
      5 ≤ p ∧ p % 2 = 1 ∧ |bias n p| ≤ 1/((p:ℝ)-2) := by
    let : Fact p.Prime := ⟨h.prime p hp⟩
    exact ⟨h.size p hp hne,(h.prime p hp).eq_two_or_odd.resolve_left hne,
      bias_bound n p (h.size p hp hne)⟩
  have hd : Fintype.card (S → F) = 2^(Fintype.card (Fin m)-1) := by simp [hc,F]
  have hbound (r : Fin m → S → F) (t : Fin m → T) : |obs S E b u A r t - 1/2| ≤ 1/2 := by
    unfold obs
    split <;> norm_num
  have hfinal := sample_bound (fun x : space n M => row S x) (fun x => tag x)
    (distribution S (bias n)) (h.joint hn) (dist_bound S (bias n) (by simp [bias]) hb)
    E (fun i => encode S (b i)) (obs S E b u A) (hidden_obs E b u A) hbound
    s (by simpa using he) h1 hd
  have eqd : (fun a b : Fin m => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
  rw [eqd] at hfinal
  exact hfinal
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}

lemma prime_shape (hm : 2 ≤ m) :
    let P := (range m).image (Nat.nth Nat.Prime)
    Shape (P.erase 3) (8 * ∏ p ∈ P.erase 2,p) ∧ (P.erase 3).card = m - 1 := by
  intro P
  have h2 : 2 ∈ P := mem_image.mpr ⟨0,mem_range.mpr (by omega),Nat.nth_prime_zero_eq_two⟩
  have h3 : 3 ∈ P := mem_image.mpr ⟨1,mem_range.mpr (by omega),Nat.nth_prime_one_eq_three⟩
  have h23 : 2 ∈ P.erase 3 := mem_erase.mpr ⟨by decide,h2⟩
  have h32 : 3 ∈ P.erase 2 := mem_erase.mpr ⟨by decide,h3⟩
  have hp (p : ℕ) (h : p ∈ P.erase 3) : p.Prime := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_erase.mp h).2
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  refine ⟨⟨h23,hp,?_,?_⟩,?_⟩
  · intro p h he
    have := (hp p h).two_le
    have := (hp p h).eq_two_or_odd.resolve_left he
    have := (mem_erase.mp h).1
    omega
  · rw [← mul_prod_erase _ _ h32,← mul_prod_erase _ md h23,erase_right_comm]
    have he : ∏ p ∈ (P.erase 3).erase 2,md p = ∏ p ∈ (P.erase 3).erase 2,p :=
      prod_congr rfl fun p hp' => ite_eq_right (mem_erase.mp hp').1
    rw [he,show md 2 = 24 by decide,← mul_assoc]
    rfl
  · rw [card_erase_of_mem h3]
    unfold P
    rw [card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective,card_range]
end ParityRows
end

noncomputable section
namespace ParityRows
open Finset

open scoped Classical
variable {S : Finset ℕ} {M n : ℕ} {m : ℕ}

def printedRows (S : Finset ℕ) (E : Finset (Fin m)) (b : Fin m → Finset ℕ)
    (x : Fin m → space n M) (i : Fin m) :=
  if i ∈ E then b i else S.filter (fun p =>
    if p=2 then (x i).val % 8=3 ∨ (x i).val % 8=5
    else (qb (x i) p + if p % 4=3 then qb (x i) 3 else 0) % 2=1)

def printedTags (x : Fin m → space n M) (i : Fin m) :=
  (decide ((qb (x i) 3 + if (x i).val % 4=3 then 1 else 0) % 2=1),decide (qb (x i) 3=1))

lemma Shape.cert (h : Shape S M) (hn : n % 24=18) (hc : S.card = m - 1)
    (E : Finset (Fin m)) (b : Fin m → Finset ℕ) (u : Fin m → L)
    (A : (Fin m → Finset ℕ) → Pattern m → Prop)
    (s : ℕ) (he : s = m - E.card) (h1 : 1 ≤ s) :
    let B := printedRows (n:=n) (M:=M) S E b
    |(∑ x : Fin m → space n M, if A (B x) (report S (B x) (give E u (printedTags x)))
      then (1:ℝ) else 0) / den (Fin m → space n M) -
    (∑ x : Fin m → space n M, ∑ t : Fin m → L, if A (B x) (report S (B x) (give E u t))
      then (1:ℝ) else 0) / (den (Fin m → space n M)*den (Fin m → L))| ≤
    (s:ℝ)*(2:ℝ)^(-((s:ℝ)-1)/2)/6 + (2/3:ℝ)^s := by
  intro B
  have hp (x : Fin m → space n M) : paint E b (fun i => row S (x i)) = B x := by
    funext i
    simp only [B,paint,printedRows,row_eq]
  have ht (x : Fin m → space n M) :
      putTag E u (fun i => tag (x i)) = give E u (printedTags x) := by
    simp only [putTag,tag_eq]
    rfl
  let e : (Fin m → T) ≃ (Fin m → L) := Equiv.piCongrRight (fun _ => tagEquiv)
  have hr (x : Fin m → space n M) :
      ∑ t : Fin m → T,obs S E b u A (fun i => row S (x i)) t =
      ∑ t : Fin m → L,if A (B x) (report S (B x) (give E u t)) then (1:ℝ) else 0 := by
    apply Fintype.sum_equiv e
    intro t
    unfold obs
    rw [hp]
    rfl
  have hf := h.probability hn hc E b u A s he h1
  have hd : den (Fin m → T) = den (Fin m → L) := by
    unfold den
    rw [Fintype.card_congr e]
  simp_rw [hr,hd] at hf
  simpa only [obs,hp,ht] using hf
end ParityRows
end


theorem Conjectures.TriangleLogSaving.Ub01 : (open scoped Classical in
let bit := fun a q : ℕ =>
 if ∃ x : ℕ, x < q ∧ (x*x) % q = a % q then (0:ℕ) else 1
let primes := fun m : ℕ => (Finset.range m).image (Nat.nth Nat.Prime)
∀ n m : ℕ, n % 24=18 → 2 ≤ m →
let P := primes m
let cols := P.erase 3
let M := 8 * ∏ p ∈ P.erase 2, p
let Ω := (Finset.range M).filter fun x => Nat.gcd (x*(n+M-x)) M = 1
let row := fun x : ℕ => cols.filter fun p =>
 if p=2 then x % 8=3 ∨ x % 8=5 else (bit x p + if p % 4=3 then bit x 3 else 0) % 2=1
let tags := fun x : ℕ => (decide ((bit x 3 + if x % 4=3 then 1 else 0) % 2=1), decide (bit x 3=1))
∀ E : Finset (Fin m), ∀ B₀ : Fin m → Finset ℕ, (∀ i ∈ E, B₀ i ⊆ cols) →
∀ t₀ : Fin m → Bool × Bool,
let s := m - E.card
1 ≤ s →
let X := Fin m → ↥Ω
let Y := Fin m → Bool × Bool
let B := fun (x : X) (i : Fin m) => if i ∈ E then B₀ i else row (x i).val
let given := fun (t : Y) (i : Fin m) => if i ∈ E then t₀ i else t i
let lab := fun x : X => given (fun i => tags (x i).val)
let out := fun (b : Fin m → Finset ℕ) (t : Y) =>
 let W := (Finset.univ : Finset (Fin m)).powerset.filter fun U =>
   ∀ p ∈ cols, (U.filter fun i => p ∈ b i).card % 2 = 0
 W.image fun U => (U, (U.filter fun i => (t i).1=true).card % 2, (U.filter fun i => (t i).2=true).card % 2)
Ω.Nonempty ∧ ∀ A : (Fin m → Finset ℕ) → Finset (Finset (Fin m) × ℕ × ℕ) → Prop,
let trueP := (∑ x : X, if A (B x) (out (B x) (lab x)) then (1:ℝ) else 0) / Fintype.card X
let refP := (∑ x : X, ∑ t : Y, if A (B x) (out (B x) (given t)) then (1:ℝ) else 0) /
 ((Fintype.card X:ℝ)*Fintype.card Y)
|trueP-refP| ≤ (s:ℝ)*(2:ℝ)^(-((s:ℝ)-1)/2)/6 + (2/3:ℝ)^s) := by
  intro bit primes n m hn hm P cols M Ω row tags E b _ u s hs X Y B given lab out
  obtain ⟨h,hc⟩ := ParityRows.prime_shape hm
  refine ⟨h.nonempty hn,fun A => ?_⟩
  exact h.cert hn hc E b u A s rfl hs

