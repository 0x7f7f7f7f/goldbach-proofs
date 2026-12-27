import Conjectures.TriangleLogSaving.Pf06Wide.Part30
import Conjectures.TriangleLogSaving.Pf06Wide.Part13

namespace GoldbachResearchWide.PF06.Balance
open Finset
open scoped Classical
noncomputable section

open AddMonoidAlgebra

abbrev ResidueBox {ι : Type} (e : ι → ℕ) := ∀ i, ZMod (2 ^ e i)
abbrev BinaryRing (G : Type) := AddMonoidAlgebra (ZMod 2) G

variable {ι κ G : Type} [AddCommMonoid G]

def basisTerm (v : G) : BinaryRing G := single v 1

theorem basis_zero : basisTerm (0:G) = 1 := one_def.symm

theorem basis_add (x y : G) : basisTerm (x + y) = basisTerm x * basisTerm y := by
  simp [basisTerm,single_mul_single]

theorem basis_sum (s : Finset κ) (v : κ → G) :
    basisTerm (∑ x ∈ s, v x) = ∏ x ∈ s, basisTerm (v x) := by
  induction s using Finset.induction_on with
  | empty => simp [basis_zero]
  | @insert x s h ih => rw [sum_insert h,prod_insert h,basis_add,ih]

theorem basis_pow (x : G) (n : ℕ) : basisTerm x ^ n = basisTerm (n • x) := by
  rw [basisTerm,single_pow,one_pow,basisTerm]

def unitSlot (e : ι → ℕ) (i : ι) : ResidueBox e :=
  Pi.single (M := fun j => ZMod (2 ^ e j)) i 1

theorem slot_torsion (e : ι → ℕ) (i : ι) : (2^e i:ℕ) • unitSlot e i = 0 := by
  funext j
  rw [Pi.smul_apply,Pi.zero_apply,unitSlot]
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,nsmul_eq_mul,mul_one,ZMod.natCast_self]
  · rw [Pi.single_eq_of_ne h,smul_zero]

theorem binary_char (G : Type) [AddCommMonoid G] : CharP (BinaryRing G) 2 := by
  refine ⟨fun x => ?_⟩
  rw [natCast_def,← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have t := congrArg (fun a : BinaryRing G => a.coeff 0) h
    simpa [coeff_single] using t
  · intro h
    rw [h,single_zero]

theorem slot_nil (e : ι → ℕ) (i : ι) :
    (basisTerm (unitSlot e i)-1) ^ (2 ^ e i) = 0 := by
  have := binary_char (ResidueBox e)
  rw [sub_pow_char_pow _ _ _ (p := 2),basis_pow,slot_torsion,basis_zero,one_pow,sub_self]

variable [Fintype ι]

theorem slot_sum (e : ι → ℕ) (v : ResidueBox e) :
    (∑ i, (v i).val • unitSlot e i) = v := by
  funext j
  rw [Finset.sum_apply (M := fun i => ZMod (2^e i)) j,sum_eq_single j]
  · rw [Pi.smul_apply,unitSlot,Pi.single_eq_same,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  · intro i _ h
    rw [Pi.smul_apply,unitSlot,Pi.single_eq_of_ne (Ne.symm h),smul_zero]
  · simp

theorem slot_expansion (e : ι → ℕ) (v : ResidueBox e) :
    ∃ b : ι → BinaryRing (ResidueBox e),
      1 + basisTerm v = ∑ i, b i * (basisTerm (unitSlot e i)-1) := by
  obtain ⟨b,h⟩ := prod_decompose (fun i => basisTerm (unitSlot e i)) (fun i => (v i).val) univ
  simp_rw [basis_pow] at h
  have := binary_char (ResidueBox e)
  rw [← basis_sum,slot_sum,sub_eq_add_neg,CharTwo.neg_eq,add_comm] at h
  exact ⟨b,h⟩

def removalLimit (e : ι → ℕ) := ∑ i, (2^e i - 1 : ℕ)

theorem binary_vanish (e : ι → ℕ) (v : κ → ResidueBox e) (s : Finset κ)
    (h : removalLimit e < s.card) : (∏ x ∈ s, (1 + basisTerm (v x))) = 0 := by
  rw [← prod_attach]
  have z : (∑ i, (2^e i - 1 : ℕ)) < Fintype.card s := by rw [Fintype.card_coe];exact h
  exact nil_product _ _ (slot_nil e) z (fun x => 1 + basisTerm (v x.val))
    (fun _ => slot_expansion _ _)

theorem binary_compress (e : ι → ℕ) (v : κ → ResidueBox e) (s : Finset κ) :
    ∃ t ⊆ s, t.card ≤ removalLimit e ∧ (∑ x ∈ t, v x) = ∑ x ∈ s, v x := by
  let A := s.powerset.filter fun t => (∑ x ∈ t, v x) = ∑ x ∈ s, v x
  have b : s ∈ A := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,rfl⟩
  obtain ⟨t,h,m⟩ := exists_min_image A Finset.card ⟨s,b⟩
  obtain ⟨i,y⟩ := mem_filter.mp h
  have a := mem_powerset.mp i
  refine ⟨t,a,?_,y⟩
  by_contra! g
  have z := binary_vanish e v t g
  rw [prod_one_add] at z
  simp_rw [← basis_sum] at z
  have w := congrArg (fun r : BinaryRing (ResidueBox e) => r.coeff (∑ x ∈ s, v x)) z
  simp only [coeff_sum,Finsupp.finsetSum_apply,basisTerm,coeff_single,Finsupp.single_apply,
    coeff_zero,Finsupp.zero_apply] at w
  rw [sum_eq_single_of_mem t (mem_powerset.mpr Subset.rfl),ite_eq_left y] at w
  · exact one_ne_zero w
  · intro u j q
    have d := mem_powerset.mp j
    apply ite_eq_right
    intro r
    exact (card_lt_card (show u ⊂ t from ⟨d,fun l => q (Subset.antisymm d l)⟩)).not_ge
      (m u (mem_filter.mpr ⟨mem_powerset.mpr (d.trans a),r⟩))

theorem binary_retain (e : ι → ℕ) (v : κ → ResidueBox e) (s : Finset κ) :
    ∃ t ⊆ s, s.card ≤ t.card + removalLimit e ∧ (∑ x ∈ t, v x) = 0 := by
  obtain ⟨u,b,a,h⟩ := binary_compress e v s
  refine ⟨s \ u,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset b]
    omega
  · exact add_right_cancel (by rw [sum_sdiff b,zero_add,h] :
      (∑ x ∈ s \ u, v x) + ∑ x ∈ u, v x = 0 + ∑ x ∈ u, v x)

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Finset
open scoped Classical
noncomputable section

variable {k t : ℕ} {b : Table} {A B : Finset ℕ}

def monomial (x : ℕ → Bool) (u : Finset ℕ) : ℤ := ∏ j ∈ u, if x j then -1 else 0

def massBit (b : Table) (A u : Finset ℕ) : ℤ := ∑ x ∈ A, monomial (b x) u

def Divisible (b : Table) (A B : Finset ℕ) (k t : ℕ) :=
  ∀ u ∈ (range k).powerset, (2:ℤ)^t ∣ reading b A u - reading b B u

def levels (k t : ℕ) (u : (range k).powerset) := t - u.val.card

def layerLoss (k t : ℕ) := removalLimit (levels k t)

theorem expand_word (x : ℕ → Bool) (u : Finset ℕ) :
    walsh x u = ∑ v ∈ u.powerset, (2:ℤ)^v.card * monomial x v := by
  have h (i : ℕ) : sgn (x i) = 1 + 2*(if x i then (-1:ℤ) else 0) := by
    cases x i <;> norm_num [sgn]
  simp only [walsh,h,prod_one_add,prod_mul_distrib,prod_const,monomial]

theorem expand_reading (b : Table) (A u : Finset ℕ) :
    reading b A u = ∑ v ∈ u.powerset, (2:ℤ)^v.card * massBit b A v := by
  simp only [reading,expand_word,massBit,mul_sum]
  rw [sum_comm]

theorem expand_single (x : ℕ → Bool) (u : Finset ℕ) :
    (2:ℤ)^u.card * monomial x u =
      ∑ v ∈ u.powerset, walsh x v * (-1:ℤ)^(u \ v).card := by
  have h (i : ℕ) : 2*(if x i then (-1:ℤ) else 0) = sgn (x i) + (-1) := by
    cases x i <;> norm_num [sgn]
  rw [monomial,← prod_const,← prod_mul_distrib]
  simp only [h,prod_add,prod_const,walsh]

theorem recover_monomial (b : Table) (A u : Finset ℕ) :
    (2:ℤ)^u.card * massBit b A u =
      ∑ v ∈ u.powerset, reading b A v * (-1:ℤ)^(u \ v).card := by
  simp only [massBit,mul_sum,expand_single,reading,sum_mul]
  rw [sum_comm]

theorem dyadic_iff : Divisible b A B k t ↔
    ∀ u ∈ (range k).powerset, (2:ℤ)^(t-u.card) ∣ massBit b A u - massBit b B u := by
  constructor
  · intro h u i
    have g : (2:ℤ)^t ∣ 2^u.card*(massBit b A u - massBit b B u) := by
      rw [mul_sub,recover_monomial,recover_monomial,← sum_sub_distrib]
      refine dvd_sum fun v j => ?_
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left (h v (powerset_mono.mpr (mem_powerset.mp i) j)) _
    by_cases e : u.card ≤ t
    · apply (mul_dvd_mul_iff_left (show (2:ℤ)^u.card ≠ 0 by positivity)).mp
      rw [← pow_add,Nat.add_sub_of_le e]
      exact g
    · rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
      exact one_dvd _
  · intro h u i
    rw [expand_reading,expand_reading,← sum_sub_distrib]
    refine dvd_sum fun v j => ?_
    rw [← mul_sub]
    refine dvd_trans (pow_dvd_pow 2 (show t ≤ v.card+(t-v.card) by omega)) ?_
    rw [pow_add]
    exact mul_dvd_mul dvd_rfl (h v (powerset_mono.mpr (mem_powerset.mp i) j))

theorem paired_retain (b : Table) (A : Finset ℕ) (f : ℕ → ℕ) (i : Set.InjOn f A) (k t : ℕ) :
    ∃ S ⊆ A, A.card ≤ S.card + layerLoss k t ∧ Divisible b S (S.image f) k t := by
  let v (x : ℕ) : ResidueBox (levels k t) := fun u =>
    (↑(monomial (b x) u.val - monomial (b (f x)) u.val) : ZMod (2 ^ levels k t u))
  obtain ⟨S,a,h,y⟩ := binary_retain (levels k t) v A
  refine ⟨S,a,h,dyadic_iff.mpr fun u j => ?_⟩
  let w : (range k).powerset := ⟨u,j⟩
  have z := congrFun y w
  rw [Finset.sum_apply (M := fun u => ZMod (2 ^ levels k t u)) w,Pi.zero_apply] at z
  change (∑ x ∈ S, (↑(monomial (b x) u - monomial (b (f x)) u) : ZMod (2 ^ (t-u.card)))) = 0 at z
  rw [← Int.cast_sum,sum_sub_distrib,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_pow] at z
  rw [massBit,massBit,sum_image (i.mono a)]
  norm_num at z
  exact z

theorem Divisible.exact_read (h : Divisible b A B k t)
    (g : ∀ u ∈ (range k).powerset, |reading b A u - reading b B u| < (2:ℤ)^t) :
    Agree b A B k := by
  intro u i
  apply sub_eq_zero.mp
  by_contra w
  have z : (2:ℤ)^t ∣ |reading b A u - reading b B u| := by
    rcases le_total 0 (reading b A u - reading b B u) with e|e
    · rw [abs_of_nonneg e]; exact h u i
    · rw [abs_of_nonpos e]; exact dvd_neg.mpr (h u i)
  have v := Int.le_of_dvd (abs_pos.mpr w) z
  exact (g u i).not_ge v

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X z m k t : ℕ} {A B S U : Finset ℕ} {D : Masks}

theorem reading_card (A U : Finset ℕ) : |(rawRead A U:ℝ)| ≤ A.card := by
  rw [raw_eq,reading,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_of_eq
  calc
    _ = ∑ _ ∈ A, (1:ℝ) := by
      refine sum_congr rfl fun q _ => ?_
      rw [walsh_parity]
      split <;> norm_num
    _ = (A.card:ℝ) := by simp

theorem reading_part (a : S ⊆ A) (U : Finset ℕ) :
    rawRead A U = rawRead S U + rawRead (A \ S) U := by
  simp only [raw_eq,reading]
  rw [add_comm,sum_sdiff a]

theorem reading_change (a : S ⊆ A) (b : U ⊆ B) (v : A.card = B.card)
    (u : S.card = U.card) (V : Finset ℕ) :
    |(rawRead S V:ℝ)-rawRead U V| ≤
      |(rawRead A V:ℝ)-rawRead B V| + 2*((A \ S).card:ℝ) := by
  have j : (A \ S).card = (B \ U).card := by rw [card_sdiff_of_subset a,card_sdiff_of_subset b,v,u]
  have i := reading_part a V
  have h := reading_part b V
  have y : (rawRead S V:ℝ)-rawRead U V =
      ((rawRead A V:ℝ)-rawRead B V) + ((rawRead (B \ U) V:ℝ)-rawRead (A \ S) V) := by
    rw [i,h]
    push_cast
    ring
  rw [y]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  exact (abs_sub _ _).trans (by linarith only [reading_card (A \ S) V,reading_card (B \ U) V,
    (show ((A \ S).card:ℝ) = (B \ U).card by exact_mod_cast j)])

theorem Choice.retain (h : Choice X z m D A B) (k t : ℕ) :
    ∃ S ⊆ A, ∃ U ⊆ B, Choice X z S.card D S U ∧
      m ≤ S.card + layerLoss k t ∧ Divisible primeTable S U k t := by
  obtain ⟨f,i,g⟩ := h.pairs
  obtain ⟨T,a,y,u⟩ := paired_retain primeTable A f i k t
  have b : T.image f ⊆ B := image_subset_iff.mpr fun q c => (g q (a c)).1
  refine ⟨T,a,_,b,⟨a.trans h.left,b.trans h.right,rfl,card_image_of_injOn (i.mono a),
    f,i.mono a,fun q c => ⟨mem_image_of_mem f c,(g q (a c)).2⟩⟩,h.ac ▸ y,u⟩

theorem fill_read (j : Disjoint S B) (a : U ⊆ B) (V : Finset ℕ) :
    rawRead (S ∪ (B \ U)) V - rawRead B V = rawRead S V - rawRead U V := by
  rw [reading_part a V]
  simp only [raw_eq,reading,sum_union (j.mono_right sdiff_subset)]
  ring

theorem fill_card (j : Disjoint S B) (a : U ⊆ B) (t : U.card = S.card) :
    (S ∪ (B \ U)).card = B.card := by
  rw [card_union_of_disjoint (j.mono_right sdiff_subset),card_sdiff_of_subset a,← t]
  exact Nat.add_sub_of_le (card_le_card a)

theorem fill_count (a : S ⊆ lo (primes X) z) (b : B ⊆ hi (primes X) z) (U : Finset ℕ) :
    |count (S ∪ (B \ U)) z - count B z| = S.card := by
  have e : lo (S ∪ (B \ U)) z = S := by
    ext q
    simp only [lo,mem_filter,mem_union]
    constructor
    · rintro ⟨j|j,v⟩
      · exact j
      · exact False.elim ((mem_filter.mp (b (mem_sdiff.mp j).1)).2 v)
    · exact fun i => ⟨Or.inl i,(mem_filter.mp (a i)).2⟩
  have i : lo B z = ∅ := filter_eq_empty_iff.mpr fun _ t => (mem_filter.mp (b t)).2
  rw [count,count,e,i,card_empty,Nat.cast_zero,sub_zero,abs_of_nonneg (by positivity)]

theorem Choice.repair (h : Choice X z m D A B) (k t : ℕ) :
    ∃ R ∈ (primes X).powersetCard m, B ∈ (primes X).powersetCard m ∧
      (m:ℝ) ≤ |count R z - count B z| + layerLoss k t ∧
      (∀ V ∈ D, rawRead R V = rawRead B V) ∧
      Divisible primeTable R B k t ∧
      ∀ V : Finset ℕ, |(rawRead R V:ℝ)-rawRead B V| ≤
        |(rawRead A V:ℝ)-rawRead B V| + 2*layerLoss k t := by
  obtain ⟨S,a,U,b,u,v,y⟩ := h.retain k t
  have i : Disjoint S B := disjoint_left.mpr fun _ x y =>
    (mem_filter.mp (h.right y)).2 (mem_filter.mp (u.left x)).2
  have e := h.right.trans (show hi (primes X) z ⊆ primes X from filter_subset _ _)
  have l := u.left.trans (show lo (primes X) z ⊆ primes X from filter_subset _ _)
  have r : (A \ S).card ≤ layerLoss k t := by rw [card_sdiff_of_subset a,h.ac];omega
  let R := S ∪ (B \ U)
  have g : ∀ V, rawRead R V - rawRead B V = rawRead S V - rawRead U V := fill_read i b
  refine ⟨R,mem_powersetCard.mpr ⟨union_subset l (sdiff_subset.trans e),
    (fill_card i b u.bc).trans h.bc⟩,mem_powersetCard.mpr ⟨e,h.bc⟩,?_,?_,?_,?_⟩
  · rw [fill_count u.left h.right U]
    exact_mod_cast v
  · intro V j
    exact sub_eq_zero.mp ((g V).trans (sub_eq_zero.mpr (u.read V j)))
  · intro V j
    rw [← raw_eq,← raw_eq,g,raw_eq,raw_eq]
    exact y V j
  · intro V
    rw [← Int.cast_sub,g,Int.cast_sub]
    exact (reading_change a b (h.ac.trans h.bc.symm) u.bc.symm V).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r) (by norm_num)))

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {α β : ℝ} {X k t : ℕ}

def dyadicDepth (α : ℝ) (X : ℕ) := ⌈α*L X/log 2⌉₊
def dyadicRate := log (4/3) / log 2

theorem layer_bound (k t : ℕ) : (layerLoss k t:ℝ) ≤ (2:ℝ)^t*(3/2:ℝ)^k := by
  have j : 0 < (2:ℝ) := by norm_num
  unfold layerLoss removalLimit levels
  rw [sum_coe_sort (range k).powerset (fun u => (2^(t-u.card)-1:ℕ)),Nat.cast_sum]
  calc
    _ ≤ ∑ u ∈ (range k).powerset, (2:ℝ)^t*(1/2:ℝ)^u.card := by
      refine sum_le_sum fun u _ => ?_
      by_cases h : u.card ≤ t
      · apply (Nat.cast_le (α := ℝ) |>.mpr (Nat.sub_le _ _)).trans
        rw [Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,← mul_div_assoc,mul_one,
          le_div_iff₀ (by positivity),← pow_add,Nat.sub_add_cancel h]
      · rw [Nat.sub_eq_zero_of_le (by omega : t ≤ u.card),pow_zero,Nat.sub_self,Nat.cast_zero]
        positivity
    _ = _ := by
      have a := prod_one_add (s := range k) (f := fun _ => (1/2:ℝ))
      simp only [prod_const,card_range,show (1:ℝ)+1/2 = 3/2 by norm_num] at a
      rw [← mul_sum,← a]

theorem rate_formula : dyadicRate = 1-log (3/2)/log 2 := by
  have p : 0 < log 2 := by linarith [log_two_gt_d9]
  rw [dyadicRate,show (4:ℝ)/3 = 2/(3/2) by norm_num,log_div (by norm_num) (by norm_num),
    sub_div,div_self p.ne']

theorem depth_range (a : 0 < α) (h : 0 < L X) :
    α*L X ≤ (dyadicDepth α X:ℝ)*log 2 ∧ (dyadicDepth α X:ℝ)*log 2 ≤ α*L X+log 2 := by
  have p : 0 < log 2 := by linarith [log_two_gt_d9]
  exact ⟨(div_le_iff₀ p).mp (Nat.le_ceil _),by
    have g := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (show 0 ≤ α*L X/log 2 by positivity)) p
    rw [add_mul,one_mul,div_mul_cancel₀ _ p.ne'] at g
    exact g.le⟩

theorem depth_size (a : 0 < α) (h : 0 < L X) (y : 0 < X) :
    (X:ℝ)^α ≤ (2:ℝ)^dyadicDepth α X := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity),log_pow]
  exact (depth_range a h).1

theorem quota_log_lower : ∀ᶠ X : ℕ in atTop, L X ≤ log (quota X) + 3*F X := by
  filter_upwards [quota_factor,L_top.eventually (eventually_ge_atTop 16),eventually_size,
    eventually_quota] with X y h r t
  have p : 0 < X := by omega
  have j : 0 < quota X := t.1
  have g : (X:ℝ) ≤ quota X * L X ^ 3 := by
    have d : (X:ℝ) ≤ 8 * size X * L X := r.2.2.1
    have m := mul_le_mul_of_nonneg_right y (show 0 ≤ L X by positivity)
    linarith only [d,m,mul_le_mul_of_nonneg_right h (show 0 ≤ quota X * L X ^ 2 by positivity)]
  have w := log_le_log (show (0:ℝ) < X by positivity) g
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at w
  exact w

theorem layer_column : ∀ᶠ X : ℕ in atTop,
    cols X 2 * log (3/2) ≤ (1-dyadicRate)*L X + 2*F X := by
  filter_upwards [good_logs,eventually_quota] with X g v
  have f := g.2.2
  have p : 0 < log 2 := by linarith [log_two_gt_d9]
  have i : 1 ≤ (size X:ℝ) := by exact_mod_cast (show 1 ≤ size X by omega)
  have a := log_nonneg i
  have j : log (size X) ≤ L X := log_le_log (by positivity) (Nat.cast_le.mpr (size_le X))
  have b : (cols X 2:ℝ)*log 2 ≤ L X + 2*F X :=
    ((le_div_iff₀ p).mp (Nat.floor_le
      (show 0 ≤ (log (size X)+2*F X) / log 2 by positivity))).trans (by linarith)
  have w : 0 ≤ log (3/2) := log_nonneg (by norm_num)
  have u : log (3/2) ≤ log 2 := log_le_log (by norm_num) (by norm_num)
  rw [rate_formula,sub_sub_cancel]
  apply le_of_mul_le_mul_right _ p
  rw [add_mul,mul_right_comm (log (3/2)/log 2),div_mul_cancel₀ _ p.ne']
  linarith only [mul_le_mul_of_nonneg_right b w,mul_le_mul_of_nonneg_left u f.le]

theorem layer_saving (a : 0 < α) (b : α+β < dyadicRate) :
    ∀ᶠ X : ℕ in atTop,
      layerLoss (cols X 2) (dyadicDepth α X) * (X:ℝ)^β ≤ quota X := by
  have v : 0 < (dyadicRate - (α+β))/6 := by linarith
  filter_upwards [good_logs,quota_log_lower,eventually_quota,layer_column,
    F_top.eventually (eventually_ge_atTop (log 2)),F_small.eventually (gt_mem_nhds v)]
    with X g q u i j h
  have l := g.2.1
  have x : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have y : 0 < quota X := u.1
  refine (mul_le_mul_of_nonneg_right (layer_bound _ _) (by positivity : 0 ≤ (X:ℝ)^β)).trans ?_
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_rpow x,show log X = L X from rfl]
  linarith only [q,i,j,(div_lt_iff₀ l).mp h,(depth_range a l).2]

theorem layer_fine (a : 0 < α) (b : α < dyadicRate) :
    ∀ᶠ X : ℕ in atTop, layerLoss (cols X 2) (dyadicDepth α X) * L X ≤ quota X := by
  let c := (dyadicRate-α)/2
  have p : 0 < c := by unfold c;linarith
  have i := (isLittleO_log_rpow_atTop p).bound zero_lt_one
  filter_upwards [layer_saving a (by unfold c;linarith : α+c < dyadicRate),
    good_logs,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually i] with X u g h
  rw [one_mul,norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h
  exact (mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans h)
    (Nat.cast_nonneg _)).trans u

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {τ σ α β : ℝ} {X : ℕ}

theorem loss_accuracy (p : 0 < τ) (v : τ < dyadicRate) (a : α < β) (b : β ≤ 1) :
    ∀ᶠ X : ℕ in atTop, quota X / (L X)^β + 2*layerLoss (cols X 2) (dyadicDepth τ X) ≤
      (quota X:ℝ) / (L X)^α := by
  filter_upwards [layer_fine p v,good_logs,saving_scale (C := 3) a,
    L_top.eventually (eventually_ge_atTop 1)] with X g h s l
  have y := h.2.1
  rw [saving_log y,saving_log y] at s
  have u : layerLoss (cols X 2) (dyadicDepth τ X) ≤ (quota X:ℝ) / (L X)^β :=
    (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le l b) (Nat.cast_nonneg _)).trans g)
  have t : 3*((quota X:ℝ)/(L X)^β) ≤ quota X/(L X)^α := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (α := ℝ) (quota X))]
  linarith only [u,t]

theorem dyadic_critical (p : 0 < τ) (q : 0 < σ) (v : τ+σ < dyadicRate)
    (a : 0 < α) (b : α < 1/4) (c : β < 1/2) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ (X:ℝ)^τ ≤ (2:ℝ)^dyadicDepth τ X ∧
      ∃ z ∈ cuts X, ∀ D : Masks, D ⊆ (range (cols X 2)).powerset → (D.card:ℝ) ≤ (L X)^β →
        ∃ R ∈ (primes X).powersetCard (quota X), ∃ S ∈ (primes X).powersetCard (quota X),
          (quota X:ℝ) ≤ |count R z - count S z| + quota X/(X:ℝ)^σ ∧
          (∀ U ∈ D, rawRead R U = rawRead S U) ∧
          ∀ t : ℝ, t ≤ 2 → ∀ U ∈ (range (cols X t)).powerset,
            ((2:ℤ)^dyadicDepth τ X ∣ rawRead R U - rawRead S U) ∧
            |(rawRead R U:ℝ) - rawRead S U| ≤ quota X/(L X)^α := by
  obtain ⟨γ,i,j⟩ := exists_between b
  filter_upwards [approximate_all (a.trans i) j c,layer_saving p v,
    loss_accuracy p (by linarith) i (by linarith),good_logs] with X h e f g
  obtain ⟨u,z,y,w⟩ := h
  have m : 0 < X := by omega
  refine ⟨u,depth_size p g.2.1 m,z,y,?_⟩
  intro D d r
  obtain ⟨A,B,l,s⟩ := w D d r
  obtain ⟨R,x,t,o,n,ee,b'⟩ := l.repair (cols X 2) (dyadicDepth τ X)
  refine ⟨R,x,B,t,o.trans (add_le_add le_rfl ((le_div_iff₀ (by positivity)).mpr e)),n,?_⟩
  intro t' ht U j'
  have k := prefix_subset g.2.2 ht j'
  refine ⟨?_,(b' U).trans ((add_le_add (s U k) le_rfl).trans f)⟩
  rw [raw_eq,raw_eq]
  exact ee U k

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Decision

variable {X k d s i j n l r M J N : ℕ} {P Q T U V A S : Finset ℕ}
variable {H D : Masks} {B C K Z R L₀ a b c t x y γ α β : ℝ} {w : ℕ → ℝ}
variable {f g h u v : Coeff}

variable {τ σ : ℝ}

theorem dyadic_quota (p : 0 < τ) (q : 0 < σ) (v : τ+σ < dyadicRate)
    (a : 0 < α) (b : α < 1/3) (c : β < 1/3) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ (X:ℝ)^τ ≤ (2:ℝ)^dyadicDepth τ X ∧
      ∃ z ∈ cuts X, ∀ D : Masks, D ⊆ (range (cols X 2)).powerset → (D.card:ℝ) ≤ (L X)^β →
        ∃ R ∈ (primes X).powersetCard (quota X), ∃ S ∈ (primes X).powersetCard (quota X),
          (quota X:ℝ) ≤ |count R z - count S z| + quota X/(X:ℝ)^σ ∧
          (∀ U ∈ D, rawRead R U = rawRead S U) ∧
          ∀ t : ℝ, t ≤ 2 → ∀ U ∈ (range (cols X t)).powerset,
            ((2:ℤ)^dyadicDepth τ X ∣ rawRead R U - rawRead S U) ∧
            |(rawRead R U:ℝ) - rawRead S U| ≤ quota X/(L X)^α := by
  obtain ⟨γ,i,j⟩ := exists_between b
  filter_upwards [quota_all (a.trans i) j c,layer_saving p v,
    loss_accuracy p (by linarith) i (by linarith),good_logs] with X h e f g
  obtain ⟨u,z,y,w⟩ := h
  have m : 0 < X := by omega
  refine ⟨u,depth_size p g.2.1 m,z,y,?_⟩
  intro D d r
  obtain ⟨A,B,l,s⟩ := w D d r
  obtain ⟨R,x,t,o,n,ee,b'⟩ := l.repair (cols X 2) (dyadicDepth τ X)
  refine ⟨R,x,B,t,o.trans (add_le_add le_rfl ((le_div_iff₀ (by positivity)).mpr e)),n,?_⟩
  intro t' ht U j'
  have k := prefix_subset g.2.2 ht j'
  refine ⟨?_,(b' U).trans ((add_le_add (s U k) le_rfl).trans f)⟩
  rw [raw_eq,raw_eq]
  exact ee U k

end Decision

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Strata
open Real Finset Filter
open scoped Topology
noncomputable section

def exponent (a : ℝ) (X : ℕ) := (1+a/F X)/2
def splitAt (b : ℝ) (X : ℕ) := (L X)^(2/b)
def linear (b : ℝ) (X : ℕ) := 2*F X/b^2

theorem exponent_limit (a : ℝ) : Tendsto (exponent a) atTop (𝓝 (1/2)) := by
  have h := ((F_top.const_div_atTop a).const_add 1).div_const 2
  rw [add_zero] at h
  exact h

theorem exponent_range (a : ℝ) :
    ∀ᶠ X : ℕ in atTop, 0 < exponent a X ∧ exponent a X < 1 :=
  (exponent_limit a).eventually (Ioo_mem_nhds (by norm_num) (by norm_num))

theorem prime_split {b : ℝ} (p : 1 < b) :
    ∀ᶠ X : ℕ in atTop, ∀ i : ℕ,
      (i:ℝ)+1 ≤ splitAt b X ∨ linear b X * ((i:ℝ)+1) ≤ primeCol i := by
  have bp : 0 < b := zero_lt_one.trans p
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (prime_upper p)
  have v : Tendsto (splitAt b) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 2/b by positivity)).comp L_top
  filter_upwards [good_logs,v.eventually (eventually_ge_atTop (Y:ℝ))] with X h t
  intro i
  by_cases s : (primeCol i:ℝ) ≤ splitAt b X
  · exact .inl ((column_floor i).trans s)
  right
  have u : Y ≤ primeCol i := by exact_mod_cast t.trans (le_of_not_ge s)
  have w := hY _ u
  rw [column_rank,Nat.cast_succ] at w
  have g := log_le_log (show 0 < splitAt b X from Real.rpow_pos_of_pos h.2.1 _)
    (le_of_not_ge s)
  rw [splitAt,Real.log_rpow h.2.1] at g
  have e := (mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ i+1)).trans w
  rw [linear,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ bp] at e
  unfold F
  linarith

theorem split_power {b : ℝ} (hb : 0 < b) (a : ℝ) {X : ℕ} (l : 0 < L X) (f : 0 < F X) :
    splitAt b X ^ (1-exponent a X) * F X / L X =
      exp (-a/b) * (F X / (L X)^(1-1/b)) := by
  have e : 2/b*(1-exponent a X) = 1/b + (-a/b)/F X := by
    unfold exponent
    field_simp
    ring
  rw [splitAt,← Real.rpow_mul l.le,e,Real.rpow_add l,
    Real.rpow_def_of_pos l ((-a/b)/F X),show log (L X) = F X from rfl,
    mul_div_cancel₀ _ f.ne',Real.rpow_sub l,Real.rpow_one,div_div_eq_mul_div]
  ring

theorem major_power {b κ : ℝ} (hb : 0 < b) (hk : 0 < κ) (a : ℝ) {X : ℕ}
    (l : 0 < L X) (f : 0 < F X) :
    (linear b X)^(-(exponent a X)) * (κ*(L X)^2/F X)^(1-exponent a X) * F X / L X =
      κ * (2*κ/b^2)^(-(exponent a X)) * exp (-a) := by
  let s := exponent a X
  let y := κ*(L X)^2/F X
  have y₀ : 0 < y := by unfold y; positivity
  have w : linear b X * y = (2*κ/b^2)*(L X)^2 := by
    unfold linear y
    field_simp
  have e : ((L X)^2)^(-s) = exp (-a) / L X := by
    rw [Real.rpow_def_of_pos (by positivity),Real.log_pow,Nat.cast_ofNat,
      show log (L X) = F X from rfl,show 2*F X * -s = -a - F X by
        unfold s exponent;field_simp;ring,Real.exp_sub,show exp (F X) = L X from exp_log l]
  change (linear b X)^(-s) * y^(1-s) * F X / L X = _
  rw [sub_eq_add_neg,Real.rpow_add y₀,Real.rpow_one,mul_left_comm,
    ← Real.mul_rpow (by unfold linear;positivity) y₀.le,w,
    Real.mul_rpow (by positivity) (by positivity),e]
  unfold y s
  field_simp

end
end GoldbachResearchWide.PF06.Strata

namespace GoldbachResearchWide.PF06.Strata
open Real Finset Filter
open scoped Topology
noncomputable section

def cost (κ b a : ℝ) (X : ℕ) :=
  (exp (-a/b) * (F X / (L X)^(1-1/b)) +
    κ * (2*κ/b^2)^(-(exponent a X)) * exp (-a))/(1-exponent a X)

def deviation (X k : ℕ) := (log (volume X k) - L X) * F X / L X

theorem cost_value {b κ : ℝ} (hb : 0 < b) (hk : 0 < κ) :
    κ * (2*κ/b^2)^(-(1/2:ℝ)) * exp (-(log (2*κ)/2)) = b/2 := by
  have p : (0:ℝ) < 2*κ/b^2 := by positivity
  rw [← exp_log (show 0 < κ * _ * exp (-(log (2*κ)/2)) from
    mul_pos (mul_pos hk (Real.rpow_pos_of_pos p (-(1/2:ℝ)))) (exp_pos _)),
    ← exp_log (show 0 < b/2 by positivity)]
  congr 1
  rw [log_mul (by positivity) (by positivity),log_mul hk.ne' (by positivity),
    log_exp,log_rpow p,log_div (by positivity) (by positivity),log_pow,
    log_div hb.ne' (by norm_num),log_mul (by norm_num) hk.ne']
  push_cast
  ring

theorem cost_limit {κ b : ℝ} (hb : 1 < b) (hk : 0 < κ) :
    Tendsto (cost κ b (log (2*κ)/2)) atTop (𝓝 b) := by
  let a := log (2*κ)/2
  have hp := zero_lt_one.trans hb
  have u : 0 < 1-1/b := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  have v := (isLittleO_log_rpow_rpow_atTop 1 u).tendsto_div_nhds_zero
  simp only [Real.rpow_one] at v
  have w : Tendsto (fun X => F X/(L X)^(1-1/b)) atTop (𝓝 0) := v.comp L_top
  have g := tendsto_const_nhds.rpow (exponent_limit a).neg
    (Or.inl (by positivity : 2*κ/b^2 ≠ 0))
  have z := ((w.const_mul (exp (-a/b))).add ((g.const_mul κ).mul_const (exp (-a)))).div
    ((exponent_limit a).const_sub 1) (by norm_num)
  have r : κ * (2*κ/b^2)^(-(1/2:ℝ)) * exp (-a) = b/2 := cost_value hp hk
  rw [mul_zero,zero_add,r,show b/2/(1-1/2) = b by ring] at z
  exact z

theorem normalized_cost {κ b : ℝ} (hb : 1 < b) (hk : 0 < κ) (a : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (k:ℝ)*F X ≤ κ*(L X)^2 →
      deviation X k ≤ a + cost κ b a X := by
  filter_upwards [good_logs,exponent_range a,prime_split hb] with X h s u
  intro k w
  obtain ⟨n,l,f⟩ := h
  have p := zero_lt_one.trans hb
  have v : 0 < linear b X := by unfold linear; positivity
  have g := sumPrime_split s.1.le s.2 v (show 0 ≤ splitAt b X from
    (Real.rpow_pos_of_pos l _).le) k fun i _ => u i
  have t := Real.rpow_le_rpow (Nat.cast_nonneg k) ((le_div_iff₀ f).mpr w) (sub_pos.mpr s.2).le
  have z := g.trans (div_le_div_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_left t (Real.rpow_pos_of_pos v _).le) _)
      (sub_pos.mpr s.2).le)
  have r := rankin (show 0 < X by omega) k s.1.le
  rw [deviation,cost,← split_power p a l f,← major_power p hk a l f]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_sub (r.trans (add_le_add_right z _)) le_rfl) f.le) l.le)
  apply le_of_eq
  have o := sub_pos.mpr s.2
  have e : 2*exponent a X*L X = L X + a*L X/F X := by unfold exponent;ring
  rw [e]
  field_simp
  ring

theorem mask_upper {κ c : ℝ} (p : 0 < κ) (h : gainRate κ < c) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (k:ℝ)*F X ≤ κ*(L X)^2 → deviation X k < c := by
  have t : 1 < c-log (2*κ)/2 := by unfold gainRate at h;linarith
  obtain ⟨b,hb,bc⟩ := exists_between t
  filter_upwards [normalized_cost hb p (log (2*κ)/2),
    (cost_limit hb p).eventually (gt_mem_nhds bc)] with X z u
  intro k hk
  linarith only [z k hk,u]

end
end GoldbachResearchWide.PF06.Strata
