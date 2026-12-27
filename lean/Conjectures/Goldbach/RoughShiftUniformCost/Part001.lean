import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ColorLimits
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutBoxes

/-!
上筛权的四组分配。对紧约束保留最后一个因子。首步和第三步用直接分组，
因此头两个素数可以用完整的标签范围。第三大标签超过上限的分支另计。
-/

namespace UniformCostResearch.RoughShift
open Finset Wang2 Wang2.Sort
open WangS1.Split (mass mass_nil mass_cons mass_append acc acc_zero acc_succ term_fin)
noncomputable section

def prunedLevel : ℝ := 57105/100000
def prunedCeiling : ℝ := prunedLevel + 2/100000
def thirdTag : ℝ := 10673/100000
def middleFloor : ℝ := 14221/100000
def middleCap : ℝ := 2*thirdTag

def Bipack {α : Type*} (v : α → ℝ) (xs : List α) (A B : ℝ) : Prop :=
  ∃ l a : List α, xs.Perm (l ++ a) ∧ mass v l ≤ A ∧ mass v a ≤ B

theorem Bipack.extend {α : Type*} {v : α → ℝ} {xs : List α} {A B : ℝ}
    (h : Bipack v xs A B) {j : α} (hx : mass v xs + 2 * v j ≤ A+B) :
    Bipack v (xs ++ [j]) A B := by
  obtain ⟨l,a,he,hl,ha⟩ := h
  have ht : mass v xs = mass v (l ++ a) := (he.map v).sum_eq
  rw [mass_append] at ht
  have e : (xs ++ [j]).Perm (j :: (l ++ a)) :=
    (List.perm_append_comm (l₂ := [j])).trans (he.cons j)
  by_cases h : v j + mass v l ≤ A
  · exact ⟨j::l,a,e,by rw [mass_cons]; exact h,ha⟩
  exact ⟨l,j::a,e.trans List.perm_middle.symm,hl,by rw [mass_cons]; linarith⟩

theorem singleton_virtual {α : Type*} (v : α → ℝ) (x : α) {A B : ℝ}
    (ha : 0 ≤ A) (hb : 15/100 ≤ B) (h : 3*v x ≤ A+B)
    (hx : middleFloor ≤ v x) (hk : v x ≤ middleCap) :
    Color v [x,x] A B middleFloor middleCap := by
  by_cases h₁ : 2*v x ≤ A
  · refine ⟨[x,x],[],[],[],by simp,?_,?_,?_,?_⟩ <;>
      simp only [mass_cons,mass_nil] <;> norm_num [middleCap,thirdTag,middleFloor] at * <;> linarith
  have h₂ : v x ≤ B := by linarith
  by_cases h₃ : v x ≤ A
  · refine ⟨[x],[],[x],[],by simp,?_,?_,?_,?_⟩ <;> simp only [mass_cons,mass_nil] <;> linarith
  refine ⟨[],[x],[x],[],by simp,?_,?_,?_,?_⟩ <;> simp only [mass_cons,mass_nil] <;> linarith

theorem second_virtual {α : Type*} (v : α → ℝ) (x y t : α) {A B : ℝ}
    (ha : 0 ≤ A) (hb : 15/100 ≤ B) (h₁ : 3*v x ≤ A+B)
    (h₂ : v x + v y + 3*v t ≤ A+B) (hxy : v y ≤ v x)
    (ht : 7125/100000 < v t) (ht' : v t ≤ thirdTag)
    (hy : 2*v t < v y) (hk : v y ≤ middleCap) :
    Color v [x,y,t,t] A B middleFloor middleCap := by
  have h₀ : middleFloor ≤ 2*v t := by unfold middleFloor; linarith only [ht]
  have hh : 2*v t ≤ middleCap := mul_le_mul_of_nonneg_left ht' zero_le_two
  by_cases h : v y ≤ B
  · have hp : Bipack v [x,t,t] A (B-v y) := by
      apply Bipack.extend (xs := [x,t]) (j := t)
      · apply Bipack.extend (xs := [x]) (j := t)
        · apply Bipack.extend (xs := []) (j := x)
          · exact ⟨[],[],by simp,by simpa,by simpa using sub_nonneg.mpr h⟩
          rw [mass_nil]
          linarith
        simp only [mass_cons,mass_nil]
        linarith
      simp only [mass_cons,mass_nil]
      linarith
    obtain ⟨l,a,he,hl,hr⟩ := hp
    have hp : [x,y,t,t].Perm ([x,t,t] ++ [y]) :=
      (List.Perm.cons x (List.perm_middle (a := y) (l₁ := [t,t]) (l₂ := [])).symm)
    refine ⟨l,a,[y],[],?_,hl,?_,?_,?_⟩
    · simpa only [List.append_nil,List.append_assoc] using hp.trans (he.append_right [y])
    all_goals simp only [mass_cons,mass_nil]; linarith
  have htB : v t ≤ B := by unfold thirdTag at ht'; linarith
  by_cases h' : 2*v t ≤ B
  · refine ⟨[x,y],[t],[],[t],by simp,?_,?_,?_,?_⟩ <;>
      simp only [mass_cons,mass_nil] <;> linarith
  refine ⟨[x,y,t],[],[],[t],by simp,?_,?_,?_,?_⟩ <;>
    simp only [mass_cons,mass_nil] <;> linarith

variable {r : ℕ} {v : Fin r → ℝ}

theorem pack_acc_mono (p : Profile v prunedCeiling true)
    {n l : ℕ} (hn : n ≤ l) (hl : l ≤ r) :
    acc v (List.finRange r) n ≤ acc v (List.finRange r) l := by
  induction l, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ l h ih =>
    rw [acc_succ,term_fin (show l < r by omega)]
    exact (ih (by omega)).trans (le_add_of_nonneg_right (p.pos _))

theorem pack_acc_lower (p : Profile v prunedCeiling true) (j : Fin r)
    (n : ℕ) (hn : n ≤ j.val) :
    (n:ℝ) * v j ≤ acc v (List.finRange r) n := by
  induction n with
  | zero => simp [acc_zero]
  | succ n ih =>
    rw [acc_succ,term_fin (show n < r by omega),Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (by omega)) (p.mono (show (⟨n,by omega⟩ : Fin r) ≤ j from
      Fin.le_def.mpr (by simp; omega)))

theorem packed_previous (p : Profile v prunedCeiling true)
    {i j : Fin r} (hij : j.val < i.val)
    (hc : acc v (List.finRange r) i.val + 3 * v i ≤ prunedCeiling)
    (hi : 7125/100000 < v i)
    (hlast : ∀ l : Fin r, l.val+1 = i.val → v l ≤ 2*v i) :
    acc v (List.finRange r) j.val + 2 * v j ≤ prunedCeiling - v i := by
  rcases Nat.eq_or_lt_of_le (show j.val+1 ≤ i.val by omega) with h|h
  · have h₁ := pack_acc_mono p h.le i.isLt.le
    rw [acc_succ,term_fin j.isLt] at h₁
    linarith only [hc,h₁,hlast j h]
  have hr : j.val + 1 < r := h.trans i.isLt
  have h₁ := pack_acc_mono p (show (j.val+1)+1 ≤ i.val by omega) i.isLt.le
  rw [acc_succ,term_fin hr,acc_succ,term_fin j.isLt] at h₁
  have h₂ : v i ≤ v ⟨j.val+1,hr⟩ := p.mono (Fin.le_def.mpr h.le)
  linarith only [hc,h₁,h₂,hi,p.cap j]

theorem packed_prefix (p : Profile v prunedCeiling true)
    {i : Fin r} (hlast : ∀ l : Fin r, l.val+1 = i.val → v l ≤ 2*v i)
    (hc : acc v (List.finRange r) i.val + 3 * v i ≤ prunedCeiling)
    (hi : 7125/100000 < v i) {A B : ℝ} (ha : 0 ≤ A) (hb : v i ≤ B)
    (he : A+B = prunedCeiling) :
    Bipack v ((List.finRange r).take i.val ++ [i]) A (B-v i) := by
  apply Bipack.extend _ (by change acc v (List.finRange r) i.val + _ ≤ _; linarith only [hc,he])
  suffices hh : ∀ n, n ≤ i.val → Bipack v ((List.finRange r).take n) A (B-v i) from
    hh _ le_rfl
  intro n hn
  induction n with
  | zero =>
    exact ⟨[],[],by simp,by simpa,by simpa using sub_nonneg.mpr hb⟩
  | succ n ih =>
    let j : Fin r := ⟨n,by omega⟩
    have hj : (List.finRange r).take (n+1) = (List.finRange r).take n ++ [j] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega),List.getElem_finRange]
      simp [j]
    rw [hj]
    apply (ih (by omega)).extend
    rw [← add_sub_assoc,he]
    exact packed_previous p (i := i) (j := j) hn hc hi hlast

theorem pruned_color (p : Profile v prunedCeiling true)
    (h3 : ∀ j, 2 ≤ j.val → v j ≤ thirdTag)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 15/100 ≤ B) (he : A+B = prunedCeiling) :
    Color v (List.finRange r) A B middleFloor middleCap := by
  apply color_fin p (by norm_num [prunedCeiling,prunedLevel]) he ha (by linarith)
    (by norm_num [middleFloor]; linarith) (by norm_num [middleCap,thirdTag])
    (by norm_num [middleCap,thirdTag,middleFloor])
  intro i hmark hclose
  have hc := p.cube i hmark
  have hi : 7125/100000 < v i := by
    norm_num [middleCap,thirdTag,middleFloor] at hclose
    linarith only [hc,hclose]
  by_cases hz : i.val = 0
  · rw [hz,acc_zero] at hc hclose
    rw [hz,List.take_zero,List.nil_append]
    apply singleton_virtual _ _ ha hb (by linarith only [hc,he])
    · norm_num [prunedCeiling,prunedLevel,middleCap,thirdTag,middleFloor] at hclose ⊢
      linarith only [hclose]
    · norm_num [middleCap,thirdTag]
      linarith only [p.cap i]
  have hm : ¬ Even (i.val+1) := by simpa [marked,JointTenth.Sort.marked] using hmark
  rw [Nat.even_iff] at hm
  have h2 : 2 ≤ i.val := by omega
  have ht := h3 i h2
  by_cases hlast : ∀ l : Fin r, l.val+1 = i.val → v l ≤ 2*v i
  swap
  · push Not at hlast
    obtain ⟨y,hy,hy'⟩ := hlast
    have hy₁ : y.val = 1 := by
      by_contra hn
      have hb' := h3 y (by omega)
      unfold thirdTag at hb'
      linarith only [hi,hy',hb']
    let x : Fin r := ⟨0,by omega⟩
    have hi₂ : i.val = 2 := by omega
    have h₁ := p.cube x (by simp [x,marked,JointTenth.Sort.marked])
    change acc v (List.finRange r) 0 + _ ≤ _ at h₁
    rw [acc_zero] at h₁
    have hl : (List.finRange r).take i.val = [x,y] := by
      rw [hi₂,List.take_succ_eq_append_getElem (by simp; omega),
        List.take_succ_eq_append_getElem (by simp; omega)]
      simp only [List.take_zero,List.getElem_finRange]
      simpa [x] using (show (⟨1,by omega⟩ : Fin r) = y by ext; exact hy₁.symm)
    rw [hl]
    unfold acc at hc
    rw [hl,mass_cons,mass_cons,mass_nil] at hc
    apply second_virtual _ _ _ _ ha hb (by linarith only [h₁,he]) (by linarith only [hc,he])
      (p.mono (Fin.le_def.mpr (Nat.zero_le _))) hi ht hy'
    norm_num [middleCap,thirdTag]
    linarith only [p.cap y]
  have hB : v i ≤ B := by norm_num [thirdTag] at ht; linarith only [ht,hb]
  obtain ⟨l,a,hp,hl,hr⟩ := packed_prefix p hlast hc hi ha hB he
  refine ⟨l,a,[],[i],?_,hl,?_,?_,?_⟩
  · simpa only [List.append_assoc,List.append_nil,List.cons_append,List.nil_append] using
      hp.append_right [i]
  · rw [mass_nil,mass_cons,mass_nil]
    linarith only [hr]
  · rw [mass_nil,mass_cons,mass_nil,middleCap]
    linarith only [ht]
  · rw [mass_nil,mass_cons,mass_nil,middleFloor]
    linarith only [hr,hi]

theorem pruned_limits {ν : ℝ} (hl : 24/1000 ≤ ν) (hu : ν ≤ 4175/10000)
    (p : Profile v prunedCeiling true)
    (h3 : ∀ j, 2 ≤ j.val → v j ≤ thirdTag) :
    ∃ l a b c : List (Fin r), (List.finRange r).Perm (l ++ a ++ b ++ c) ∧
      Pack.Limits ν (1/100000 + mass v l) (mass v a) (mass v b) (mass v c) := by
  obtain ⟨l,a,b,c,hp,hq,h₁,h₂,h₃⟩ := pruned_color p h3
    (A := ν-3/100000) (B := 5711/10000-ν) (by linarith) (by linarith)
    (by rw [prunedCeiling,prunedLevel]; ring)
  refine ⟨l,a,b,c,hp,?_⟩
  norm_num [middleCap,thirdTag,middleFloor] at h₂ h₃
  constructor <;> norm_num [Goldbach.Dyadic2k.HighModulus.r6η] <;> linarith

end
end UniformCostResearch.RoughShift

/-!
上筛只保留至多两个大标签。两个不同素数的标签相同时仍分别计数。
由 Goldbach-Proofs 贡献者的 WeakChenLi2026S2SieveLower 的 CutBoxes 和 RosserAllocation 改写。
来源为研究台 f2c997a6 版本，原始筛层来自 logtrusoul 等贡献者。
按 Apache License 2.0 授权，见 tools/rough_shift/LICENSE-GOLDBACH.txt。
-/

namespace UniformCostResearch.RoughShift
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open Wang2 Wang2.Sort
open scoped Classical
noncomputable section

open WangS1.Split (Rows support_iff Grid fourier_tuple)

/-- 允许二分标签本身的完整范围。压缩到第三个因子后不再要求头两个素数至多为块高的 0.162 次方。 -/
structure RoomFrame (θ : ℝ) (k Pₗ : ℕ) (P : Finset ℕ) : Prop where
  level₂ : 2 ≤ Pₗ
  cost : (Pₗ : ℝ) ≤ (2^k:ℝ)^(θ-1/100000)
  level_cap : Pₗ ≤ 2^k
  prime : ∀ p ∈ P, p.Prime
  cap : ∀ p ∈ P, (p : ℝ) ≤ (2^k : ℝ)^(201/1000 : ℝ)
  cap' : ∀ p ∈ P, p ≤ 2^k

variable {r k D : ℕ} {x j : Fin r → ℕ} {v : Fin r → ℝ} {u : Bool}
  {P : Finset ℕ} {θ : ℝ}

theorem RoomFrame.profile (f : RoomFrame θ k D P) (hθ : 51/100 ≤ θ) (hk : (r+2)*100000 ≤ k)
    (hx : x ∈ Fintype.piFinset (fun i => primeBin P (j i))) (ht : tupleRosserCut D u x) :
    Profile (fun i => tagWeight k (j i)) θ u := by
  rw [← JointTenth.Sort.weight_eq (k:=k) hx]
  exact bin_profile hθ hk (fun i =>
    (f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1).pos) f.cost ht

theorem RoomFrame.rows (f : RoomFrame θ k D P) (hk : 0 < k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k)) {g : Fin r → ArithmeticFunction ℂ}
    (hg : ∀ i n, ‖g i n‖ ≤ 1 ∧ (g i n ≠ 0 → n ∈ primeBin P (j i))) :
    Rows k (fun i => tagWeight k (j i)) g := by
  refine ⟨fun i n => (hg i n).1,?_,?_⟩
  · intro i n hn
    obtain ⟨hp,he⟩ := mem_filter.mp ((hg i n).2 hn)
    have hc := f.cap n hp
    have hh := JointTenth.Sort.bin_covers hk hc
    rw [JointTenth.Sort.bin,he] at hh
    exact hh
  intro i n hn
  have hm := (mem_filter.mp ((hg i n).2 hn)).1
  have hp := f.prime _ hm
  refine support_iff.mpr ⟨hp.pos,?_⟩
  intro a ha h
  rw [(Nat.prime_dvd_prime_iff_eq ha hp).mp h]
  exact hrough _ hm

theorem RoomFrame.fourier (f : RoomFrame θ k D P) (u : Bool) (j : Fin r → ℕ) :
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin r → ArithmeticFunction ℂ),
      (∑ a, ‖w a‖) ≤ (3 + 2 * Real.log (rosserGridModulus (2^k) r)) ^ Fintype.card (RosserRow r) ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ primeBin P (j i))) ∧
      ∀ d, rosserBoxCount P j D u d = ∑ a, w a * (∏ i, g a i) d :=
  fourier_tuple f.level₂ f.level_cap f.prime f.cap' u j

def tagOK (k : ℕ) (S : Finset ℕ) : Prop :=
  (S.filter fun p => thirdTag < bin k p).card ≤ 2

def prunedWeight (k D : ℕ) (P : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if tagOK k d.primeFactors then rosserArithmeticWeight P D true d else 0,
    by simp⟩

theorem pruned_apply (k D : ℕ) (P : Finset ℕ) (d : ℕ) :
    prunedWeight k D P d =
      if tagOK k d.primeFactors then rosserArithmeticWeight P D true d else 0 := rfl

theorem pruned_ne {k D d : ℕ} {P : Finset ℕ} (h : prunedWeight k D P d ≠ 0) :
    rosserArithmeticWeight P D true d ≠ 0 := by
  rw [pruned_apply] at h
  split at h
  · exact h
  · exact (h rfl).elim

theorem pruned_le (k D d : ℕ) (P : Finset ℕ) : |prunedWeight k D P d| ≤ 1 := by
  rw [pruned_apply]
  split
  · exact rosserArithmeticWeight_abs_le_one _ _ _ _
  · simp

def tagsPass (k : ℕ) {r : ℕ} (j : Fin r → ℕ) : Prop :=
  (univ.filter fun i => thirdTag < tagWeight k (j i)).card ≤ 2

def prunedBoxes (k D r : ℕ) (P : Finset ℕ) :=
  (boxProfiles P (2^k) r D true).filter fun j => tagsPass k j

def prunedRank (k D r : ℕ) (P : Finset ℕ) (d : ℕ) :=
  ∑ j ∈ prunedBoxes k D r P, rosserBoxCount P j D true d

variable {θ η : ℝ} {k D R r : ℕ} {P : Finset ℕ} {x j : Fin r → ℕ}

theorem pruned_box_iff (f : RoomFrame θ k D P)
    (hx : x ∈ Fintype.piFinset (fun i => primeBin P (j i))) (ht : tupleRosserCut D true x) :
    tagOK k (∏ i, x i).primeFactors ↔ tagsPass k j := by
  have hp (i : Fin r) := f.prime _ (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  obtain ⟨he,_,_⟩ := tuple_primes_facts ht.1 hp
  have hw := JointTenth.Sort.weight_eq (k:=k) hx
  have h : (univ.filter fun i => thirdTag < bin k (x i)) =
      (univ.filter fun i => thirdTag < tagWeight k (j i)) := by
    ext i
    simp only [mem_filter,congrFun hw i]
  rw [tagOK,he,tuplePrimes,filter_image,card_image_of_injective _ ht.1.injective]
  exact iff_of_eq (congrArg (fun s : Finset (Fin r) => s.card ≤ 2) h)

theorem pruned_rank_eq (f : RoomFrame θ k D P) (r d : ℕ) :
    prunedRank k D r P d =
      if tagOK k d.primeFactors then rosserDegreeCount P r D true d else 0 := by
  have hiff (j : Fin r → ℕ) (hn : rosserBoxCount P j D true d ≠ 0) :
      tagOK k d.primeFactors ↔ tagsPass k j := by
    obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
    have hh : tupleRosserCut D true x ∧ (∏ i, x i) = d := by
      by_contra h
      exact hne (ite_eq_right h)
    rw [← hh.2]
    exact pruned_box_iff f hx hh.1
  rw [prunedRank,prunedBoxes,rosserDegreeCount,
    rosser_group_by_bins P (2^k) r D d true f.cap',sum_filter,ite_sum_zero]
  apply sum_congr rfl
  intro j _
  by_cases hn : rosserBoxCount P j D true d = 0
  · simp [hn]
  rw [← hiff j hn]

theorem pruned_rank_expansion (f : RoomFrame θ k D P)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k : ℕ) : ℝ)^η ≤ p) (d : ℕ) :
    prunedWeight k D P d =
      ∑ r : Fin (R+1), (-1:ℝ) ^ r.val * (prunedRank k D r.val P d).re := by
  rw [pruned_apply]
  simp_rw [fun r => pruned_rank_eq f r d]
  by_cases hc : tagOK k d.primeFactors
  swap
  · simp only [ite_eq_right hc, Complex.zero_re, mul_zero, sum_const_zero]
  simp only [ite_eq_left hc]
  simp_rw [← rosser_degree_eq_count P D _ d true f.prime]
  change mainRosser P D true d = _
  by_cases hd : rosserPermitted P D true d
  · obtain ⟨x,hx,ht,_⟩ := permitted_tuple_exists f.prime hd rfl
    have hr := (rosser_tuple_rank_le hη (f.level₂.trans f.level_cap)
      f.level_cap (fun i => hp _ (hx i)) ht).trans hR
    let i : Fin (R+1) := ⟨d.primeFactors.card,by omega⟩
    rw [sum_eq_single i]
    · exact (ite_eq_left (show d.primeFactors.card = i.val from rfl)).symm
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Fin.ext h.symm))
    exact fun h => False.elim (h (mem_univ i))
  simp [rosser_signed_indicator,hd]

end
end UniformCostResearch.RoughShift
