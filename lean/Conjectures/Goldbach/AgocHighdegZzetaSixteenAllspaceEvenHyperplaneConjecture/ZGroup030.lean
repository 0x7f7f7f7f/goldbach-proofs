import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup029

-- SPDX-License-Identifier: Apache-2.0

section
-- Range
open Finset
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

variable {m n k : ℕ} {p : Fin 4} {L M D : ℝ} {U V : Finset O}
  {I J : Type} {a : I → Oˣ} {b : J → Oˣ}

def Residual (m : ℕ) (W : Finset O) : Prop :=
  ∃ q, ∀ x ∈ W, Ideal.Quotient.mk (frozenLevel m) x = q

def Below (a : I → Oˣ) (p : Fin 4) (M : ℝ) :=
  ∀ t, ‖wedgeEmb p (a t : O)‖ ≤ M

def Inside (m : ℕ) (a : I → Oˣ) (L : ℝ) (W : Finset O) : Prop :=
  Residual m W ∧ ∀ p M, 0 ≤ M → Below a p M → SizeAt p (L*M) W

lemma Residual.zero : Residual m {0} := ⟨0,by simp⟩

lemma Residual.plus (h : Residual m U) (h' : Residual m V) : Residual m (combine U V) := by
  obtain ⟨q,h⟩ := h
  obtain ⟨r,h'⟩ := h'
  refine ⟨q+r,?_⟩
  intro x hx
  obtain ⟨⟨u,v⟩,hh,rfl⟩ := mem_image.mp hx
  rw [map_add,h _ (mem_product.mp hh).1,h' _ (mem_product.mp hh).2]

lemma Residual.sum [Fintype J] [DecidableEq J] {W : J → Finset O} (h : ∀ i, Residual m (W i)) :
    Residual m (stack W) := by
  choose q hq using h
  refine ⟨∑ i, q i,?_⟩
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  rw [map_sum]
  exact sum_congr rfl fun i _ => hq i _ (Fintype.mem_piFinset.mp hv i)

lemma Residual.one {c : Oˣ} (h : c ∈ coneE (frozenLevel m)) (l : Digit m p k) (i : Fin 8) :
    Residual m (singletonDigit l c i) := by
  refine ⟨Ideal.Quotient.mk _ (direction i),?_⟩
  intro v hv
  obtain ⟨x,rfl⟩ := mem_one hv
  rw [Digit.put,map_mul,((coneE_mem _ _).mp (l.mem_unit h x)).2,mul_one]

lemma Inside.empty_row (hL : 0 ≤ L) : Inside m a L {0} := by
  refine ⟨Residual.zero,?_⟩
  intro p M hM _ x hx
  rw [mem_singleton.mp hx,map_zero,norm_zero]
  positivity

lemma Inside.mono (h : Inside m a L U) (hl : L ≤ D)
    (hab : ∀ p M, Below b p M → Below a p M) : Inside m b D U :=
  ⟨h.1,fun p M hm hM => (h.2 p M hm (hab p M hM)).mono (mul_le_mul_of_nonneg_right hl hm)⟩

lemma Inside.plus (h : Inside m a L U) (h' : Inside m a D V) :
    Inside m a (L+D) (combine U V) := by
  refine ⟨h.1.plus h'.1,fun p M hm hM => ?_⟩
  rw [add_mul]
  exact (h.2 _ _ hm hM).combine (h'.2 _ _ hm hM)

lemma Inside.sum [Fintype J] [DecidableEq J] {W : J → Finset O} (h : ∀ i, Inside m a L (W i)) :
    Inside m a (Fintype.card J * L) (stack W) := by
  refine ⟨Residual.sum (fun i => (h i).1),fun p M hm hM => ?_⟩
  have hw := SizeAt.stack (H:=fun _ => L*M) fun i => (h i).2 p M hm hM
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc] using hw

lemma inside_single {l : Digit m p k} {t : I} {i : Fin 8}
    (hL : 0 ≤ L) (hd : ∀ p i, ‖side p i‖ ≤ L)
    (ha : ∀ t, a t ∈ coneE (frozenLevel m)) :
    Inside m (rowSample l a) L (singletonDigit l (a t) i) := by
  refine ⟨Residual.one (ha t) _ _,?_⟩
  intro q M hm hM v hv
  obtain ⟨x,rfl⟩ := mem_one hv
  rw [Digit.put,map_mul,norm_mul]
  exact mul_le_mul (hd q i) (hM (x,t)) (norm_nonneg _) hL

lemma Member.inside {l : Digit m p k} (h : Member l a U)
    (hL : 0 ≤ L) (hd : ∀ p i, ‖side p i‖ ≤ L)
    (ha : ∀ t, a t ∈ coneE (frozenLevel m)) : Inside m (rowSample l a) (2*L) U := by
  rcases h with rfl|⟨i,t,rfl⟩|⟨i,j,r,t,_,rfl⟩
  · exact Inside.empty_row (by positivity)
  · exact (inside_single hL hd ha).mono (by linarith) (fun _ _ h => h)
  · rw [two_mul]
    exact (inside_single hL hd ha).plus (inside_single hL hd ha)

end
end Sixteen.Front

end

section
-- PrefixRows
/- Sums of digits from distinct heights, with a bound uniform over prefixes. -/
open Finset
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

variable {n : ℕ} {p : Fin 4} {b B F : ℝ} {a : Fin n → ℝ}

def Steep (a : Fin n → ℝ) (b B : ℝ) :=
  0 < b ∧ 0 < B ∧ (∀ i, 0 < a i) ∧ ∀ i j, i < j → (1+4*b*B)*a j ≤ a i

lemma Steep.tail (h : Steep a b B) (s : Finset (Fin n)) (i : Fin n) (hs : ∀ j ∈ s, i < j) :
    4*b*B * (∑ j ∈ s, a j) ≤ a i := by
  induction s using Finset.strongInductionOn generalizing i with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simpa using (h.2.2.1 i).le
    let j := s.min' hne
    have hj : j ∈ s := s.min'_mem hne
    have ht : ∀ l ∈ s.erase j, j < l := by
      intro l hl
      obtain ⟨hne,hl⟩ := mem_erase.mp hl
      exact (s.min'_le _ hl).lt_of_ne hne.symm
    have hb := ih (s.erase j) (erase_ssubset hj) j ht
    rw [← sum_erase_add _ _ hj,mul_add]
    linarith only [hb,h.2.2.2 i j (hs j hj)]

theorem Steep.sum_gap (h : Steep a b B) (v : Fin n → ℂ)
    (hu : ∀ i, ‖v i‖ ≤ 2*(b*a i))
    (hl : ∀ i, v i ≠ 0 → a i ≤ B*‖v i‖)
    (ht : ∀ i, v i ≠ 0 → F ≤ a i) (hn : ∃ i, v i ≠ 0) :
    F ≤ 2*B*‖∑ i, v i‖ := by
  have hB := h.2.1
  let s := univ.filter (fun i => v i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let j := s.min' hs
  have hj : j ∈ s := s.min'_mem hs
  have hj' : v j ≠ 0 := (mem_filter.mp hj).2
  let T := s.erase j
  have hT : ∀ i ∈ T, j < i := by
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    exact (s.min'_le i hi).lt_of_ne hne.symm
  have hg : 2*B*‖∑ i ∈ T, v i‖ ≤ a j := by
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (sum_le_sum fun i _ => hu i)) (by positivity : 0 ≤ 2*B)).trans ?_
    simp only [← mul_sum]
    linarith only [h.tail T j hT]
  have he : ∑ i, v i = (∑ i ∈ T, v i) + v j := by
    rw [show T = s.erase j from rfl,sum_erase_add _ _ hj]
    exact (sum_subset (filter_subset _ _) fun i hi hn =>
      by_contra fun h => hn (mem_filter.mpr ⟨hi,h⟩)).symm
  rw [he]
  have hw := norm_sub_le ((∑ i ∈ T, v i) + v j) (∑ i ∈ T, v i)
  rw [add_sub_cancel_left] at hw
  linarith only [mul_le_mul_of_nonneg_left hw hB.le,ht j hj',hl j hj',hg]

def Rows (p : Fin 4) (a : Fin n → ℝ) (b B F : ℝ) (W : Fin n → Finset O) :=
  ∀ i, (SizeAt p (b*a i) (W i) ∧ Separated p (a i) B (W i) ∧ F ≤ a i) ∨ W i = {0}

theorem Rows.gap {W : Fin n → Finset O} (h : Rows p a b B F W) (ha : Steep a b B)
    {x y : Fin n → O} (hx : x ∈ Fintype.piFinset W) (hy : y ∈ Fintype.piFinset W)
    (hne : x ≠ y) : F ≤ 2*B*‖wedgeEmb p ((∑ i, x i) - (∑ i, y i))‖ := by
  let v i := wedgeEmb p (x i-y i)
  have hr i : ‖v i‖ ≤ 2*(b*a i) ∧ (v i ≠ 0 → a i ≤ B*‖v i‖ ∧ F ≤ a i) := by
    have hx' := Fintype.mem_piFinset.mp hx i
    have hy' := Fintype.mem_piFinset.mp hy i
    rcases h i with ⟨hu,hl,hf⟩|he
    · constructor
      · rw [show v i = wedgeEmb p (x i) - wedgeEmb p (y i) by rw [← map_sub],two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hu _ hx') (hu _ hy'))
      · exact fun hn => ⟨hl _ hx' _ hy' (fun e => hn (by simp [v,e])),hf⟩
    · rw [he,mem_singleton] at hx' hy'
      simp only [v,hx',hy',sub_self,map_zero,norm_zero,ne_eq,not_true_eq_false,false_implies,
        and_true]
      exact mul_nonneg (by norm_num) (mul_nonneg ha.1.le (ha.2.2.1 i).le)
  rw [← sum_sub_distrib,map_sum]
  refine ha.sum_gap v (fun i => (hr i).1) (fun i hn => ((hr i).2 hn).1)
    (fun i hn => ((hr i).2 hn).2) ?_
  by_contra! hz
  exact hne (funext fun i => sub_eq_zero.mp (places_injective p ((hz i).trans (map_zero _).symm)))

theorem Rows.build {W : Fin n → Finset O} (h : Rows p a b B F W)
    (ha : Steep a b B) (hf : 0 < F) :
    Free W ∧ Separated p F (2*B) (stack W) := by
  constructor
  · intro x hx y hy he
    by_contra hn
    have hw := h.gap ha hx hy hn
    change (∑ i, x i) = (∑ i, y i) at he
    rw [he,sub_self,map_zero,norm_zero,mul_zero] at hw
    exact hf.not_ge hw
  · intro u hu v hv hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact h.gap ha hx hy (by rintro rfl; exact hn rfl)

end
end Sixteen.Front

end

section
-- RowBook
open Finset
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

structure Frame (D K : ℝ) : Prop where
  cone : 1 ≤ D
  side : ∀ p i, ‖Front.side p i‖ ≤ D
  constant : 1 ≤ K
  gap : ChordGap K

theorem frame_exists : ∃ D K, Frame D K := by
  obtain ⟨K,hK,h⟩ := chord_gap
  obtain ⟨D,hD,h'⟩ := direction_bound
  exact ⟨D,K,hD,h',hK,h⟩

variable {n m k : ℕ} {p : Fin 4} {D K C F : ℝ} {a : Fin n → ℝ}
    {J : Fin n → Type} {l : Digit m p k} {u : ∀ i, J i → Oˣ}

structure Layout (l : Digit m p k) (u : ∀ i, J i → Oˣ)
    (D K C : ℝ) (a : Fin n → ℝ) : Prop where
  hk : 0 < k
  frame : Frame D K
  upper : 1 ≤ C
  fixed : ∀ i t, u i t ∈ coneE (frozenLevel m)
  lo : ∀ i t, a i ≤ ‖wedgeEmb p (u i t:O)‖
  hi : ∀ i, Below (rowSample l (u i)) p (C*a i)
  decays : Steep a (2*D*C) (2*k*K)

lemma Layout.frozen (h : Layout l u D K C a) (t) :
    grow l u t ∈ coneE (frozenLevel m) :=
  l.mem_unit (h.fixed _ _) _

lemma Layout.row (h : Layout l u D K C a) {i} {W : Finset O}
    (hw : Member l (u i) W) :
    Inside m (grow l u) (2*D) W ∧
    SizeAt p (2*D*C*a i) W ∧ Separated p (a i) (2*k*K) W := by
  have hd := zero_le_one.trans h.frame.cone
  have hc := zero_le_one.trans h.upper
  have hf := (h.decays.2.2.1 i).le
  have ht := hw.inside hd h.frame.side (h.fixed i)
  refine ⟨ht.mono le_rfl (fun _ _ hM t => hM ⟨i,t⟩),?_,?_⟩
  · rw [mul_assoc (2*D)]
    exact ht.2 p _ (by positivity) (h.hi i)
  · rcases hw with rfl|⟨r,t,rfl⟩|⟨r,s,v,w,he,rfl⟩
    · intro x hx y hy hn
      exact (hn ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
    · exact (h.frame.gap l (h.fixed _ _) (h.lo _ _) r).1
    · exact (h.frame.gap l (h.fixed _ _) (h.lo _ _) r).2 _ (h.fixed _ _) (h.lo _ _) s he

lemma Layout.child (h : Layout l u D K C a) (i) (x : Fin k) :
    Below (reflected l (u i) x) p (C*a i) :=
  fun t => h.hi i (x,t)

variable [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]

set_option maxHeartbeats 600000 in
theorem Layout.rows (h : Layout l u D K C a) (S : Finset (Fin n)) (hf : 0 < F)
    (hF : ∀ i ∈ S, F ≤ a i) :
    Admits (fun W => Inside m (grow l u) (n*(2*D)) W ∧ Separated p F (2*(2*k*K)) W)
      (65^n) (fun ξ => ∏ i ∈ S, bank l (u i) ξ) := by
  let P i W := Member l (u i) W ∧ (i ∉ S → W = {0})
  let g i ξ := if i ∈ S then bank l (u i) ξ else 1
  have ht (i) : Admits (P i) 65 (g i) := by
    by_cases hi : i ∈ S
    · exact (bank_majorant l _ (h.fixed i)).mono
        (fun _ hW => ⟨hW,fun hn => (hn hi).elim⟩) le_rfl (by simp [g,hi])
    · refine (Admits.one (P:=P i) ⟨Or.inl rfl,fun _ => rfl⟩).mono
        (fun _ h => h) (by norm_num) ?_
      simp [g,hi]
  have hg (i ξ) : 0 ≤ g i ξ := by
    unfold g
    split
    · exact zero_le_one.trans (bank_one _ _ _)
    · exact zero_le_one
  refine (Admits.product ht hg (P:=fun W => Inside m (grow l u) (n*(2*D)) W ∧
    Separated p F (2*(2*k*K)) W) ?_).mono (fun _ h => h) ?_ ?_
  · intro W hw
    have hr : Rows p a (2*D*C) (2*k*K) F W := by
      intro i
      by_cases hi : i ∈ S
      · exact Or.inl ⟨(h.row (hw i).1).2.1,(h.row (hw i).1).2.2,hF i hi⟩
      · exact Or.inr ((hw i).2 hi)
    obtain ⟨h₁,h₂⟩ := hr.build h.decays hf
    exact ⟨h₁,by simpa using Inside.sum (fun i => (h.row (hw i).1).1),h₂⟩
  · simp
  · intro ξ
    unfold g
    rw [← prod_filter]
    simp

end
end Sixteen.Front

end

section
-- BookCost
open Finset
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

variable {n m k d : ℕ} {p : Fin 4} {D K C L M B γ Z : ℝ} {a : Fin n → ℝ}
  {J : Fin n → Type} {l : Digit m p k} {u : ∀ i, J i → Oˣ}
  [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
  {f : Fin n → Fin k → Freq → ℝ}

def NoOverlap (G : ℕ) (k : ℕ) (K C L : ℝ) (a : Fin n → ℝ) : Prop :=
  ∀ j, ∃ F : ℝ, 0 < F ∧ 2*(2*k*K)*(2*(L*(C*a j))) < F ∧
    ∀ i, lead G i j → F ≤ a i

def stepCost (G n k : ℕ) (B M : ℝ) :=
  sweepFactor G B * (65^n + n*(k*(65^n*M)))

variable {G : ℕ}

theorem Layout.branch (h : Layout l u D K C a)
    (hn : NoOverlap G k K C L a)
    (hA : ∀ i x, Admits (Inside m (reflected l (u i) x) L) M (f i x))
    (hf : ∀ i x ξ, 1 ≤ f i x ξ)
    (j : Fin n) (x : Fin k) :
    Admits (Inside m (grow l u) (n*(2*D) + L)) (65^n*M)
      (fun ξ => trunk G (fun i => bank l (u i) ξ) j * f j x ξ) := by
  obtain ⟨F,hF,hF',hs⟩ := hn j
  have hB := h.rows (univ.filter (fun i => lead G i j)) hF
    (fun i hi => hs i (mem_filter.mp hi).2)
  refine hB.mul (hA j x)
    (fun ξ => prod_nonneg fun _ _ => zero_le_one.trans (bank_one _ _ _))
    (fun ξ => zero_le_one.trans (hf j x ξ)) ?_
  rintro A W ⟨ha,hs⟩ hw
  have hC := zero_le_one.trans h.upper
  have hK := zero_le_one.trans h.frame.constant
  have hx := h.decays.2.2.1 j
  have hw' := hw.2 p _ (by positivity) (h.child j x)
  exact ⟨hs.direct hw' (by positivity) hF',
    ha.plus (hw.mono le_rfl (fun _ _ hM t => hM ⟨j,x,t⟩))⟩

theorem Layout.whole [NeZero n] (h : Layout l u D K C a) (hL : 0 ≤ L) :
    Admits (Inside m (grow l u) (n*(2*D) + L)) (65^n)
      (fun ξ => ∏ i, bank l (u i) ξ) := by
  obtain ⟨j,_,hj⟩ := exists_min_image univ a univ_nonempty
  exact (h.rows _ (h.decays.2.2.1 j) hj).mono
    (fun _ hw => hw.1.mono (le_add_of_nonneg_right hL) (fun _ _ h => h)) le_rfl (fun _ => le_rfl)

theorem Layout.sweep [NeZero n] (h : Layout l u D K C a)
    (hn : NoOverlap G k K C L a) (hL : 0 ≤ L) (B : ℝ)
    (hA : ∀ i x, Admits (Inside m (reflected l (u i) x) L) M (f i x))
    (hf : ∀ i x ξ, 1 ≤ f i x ξ) :
    Admits (Inside m (grow l u) (n*(2*D) + L)) (stepCost G n k B M)
      (sweepTest l u G B f) := by
  have h₁ := Admits.total univ (fun i _ =>
    Admits.total univ (fun x _ => h.branch hn hA hf i x))
  have h₂ := ((h.whole hL).add h₁).scale (show 0 ≤ sweepFactor G B from (Real.exp_pos _).le)
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h₂
  exact h₂

def Cert {I : Type} [Fintype I] (m : ℕ) (a : I → Oˣ) (d : ℕ) (γ Z L M : ℝ) :=
  ∃ f : Freq → ℝ, Priced a d γ Z f ∧ Admits (Inside m a L) M f

lemma leaf (m : ℕ) (u : Oˣ) (hγ : 0 ≤ γ) :
    Cert m (fun _ : Unit => u) 0 γ 1 0 1 :=
  ⟨_,priced_unit u hγ,Admits.one (Inside.empty_row le_rfl)⟩

theorem Layout.raise [NeZero n] [NeZero k] (h : Layout l u D K C a)
    (hn : NoOverlap G k K C L a) (hL : 0 ≤ L) (hd : d ≤ 2) (hγ : 0 ≤ γ)
    (hZ : 0 ≤ Z) (hB : 0 < B) (he : Real.exp B ≤ k*γ^2)
    (hs : ∀ i x, Cert m (reflected l (u i) x) d γ Z L M) :
    Cert m (grow l u) (d+1) γ (rate (k*Z) B d) (n*(2*D)+L) (stepCost G n k B M) := by
  choose f hf ha using hs
  exact ⟨_,priced_sweep G l u hγ hd hZ hB he hf,
    h.sweep hn hL _ ha (fun i x ξ => (hf i x ξ).1)⟩

end
end Sixteen.Front

end

section
-- Stretch
/- Multiplicative shifts change a character by precomposition. The relative
   size of a test and the cardinality of its support are preserved. -/
open Finset
open scoped Classical BigOperators
namespace Sixteen.Front
noncomputable section

def stretch (w : Oˣ) : O →+ O := AddMonoidHom.mulRight (w:O)

variable {I : Type} {a : I → Oˣ} {m k d : ℕ} {p : Fin 4} {γ Z L M : ℝ}
    {S : Finset O}

lemma stretch_apply (w : Oˣ) (v : O) : stretch w v = v * (w:O) := rfl

lemma stretch_inj (w : Oˣ) : Function.Injective (stretch w) :=
  fun _ _ h => mul_right_cancel₀ w.isUnit.ne_zero h

lemma stretch_probe (ξ : Freq) (w : Oˣ) (A : Finset O) :
    probe A (ξ.compAddMonoidHom (stretch w)) = probe (A.image (stretch w)) ξ := by
  simp only [probe,amp,expect_eq_sum_div_card,card_image_of_injective _ (stretch_inj w),
    sum_image (stretch_inj w).injOn]
  rfl

def byUnit (a : I → Oˣ) (w : Oˣ) (t : I) := a t * w

lemma Inside.stretch (h : Inside m a L S) (w : Oˣ) :
    Inside m (byUnit a w) L (S.image (Front.stretch w)) := by
  constructor
  · obtain ⟨r,hr⟩ := h.1
    refine ⟨r * Ideal.Quotient.mk _ (w:O),?_⟩
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [stretch_apply,map_mul,hr v hv]
  · intro p M hm hM x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    let r := ‖wedgeEmb p (w:O)‖
    have hr : 0 < r := norm_pos_iff.mpr (w.isUnit.map (wedgeEmb p)).ne_zero
    have hb : Below a p (M/r) := by
      intro t
      rw [le_div_iff₀ hr]
      simpa only [byUnit,Units.val_mul,map_mul,norm_mul,r] using hM t
    rw [stretch_apply,map_mul,norm_mul]
    have ht := mul_le_mul_of_nonneg_right (h.2 p _ (by positivity) hb v hv) hr.le
    rwa [mul_assoc,div_mul_cancel₀ _ hr.ne'] at ht

variable [Fintype I]

lemma byUnit_margin (w : Oˣ) (ξ : Freq) :
    margin (byUnit a w) γ ξ = margin a γ (ξ.compAddMonoidHom (stretch w)) := by
  funext i
  have he (t) : ξ (direction i * (byUnit a w t : O)) =
      (ξ.compAddMonoidHom (stretch w)) (direction i * (a t:O)) := by
    change ξ (direction i * ((a t:O) * (w:O))) = ξ ((direction i * (a t:O)) * (w:O))
    rw [mul_assoc]
  simp only [margin,sumPhase,he]

theorem Cert.by_unit (h : Cert m a d γ Z L M) (w : Oˣ) : Cert m (byUnit a w) d γ Z L M := by
  obtain ⟨f,hf,J,t,v,A,hv,hm,ha,ht⟩ := h
  let g (ξ : Freq) := f (ξ.compAddMonoidHom (stretch w))
  refine ⟨g,?_,J,t,v,fun i => (A i).image (stretch w),hv,hm,fun i => (ha i).stretch w,?_⟩
  · intro ξ
    refine ⟨(hf _).1,fun hξ => ?_⟩
    rw [byUnit_margin]
    exact (hf _).2 (fun x => hξ _)
  · intro ξ
    simpa only [stretch_probe] using ht (ξ.compAddMonoidHom (stretch w))

theorem Cert.shift (h : Cert m a d γ Z L M) (l : Digit m p k) (x : Fin k) :
    Cert m (reflected l a x) d γ Z L M := h.by_unit (l.g ^ x.val)

lemma Cert.mono (h : Cert m a d γ Z L M) {Z' L' M' : ℝ} (hz : Z ≤ Z') (hl : L ≤ L')
    (hm : M ≤ M') : Cert m a d γ Z' L' M' := by
  obtain ⟨f,hf,ha⟩ := h
  refine ⟨f,?_,ha.mono (fun _ h => h.mono hl (fun _ _ h => h)) hm (fun _ => le_rfl)⟩
  intro ξ
  refine ⟨(hf ξ).1,fun hξ => ((hf ξ).2 hξ).mono (fun _ => le_rfl) ?_⟩
  exact mul_le_mul_of_nonneg_right hz (pow_nonneg (heat_nonneg (hf ξ).1) _)

end
end Sixteen.Front

end

section
-- BinCount
/- Counting unit samples obtained by slicing a simplex at spacing W. -/
open Finset
open scoped Classical
namespace Sixteen.Front
noncomputable section

def bins (t W : ℝ) := ⌊t/W⌋₊ + 1

variable {W t R ε Z B : ℝ} {d k : ℕ}

instance (t W : ℝ) : NeZero (bins t W) := ⟨Nat.succ_ne_zero _⟩

lemma left_in_bin (ht : 0 ≤ t) (hw : 0 < W) {i : ℕ} (hi : i < bins t W) :
    0 ≤ t - (i:ℝ)*W := by
  have h : i ≤ ⌊t/W⌋₊ := Nat.le_of_lt_succ hi
  exact sub_nonneg.mpr ((le_div_iff₀ hw).mp
    ((Nat.cast_le.mpr h).trans (Nat.floor_le (div_nonneg ht hw.le))))

lemma bins_bound (ht : 0 ≤ t) (hw : 0 < W) :
    (bins t W : ℝ) ≤ t/W+1 := by
  rw [bins,Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

lemma consume (d : ℕ) (hw : 0 < W) {x : ℝ} (hx : 0 ≤ x) :
    x^(d+1) - (max (x-W) 0)^(d+1) ≤ ((d:ℝ)+1)*W*x^d := by
  let y := max (x-W) 0
  have hy : 0 ≤ y := le_max_right _ _
  have hyx : y ≤ x := max_le (by linarith) hx
  have hd : x-y ≤ W := by unfold y; linarith [le_max_left (x-W) 0]
  rw [← geom_sum₂_mul,mul_right_comm]
  refine mul_le_mul ?_ hd (sub_nonneg.mpr hyx) (by positivity)
  have he : ((d:ℝ)+1)*x^d = ∑ _ ∈ range (d+1), x^d := by simp
  rw [he]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyx _) (by positivity : 0 ≤ x^i)).trans_eq ?_
  rw [← pow_add,show i+(d+1-1-i) = d by omega]

lemma cover_count (d : ℕ) (ht : 0 ≤ t) (hw : 0 < W) :
    t^(d+1) ≤ ((d:ℝ)+1)*W * ∑ i : Fin (bins t W), (t-i.val*W)^d := by
  let f (i : ℕ) := (max (t-i*W) 0)^(d+1)
  have h : ∑ i ∈ range (bins t W), (f i-f (i+1)) ≤
      ((d:ℝ)+1)*W * ∑ i ∈ range (bins t W), (t-i*W)^d := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hl := left_in_bin ht hw (mem_range.mp hi)
    dsimp [f]
    rw [max_eq_left hl,Nat.cast_succ,add_mul,one_mul,← sub_sub]
    exact consume d hw hl
  rw [sum_range_sub'] at h
  have hf : f 0 = t^(d+1) := by simp [f,ht]
  have h' : t - (bins t W:ℝ)*W ≤ 0 := by
    rw [bins,Nat.cast_succ,sub_nonpos]
    exact (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (t/W)) |>.le
  have hz : f (bins t W) = 0 := by dsimp [f]; rw [max_eq_right h',zero_pow (by omega)]
  rw [hf,hz,sub_zero] at h
  rwa [Fin.sum_univ_eq_sum_range (fun i => (t-i*W)^d)]

set_option maxHeartbeats 600000 in
lemma grow_lower {m : ℕ} {p : Fin 4} {J : Fin (bins t W) → Type}
    [∀ i, Fintype (J i)] (u : ∀ j, J j → Oˣ) (l : Digit m p k)
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (hz : 0 ≤ Z) (hB : 0 < B)
    (hw : 0 < W) (hwb : W ≤ B*(1+ε))
    (hj : ∀ i : Fin (bins t W), Z*((t-i.val*W)/(1+ε))^d ≤ Fintype.card (J i)) :
    rate (k*Z) B d * (t/(1+ε))^(d+1) ≤ (Fintype.card (Σ j, Fin k × J j):ℝ) := by
  rw [grow_card u l,Nat.cast_mul,Nat.cast_sum]
  have h := cover_count d ht hw
  have hs : 0 ≤ ∑ i : Fin (bins t W), (t-i.val*W)^d :=
    sum_nonneg (fun i _ => pow_nonneg (left_in_bin ht hw i.isLt) d)
  have hc := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hwb (by positivity : 0 ≤ (d:ℝ)+1)) hs)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hj i) (Nat.cast_nonneg k))
  simp only [div_pow,← mul_sum,← sum_div]
  unfold rate
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc (by positivity))
    (by positivity : 0 ≤ (k:ℝ)*Z / (B*((d:ℝ)+1)))).trans_eq ?_
  rw [pow_succ]
  field_simp
  simp only [mul_comm W]

end
end Sixteen.Front

end

section
-- LevelCaps
open Finset Real
open scoped Classical
namespace Sixteen.Front
noncomputable section

abbrev Logs := Fin 4 → ℝ

def lowerAt (h : Logs) (p : Fin 4) (t : ℝ) : Logs :=
  fun q => h q - if q = p then t else 0

lemma lowerAt_sum (h : Logs) (p : Fin 4) (t : ℝ) :
    ∑ q, lowerAt h p t q = (∑ q, h q) - t := by
  simp only [lowerAt,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]

def Cap {I : Type} (u : I → Oˣ) (m d : ℕ) (h : Logs) (E : ℝ) : Prop :=
  (∀ t, u t ∈ coneE (frozenLevel m)) ∧
  (∀ i t, unitLog (wedgeEmb i) (u t) ≤ h i+E) ∧
  (∀ i : Fin 4, d ≤ i.val → i.val < 3 → ∀ t, h i-E ≤ unitLog (wedgeEmb i) (u t))

variable {m n d k : ℕ} {p : Fin 4} {D K C W E : ℝ} {h : Logs}
  {J : Fin n → Type} {u : ∀ i, J i → Oˣ}

lemma base_caps (hm : 0 < m) :
    ∃ E : ℝ, 0 < E ∧ ∀ h : Logs, 0 ≤ ∑ i, h i →
      ∃ u : Oˣ, Cap (fun _ : Unit => u) m 0 h E := by
  obtain ⟨E,hE,hr⟩ := lattice_round hm
  refine ⟨E,hE,fun h ht => ?_⟩
  obtain ⟨u,hu,hb⟩ := hr (lowerAt h 3 (∑ i, h i)) (by rw [lowerAt_sum,sub_self])
  refine ⟨u,fun _ => hu,?_,?_⟩
  · intro i _
    have hl := (abs_le.mp (hb i)).2
    unfold lowerAt at hl
    split at hl <;> linarith
  · intro i _ hi _
    have hl := (abs_le.mp (hb i)).1
    rw [lowerAt,ite_eq_right (show i ≠ 3 by omega)] at hl
    linarith

def steps (h : Logs) (p : Fin 4) (W E : ℝ) (i : Fin n) :=
  exp (h p - i.val*W - E)

def widenBy (E : ℝ) := exp (2*E+1)

lemma digit_logs (l : Digit m p k) (x : Fin k) (a : Oˣ) (q : Fin 4) :
    unitLog (wedgeEmb q) (l.unit a x) =
      unitLog (wedgeEmb q) a + x.val * unitLog (wedgeEmb q) l.g := by
  rw [Digit.unit,unitLog_mul,← zpow_natCast,unitLog_zpow,Int.cast_natCast]

lemma digit_cap (l : Digit m p k) (x : Fin k) :
    (x.val:ℝ) * unitLog (wedgeEmb p) l.g ≤ 1 := by
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (Fin.pos x)
  exact (mul_le_mul_of_nonneg_left l.hi (by positivity : 0 ≤ (x.val:ℝ))).trans
    (by rw [← div_eq_mul_one_div,div_le_iff₀ hk,one_mul]; exact_mod_cast x.isLt.le)

lemma digit_cross (l : Digit m p k) : ∃ X : ℝ, 0 ≤ X ∧
    ∀ x : Fin k, ∀ q, |(x.val:ℝ)*unitLog (wedgeEmb q) l.g| ≤ X := by
  let f (i : Fin k × Fin 4) := |(i.1.val:ℝ)*unitLog (wedgeEmb i.2) l.g|
  obtain ⟨X,hX⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 0 X,le_max_left _ _,fun x q =>
    (hX (Set.mem_range_self (x,q))).trans (le_max_right _ _)⟩

lemma cap_grow (l : Digit m p k) (hp : p.val = d) (hw : 0 ≤ W)
    (hu : ∀ i, Cap (u i) m d (lowerAt h p (i.val*W)) E) {X : ℝ}
    (hx : ∀ x : Fin k, ∀ q, |(x.val:ℝ)*unitLog (wedgeEmb q) l.g| ≤ X) :
    Cap (grow l u) m (d+1) h (E+X) := by
  refine ⟨fun t => l.mem_unit ((hu _).1 _) _,?_,?_⟩
  · rintro q ⟨i,x,t⟩
    change unitLog (wedgeEmb q) (l.unit (u i t) x) ≤ _
    rw [digit_logs]
    have ht := (hu i).2.1 q t
    have hl := (abs_le.mp (hx x q)).2
    unfold lowerAt at ht
    split at ht <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hw]
  · rintro q hd hq ⟨i,x,t⟩
    change _ ≤ unitLog (wedgeEmb q) (l.unit (u i t) x)
    rw [digit_logs]
    have ht := (hu i).2.2 q (by omega) hq t
    have hl := (abs_le.mp (hx x q)).1
    rw [lowerAt,ite_eq_right (show q ≠ p by intro e; subst q; omega)] at ht
    linarith

end
end Sixteen.Front

end

section
-- CapLayout
open Finset Real
open scoped Classical
namespace Sixteen.Front
noncomputable section

variable {m n d k G : ℕ} {p : Fin 4} {D K W E L : ℝ} {h : Logs}
  {J : Fin n → Type} {u : ∀ i, J i → Oˣ}

lemma steps_nonneg (i : Fin n) : 0 < steps h p W E i := exp_pos _

lemma steps_far {i j : Fin n} (hg : lead G i j) (hw : 0 ≤ W) :
    exp ((G+1:ℝ)*W) * steps h p W E j ≤ steps h p W E i := by
  have ht : (i.val:ℝ)+G+1 ≤ j.val := by exact_mod_cast (show i.val+G+1 ≤ j.val from hg)
  rw [steps,steps,← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right ht hw]

lemma layout_of_caps (f : Frame D K) (l : Digit m p k) (hk : 0 < k)
    (hp : p.val = d) (hd : d < 3) (hE : 0 ≤ E)
    (hw : 0 < W) (hW : 1+4*(2*D*widenBy E)*(2*k*K) ≤ exp W)
    (hu : ∀ i, Cap (u i) m d (lowerAt h p (i.val*W)) E) :
    Layout l u D K (widenBy E) (steps h p W E) := by
  have hD := zero_lt_one.trans_le f.cone
  have hK := zero_lt_one.trans_le f.constant
  have hc : 0 < widenBy E := exp_pos _
  refine ⟨hk,f,one_le_exp_iff.mpr (by positivity),fun i => (hu i).1,?_,?_,?_⟩
  · intro i t
    have ht := (hu i).2.2 p hp.ge (by omega) t
    simp only [lowerAt,ite_true] at ht
    rw [steps]
    exact (Real.le_log_iff_exp_le (norm_pos_iff.mpr ((u i t).isUnit.map _).ne_zero)).mp ht
  · rintro i ⟨x,t⟩
    have ht := (hu i).2.1 p t
    simp only [lowerAt,ite_true] at ht
    rw [widenBy,steps,← exp_add]
    refine (log_le_iff_le_exp
      (norm_pos_iff.mpr ((rowSample l (u i) (x,t)).isUnit.map (wedgeEmb p)).ne_zero)).mp ?_
    change unitLog (wedgeEmb p) (l.unit (u i t) x) ≤ _
    rw [digit_logs]
    linarith only [ht,digit_cap l x]
  · refine ⟨by positivity,by positivity,steps_nonneg,?_⟩
    intro i j hij
    have ht := steps_far (G:=0) (h:=h) (p:=p) (E:=E) (i:=i) (j:=j) (by
      simpa only [lead,Nat.add_zero,Fin.lt_def] using hij) hw.le
    rw [Nat.cast_zero,zero_add,one_mul] at ht
    exact (mul_le_mul_of_nonneg_right hW (steps_nonneg j).le).trans ht

lemma layout_gap (h : Logs) (p : Fin 4) (hw : 0 ≤ W)
    (hg : 2*(2*k*K)*(2*(L*widenBy E)) < exp ((G+1:ℝ)*W)) :
    NoOverlap G k K (widenBy E) L (steps (n:=n) h p W E) := by
  intro j
  let a := steps h p W E j
  have ha : 0 < a := steps_nonneg j
  refine ⟨exp ((G+1:ℝ)*W) * a,by positivity,?_,fun i hi => steps_far hi hw⟩
  exact lt_of_eq_of_lt (by dsimp [a]; ring) (mul_lt_mul_of_pos_right hg ha)

end
end Sixteen.Front

end

section
-- BinWidths
open Real Filter
namespace Sixteen.Front
noncomputable section

variable {ε γ D K E W B t R L : ℝ} {k : ℕ}

theorem widths (hf : Frame D K) (E : ℝ) (he : 0 < ε) (hγ : 0 < γ) :
    ∃ (k : ℕ) (B W : ℝ), 0 < k ∧ 0 < B ∧ 1 ≤ W ∧
    exp B ≤ k*γ^2 ∧ W ≤ B*(1+ε) ∧ 8*log 65 ≤ W*ε ∧
    1 + 4*(2*D*widenBy E)*(2*k*K) ≤ exp W := by
  let a := 1 + 4*(2*D*widenBy E)*(2*K)
  have hD := zero_lt_one.trans_le hf.cone
  have hK := zero_lt_one.trans_le hf.constant
  have hE : 0 < widenBy E := exp_pos _
  have ha : 0 < a := by unfold a; positivity
  let f (k : ℕ) := log (k:ℝ)
  have ht : Tendsto f atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk,hB,hw,hg,hw'⟩ : ∃ k : ℕ, 1 ≤ k ∧
      -log (γ^2) < f k ∧ 1-log a ≤ f k ∧
      (log a-log (γ^2)*(1+ε))/ε ≤ f k ∧
      8*log 65/ε-log a ≤ f k :=
    ((eventually_ge_atTop 1).and
      ((ht.eventually (eventually_gt_atTop _)).and
        ((ht.eventually (eventually_ge_atTop _)).and
          ((ht.eventually (eventually_ge_atTop _)).and
            (ht.eventually (eventually_ge_atTop _)))))).exists
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk₀ : 0 < (k:ℝ) := by linarith
  refine ⟨k,f k+log (γ^2),f k+log a,hk,by linarith,by linarith,?_,?_,?_,?_⟩
  · rw [exp_add,show f k = log (k:ℝ) by rfl,exp_log hk₀,exp_log (by positivity)]
  · linarith only [(div_le_iff₀ he).mp hg]
  · rw [← div_le_iff₀ he]
    linarith
  · rw [exp_add,show f k = log (k:ℝ) by rfl,exp_log hk₀,exp_log ha]
    dsimp [a]
    linarith only [hk']

theorem eventually_beats_line {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ R : ℝ in atTop, b*R < exp (a*R) := by
  have ht : Tendsto (fun R : ℝ => a*R) atTop atTop := tendsto_id.const_mul_atTop ha
  filter_upwards [eventually_gt_atTop 0, ((tendsto_exp_div_pow_atTop 1).comp ht).eventually
    (eventually_gt_atTop (b/a))] with R hr hh
  change b/a < exp (a*R)/(a*R)^1 at hh
  rw [pow_one,lt_div_iff₀ (by positivity),← mul_assoc,div_mul_cancel₀ _ ha.ne'] at hh
  exact hh

lemma width_power (hw : 1 ≤ W) (hg : 8*log 65 ≤ W*ε)
    (ht : 0 ≤ t) (hr : W ≤ R) (ht' : t ≤ R) :
    (bins t W:ℝ) ≤ 2*R ∧ (65:ℝ)^bins t W ≤ exp (ε/4*R) := by
  have hW : 0 < W := zero_lt_one.trans_le hw
  have h₁ : (bins t W:ℝ) * W ≤ 2*R := by
    have ht'' := mul_le_mul_of_nonneg_right (bins_bound ht hW) hW.le
    rw [add_mul,div_mul_cancel₀ _ hW.ne'] at ht''
    linarith
  have h₂ := (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) (bins t W)) hw).trans h₁
  refine ⟨h₂,?_⟩
  have he : 0 ≤ ε := nonneg_of_mul_nonneg_right
    ((by positivity : 0 ≤ 8 * log (65:ℝ)).trans hg) hW
  have hc : exp ((bins t W:ℝ) * log 65) = (65:ℝ)^bins t W := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  rw [← hc,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) (bins t W)),
    mul_le_mul_of_nonneg_right h₁ he]

end
end Sixteen.Front

end

section
-- BinSchedule
open Real Filter
namespace Sixteen.Front
noncomputable section

variable {ε D K E W B t R L : ℝ} {k n G : ℕ}

lemma price4 (he : 0 < ε) (hr : 1 ≤ R)
    (hn : (n:ℝ) ≤ 2*R) (h65 : (65:ℝ)^n ≤ exp (ε/4*R))
    (hk : (1 + 2*k:ℝ) * R ≤ exp (ε/4*R))
    (hs : sweepFactor G B ≤ exp (ε/4*R)) :
    stepCost G n k B (exp (ε/4*R)) ≤ exp (ε*R) := by
  let x := exp (ε/4*R)
  have hx : 1 ≤ x := one_le_exp_iff.mpr (by have := zero_lt_one.trans_le hr; positivity)
  have hx' : 0 < x := exp_pos _
  have ht : 1+(n:ℝ)*k ≤ x := le_trans (by
    linarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) k),hr]) hk
  calc
    _ ≤ x * (x+n*(k*(x*x))) := by unfold stepCost; gcongr
    _ ≤ x * ((1+n*(k:ℝ))*(x*x)) := by
      nlinarith only [mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right hx'.le hx) hx'.le]
    _ ≤ x * (x*(x*x)) := by gcongr
    _ = exp (ε*R) := by
      unfold x
      rw [← exp_add,← exp_add,← exp_add]
      congr 1
      ring

theorem separate_price (he : 0 < ε) (hB : 0 < B) (hw : 0 < W) (z : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∃ G : ℕ, z*R < exp ((G+1:ℝ)*W) ∧
      sweepFactor G B ≤ exp (ε/4*R) := by
  let c := ε/(16*B)
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [eventually_beats_line (mul_pos hc hw) z,
    eventually_ge_atTop (1/c)] with R hz ht
  have hR : 1 ≤ c*R := (div_le_iff₀' hc).mp ht
  refine ⟨⌊c*R⌋₊,hz.trans_le (exp_le_exp.mpr ?_),exp_le_exp.mpr ?_⟩
  · linarith only [mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (c*R)).le hw.le]
  · have hG := Nat.floor_le (zero_le_one.trans hR)
    have hh : c*R*B = ε/16*R := by unfold c; field_simp
    linarith only [hh,mul_le_mul_of_nonneg_right hG hB.le,
      mul_le_mul_of_nonneg_right hR hB.le]

set_option maxHeartbeats 600000 in
theorem schedule_caps (he : 0 < ε) (hB : 0 < B) (hw : 1 ≤ W) (hg : 8*log 65 ≤ W*ε)
    (hD : 0 ≤ D) (K E L : ℝ) (k : ℕ) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∃ G : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ R →
      (bins t W:ℝ)*(2*D) + L*R ≤ (4*D+L)*R ∧
      stepCost G (bins t W) k B (exp (ε/4*R)) ≤ exp (ε*R) ∧
      ∀ (h : Logs) (p : Fin 4), NoOverlap G k K (widenBy E) (L*R)
        (steps (n:=bins t W) h p W E) := by
  have hw' := zero_lt_one.trans_le hw
  filter_upwards [eventually_ge_atTop W,eventually_beats_line (show 0 < ε/4 by positivity)
    (1+2*k),separate_price he hB hw' (2*(2*k*K)*(2*(L*widenBy E)))]
    with R hr hk ⟨G,hG,hG'⟩
  refine ⟨hw.trans hr,G,?_⟩
  intro t ht ht'
  obtain ⟨hn,hh⟩ := width_power hw hg ht hr ht'
  refine ⟨?_,price4 he (hw.trans hr) hn hh hk.le hG',?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hn hD]
  · intro h p
    apply layout_gap h p hw'.le
    exact lt_of_eq_of_lt (by ring) hG

end
end Sixteen.Front

end

section
-- Simplices
/- A family of unit samples simultaneously testing all additive characters.
   The physical cap is any four-coordinate half-space cut in logarithm space.
   Up to an arbitrarily small relative loss the normalized third power of
   the test height bounds the mean of the eight absolute phase averages. -/
open Real Finset Filter
open scoped Classical

namespace Sixteen.Front
noncomputable section

def Scheme (m d : ℕ) (γ δ ε : ℝ) : Prop :=
  ∃ E Z L : ℝ, 0 ≤ E ∧ 0 < Z ∧ 0 ≤ L ∧ ∀ᶠ R : ℝ in atTop,
    ∀ h : Logs, 0 ≤ ∑ i, h i → ∑ i, h i ≤ R →
      ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (u : I → Oˣ),
        Cap u m d h E ∧ Z*((∑ i, h i)/(1+δ))^d ≤ Fintype.card I ∧
        Cert m u d γ Z (L*R) (exp (ε*R))

variable {m d : ℕ} {γ δ ε : ℝ}

lemma scheme_zero (hm : 0 < m) (hγ : 0 < γ) (δ : ℝ) (he : 0 < ε) :
    Scheme m 0 γ δ ε := by
  obtain ⟨E,hE,hu⟩ := base_caps hm
  refine ⟨E,1,0,hE.le,one_pos,le_rfl,?_⟩
  filter_upwards [eventually_gt_atTop 0] with R hr h ht _
  obtain ⟨u,hu'⟩ := hu h ht
  exact ⟨Unit,inferInstance,inferInstance,fun _ => u,hu',by simp,
    (leaf m u hγ.le).mono le_rfl (by simp) (one_le_exp_iff.mpr (by positivity))⟩

lemma fine_widths {D K E : ℝ} (hf : Frame D K) (he : 0 < ε) (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ (k : ℕ) (B W : ℝ), 0 < k ∧ 0 < B ∧ 1 ≤ W ∧
    exp B ≤ k*γ^2 ∧ W ≤ B*(1+δ) ∧ 8*log 65 ≤ W*ε ∧
    1 + 4*(2*D*widenBy E)*(2*k*K) ≤ exp W := by
  obtain ⟨k,B,W,hk,hB,hW,h₁,h₂,h₃,h₄⟩ := widths hf E (lt_min he hδ) hγ
  refine ⟨k,B,W,hk,hB,hW,h₁,h₂.trans ?_,h₃.trans ?_,h₄⟩
  · gcongr
    exact min_le_right _ _
  · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (zero_le_one.trans hW)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem Scheme.succ (hm : 0 < m) (hd : d ≤ 2) (hγ : 0 < γ)
    (hδ : 0 < δ) (he : 0 < ε) (hs : Scheme m d γ δ (ε/4)) :
    Scheme m (d+1) γ δ ε := by
  obtain ⟨E,Z,L,hE,hZ,hL,hs⟩ := hs
  obtain ⟨D,K,hf⟩ := frame_exists
  have hD := zero_lt_one.trans_le hf.cone
  obtain ⟨k,B,W,hk,hB,hW,hprice,hwb,hg,hstep⟩ := fine_widths (E:=E) hf he hγ hδ
  have hw := zero_lt_one.trans_le hW
  let _ : NeZero k := ⟨hk.ne'⟩
  let p : Fin 4 := ⟨d,by omega⟩
  obtain ⟨l⟩ := digit_exists hm hk p
  obtain ⟨X,hx,hcross⟩ := digit_cross l
  refine ⟨E+X,rate (k*Z) B d,4*D+L,by positivity,by unfold rate; positivity,by positivity,?_⟩
  filter_upwards [hs,schedule_caps he hB hW hg hD.le K E L k] with R hchild hsch
  obtain ⟨hR,G,hG⟩ := hsch
  intro h ht ht'
  let t := ∑ i, h i
  let n := bins t W
  let hh (i : Fin n) := lowerAt h p (i.val*W)
  have hx (i : Fin n) : ∑ j, hh i j = t-(i.val:ℝ)*W := lowerAt_sum _ _ _
  have ht₀ (i : Fin n) : 0 ≤ ∑ j, hh i j := by
    rw [hx]
    exact left_in_bin ht hw i.isLt
  have ht₁ (i : Fin n) : ∑ j, hh i j ≤ R := by
    rw [hx]
    exact (sub_le_self _ (by positivity)).trans ht'
  choose J fj nj u hu hj hc using fun i => hchild (hh i) (ht₀ i) (ht₁ i)
  let _ : ∀ i, Fintype (J i) := fj
  let _ : ∀ i, Nonempty (J i) := nj
  let _ : NeZero n := ⟨Nat.succ_ne_zero _⟩
  have hR' : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨hl,hm',hn⟩ := hG t ht ht'
  have hlayout := layout_of_caps (h:=h) hf l hk (show p.val=d from rfl) (by omega) hE hw hstep hu
  refine ⟨(Σ i, Fin k × J i),inferInstance,⟨⟨0,0,Classical.choice (nj 0)⟩⟩,grow l u,
    cap_grow l rfl hw.le hu hcross,?_,?_⟩
  · refine grow_lower u l ht hδ.le hZ.le hB hw hwb ?_
    intro i
    rw [← show ∑ j, hh i j = (∑ j, h j) - (i.val:ℝ)*W from hx i]
    exact hj i
  · have hh' := hlayout.raise (hn h p) (by positivity) hd hγ.le hZ.le hB hprice
      (fun i x => (hc i).shift l x)
    exact hh'.mono le_rfl hl hm'

theorem scheme (hm : 0 < m) (hd : d ≤ 3) (hγ : 0 < γ)
    (hδ : 0 < δ) (he : 0 < ε) : Scheme m d γ δ ε := by
  induction d generalizing ε with
  | zero => exact scheme_zero hm hγ δ he
  | succ d ih =>
    exact Scheme.succ hm (by omega) hγ hδ he (ih (by omega) (by positivity))

end
end Sixteen.Front

end

section
-- PhaseCount
open Finset Real
open scoped Classical ComplexConjugate BigOperators
namespace Sixteen.Front
noncomputable section

variable {G : Type} [AddCommGroup G] [Fintype G] {I : Type} [Fintype I]
variable {u : I → Oˣ} {f : Freq → ℝ} {m : ℕ} {Z γ r R δ M L : ℝ}

def pull (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) : Freq :=
  ξ.compAddMonoidHom (φ.comp (AddMonoidHom.mulLeft z))

lemma pull_unit (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) (x : O) :
    ‖pull φ z ξ x‖ = 1 := AddChar.norm_apply ξ _

omit [Fintype G] in
lemma pull_eval (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) (x : O) :
    pull φ z ξ x = ξ (φ (z*x)) := rfl

lemma pull_norm (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) (i : Fin 8) :
    ‖sumPhase u (pull φ z ξ) i‖ = Fintype.card I * wave φ z (fun t => (u t : O)) i ξ := by
  have he (t) : ξ (φ (z*direction i*((u t:O)-1))) =
      pull φ z ξ (direction i * (u t:O)) * ξ (-φ (z*direction i)) := by
    rw [pull_eval,← AddChar.map_add_eq_mul,mul_sub,mul_one,map_sub,sub_eq_add_neg,mul_assoc]
  by_cases hI : Nonempty I
  · let _ := hI
    simp only [sumPhase,wave,Fintype.expect_eq_sum_div_card,he,← sum_mul,norm_div,
      norm_mul,AddChar.norm_apply,mul_one,Complex.norm_natCast]
    field_simp
  · let _ : IsEmpty I := not_nonempty_iff.mp hI
    simp [sumPhase]

set_option maxHeartbeats 600000 in
lemma margin_score (φ : O →+ G) (z : O) (ξ : AddChar G ℂ) (u : I → Oˣ) (γ : ℝ) :
    8*((Fintype.card I:ℝ)*(score φ z (fun t => (u t : O)) ξ-γ)) ≤
      ∑ i, margin u γ (pull φ z ξ) i := by
  have hl i : Fintype.card I * wave φ z (fun t => (u t:O)) i ξ - γ*Fintype.card I ≤
      margin u γ (pull φ z ξ) i := by
    rw [margin,excess,pull_norm]
    exact le_max_left _ _
  refine le_trans ?_ (sum_le_sum fun i _ => hl i)
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    score,Fintype.expect_eq_sum_div_card,Fintype.card_fin,Nat.cast_ofNat]
  exact le_of_eq (by ring)

lemma priced_high (φ : O →+ G) (z : O) (ξ : AddChar G ℂ)
    (h : Priced u 3 γ Z f) (hz : 0 < Z) (_hR : 0 ≤ R) (hr : 0 ≤ r)
    (hI : Z*R^3 ≤ Fintype.card I)
    (hs : γ+r^3 ≤ score φ z (fun t => (u t:O)) ξ) :
    exp (2*(r*R)) ≤ f (pull φ z ξ) := by
  obtain ⟨h₁,h₂⟩ := h (pull φ z ξ)
  have ht := (margin_score φ z ξ u γ).trans (h₂ (pull_unit φ z ξ)).1
  have hl := mul_le_mul hI (show r^3 ≤ score φ z (fun t => (u t:O)) ξ-γ by linarith only [hs])
    (by positivity) (Nat.cast_nonneg (Fintype.card I))
  have hu : (r*R)^3 ≤ heat (f (pull φ z ξ))^3 := by
    apply le_of_mul_le_mul_left _ hz
    rw [mul_pow]
    linarith only [ht,hl]
  rw [← unheat (zero_lt_one.trans_le h₁),exp_le_exp]
  have hp : r*R ≤ heat (f (pull φ z ξ)) := by
    by_contra! hn
    exact hu.not_gt (pow_lt_pow_left₀ hn (heat_nonneg h₁) (by decide))
  linarith only [hp]

lemma square_mean (A : Finset O) (φ : O →+ G) (z : O)
    (hi : Set.InjOn (fun x => φ (z*x)) (A:Set O)) :
    (𝔼 ξ : AddChar G ℂ, ‖∑ x ∈ A, pull φ z ξ x‖^2) = A.card := by
  have he (ξ : AddChar G ℂ) (x y : O) :
      pull φ z ξ x * conj (pull φ z ξ y) = ξ (φ (z*x) - φ (z*y)) := by
    rw [pull_eval,pull_eval,AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]
  simp_rw [← norm_sq_real, map_sum, sum_mul, mul_sum,he]
  rw [← Complex.re_expect,expect_sum_comm,Complex.re_sum]
  have hh (x) (hx : x ∈ A) : (𝔼 ξ : AddChar G ℂ, ∑ y ∈ A, ξ (φ (z*x) - φ (z*y))) = 1 := by
    rw [expect_sum_comm,sum_eq_single_of_mem x hx]
    · simp
    · intro y hy hxy
      rw [AddChar.expect_apply_eq_ite,ite_eq_right]
      exact fun hz => hxy (hi hx hy (sub_eq_zero.mp hz)).symm
  rw [sum_congr rfl (fun x hx => congrArg Complex.re (hh x hx))]
  simp

lemma probe_mean (A : Finset O) (φ : O →+ G) (z : O)
    (hi : Set.InjOn (fun x => φ (z*x)) (A:Set O)) :
    (𝔼 ξ, probe A (pull φ z ξ)) ≤ 1 := by
  simp only [probe,amp,expect_eq_sum_div_card (K:=ℂ),norm_div,Complex.norm_natCast,div_pow,
    ← mul_expect,← expect_div,square_mean A φ z hi]
  rcases Nat.eq_zero_or_pos A.card with he|he
  · simp [he]
  field_simp
  exact le_rfl

end
end Sixteen.Front

end
