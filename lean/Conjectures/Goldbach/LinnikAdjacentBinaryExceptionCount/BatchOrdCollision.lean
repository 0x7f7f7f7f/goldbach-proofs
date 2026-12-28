import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdProfile

section FileOrdCollision

/-! Errors from integer products near an endpoint or with two prime factors
in the same interval. All counting takes place in a single wheel class. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox
open scoped Classical Topology
noncomputable section

variable {X W q n : ℕ} {s a b : ℝ} {I : Finset ℕ} {z : ZMod W}

def lane (X : ℕ) {W : ℕ} (z : ZMod W) : Finset ℕ :=
  (Icc 1 (Y X)).filter fun n : ℕ => (n:ZMod W) = z

def badProducts (X : ℕ) (s : ℝ) {W : ℕ} (z : ZMod W) : Finset ℕ :=
  (lane X z).filter fun n => collision X s n

def badEdges (X : ℕ) {W : ℕ} (z : ZMod W) : Finset ℕ :=
  (lane X z).filter fun n => flank X n ∧ ¬centralBand X n

def colliding (X : ℕ) {W : ℕ} (z : ZMod W) (p m : ℕ) : Finset ℕ :=
  (lane X z).filter fun n : ℕ => p*m ∣ n ∧ p^2*m ≤ n ∧
    (n:ℝ) ≤ (1+tolerance X)*(p:ℝ)^2*m

theorem mem_lane : n ∈ lane X z ↔ (1 ≤ n ∧ n ≤ Y X) ∧ (n:ZMod W) = z := by
  rw [lane,mem_filter,mem_Icc]

theorem span_card (hq : 0 < q) (hab : a ≤ b)
    (hi : ∀ n ∈ I, 0 < n ∧ a ≤ n ∧ (n:ℝ) ≤ b)
    (he : ∀ n ∈ I, ∀ m ∈ I, n ≡ m [MOD q]) :
    (q:ℝ)*I.card ≤ b-a + 2*q := by
  rcases I.eq_empty_or_nonempty with rfl | h
  · simp only [card_empty,Nat.cast_zero,mul_zero]
    linarith [(Nat.cast_nonneg q : (0:ℝ) ≤ _)]
  let A := I.min' h
  let B := I.max' h
  have hA : A ∈ I := min'_mem _ _
  have hB : B ∈ I := max'_mem _ _
  have ha := hi A hA
  have hb := hi B hB
  have hsub : I ⊆ (Ioc (A-1) B).filter (fun n => n ≡ A [MOD q]) := by
    intro n hn
    have han : A ≤ n := min'_le _ _ hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,le_max' _ _ hn⟩,he n hn A hA⟩
  have hab' : A-1 ≤ B := by
    have : A ≤ B := min'_le _ _ hB
    omega
  have hcard := (abs_le.mp (card_modEq_Ioc_sub_abs_le (A-1) B q A hq hab')).2
  have hd := (Nat.cast_le.mpr (card_le_card hsub) : (I.card:ℝ) ≤ _)
  have h1 : (I.card:ℝ)-1 ≤ ((B:ℝ)-((A-1:ℕ):ℝ))/q := by linarith
  rw [le_div_iff₀ (by positivity : (0:ℝ) < q),Nat.cast_sub ha.1,Nat.cast_one] at h1
  linarith [ha.2.1,hb.2.2,show (1:ℝ) ≤ q by exact_mod_cast hq]

theorem lane_span (hW : 0 < W) (hsub : I ⊆ lane X z) (hab : a ≤ b)
    (hi : ∀ n ∈ I, a ≤ n ∧ (n:ℝ) ≤ b) :
    (W:ℝ)*I.card ≤ b-a + 2*W := by
  refine span_card hW hab (fun n hn => ⟨(mem_lane.mp (hsub hn)).1.1,hi n hn⟩) ?_
  intro n hn m hm
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp
    ((mem_lane.mp (hsub hn)).2.trans (mem_lane.mp (hsub hm)).2.symm)

theorem lane_span_dvd (hW : 0 < W) (hz : IsUnit z) (hq : 0 < q)
    (hsub : I ⊆ lane X z) (hab : a ≤ b)
    (hi : ∀ n ∈ I, q ∣ n ∧ a ≤ n ∧ (n:ℝ) ≤ b) :
    (q:ℝ)*W*I.card ≤ b-a + 2*((q:ℝ)*W) := by
  rw [← Nat.cast_mul]
  refine span_card (Nat.mul_pos hq hW) hab
    (fun n hn => ⟨(mem_lane.mp (hsub hn)).1.1,(hi n hn).2⟩) ?_
  intro n hn m hm
  have hu : IsUnit (n:ZMod W) := (mem_lane.mp (hsub hn)).2.symm ▸ hz
  have hc := Nat.Coprime.of_dvd_left (hi n hn).1 ((ZMod.isUnit_iff_coprime _ _).mp hu)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨(Nat.modEq_zero_iff_dvd.mpr (hi n hn).1).trans
    (Nat.modEq_zero_iff_dvd.mpr (hi m hm).1).symm, (ZMod.natCast_eq_natCast_iff _ _ _).mp
    ((mem_lane.mp (hsub hn)).2.trans (mem_lane.mp (hsub hm)).2.symm)⟩

theorem colliding_bound (hW : 0 < W) (hz : IsUnit z) (h : BinReady X s)
    (hsmall : 2*(W:ℝ) ≤ tolerance X*(X:ℝ)^s) {p m : ℕ} (hp : (X:ℝ)^s < p) (hm : 0 < m) :
    (W:ℝ) * (colliding X z p m).card ≤ 2*tolerance X*p := by
  have hp0 : 0 < p := by exact_mod_cast ((by norm_num : (0:ℝ) < 2).trans_le h.rough).trans hp
  have he := h.tol_pos
  have hab : ((p^2*m:ℕ):ℝ) ≤ (1+tolerance X)*(p:ℝ)^2*m := by
    push_cast
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right he.le)) (by positivity)
  have hc := lane_span_dvd hW hz (Nat.mul_pos hp0 hm)
    (show colliding X z p m ⊆ lane X z from filter_subset _ _) hab (fun n hn => by
      obtain ⟨_,hd,h₁,h₂⟩ := mem_filter.mp hn
      exact ⟨hd,Nat.cast_le.mpr h₁,h₂⟩)
  push_cast at hc
  have hi := hsmall.trans (mul_le_mul_of_nonneg_left hp.le he.le)
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < p*m by positivity)).mp
  linarith [mul_le_mul_of_nonneg_left hi (show (0:ℝ) ≤ p*m by positivity)]

def smaller (X : ℕ) (s : ℝ) := (Icc 1 (Y X)).filter fun p : ℕ => (X:ℝ)^s < p

theorem badProducts_cover (X : ℕ) (s : ℝ) (z : ZMod W) :
    badProducts X s z ⊆ (smaller X s).biUnion (fun p =>
      (Icc 1 (Y X / p^2)).biUnion fun m => colliding X z p m) := by
  intro n hn
  obtain ⟨hg,p,q,hp,hq,hq',hd⟩ := mem_filter.mp hn
  have hn' := (mem_lane.mp hg).1
  have hpl : p ∣ n := (dvd_mul_right p q).trans hd
  have hp0 : 0 < p := by exact_mod_cast (by positivity : 0 ≤ (X:ℝ)^s).trans_lt hp
  obtain ⟨m,rfl⟩ := hd
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn'.1
  have hle : p^2*m ≤ p*q*m := by rw [sq];gcongr
  have hm' : m ≤ Y X/p^2 := by
    rw [Nat.le_div_iff_mul_le (by positivity),Nat.mul_comm]
    exact hle.trans hn'.2
  refine mem_biUnion.mpr ⟨p,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hp0,(Nat.le_of_dvd hn'.1 hpl).trans hn'.2⟩,hp⟩,
      mem_biUnion.mpr ⟨m,mem_Icc.mpr ⟨hm,hm'⟩,mem_filter.mpr ⟨hg,?_,hle,?_⟩⟩⟩
  · rw [mul_right_comm p q m]; exact dvd_mul_right _ _
  · push_cast
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq'
      (Nat.cast_nonneg p)) (Nat.cast_nonneg m)).trans_eq (by ring)

theorem badProducts_count (hW : 0 < W) (hz : IsUnit z) (h : BinReady X s)
    (hsmall : 2*(W:ℝ) ≤ tolerance X*(X:ℝ)^s) :
    (W:ℝ) * (badProducts X s z).card ≤ 4*X*tolerance X*L X := by
  have h1 := (card_le_card (badProducts_cover X s z)).trans card_biUnion_le
  have he := h.tol_pos
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h1) (Nat.cast_nonneg W)).trans ?_
  rw [Nat.cast_sum,mul_sum]
  have h2 (p : ℕ) (hp : p ∈ smaller X s) :
      (W:ℝ) * ((Icc 1 (Y X/p^2)).biUnion (fun m => colliding X z p m)).card ≤
      4*X*tolerance X*(p:ℝ)⁻¹ := by
    have hp0 := (mem_Icc.mp (mem_filter.mp hp).1).1
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le)
      (Nat.cast_nonneg W)).trans ?_
    rw [Nat.cast_sum,mul_sum]
    refine (sum_le_sum (fun m hm => colliding_bound hW hz h hsmall (mem_filter.mp hp).2
      (show 0 < m from (mem_Icc.mp hm).1))).trans ?_
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    have hd : ((Y X / p^2:ℕ):ℝ) * (p:ℝ)^2 ≤ 2*X := by
      exact_mod_cast Nat.div_mul_le_self (Y X) (p^2)
    have hp' : (0:ℝ) < p := by exact_mod_cast hp0
    rw [← div_eq_mul_inv,le_div_iff₀ hp']
    linarith [mul_le_mul_of_nonneg_right hd he.le]
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg (show smaller X s ⊆ Icc 1 (Y X) from filter_subset _ _)
    (fun _ _ _ => by positivity)).trans ?_
  simpa [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Y,L] using
    harmonic_le_one_add_log (Y X)

theorem badEdges_count (hW : 0 < W) (h : BinReady X s) :
    (W:ℝ) * (badEdges X z).card ≤ 4*X*tolerance X + 4*W := by
  let A := (badEdges X z).filter fun n : ℕ => 5*n < X
  let B := (badEdges X z).filter fun n : ℕ => 15*X < 8*n
  have he := h.tol_pos
  have hA : (W:ℝ)*A.card ≤ (X:ℝ)/5 - (X/5 - 2*X*tolerance X) + 2*W := by
    apply lane_span (z := z) hW ((filter_subset _ _).trans (filter_subset _ _))
      (sub_le_self _ (by positivity))
    intro n hn
    obtain ⟨hn,hh⟩ := mem_filter.mp hn
    exact ⟨(mem_filter.mp hn).2.1.1, by linarith [show 5*(n:ℝ) < X by exact_mod_cast hh]⟩
  have hB : (W:ℝ)*B.card ≤ 15*X/8+2*X*tolerance X-(15*(X:ℝ)/8) + 2*W := by
    apply lane_span (z := z) hW ((filter_subset _ _).trans (filter_subset _ _))
      (le_add_of_nonneg_right (by positivity))
    intro n hn
    obtain ⟨hn,hh⟩ := mem_filter.mp hn
    exact ⟨by linarith [show 15*(X:ℝ) < 8*n by exact_mod_cast hh],(mem_filter.mp hn).2.1.2⟩
  have hsub : badEdges X z ⊆ A ∪ B := by
    intro n hn
    by_cases h' : 5*n < X
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,lt_of_not_ge fun h2 =>
        (mem_filter.mp hn).2.2 ⟨le_of_not_gt h',h2⟩⟩)
  have hu := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card hsub).trans
    (card_union_le _ _))) (Nat.cast_nonneg W : (0:ℝ) ≤ _)
  rw [Nat.cast_add,mul_add] at hu
  linarith

open Shares

def coarseWeight (X : ℕ) (s : ℝ) (cs : List Column) (n : ℕ) : ℝ :=
  if centralBand X n then Real.log X * rawScore X s cs n else 0

def signal (X : ℕ) (f : ℕ → ℝ) := series (fun n => (f n : ℂ)) (Y X)

theorem mass_signal_sub [NeZero W] {A : Finset ℤ}
    (hA : ∀ d ∈ A, (W:ℤ) ∣ d) (a : ℤ) (X : ℕ) (f g : ℕ → ℝ) (E : Set Torus) :
    mass (mask W a (shifted A (signal X f - signal X g))) E ≤
      ∑ n ∈ lane X (a:ZMod W), |f n - g n|^2 := by
  let r : ℕ → ℂ := fun n => (↑(f n - g n):ℂ)
  have hr : signal X f - signal X g = series r (Y X) := by
    funext x
    simp only [Pi.sub_apply,signal,series,r,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  rw [hr,← extend_series]
  refine (mask_translate_le a _ _ _ hA E).trans_eq ?_
  symm
  refine sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := mem_lane.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h₃)⟩
  · intro n _ m _ he
    exact_mod_cast he
  · intro i hi
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    rw [mem_Icc] at hi
    have he : (i.toNat : ℤ) = i := by omega
    refine ⟨i.toNat,mem_lane.mpr ⟨⟨by omega,by omega⟩,?_⟩,he⟩
    rw [← he] at ha
    simpa only [Int.cast_natCast] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr ha
  · intro n hn
    have hi := (mem_lane.mp hn).1
    have h' : 1 ≤ (n:ℤ) ∧ (n:ℤ) ≤ Y X := by omega
    simp only [extend,ite_eq_left h',Int.toNat_natCast,r,Complex.norm_real,Real.norm_eq_abs]

variable {δ C : ℝ} {cs : List Column}

theorem coarse_eq (h : veryLarge X s) (hδ : 0 < δ) (hc : ∀ c ∈ cs, admitted δ c)
    (hn : n ∈ lane X z) (hgood : n ∉ badProducts X s z ∪ badEdges X z) :
    (tiled X s cs).raw n = coarseWeight X s cs n := by
  unfold coarseWeight
  split
  next hh =>
    rw [tiled_matches h.1 h.2.2.2 hc n hh.1 hh.2,
      arithmetic_collision h hδ hc hh (fun h' => hgood
        (mem_union_left _ (mem_filter.mpr ⟨hn,h'⟩)))]
  next hh =>
    by_contra he
    exact hgood (mem_union_right _ (mem_filter.mpr ⟨hn,tiled_near h.1 he,hh⟩))

def collisionCost (X W : ℕ) (C : ℝ) :=
  (4*X*tolerance X*L X + (4*X*tolerance X + 4*W)) * (10*(Real.log X*C))^2

theorem mass_coarse [NeZero W] {A : Finset ℤ} (a : ℤ) (E : Set Torus)
    (hA : ∀ d ∈ A, (W:ℤ) ∣ d) (ha : IsUnit (a:ZMod W))
    (h : veryLarge X s) (hδ : 0 < δ) (hc : ∀ c ∈ cs, admitted δ c)
    (hsmall : 2*(W:ℝ) ≤ tolerance X*(X:ℝ)^s) (hC : 1 ≤ C)
    (hcs : ∀ k, k ≤ 9 → ∀ x : Fin k → ℝ, |score cs x| ≤ C)
    (hct : ∀ n, 0 < n → n ≤ 2*X → |countScore X s cs n| ≤ C) :
    (W:ℝ) * mass (mask W a (shifted A
      ((tiled X s cs).rawSeries X - signal X (coarseWeight X s cs)))) E ≤
      collisionCost X W C := by
  let z := (a:ZMod W)
  let I := badProducts X s z ∪ badEdges X z
  have hsub : I ⊆ lane X z := union_subset (filter_subset _ _) (filter_subset _ _)
  have hW := NeZero.pos W
  have hcard : (W:ℝ)*I.card ≤ 4*X*tolerance X*L X + (4*X*tolerance X + 4*W) := by
    refine (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (show I.card ≤ _ from card_union_le _ _)) (Nat.cast_nonneg W)).trans ?_
    rw [Nat.cast_add,mul_add]
    exact add_le_add (badProducts_count hW ha h.1 hsmall) (badEdges_count hW h.1)
  refine (mul_le_mul_of_nonneg_left (mass_signal_sub hA a X (tiled X s cs).raw
    (coarseWeight X s cs) E) (Nat.cast_nonneg W)).trans ?_
  rw [← sum_subset hsub (fun n hn hd => by
      rw [coarse_eq h hδ hc hn hd,sub_self,abs_zero,zero_pow (by decide : 2 ≠ 0)])]
  have hl := Real.log_natCast_nonneg X
  refine (mul_le_mul_of_nonneg_left (sum_le_sum
    (g := fun _ => (10*(Real.log X*C))^2) ?_) (Nat.cast_nonneg W)).trans ?_
  · intro n hn
    obtain ⟨hn₁,hn₂⟩ := (mem_lane.mp (hsub hn)).1
    have ht := tiled_raw_bound h.1 hC hcs hn₂
    have hh : |coarseWeight X s cs n| ≤ Real.log X*C := by
      simp only [coarseWeight,rawScore]
      split_ifs
      · rw [abs_mul,abs_of_nonneg hl]
        exact mul_le_mul_of_nonneg_left (hct n hn₁ hn₂) hl
      all_goals simp only [mul_zero,abs_zero]; exact mul_nonneg hl (by linarith)
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) _
  · rw [sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

end
end AdjacentPair.Ord

end FileOrdCollision

section FileOrdPrefix

/-! A variable upper endpoint on a rectangle costs the square of a logarithm. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

variable {M T d k : ℕ} {P : Finset ℕ} {a : ℕ → ℂ} {t : ℕ → ℕ} {E : Set Torus}
  {C B : ℝ}

def tileCost (M : ℕ) (P : Finset ℕ) (E : Set Torus) (C B : ℝ) : Prop :=
  ∀ a b : ℕ → ℂ, (∀ u ∈ Ico M (2*M), ‖a u‖ ≤ C) →
    (∀ p ∈ P, ‖b p‖ ≤ 1) → mass (rectangle M P a b) E ≤ B

def cutStep (p t d : ℕ) := p / d % 2 = 0 ∧ p / d + 1 = t / d

theorem cut_step_eq (p t d : ℕ) (w : ℂ) :
    (if p / d < t / d then w else 0) =
      (if p / (d*2) < t / (d*2) then w else 0) +
      (if cutStep p t d then w else 0) := by
  rw [← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  unfold cutStep
  split_ifs <;> first | omega | simp

theorem cut_sum (p t k : ℕ) (w : ℂ) (h : t < 2^k) :
    (if p < t then w else 0) = ∑ j ∈ range k, if cutStep p t (2^j) then w else 0 := by
  have hh (i : ℕ) : (if p < t then w else 0) = (if p/2^i < t/2^i then w else 0) +
      ∑ j ∈ range i, if cutStep p t (2^j) then w else 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [ih,cut_step_eq p t (2^i),sum_range_succ,pow_succ]
      ring
  simpa [Nat.div_eq_of_lt h] using hh k

def leftCut {T : ℕ} [NeZero T] (t : ℕ → ℕ) (d : ℕ) (a : ℕ → ℂ)
    (j : ZMod T) (u : ℕ) := a u * fourier (-((t u / d : ℕ):ℤ)) (ZMod.toAddCircle j)

def rightCut {T : ℕ} [NeZero T] (d : ℕ) (j : ZMod T) (p : ℕ) : ℂ :=
  if p / d % 2 = 0 then fourier ((p/d+1:ℕ):ℤ) (ZMod.toAddCircle j) else 0

theorem cut_orth [NeZero T] (t : ℕ → ℕ) (d : ℕ) (a : ℕ → ℂ) (p u : ℕ)
    (hp : p+1 < T) (ht : t u < T) (w : ℂ) :
    (∑ j : ZMod T, (T:ℂ)⁻¹ * (leftCut t d a j u * (rightCut d j p * w))) =
      if cutStep p (t u) d then a u*w else 0 := by
  by_cases h : p/d % 2 = 0
  · have ht' := (Nat.div_le_self (t u) d).trans_lt ht
    have hp' := (Nat.succ_le_succ (Nat.div_le_self p d)).trans_lt hp
    have he (j : ZMod T) :
        (T:ℂ)⁻¹ * (leftCut t d a j u * (rightCut d j p * w)) =
        (T:ℂ)⁻¹ * fourier (((p/d+1:ℕ):ℤ) - ((t u/d:ℕ):ℤ)) (ZMod.toAddCircle j) *
          (a u*w) := by
      rw [leftCut,rightCut,ite_eq_left h,sub_eq_add_neg,fourier_add]
      ring
    simp_rw [he]
    rw [← sum_mul,← mul_sum,root_sum]
    simp only [Int.natCast_modEq_iff,Nat.ModEq,Nat.mod_eq_of_lt hp',Nat.mod_eq_of_lt ht']
    have hT : (T:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
    by_cases heq : p/d+1 = t u/d <;> simp [cutStep,h,hT,heq]
  · simp [rightCut,h,cutStep]

def staircase (M : ℕ) (P : Finset ℕ) (a : ℕ → ℂ) (t : ℕ → ℕ)
    (cond : ℕ → ℕ → Prop) [DecidableRel cond] (x : Torus) :=
  ∑ u ∈ Ico M (2*M), ∑ p ∈ P,
    if cond p (t u) then a u * fourier ((u:ℤ) * p) x else 0

theorem staircase_cont (M : ℕ) (P : Finset ℕ) (a : ℕ → ℂ) (t : ℕ → ℕ)
    (cond : ℕ → ℕ → Prop) [DecidableRel cond] : Continuous (staircase M P a t cond) := by
  unfold staircase
  apply continuous_finsetSum
  intro u _
  apply continuous_finsetSum
  intro p _
  by_cases hc : cond p (t u)
  · simp only [hc, ↓reduceIte]
    fun_prop
  · simp only [hc, ↓reduceIte]
    exact continuous_const

theorem step_cost [NeZero T] (hp : ∀ p ∈ P, p+1 < T)
    (ht : ∀ u ∈ Ico M (2*M), t u < T)
    (ha : ∀ u ∈ Ico M (2*M), ‖a u‖ ≤ C) (h : tileCost M P E C B) (d : ℕ) :
    mass (staircase M P a t (fun p y => cutStep p y d)) E ≤ B := by
  let F := fun j : ZMod T => rectangle M P (leftCut t d a j) (rightCut d j)
  have he : staircase M P a t (fun p y => cutStep p y d) =
      fun x => ∑ j : ZMod T, (T:ℂ)⁻¹ * F j x := by
    funext x
    unfold F rectangle staircase
    simp_rw [mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun p h' => (cut_orth t d a p u (hp p h') (ht u hu) _).symm
  have hc (j : ZMod T) (_ : j ∈ (univ : Finset (ZMod T))) : Continuous (F j) := by
    unfold F rectangle
    fun_prop
  have hb (j : ZMod T) (_ : j ∈ (univ : Finset (ZMod T))) : mass (F j) E ≤ B := by
    apply h
    · intro u hu
      simpa only [leftCut,norm_mul,fourier_norm,mul_one] using ha u hu
    · intro p _
      unfold rightCut
      split <;> simp
  rw [he]
  refine (mass_weighted_sum _ F (fun _ => (T:ℂ)⁻¹) hc
    (C := (T:ℝ)⁻¹) (fun _ _ => by simp) hb).trans_eq ?_
  simp [ZMod.card,NeZero.ne T]

theorem prefix_cost (hp : ∀ p ∈ P, p+1 < 2^k)
    (ht : ∀ u ∈ Ico M (2*M), t u < 2^k)
    (ha : ∀ u ∈ Ico M (2*M), ‖a u‖ ≤ C) (h : tileCost M P E C B) :
    mass (staircase M P a t (· < ·)) E ≤ (k:ℝ)^2 * B := by
  let F := fun j : ℕ => staircase M P a t (fun p y => cutStep p y (2^j))
  have he : staircase M P a t (· < ·) = fun x => ∑ j ∈ range k, F j x := by
    funext x
    unfold F staircase
    rw [sum_comm (s := range k)]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_comm (s := range k)]
    exact sum_congr rfl fun p _ => cut_sum p (t u) k _ (ht u hu)
  rw [he]
  have hi : NeZero ((2:ℕ)^k) := ⟨by positivity⟩
  simpa only [one_mul,card_range,mul_one] using
    mass_weighted_sum (range k) F (fun _ => 1) (E := E)
      (fun _ _ => staircase_cont _ _ _ _ _) (C := 1) (fun _ _ => by simp)
      (fun j _ => step_cost hp ht ha h (2^j))

def clipped (M : ℕ) (P : Finset ℕ) (a : ℕ → ℂ) (cond : ℕ → ℕ → Prop)
    (x : Torus) :=
  ∑ u ∈ Ico M (2*M), ∑ p ∈ P,
    if cond u p then a u * fourier ((u:ℤ) * p) x else 0

theorem clipped_cont (M : ℕ) (P : Finset ℕ) (a : ℕ → ℂ) (cond : ℕ → ℕ → Prop) :
    Continuous (clipped M P a cond) := by
  unfold clipped
  apply continuous_finsetSum
  intro u _
  apply continuous_finsetSum
  intro p _
  by_cases hc : cond u p <;> simp only [hc, ↓reduceIte] <;> fun_prop

theorem clipped_cost {l : ℕ → ℕ} {cond : ℕ → ℕ → Prop}
    (hp : ∀ p ∈ P, p+1 < 2^k)
    (ht : ∀ u ∈ Ico M (2*M), t u < 2^k)
    (ha : ∀ u ∈ Ico M (2*M), ‖a u‖ ≤ C) (h : tileCost M P E C B)
    (he : MeasurableSet E)
    (hc : ∀ u ∈ Ico M (2*M), ∀ p ∈ P, cond u p ↔ l u ≤ p ∧ p < t u) :
    mass (clipped M P a cond) E ≤ 4*(k:ℝ)^2 * B := by
  let l' := fun u => min (l u) (t u)
  have hl : ∀ u ∈ Ico M (2*M), l' u < 2^k := fun u hu => lt_of_le_of_lt
    (min_le_right _ _) (ht u hu)
  have heq : clipped M P a cond = fun x =>
      staircase M P a t (· < ·) x - staircase M P a l' (· < ·) x := by
    funext x
    unfold clipped staircase l'
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p h' => ?_
    simp only [hc u hu p h']
    split_ifs <;> first | omega | simp
  rw [heq]
  refine (mass_sub (staircase_cont M P a t _) (staircase_cont M P a l' _) he).trans ?_
  linarith [prefix_cost hp ht ha h,prefix_cost hp hl ha h]

def levels (X : ℕ) := Nat.log 2 (Y X + 1) + 1

theorem levels_bound (X : ℕ) : Y X + 1 < 2^levels X :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

theorem levels_pos (X : ℕ) : 0 < levels X := Nat.succ_pos _

theorem dyad_mem {n i : ℕ} (hn : 0 < n) :
    n ∈ Ico (2^i) (2*2^i) ↔ i = Nat.log 2 n := by
  rw [mem_Ico,mul_comm,← pow_succ]
  constructor
  · intro h
    exact le_antisymm (Nat.le_log_of_pow_le (by decide) h.1)
      (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) hn.ne').mpr h.2))
  · rintro rfl
    exact ⟨Nat.pow_log_le_self _ hn.ne',Nat.lt_pow_succ_log_self (by decide) _⟩

theorem dyad_sum {X : ℕ} (f : ℕ → ℂ) :
    (∑ n ∈ Icc 1 (Y X), f n) =
      ∑ i ∈ range (levels X), ∑ n ∈ Ico (2^i) (2*2^i),
        if n ≤ Y X then f n else 0 := by
  have hh (i : ℕ) :
      (∑ n ∈ Ico (2^i) (2*2^i), if n ≤ Y X then f n else 0) =
      ∑ n ∈ Icc 1 (Y X), if i = Nat.log 2 n then f n else 0 := by
    rw [← sum_filter, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    by_cases hn : 0 < n
    · rw [mem_filter,mem_filter,dyad_mem hn,mem_Icc]
      tauto
    · have hi : 0 < 2^i := by positivity
      rw [mem_filter,mem_filter,mem_Icc,mem_Ico]
      omega
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have h := mem_Icc.mp hn
  have hi := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.ne_of_gt h.1)).mpr
    (lt_trans (Nat.lt_succ_of_le h.2) (levels_bound X))
  simp [hi]

end
end AdjacentPair.Ord

end FileOrdPrefix

section FileOrdPeel

/-! Removing the least prime factor and arranging the peeled terms in rectangles. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

variable {X p n z u : ℕ} {s : ℝ} {c : Column} {cs : List Column}

def avoids (z n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → z < p

def smallSieve (X : ℕ) (s : ℝ) (cs : List Column) (z n : ℕ) : ℝ :=
  if centralBand X n ∧ avoids z n then Real.log X * countScore X s cs n else 0

def middlePrime (X : ℕ) (s : ℝ) (z p : ℕ) : Prop :=
  p.Prime ∧ z < p ∧ (p:ℝ) ≤ (X:ℝ)^s

def middlePool (X : ℕ) (s : ℝ) (z N : ℕ) :=
  (Ico N (2*N)).filter (middlePrime X s z)

def peelCond (X u p : ℕ) : Prop :=
  centralBand X (u*p) ∧ p ≤ u.minFac

def peelCoeff (X : ℕ) (s : ℝ) (cs : List Column) (u : ℕ) : ℂ :=
  (↑(Real.log X * countScore X s cs u) : ℂ)

def peeled (X : ℕ) (s : ℝ) (cs : List Column) (z M N : ℕ) :=
  clipped M (middlePool X s z N) (peelCoeff X s cs) (peelCond X)

theorem pool_coprime {t : Fin c.n → ℕ} (ht : t ∈ marksPool X s c)
    (hp : p.Prime) (hs : (p:ℝ) ≤ (X:ℝ)^s) : (pref t).Coprime p := by
  apply Nat.coprime_prod_left_iff.mpr
  intro i _
  apply (pool_values ht i).1.coprime_iff_not_dvd.mpr
  intro hd
  have hlt : p < t i := by exact_mod_cast hs.trans_lt (pool_values ht i).2.1
  exact hlt.not_ge (Nat.le_of_dvd hp.pos hd)

theorem countScore_strip (cs : List Column) (u : ℕ) (hp : p.Prime)
    (hs : (p:ℝ) ≤ (X:ℝ)^s) :
    countScore X s cs (u*p) = countScore X s cs u := by
  have hh (c : Column) : taken X s c (u*p) = taken X s c u := by
    ext t
    rw [taken,taken,mem_filter,mem_filter]
    exact and_congr_right fun ht => ⟨(pool_coprime ht hp hs).dvd_of_dvd_mul_right,
      fun h => dvd_mul_of_dvd_left h _⟩
  simp only [countScore,hh]

theorem central_size (h : veryLarge X s) (hn : centralBand X n) :
    1 < n ∧ n ≤ Y X := by
  have hx := h.1.large
  unfold centralBand at hn
  unfold Y
  omega

theorem middle_size (h : veryLarge X s) (hp : middlePrime X s z p) : 5*p < X := by
  have hi := hp.2.2.trans_lt h.2.2.2
  exact_mod_cast (by linarith [Nat.cast_nonneg p (α := ℝ)] : 5*(p:ℝ) < X)

theorem peel_iff (h : veryLarge X s) (hp : middlePrime X s z p) :
    peelCond X u p ↔ centralBand X (u*p) ∧ p = (u*p).minFac := by
  unfold peelCond
  refine and_congr_right fun hn => ?_
  have hu : u ≠ 1 := by
    rintro rfl
    exact (middle_size h hp).not_ge (by simpa using hn.1)
  have hn' := (central_size h hn).1.ne'
  have hmin := Nat.minFac_prime hn'
  constructor
  · intro hl
    refine le_antisymm ?_ (Nat.minFac_le_of_dvd hp.1.two_le (dvd_mul_left _ _))
    rcases hmin.dvd_mul.mp (Nat.minFac_dvd (u*p)) with hd | hd
    · exact hl.trans (Nat.minFac_le_of_dvd hmin.two_le hd)
    · exact hp.1.minFac_eq.symm.trans_le (Nat.minFac_le_of_dvd hmin.two_le hd)
  · intro he
    exact he.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime hu).two_le
      (dvd_mul_of_dvd_left (Nat.minFac_dvd u) _))

theorem middle_iff (hn : 1 < n) :
    middlePrime X s z n.minFac ↔ avoids z n ∧ ¬rough X s n := by
  have hpr := Nat.minFac_prime hn.ne'
  have hd := Nat.minFac_dvd n
  constructor
  · intro h
    exact ⟨fun p hp hpn => h.2.1.trans_le (Nat.minFac_le_of_dvd hp.two_le hpn),
      fun hh => h.2.2.not_gt (hh _ hpr hd)⟩
  · rintro ⟨h,h'⟩
    refine ⟨hpr,h _ hpr hd,le_of_not_gt (fun hlt => h' ?_)⟩
    exact fun p hp hpn => hlt.trans_le (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hp.two_le hpn))

def midPrimes (X : ℕ) (s : ℝ) (z : ℕ) :=
  (Icc 1 (Y X)).filter (middlePrime X s z)

theorem small_diff (h : veryLarge X s) (hz : (z:ℝ) ≤ (X:ℝ)^s)
    (cs : List Column) (n : ℕ) :
    (↑(smallSieve X s cs z n - coarseWeight X s cs n) : ℂ) =
    if centralBand X n ∧ middlePrime X s z n.minFac then peelCoeff X s cs n else 0 := by
  by_cases hn : centralBand X n
  · have hh : rough X s n → avoids z n := by
      intro hr p hp hd
      exact_mod_cast hz.trans_lt (hr p hp hd)
    simp only [smallSieve,coarseWeight,peelCoeff,rawScore,hn,true_and,↓reduceIte,
      middle_iff (central_size h hn).1]
    by_cases hr : rough X s n
    · simp [hr,hh hr]
    by_cases ha : avoids z n <;> simp [hr,ha]
  · simp [hn,smallSieve,coarseWeight]

theorem mid_expand (n : ℕ) (w : ℂ) (h : veryLarge X s) :
    (if centralBand X n ∧ middlePrime X s z n.minFac then w else 0) =
      ∑ p ∈ midPrimes X s z, if centralBand X n ∧ p = n.minFac then w else 0 := by
  by_cases hn : centralBand X n
  · have hn' := central_size h hn
    have hi : n.minFac ∈ Icc 1 (Y X) :=
      mem_Icc.mpr ⟨(Nat.minFac_prime hn'.1.ne').pos,(Nat.minFac_le_of_dvd
        (show 2 ≤ n from hn'.1) (dvd_refl n)).trans hn'.2⟩
    simp [hn,midPrimes,hi]
  · simp [hn]

theorem strip_sum (x : Torus) (cs : List Column)
    (h : veryLarge X s) (hp : middlePrime X s z p) :
    (∑ u ∈ Icc 1 (Y X), if peelCond X u p then
      peelCoeff X s cs u * fourier ((u:ℤ) * p) x else 0) =
    ∑ n ∈ Icc 1 (Y X), if centralBand X n ∧ p = n.minFac then
      peelCoeff X s cs n * fourier (n:ℤ) x else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun u _ => u*p) ?_ ?_ ?_ ?_
  · intro u hu
    have h' := (peel_iff h hp).mp (mem_filter.mp hu).2
    have hc := central_size h h'.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hc.1.le,hc.2⟩,h'⟩
  · intro u _ v _ he
    exact Nat.eq_of_mul_eq_mul_right hp.1.pos he
  · intro n hn
    obtain ⟨hn,hc,he⟩ := mem_filter.mp hn
    have hd : p ∣ n := he.symm ▸ Nat.minFac_dvd n
    obtain ⟨u,h'⟩ := hd
    rw [mul_comm] at h'
    subst n
    have hi := mem_Icc.mp hn
    have hu : 1 ≤ u := Nat.pos_of_mul_pos_right hi.1
    exact ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨hu,
      (Nat.le_of_dvd hi.1 (dvd_mul_right _ _)).trans hi.2⟩,(peel_iff h hp).mpr ⟨hc,he⟩⟩,rfl⟩
  · intro u _
    rw [peelCoeff,peelCoeff,countScore_strip cs u hp.1 hp.2.2,Nat.cast_mul]

theorem mid_dyad (f : ℕ → ℂ) (h : veryLarge X s) :
    (∑ p ∈ midPrimes X s z, f p) =
      ∑ j ∈ range (levels X), ∑ p ∈ middlePool X s z (2^j), f p := by
  rw [midPrimes,sum_filter,dyad_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [middlePool,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : middlePrime X s z p
  · have hy : p ≤ Y X := by
      have := middle_size h hp
      unfold Y
      omega
    rw [ite_eq_left hy]
  · simp [hp]

theorem peeled_sum (x : Torus) (cs : List Column) (h : veryLarge X s)
    (hz : (z:ℝ) ≤ (X:ℝ)^s) :
    signal X (smallSieve X s cs z) x - signal X (coarseWeight X s cs) x =
      ∑ j ∈ range (levels X), ∑ i ∈ range (levels X), peeled X s cs z (2^i) (2^j) x := by
  have h1 : signal X (smallSieve X s cs z) x - signal X (coarseWeight X s cs) x =
      ∑ p ∈ midPrimes X s z, ∑ n ∈ Icc 1 (Y X),
        if centralBand X n ∧ p = n.minFac then peelCoeff X s cs n * fourier (n:ℤ) x
        else 0 := by
    unfold signal series
    rw [← sum_sub_distrib,sum_comm (s := midPrimes X s z)]
    refine sum_congr rfl fun n _ => ?_
    rw [← sub_mul,← Complex.ofReal_sub,small_diff h hz,ite_mul,zero_mul,mid_expand n _ h]
  rw [h1]
  have h2 : (∑ p ∈ midPrimes X s z, ∑ n ∈ Icc 1 (Y X),
        if centralBand X n ∧ p = n.minFac then peelCoeff X s cs n * fourier (n:ℤ) x
        else 0) =
      ∑ p ∈ midPrimes X s z, ∑ u ∈ Icc 1 (Y X),
        if peelCond X u p then peelCoeff X s cs u * fourier ((u:ℤ)*p) x else 0 :=
    sum_congr rfl fun _ hp => (strip_sum x cs h (mem_filter.mp hp).2).symm
  rw [h2,mid_dyad _ h]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,dyad_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
  by_cases hu : u ≤ Y X
  · rw [ite_eq_left hu]
  rw [ite_eq_right hu]
  symm
  refine sum_eq_zero fun p hp => ite_eq_right (fun hs => ?_)
  have hc := central_size h hs.1
  exact hu ((Nat.le_of_dvd hc.1.le (dvd_mul_right _ _)).trans hc.2)

def lowerPeel (X u : ℕ) := (X-1)/(5*u)+1

def upperPeel (X u : ℕ) := min (15*X/(8*u)) u.minFac + 1

theorem peel_range (h : veryLarge X s) (hu : 0 < u) (p : ℕ) :
    peelCond X u p ↔ lowerPeel X u ≤ p ∧ p < upperPeel X u := by
  unfold peelCond centralBand lowerPeel upperPeel
  rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by positivity),Nat.lt_succ_iff,
    le_min_iff,Nat.le_div_iff_mul_le (by positivity)]
  rw [show p*(5*u) = 5*(u*p) by ring,show p*(8*u) = 8*(u*p) by ring]
  have := h.1.large
  omega

theorem upperPeel_lt (h : veryLarge X s) (hu : 0 < u) : upperPeel X u < 2^levels X := by
  have h' : 15*X/(8*u) < Y X := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),Y]
    have := h.1.large
    nlinarith
  exact lt_trans (Nat.succ_lt_succ (lt_of_le_of_lt (min_le_left _ _) h')) (levels_bound X)

theorem peeled_cont (X : ℕ) (s : ℝ) (cs : List Column) (z M N : ℕ) :
    Continuous (peeled X s cs z M N) := clipped_cont _ _ _ _

theorem peeled_zero {M N : ℕ} (h : veryLarge X s)
    (hb : Y X < M*N ∨ middlePool X s z N = ∅) :
    peeled X s cs z M N = 0 := by
  funext x
  unfold peeled clipped
  refine sum_eq_zero fun u hu => sum_eq_zero fun p hp => ite_eq_right (fun hs => ?_)
  rcases hb with h'|h'
  · have hmn := Nat.mul_le_mul (mem_Ico.mp hu).1 (mem_Ico.mp (mem_filter.mp hp).1).1
    exact h'.not_ge (hmn.trans (central_size h hs.1).2)
  · simp [h'] at hp

theorem peeled_cost {M N : ℕ} {C B : ℝ} {E : Set Torus}
    (h : veryLarge X s) (hm : 0 < M) (hX : 2*M ≤ Y X)
    (ha : ∀ n, 0 < n → n ≤ 2*X → |countScore X s cs n| ≤ C)
    (he : MeasurableSet E)
    (ht : tileCost M (middlePool X s z N) E (Real.log X*C) B) :
    mass (peeled X s cs z M N) E ≤ 4*(levels X:ℝ)^2 * B := by
  apply clipped_cost (l := lowerPeel X) (t := upperPeel X) _ _ _ ht he
  · intro u hu p _
    exact peel_range h (hm.trans_le (mem_Ico.mp hu).1) p
  · intro p hp
    have h' := middle_size h (mem_filter.mp hp).2
    refine lt_of_le_of_lt ?_ (levels_bound X)
    unfold Y
    omega
  · exact fun _ hu => upperPeel_lt h (hm.trans_le (mem_Ico.mp hu).1)
  · intro u hu
    rw [peelCoeff,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (Real.log_natCast_nonneg X)]
    exact mul_le_mul_of_nonneg_left
      (ha _ (hm.trans_le (mem_Ico.mp hu).1) ((mem_Ico.mp hu).2.le.trans hX))
      (Real.log_natCast_nonneg _)

theorem mass_sum_bound {ι : Type*} (S : Finset ι) (F : ι → Torus → ℂ)
    (hf : ∀ i ∈ S, Continuous (F i)) {E : Set Torus} {B : ℝ}
    (hb : ∀ i ∈ S, mass (F i) E ≤ B) :
    mass (fun x => ∑ i ∈ S, F i x) E ≤ (S.card:ℝ)^2 * B := by
  simpa only [one_mul,mul_one] using mass_weighted_sum S F (fun _ => 1) hf
    (C := 1) (fun _ _ => by simp) hb

def rows (X : ℕ) := range (levels X) ×ˢ range (levels X)

def rowPiece (X : ℕ) (s : ℝ) (cs : List Column) (z : ℕ) (i : ℕ × ℕ) :=
  peeled X s cs z (2^i.2) (2^i.1)

theorem row_sum (cs : List Column) (h : veryLarge X s) (hz : (z:ℝ) ≤ (X:ℝ)^s) :
    signal X (smallSieve X s cs z) - signal X (coarseWeight X s cs) =
      fun x => ∑ i ∈ rows X, rowPiece X s cs z i x := by
  funext x
  rw [Pi.sub_apply,peeled_sum x cs h hz,rows,sum_product]
  rfl

theorem row_count (X : ℕ) : (rows X).card = (levels X)^2 := by
  simp [rows,sq]

end
end AdjacentPair.Ord

end FileOrdPeel

section FileOrdRows

/-! A common exceptional region for all dyadic parts of the least-prime sieve. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

variable {X W M N U z : ℕ} {A : Finset ℤ} {s ν η C G : ℝ}
  {F : Torus → ℂ} {cs : List Column}

def singleHigh (W M U z : ℕ) (A : Finset ℤ) (F : Torus → ℂ) (ν G : ℝ) :=
  ∀ (N : ℕ) (t : PrimeModes), z ≤ 2*N →
    (∀ j ∈ t.I, W.Coprime (t.p j)) → (∀ j ∈ t.I, z ≤ t.p j) →
    mass F ((wheelNear M W U)ᶜ ∩ high A t N ν) ≤ G

def tileBound (X : ℕ) (C ν η : ℝ) := 4*X*(Real.log X*C)^2*((1/η)*ν)

def rowBound (X : ℕ) (C ν η : ℝ) := 4*(levels X:ℝ)^2 * tileBound X C ν η

theorem complete_bij (P : Finset ℕ) (M : ℕ) (hm : 0 < M)
    (hp : ∀ a ∈ P, a.Prime ∧ 4 ≤ a) :
    ∃ t : PrimeModes, (∀ j ∈ t.I, t.p j ∈ P) ∧
      Set.BijOn (fun j => (t.p j, t.d j)) (t.I : Set ℕ)
        ((P ×ˢ ((signedModes M).erase 0) : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)) := by
  obtain ⟨t,⟨_,Q,hq,hbij⟩,ht⟩ := complete_prime_modes P M hm hp
  have hsub : Q ⊆ P := by
    intro p hp
    have hd : (1:ℤ) ∈ (signedModes M).erase 0 :=
      mem_erase.mpr ⟨by decide,mem_Ioo.mpr ⟨by omega,by omega⟩⟩
    obtain ⟨j,hj,he⟩ := hbij.surjOn (show (p,1) ∈
      ((Q ×ˢ ((signedModes M).erase 0) : Finset (ℕ × ℤ)) : Set (ℕ × ℤ))
      from mem_product.mpr ⟨hp,hd⟩)
    have h' : t.p j = p := congrArg Prod.fst he
    exact h' ▸ ht j hj
  have he := eq_of_subset_of_card_le hsub hq.ge
  exact ⟨t,ht,he ▸ hbij⟩

theorem middle_count (X N z : ℕ) (s : ℝ) :
    ((middlePool X s z N).card:ℝ) ≤ (X:ℝ)^s := by
  have hsub : middlePool X s z N ⊆ Icc 1 ⌊(X:ℝ)^s⌋₊ := by
    intro p hp
    have h := (mem_filter.mp hp).2
    exact mem_Icc.mpr ⟨h.1.pos,Nat.le_floor h.2.2⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

theorem row_tile {a : ℕ} {E : Set Torus} {t : PrimeModes}
    (ha : 0 < a) (hx : a*N ≤ Y X)
    (hbij : Set.BijOn (fun j => (t.p j, t.d j)) (t.I : Set ℕ)
      ((middlePool X s z N ×ˢ ((signedModes a).erase 0) : Finset (ℕ × ℤ)) :
        Set (ℕ × ℤ)))
    (hA : 0 < A.card) (hsize : 4*(X:ℝ)^s ≤ ν * A.card)
    (hν : 0 < ν) (hη : 0 < η) (he : MeasurableSet E)
    (ht : ∀ x ∈ E, 1 ≤ (1/η)*targetEnergy A x) (hd : Disjoint E (high A t N ν)) :
    tileCost a (middlePool X s z N) E (Real.log X*C) (tileBound X C ν η) := by
  intro f g hf hg
  have hq : 4*((middlePool X s z N).card:ℝ) ≤ ν * A.card :=
    (mul_le_mul_of_nonneg_left (middle_count _ _ _ _) (by norm_num)).trans hsize
  refine (rectangle_far _ t f g ha (filter_subset _ _) hbij
    (by positivity) hν.le zero_le_one hg he ht hA hq hd).trans ?_
  have h' : (∑ u ∈ Ico a (2*a), ‖f u‖^2) ≤ a * (Real.log X*C)^2 := by
    refine (sum_le_sum (fun u hu => pow_le_pow_left₀ (norm_nonneg _) (hf u hu) 2)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*a-a = a by omega]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' zero_le_two)
    (by positivity)).trans ?_
  have h'' : (a:ℝ)*N ≤ 2*X := by exact_mod_cast hx
  unfold tileBound
  linarith [mul_le_mul_of_nonneg_right h''
    (show 0 ≤ (Real.log X*C)^2*((1/η)*ν) by positivity)]

theorem exceptional_row {a : ℕ}
    (h : veryLarge X s) (ha : 0 < a)
    (hz : 4 ≤ z) (hW : 0 < W) (hw : W ≤ z)
    (hA : 0 < A.card) (hsize : 4*(X:ℝ)^s ≤ ν * A.card)
    (hν : 0 < ν) (hη : 0 < η) (hG : 0 ≤ G)
    (hshift : ∀ d ∈ A, (W:ℤ) ∣ d)
    (hh : singleHigh W M U z A F ν G)
    (hc : ∀ n, 0 < n → n ≤ 2*X → |countScore X s cs n| ≤ C) :
    ∃ H : Set Torus, MeasurableSet H ∧ WheelStable W H ∧
      mass F ((wheelNear M W U)ᶜ ∩ H) ≤ G ∧
      ∀ E : Set Torus, MeasurableSet E →
        (∀ x ∈ E, 1 ≤ (1/η)*targetEnergy A x) → Disjoint E H →
        mass (peeled X s cs z a N) E ≤ rowBound X C ν η := by
  by_cases hbad : Y X < a*N ∨ middlePool X s z N = ∅
  · refine ⟨∅,MeasurableSet.empty,fun _ _ _ => Iff.rfl,by simpa [mass] using hG,?_⟩
    intro E _ _ _
    rw [peeled_zero h hbad]
    simp only [mass,Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),
      MeasureTheory.integral_zero]
    unfold rowBound tileBound
    positivity
  push Not at hbad
  have hp (p : ℕ) (hp : p ∈ middlePool X s z N) : p.Prime ∧ 4 ≤ p :=
    ⟨(mem_filter.mp hp).2.1,hz.trans (mem_filter.mp hp).2.2.1.le⟩
  obtain ⟨t,ht,hbij⟩ := complete_bij _ _ ha hp
  obtain ⟨p,hp'⟩ := hbad.2
  have hn := ((mem_filter.mp hp').2.2.1.trans (mem_Ico.mp (mem_filter.mp hp').1).2)
  have hn' : 2*a ≤ Y X :=
    le_trans (by rw [mul_comm];exact Nat.mul_le_mul_left a (by omega : 2 ≤ N)) hbad.1
  have hz' (j : ℕ) (hj : j ∈ t.I) : z < t.p j := (mem_filter.mp (ht j hj)).2.2.1
  have hp' (j : ℕ) (hj : j ∈ t.I) : W.Coprime (t.p j) :=
    ((t.prime j hj).coprime_iff_not_dvd.mpr
      (fun hd => (hw.trans_lt (hz' j hj)).not_ge (Nat.le_of_dvd hW hd))).symm
  refine ⟨high A t N ν,high_measurable _ _ _ _,fun _ _ => high_period hshift hp',
    hh N t hn.le hp' (fun j hj => (hz' j hj).le),?_⟩
  intro E he ht hd
  exact peeled_cost h ha hn' hc he (row_tile ha hbad.1 hbij hA hsize hν hη he ht hd)

def peeledBound (X : ℕ) (C ν η : ℝ) :=
  ((rows X).card:ℝ)^2 * rowBound X C ν η

theorem signal_cont (X : ℕ) (f : ℕ → ℝ) : Continuous (signal X f) := series_cont _ _

theorem peeled_rows [NeZero W] (a : ℤ)
    (h : veryLarge X s) (hz' : (z:ℝ) ≤ (X:ℝ)^s)
    (hz : 4 ≤ z) (hw : W ≤ z)
    (hA : 0 < A.card) (hsize : 4*(X:ℝ)^s ≤ ν * A.card)
    (hν : 0 < ν) (hη : 0 < η) (hG : 0 ≤ G)
    (hshift : ∀ d ∈ A, (W:ℤ) ∣ d)
    (hh : singleHigh W M U z A F ν G) (hf : Continuous F)
    (hc : ∀ n, 0 < n → n ≤ 2*X → |countScore X s cs n| ≤ C) :
    ∃ H : Set Torus, MeasurableSet H ∧ WheelStable W H ∧
      mass F ((wheelNear M W U)ᶜ ∩ H) ≤ (rows X).card * G ∧
      mass (mask W a (shifted A
        (signal X (smallSieve X s cs z) - signal X (coarseWeight X s cs))))
        (critical A M W U η H) ≤ peeledBound X C ν η := by
  choose H hm hs hb he using fun i : ℕ × ℕ => exceptional_row
    (a := 2^i.2) (N := 2^i.1) h (by positivity) hz (NeZero.pos W) hw hA hsize
    hν hη hG hshift hh hc
  let T := ⋃ i ∈ rows X, H i
  have hT : MeasurableSet T := MeasurableSet.biUnion (rows X).countable_toSet fun i _ => hm i
  have ht : WheelStable W T := by
    intro x y hxy
    simp only [T,Set.mem_iUnion]
    exact exists_congr fun i => exists_congr fun _ => hs i hxy
  refine ⟨T,hT,ht,?_,?_⟩
  · have hU : (wheelNear M W U)ᶜ ∩ T = ⋃ i ∈ rows X, (wheelNear M W U)ᶜ ∩ H i := by
      simp only [T,Set.inter_iUnion]
    rw [hU]
    refine (mass_iUnion hf (rows X) (fun i => (wheelNear M W U)ᶜ ∩ H i)
      (fun i => (wheelNear_meas _ _ _).compl.inter (hm i))).trans ?_
    exact (sum_le_sum (fun i _ => hb i)).trans_eq (by rw [sum_const,nsmul_eq_mul])
  · have hE := critical_meas A M W U η hT
    have hv := (signal_cont X (smallSieve X s cs z)).sub (signal_cont X (coarseWeight X s cs))
    refine (mass_mask a (shifted_cont A hv) hE (critical_stable hshift _ _ _ ht)).trans
      ((mass_shifted_le A hv _).trans ?_)
    rw [row_sum cs h hz']
    refine mass_sum_bound (rows X) (rowPiece X s cs z) (fun _ _ => peeled_cont _ _ _ _ _ _) ?_
    intro i hi
    apply he i _ hE (critical_rich hη)
    exact Set.disjoint_left.mpr fun x hx hx' =>
      hx.2.2 (Set.mem_iUnion₂.mpr ⟨i,hi,hx'⟩)

def combBound (K C R ν : ℝ) (X n : ℕ) :=
  (n*C)^2 * (4 * farCost K X * L X / (R * ν))

theorem single_rows {ι : Type} (B : Bundle ι) {K Z R : ℝ} {J : ℕ}
    (hK : 0 < K) (hT : TwistBound K) (h : B.Bounded X Z C)
    (hX : 24 ≤ X) (hZ : 2 ≤ Z) (hZx : Z ≤ (X:ℝ)) (hM : 0 < M)
    (hU : 0 < U) (hok : TailOK X (M*W) U J) (hJ : 0 < J) (hJZ : (J:ℝ) ≤ Z)
    (hspan : 48*J ≤ z) (hR : 0 < R)
    (hr : R ^ 2 ≤ (J:ℝ)) (hN : 2*(J:ℝ) * R ≤ z)
    (hν : 0 < ν) (hA : ∀ d ∈ A, (W:ℤ) ∣ d)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, (a - b).natAbs ≤ Y X)
    (hW : 0 < W) :
    singleHigh W M U z A (B.rawSeries X) ν (combBound K C R ν X B.I.card) := by
  intro N t hn hp hz
  refine B.mass_high hK hT h hX hZ hZx hM hU hok hJ hJZ ?_ hR hr ?_ hν
    (by unfold L; exact add_nonneg zero_le_one (Real.log_nonneg (by linarith [show (24:ℝ) ≤ X by exact_mod_cast hX]))) (by unfold L Y; push_cast;linarith)
    hA hdiam hW hp hz
  · intro d hd
    unfold Y at hd
    nlinarith [Nat.mul_le_mul_left d hspan]
  · linarith [show (z:ℝ) ≤ 2*N by exact_mod_cast hn]

end
end AdjacentPair.Ord

end FileOrdRows

section FileOrdTruncate

/-! A truncated inclusion-exclusion and a local remainder counted by short smooth divisors. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

open Walk.Selberg

variable {p n Q z : ℕ} {P S T : Pool}

def little (z : ℕ) := primesIn 1 (z:ℝ)

theorem mem_little : p ∈ little z ↔ p.Prime ∧ p ≤ z := by
  rw [little,mem_primesIn]
  constructor
  · exact fun h => ⟨h.1,Nat.cast_le.mp h.2.2⟩
  · exact fun h => ⟨h.1,by exact_mod_cast h.1.one_lt,Nat.cast_le.mpr h.2⟩

theorem little_prime (z : ℕ) : PrimePool (little z) := fun _ hp => (mem_little.mp hp).1

def hitMod (S : Pool) (n : ℕ) : ℝ := if modulus S ∣ n then 1 else 0

def roughAtom (z n : ℕ) : ℝ := if avoids z n then 1 else 0

def truncValue (P : Pool) (Q n : ℕ) :=
  ∑ S ∈ divs P Q, (-1:ℝ)^S.card * hitMod S n

def overflow (P : Pool) (z Q : ℕ) :=
  P.powerset.filter fun S => Q < modulus S ∧ modulus S ≤ Q*z

def overshoot (P : Pool) (z Q n : ℕ) := ∑ S ∈ overflow P z Q, hitMod S n

theorem hitMod_nonneg (S : Pool) (n : ℕ) : 0 ≤ hitMod S n := by
  unfold hitMod
  split <;> norm_num

theorem hitMod_insert (hP : PrimePool P) (hp : p.Prime) (hn : p ∉ P)
    (hd : p ∣ n) : hitMod (insert p P) n = hitMod P n := by
  have hi : modulus (insert p P) ∣ n ↔ modulus P ∣ n := by
    rw [modulus,prod_insert hn]
    exact ⟨fun h => (dvd_mul_left _ _).trans h,
      (coprime_modulus hP hp hn).mul_dvd_of_dvd_of_dvd hd⟩
  simp only [hitMod,hi]

theorem trunc_bad (hP : PrimePool P) (hp : p.Prime) (hn : p ∉ P)
    (hd : p ∣ n) (hz : p ≤ z) (Q : ℕ) :
    |truncValue (insert p P) Q n| ≤ overshoot (insert p P) z Q n := by
  unfold truncValue divs overshoot overflow
  rw [sum_filter,sum_filter,sum_powerset_insert hn,sum_powerset_insert hn,
    ← sum_add_distrib,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro S hs
  have hs' := mem_powerset.mp hs
  have hn' : p ∉ S := fun h => hn (hs' h)
  have he := hitMod_insert (sub_pool hP hs') hp hn' hd
  have hm : modulus (insert p S) = p * modulus S := prod_insert hn'
  have hm' : modulus S ≤ p*modulus S := Nat.le_mul_of_pos_left _ hp.pos
  have hh := hitMod_nonneg S n
  rw [he,hm,card_insert_of_notMem hn',pow_succ]
  by_cases hq : modulus S ≤ Q
  · have ht : p * modulus S ≤ Q*z :=
      (Nat.mul_le_mul hz hq).trans_eq (Nat.mul_comm _ _)
    by_cases hs : p * modulus S ≤ Q
    · simp [hs,hq,not_lt_of_ge hq,not_lt_of_ge hs]
    · simp [hs,hq,not_lt_of_ge hq,lt_of_not_ge hs,ht,abs_mul,abs_pow,abs_of_nonneg hh]
  · have h' := mt (hm'.trans ·) hq
    simp only [h',hq,↓reduceIte,add_zero,abs_zero]
    split_ifs <;> linarith

theorem trunc_good (hQ : 0 < Q) (hh : ∀ p ∈ P, ¬p ∣ n) :
    truncValue P Q n = 1 := by
  unfold truncValue
  rw [sum_eq_single_of_mem (∅ : Pool) (mem_divs.mpr
      ⟨empty_subset _,by simpa [modulus] using (show 1 ≤ Q from hQ)⟩)]
  · simp [hitMod,modulus]
  · intro S hS hs
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hs
    have hd : ¬ modulus S ∣ n := fun hd =>
      hh p ((mem_divs.mp hS).1 hp) ((dvd_modulus hp).trans hd)
    simp [hitMod,hd]

theorem trunc_error (hQ : 0 < Q) (z n : ℕ) :
    |truncValue (little z) Q n - roughAtom z n| ≤ overshoot (little z) z Q n := by
  unfold roughAtom
  split
  next ha =>
    have hs := trunc_good (P := little z) hQ (n := n)
      (fun p hp hd => (ha p (mem_little.mp hp).1 hd).not_ge (mem_little.mp hp).2)
    rw [hs,sub_self,abs_zero]
    exact sum_nonneg fun _ _ => hitMod_nonneg _ _
  next ha =>
    unfold avoids at ha
    push Not at ha
    obtain ⟨p,hp,hd,hz⟩ := ha
    have h := trunc_bad (sub_pool (little_prime z) (erase_subset p _)) hp
      (notMem_erase p _) hd hz Q
    rw [insert_erase (mem_little.mpr ⟨hp,hz⟩)] at h
    rwa [sub_zero]

theorem modulus_dvd_of_all (hP : PrimePool P) (ha : ∀ p ∈ P, p ∣ n) : modulus P ∣ n := by
  induction P using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p P hp ih =>
    have hP' := sub_pool hP (subset_insert p P)
    rw [modulus,prod_insert hp]
    exact (coprime_modulus hP' (hP _ (mem_insert_self _ _)) hp).mul_dvd_of_dvd_of_dvd
      (ha p (mem_insert_self _ _)) (ih hP' (fun q hq => ha q (mem_insert_of_mem hq)))

theorem hitMod_mul (hS : PrimePool S) (hT : PrimePool T) (n : ℕ) :
    hitMod S n * hitMod T n = hitMod (S ∪ T) n := by
  have hu : modulus (S ∪ T) ∣ n ↔ modulus S ∣ n ∧ modulus T ∣ n := by
    constructor
    · intro hd
      exact ⟨modulus_dvd_of_all hS (fun _ h => (dvd_modulus (mem_union_left _ h)).trans hd),
        modulus_dvd_of_all hT (fun _ h => (dvd_modulus (mem_union_right _ h)).trans hd)⟩
    · rintro ⟨hs,ht⟩
      apply modulus_dvd_of_all
      · exact fun _ h => (mem_union.mp h).elim (hS _) (hT _)
      · exact fun _ h => (mem_union.mp h).elim (fun hp => (dvd_modulus hp).trans hs)
          (fun hp => (dvd_modulus hp).trans ht)
  unfold hitMod
  simp only [hu]
  split_ifs <;> first | tauto | norm_num

theorem union_size (hS : PrimePool S) (T : Pool) :
    modulus (S ∪ T) ≤ modulus S * modulus T := by
  have hi := modulus_pos (sub_pool hS (inter_subset_left (s₂ := T)))
  refine (Nat.le_mul_of_pos_right _ hi).trans_eq ?_
  exact prod_union_inter

variable {X W : ℕ} {a : ZMod W}

theorem lane_hit (hW : 0 < W) (ha : IsUnit a) (hP : PrimePool P)
    (hsmall : modulus P * W ≤ X) :
    (W:ℝ) * (∑ n ∈ lane X a, hitMod P n) ≤ 4*X / modulus P := by
  have hsum : (∑ n ∈ lane X a, hitMod P n) =
      (((lane X a).filter fun n => modulus P ∣ n).card:ℝ) := by
    rw [← nsmul_one,← sum_const,sum_filter]
    rfl
  rw [hsum,le_div_iff₀ (Nat.cast_pos.mpr (modulus_pos hP))]
  have h := lane_span_dvd hW ha (modulus_pos hP)
    (show (lane X a).filter (fun n => modulus P ∣ n) ⊆ lane X a from filter_subset _ _)
    (show (0:ℝ) ≤ (Y X:ℝ) by positivity) (fun n hn =>
      ⟨(mem_filter.mp hn).2,Nat.cast_nonneg _,Nat.cast_le.mpr
        (mem_lane.mp (mem_filter.mp hn).1).1.2⟩)
  unfold Y at h
  push_cast at h
  linarith [show (modulus P:ℝ)*W ≤ X by exact_mod_cast hsmall]

def pairTail (S T : Pool) := (2:ℝ)^S.card / modulus (S ∪ T)

theorem pairTail_eq (hP : PrimePool P) :
    (∑ S ∈ P.powerset, ∑ T ∈ P.powerset, pairTail S T) =
      ∏ p ∈ P, (1 + 5/(p:ℝ)) := by
  induction P using Finset.induction_on with
  | empty => simp [pairTail,modulus]
  | @insert p P hp ih =>
    have hP' := sub_pool hP (subset_insert p P)
    have hpp := hP p (mem_insert_self _ _)
    have hpos := hpp.pos
    rw [prod_insert hp,← ih hP',sum_powerset_insert hp,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun S hs => ?_
    rw [sum_powerset_insert hp,sum_powerset_insert hp,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun T ht => ?_
    have hs' : p ∉ S := fun h => hp (mem_powerset.mp hs h)
    have ht' : p ∉ T := fun h => hp (mem_powerset.mp ht h)
    have hu : p ∉ S ∪ T := by simp [hs',ht']
    have hm := modulus_pos (P := S ∪ T)
      (sub_pool hP' (union_subset (mem_powerset.mp hs) (mem_powerset.mp ht)))
    have hi : modulus (insert p (S ∪ T)) = p * modulus (S ∪ T) := prod_insert hu
    simp only [pairTail,card_insert_of_notMem hs',insert_union,union_insert,
      insert_idem,hi,pow_succ,Nat.cast_mul]
    field_simp
    ring

theorem pairTail_le (z : ℕ) :
    (∑ S ∈ (little z).powerset, ∑ T ∈ (little z).powerset, pairTail S T) ≤
      Real.exp (5*recip 1 z) := by
  rw [pairTail_eq (little_prime z),recip,mul_sum,Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro p _
  exact (by ring : 1 + 5 / (p:ℝ) = 5*(1/(p:ℝ))+1).trans_le (Real.add_one_le_exp _)

theorem rankin {r : ℝ} (hr : 0 ≤ r) (hz : (z:ℝ)^r ≤ 2)
    (hs : S ∈ overflow (little z) z Q) : (Q:ℝ)^r ≤ 2^S.card := by
  obtain ⟨hs,hq,_⟩ := mem_filter.mp hs
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hq.le) hr).trans ?_
  rw [modulus,Nat.cast_prod,← Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
  exact (Finset.prod_le_prod₀ (s := S) (f := fun p : ℕ => (p:ℝ)^r) (g := fun _ => (2:ℝ)) (fun _ _ => by positivity)
    (fun p hp => (Real.rpow_le_rpow (Nat.cast_nonneg p)
      (Nat.cast_le.mpr (mem_little.mp (mem_powerset.mp hs hp)).2) hr).trans hz)).trans_eq
      (prod_const _)


theorem lane_pair {r : ℝ} (hW : 0 < W) (ha : IsUnit a) (hsmall : (Q*z)^2*W ≤ X)
    (hr : 0 ≤ r) (hz : (z:ℝ)^r ≤ 2)
    (hs : S ∈ overflow (little z) z Q) (ht : T ∈ overflow (little z) z Q) :
    (Q:ℝ)^r * W * (∑ n ∈ lane X a, hitMod S n * hitMod T n) ≤
      4*X * pairTail S T := by
  have hS := sub_pool (little_prime z) (mem_powerset.mp (mem_filter.mp hs).1)
  have hT := sub_pool (little_prime z) (mem_powerset.mp (mem_filter.mp ht).1)
  have hu : PrimePool (S ∪ T) := fun _ h => (mem_union.mp h).elim (hS _) (hT _)
  have he := (union_size hS T).trans
    (Nat.mul_le_mul (mem_filter.mp hs).2.2 (mem_filter.mp ht).2.2)
  rw [← sq] at he
  have hh := lane_hit hW ha hu ((Nat.mul_le_mul_right W he).trans hsmall)
  simp_rw [hitMod_mul hS hT]
  rw [mul_assoc]
  exact (mul_le_mul (rankin hr hz hs) hh
    (mul_nonneg (Nat.cast_nonneg W) (sum_nonneg fun _ _ => hitMod_nonneg _ _))
    (by positivity)).trans_eq (by unfold pairTail;ring)

theorem lane_over {r : ℝ} (hW : 0 < W) (ha : IsUnit a) (hsmall : (Q*z)^2*W ≤ X)
    (hr : 0 ≤ r) (hz : (z:ℝ)^r ≤ 2) :
    (Q:ℝ)^r * W * (∑ n ∈ lane X a, overshoot (little z) z Q n ^ 2) ≤
      4*X * Real.exp (5*recip 1 z) := by
  let D := overflow (little z) z Q
  let V := (little z).powerset
  have hsub : D ⊆ V := filter_subset _ _
  have he : (∑ n ∈ lane X a, overshoot (little z) z Q n ^ 2) =
      ∑ S ∈ D, ∑ T ∈ D, ∑ n ∈ lane X a, hitMod S n * hitMod T n := by
    simp only [sq,overshoot,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he,mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pairTail_le z) (by positivity))
  rw [mul_sum]
  have hpos (S T : Pool) : 0 ≤ 4*X*pairTail S T := by unfold pairTail;positivity
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => by unfold pairTail;positivity)))
  refine sum_le_sum fun S hs => ?_
  rw [mul_sum,mul_sum]
  exact (sum_le_sum (fun _ ht => lane_pair hW ha hsmall hr hz hs ht)).trans
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hpos _ _))

def shortWeight (X : ℕ) (s : ℝ) (cs : List Column) (z Q n : ℕ) : ℝ :=
  if centralBand X n then
    (Real.log X * countScore X s cs n) * truncValue (little z) Q n else 0

variable {s C : ℝ} {cs : List Column}

theorem shortWeight_error (hQ : 0 < Q) (z : ℕ) (hC : 0 ≤ C)
    (hn : |countScore X s cs n| ≤ C) :
    |shortWeight X s cs z Q n - smallSieve X s cs z n| ≤
      Real.log X * C * overshoot (little z) z Q n := by
  have hl := Real.log_natCast_nonneg X
  have ho : 0 ≤ overshoot (little z) z Q n := sum_nonneg fun _ _ => hitMod_nonneg _ _
  by_cases hc : centralBand X n
  · have he : smallSieve X s cs z n = Real.log X * countScore X s cs n * roughAtom z n := by
      simp [smallSieve,roughAtom,hc]
    rw [he,shortWeight,ite_eq_left hc,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hl]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hn hl) (trunc_error hQ z n)
      (abs_nonneg _) (mul_nonneg hl hC)
  · simpa [shortWeight,smallSieve,hc] using (mul_nonneg (mul_nonneg hl hC) ho)

def truncCost (X z Q : ℕ) (C r : ℝ) :=
  (Real.log X*C)^2 * (4*X * Real.exp (5*recip 1 z)) / (Q:ℝ)^r

theorem mass_trunc [NeZero W] {A : Finset ℤ} {r : ℝ} (a : ℤ) (E : Set Torus)
    (hA : ∀ d ∈ A, (W:ℤ) ∣ d) (ha : IsUnit (a:ZMod W))
    (hQ : 0 < Q) (hsmall : (Q*z)^2*W ≤ X)
    (hr : 0 ≤ r) (hz : (z:ℝ)^r ≤ 2)
    (hC : 0 ≤ C) (hc : ∀ n, 0 < n → n ≤ 2*X → |countScore X s cs n| ≤ C) :
    (W:ℝ) * mass (mask W a (shifted A
      (signal X (shortWeight X s cs z Q) - signal X (smallSieve X s cs z)))) E ≤
      truncCost X z Q C r := by
  have he := lane_over (NeZero.pos W) ha hsmall hr hz
  refine (mul_le_mul_of_nonneg_left
    (mass_signal_sub hA a X (shortWeight X s cs z Q) (smallSieve X s cs z) E)
    (Nat.cast_nonneg W)).trans ?_
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun n hn =>
    pow_le_pow_left₀ (abs_nonneg _) (shortWeight_error hQ z hC
      (hc n (mem_lane.mp hn).1.1 (mem_lane.mp hn).1.2)) 2)) (Nat.cast_nonneg W)).trans ?_
  simp only [mul_pow,← mul_sum]
  rw [truncCost,le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg (Real.log X*C))]

end
end AdjacentPair.Ord

end FileOrdTruncate
