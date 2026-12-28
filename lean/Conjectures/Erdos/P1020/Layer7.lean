import Conjectures.Erdos.P1020.Layer6

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Erdos1020General.FixedLayerThreeRows
section
open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {ι : Type*} [Fintype ι] {n r : ℕ} {G : Family n} {H f g h : Row n → ℝ} {X Z : Row n}
def Triple (r : ℕ) (q : Row n → Row n → Row n → ℝ) : ℝ :=
  avg (space r (Fin n)) fun X => avg (layer r (univ \ X)) fun Z => q X Z ((univ \ X) \ Z)
theorem triple_congr {p q : Row n → Row n → Row n → ℝ}
    (e : ∀ X ∈ space r (Fin n), ∀ Z ∈ layer r (univ \ X),
      p X Z ((univ \ X) \ Z) = q X Z ((univ \ X) \ Z)) : Triple r p = Triple r q :=
  avg_congr fun X hX => avg_congr fun Z hZ => e X hX Z hZ
theorem triple_symm (q : Row n → Row n → Row n → ℝ) :
    Triple r q = Triple r (fun X Z Y => q Z X Y) := by
  unfold Triple space
  rw [avg_disj_comm]
  refine avg_congr fun Z _ => avg_congr fun X _ => ?_
  congr 1
  ext x
  simp [and_comm]
theorem triple_upper (f g : Row n → ℝ) :
    Triple r (fun X Z _ => f X*g Z) = ip r f (K r univ g) := by
  unfold Triple ip dot K
  simp only [avg_mul_left]
theorem triple_lower (hr : 2 ≤ r) (pop : n = 3*r-1) (f h : Row n → ℝ) :
    Triple r (fun X _ Y => f X*h Y) = ip r f (K r univ (nested (r-1) h)) := by
  have e : Triple r (fun X _ Y => f X*h Y) = avg (space r (Fin n)) fun X =>
      f X * K r univ (nested (r-1) h) X := by
    refine avg_congr fun X hX => ?_
    have size : r+(r-1) = (univ \ X).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        (mem_powersetCard.mp hX).2]
      omega
    have k : K r univ (nested (r-1) h) X = avg (layer (r-1) (univ \ X)) h :=
      K_nested (by omega) h
    have c : avg (layer r (univ \ X)) (fun Z => h ((univ \ X) \ Z)) =
        avg (layer (r-1) (univ \ X)) h := complement size h
    rw [avg_mul_left,k,c]
  exact e
theorem triple_mark (c : Fin n → ℝ) (hZ : Z ∈ layer r (univ \ X)) :
    lin c Z = (∑ i, c i)-lin c X-lin c ((univ \ X) \ Z) := by
  have a := sum_sdiff (f := c) (subset_univ X)
  have b := sum_sdiff (f := c) (mem_powersetCard.mp hZ).1
  unfold lin
  linarith only [a,b]
theorem no_three (p : Pair 3 r G H) (hr : 1 ≤ r) (hZ : Z ∈ layer r (univ \ X)) :
    ind G X*ind G Z*H ((univ \ X) \ Z) = 0 := by
  have e : (univ \ X : Row n) = Xᶜ := (compl_eq_univ_sdiff X).symm
  rw [e] at hZ ⊢
  by_cases x : X ∈ G
  · by_cases z : Z ∈ G
    · rw [Ordered.disjoint_pair p hr x z (mem_powersetCard.mp hZ).1,mul_zero]
    simp [ind,z]
  simp [ind,x]
theorem fail_identity (p : Pair 3 r G H) (hr : 1 ≤ r) (hZ : Z ∈ layer r (univ \ X)) :
    let Y := (univ \ X) \ Z
    upFail G X*upFail G Z*lowFail H Y = 1-upFail G X-upFail G Z-lowFail H Y +
      upFail G X*upFail G Z + upFail G X*lowFail H Y + upFail G Z*lowFail H Y := by
  have t := no_three p hr hZ
  dsimp only [upFail,lowFail]
  linear_combination -t
def choose (fail : Bool) (q : ℝ) : ℝ := if fail then q else 1-q
theorem choose_nonneg {q : ℝ} (b : Bool) (h : 0 ≤ q ∧ q ≤ 1) : 0 ≤ choose b q := by
  cases b
  · exact sub_nonneg.mpr h.2
  exact h.1
def pattern (G : Family n) (H : Row n → ℝ) (a b c : Bool) (X Z Y : Row n) : ℝ :=
  choose a (upFail G X)*choose b (upFail G Z)*choose c (lowFail H Y)
theorem pattern_nonneg (p : Pair 3 r G H) (a b c : Bool) (X Z Y : Row n) :
    0 ≤ pattern G H a b c X Z Y := by
  have u (W) : 0 ≤ upFail G W ∧ upFail G W ≤ 1 := by
    have h := ind_range G W
    unfold upFail
    constructor <;> linarith only [h.1,h.2]
  have v : 0 ≤ lowFail H Y ∧ lowFail H Y ≤ 1 := by
    have h := p.range Y
    unfold lowFail
    constructor <;> linarith only [h.1,h.2]
  exact mul_nonneg (mul_nonneg (choose_nonneg a (u X)) (choose_nonneg b (u Z)))
    (choose_nonneg c v)
theorem pattern_measure (p : Pair 3 r G H) (a b c : Bool)
    (F : ι → Row n → Row n → Row n → ℝ) :
    Positive (fun i j => Triple r (fun X Z Y => pattern G H a b c X Z Y*(F i X Z Y*F j X Z Y))) :=
  Positive.avg _ (fun X i j => avg (layer r (univ \ X)) fun Z =>
    pattern G H a b c X Z ((univ \ X) \ Z)*
      (F i X Z ((univ \ X) \ Z)*F j X Z ((univ \ X) \ Z))) fun X _ =>
    positive_gram _ (fun Z => pattern G H a b c X Z ((univ \ X) \ Z))
      (fun i Z => F i X Z ((univ \ X) \ Z)) fun Z _ => pattern_nonneg p a b c X Z _
theorem success_zero (p : Pair 3 r G H) (hr : 1 ≤ r) (q : Row n → Row n → Row n → ℝ) :
    Triple r (fun X Z Y => pattern G H false false false X Z Y*q X Z Y) = 0 := by
  have e : Triple r (fun X Z Y => pattern G H false false false X Z Y*q X Z Y) =
      Triple r (fun _ _ _ : Row n => (0:ℝ)) := by
    refine triple_congr fun X _ Z hZ => ?_
    have t := no_three p hr hZ
    have k : pattern G H false false false X Z ((univ \ X) \ Z) = 0 := by
      simp only [pattern,choose,upFail,lowFail,sub_sub_cancel,Bool.false_eq_true,ite_false]
      exact t
    rw [k,zero_mul]
  rw [e]
  simp [Triple,avg]
theorem triple_fail (p : Pair 3 r G H) (hr : 1 ≤ r) (q : Row n → Row n → Row n → ℝ) :
    Triple r (fun X Z Y => upFail G X*upFail G Z*lowFail H Y*q X Z Y) =
      Triple r (fun X Z Y => (1-upFail G X-upFail G Z-lowFail H Y + upFail G X*upFail G Z +
        upFail G X*lowFail H Y + upFail G Z*lowFail H Y)*q X Z Y) :=
  triple_congr fun _ _ _ hZ => congrArg (· * _) (fail_identity p hr hZ)
def imbalance (r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  K r univ (ind G) X - K r univ (nested (r-1) H) X
theorem half_gate (hr : 2 ≤ r) (pop : n = 3*r-1) (hX : X ∈ space r (Fin n)) :
    1/2 - rate n r*gate 2 r G H X =
      (K r univ (ind G) X + K r univ (nested (r-1) H) X)/2 := by
  have q := rate_pos hr (by omega : r < n)
  have w := Weights.two_eq hr
  have e : K r univ (upperTest 2 r G H) X =
      (K r univ (ind G) X + K r univ (nested (r-1) H) X)/2 := by
    unfold upperTest blend K upWeight
    rw [avg_add,avg_mul_left,avg_mul_left,w]
    ring
  rw [gate,K_mix (by omega) hX,e,w]
  field_simp
  ring
theorem three_product (p : Pair 3 r G H) (hr : 2 ≤ r) (pop : n = 3*r-1) :
    ip r (ind G) (K r univ (nested (r-1) H)) ≤
      mean r (fun X => upFail G X*(1/2-rate n r*gate 2 r G H X)^2) -
        1/4*mean r (fun X => upFail G X*imbalance r G H X^2) := by
  rw [← Ordered.mean_product hr pop]
  unfold mean
  rw [← avg_mul_left,← avg_sub]
  refine avg_mono fun X hX => ?_
  rw [half_gate hr pop hX]
  by_cases x : X ∈ G
  · rw [Ordered.product_zero p (by omega) x]
    simp [upFail,ind,x]
  have size : r+(r-1) = Xᶜ.card := by
    rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hX).2]
    omega
  have w : Ordered.offProduct r G H X ≤ K r univ (ind G) X*K (r-1) univ H X :=
    Ordered.complementary size _ _ (decreasing_ind p.shifted) p.dec
  have low : K r univ (nested (r-1) H) X = K (r-1) univ H X :=
    K_nested (by change r ≤ Xᶜ.card; omega) H
  have miss : upFail G X = 1 := by simp [upFail,ind,x]
  rw [miss]
  unfold imbalance
  rw [low]
  linarith only [w]
theorem three_square (p : Pair 3 r G H) (hr : 2 ≤ r) (pop : n = 3*r-1) (s t : ℝ) :
    0 ≤ s^2*mean r (upFail G) + 2*s*t*(mean r (fun X => upFail G X*imbalance r G H X)/2) +
      t^2*(mean r (fun X => upFail G X*(1/2-rate n r*gate 2 r G H X)^2) -
        ip r (ind G) (K r univ (nested (r-1) H))) := by
  have sq : 0 ≤ mean r (fun X => upFail G X*(s+t*(imbalance r G H X/2))^2) :=
    div_nonneg (sum_nonneg fun X _ => mul_nonneg (sub_nonneg.mpr (ind_range G X).2)
      (sq_nonneg _)) (Nat.cast_nonneg _)
  have e : mean r (fun X => upFail G X*(s+t*(imbalance r G H X/2))^2) =
      s^2*mean r (upFail G) + s*t*mean r (fun X => upFail G X*imbalance r G H X) +
        t^2/4*mean r (fun X => upFail G X*imbalance r G H X^2) := by
    unfold mean
    rw [← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_add,← avg_add]
    exact avg_congr fun _ _ => by ring
  rw [e] at sq
  linarith only [sq,mul_le_mul_of_nonneg_left (three_product p hr pop) (sq_nonneg t)]
theorem imbalance_mean : mean r (fun X => upFail G X*imbalance r G H X) =
    ip r (upFail G) (K r univ (ind G)) - ip r (upFail G) (K r univ (nested (r-1) H)) := by
  unfold mean ip dot
  rw [← avg_sub]
  exact avg_congr fun _ _ => by unfold imbalance; ring
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.FixedLayerBridge
section
open Finset EMC
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {k r : ℕ}
def Statement : Prop :=
  ∀ (r : ℕ) (_hr : 3 ≤ r) (n k : ℕ) (_hk : 0 < k) (_hrk : r * k - 1 ≤ n),
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)
theorem full_empty (hr : 2 ≤ r) :
    Twin.eligible k r (Twin.layer (k*r-1) r) = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro Y hY
  obtain ⟨hy,_,free⟩ := mem_filter.mp hY
  have sz := Twin.in_layer.mp hy
  have room : (k-1)*r ≤ Yᶜ.card := by
    rw [card_compl,Fintype.card_fin,Nat.sub_mul,one_mul]
    omega
  obtain ⟨M,small,num,dis⟩ := matching_on Yᶜ (by omega : 1 ≤ r) room
  refine free ⟨M,?_,num,dis⟩
  intro X hx
  obtain ⟨inc,card⟩ := mem_powersetCard.mp (small hx)
  exact mem_filter.mpr ⟨Twin.in_layer.mpr card,(subset_compl_iff_disjoint_left.mp inc).symm⟩
theorem covered_small {n : ℕ} {G : Family n} (c : Covered k G) (u : ∀ X ∈ G, X.card = r) :
    G.card ≤ Twin.star n (k-1) r := by
  by_contra! big
  exact big.ne' (c.full u big.le).card
theorem scaled_pair (hk : 2 ≤ k) (hr : 2 ≤ r) {G L : Family (k*r-1)}
    (sh : IsLeftShifted G) (ug : ∀ X ∈ G, X.card = r)
    (sl : IsLeftShifted L) (sub : L ⊆ Twin.eligible k r G)
    (large : (k*r-1).choose r * Twin.star (k*r-1) (k-1) (r-1) ≤
      G.card * Twin.star (k*r-1) (k-1) (r-1) + L.card * (k*r-1-(k-1)).choose r)
    (part : G ≠ Twin.layer (k*r-1) r) (unc : ¬ Covered k G) :
    ∃ H : Row (k*r-1) → ℝ, Scaled k r G H := by
  classical
  have room := ChordCut.room hk hr rfl
  have rn := room.trans (Nat.sub_le _ _)
  have miss := (missing_iff ug rn).mpr part
  have hD : (0:ℝ) < (k*r-1-(k-1)).choose r := by exact_mod_cast Nat.choose_pos room
  have hS : (0:ℝ) < Twin.star (k*r-1) (k-1) (r-1) := by
    have h := target_pos hk hr
    have b : (0:ℝ) < (k*r-1).choose (r-1) := by
      exact_mod_cast Nat.choose_pos (show r-1 ≤ k*r-1 by omega)
    exact (div_pos_iff_of_pos_right b).mp h
  have less : (G.card:ℝ) < (k*r-1).choose r := by
    have b : (0:ℝ) < (k*r-1).choose r := by exact_mod_cast Nat.choose_pos rn
    rw [mean,← density_mean ug,density,div_lt_one b] at miss
    exact miss
  have cast : ((k*r-1).choose r:ℝ) * Twin.star (k*r-1) (k-1) (r-1) ≤
      G.card * Twin.star (k*r-1) (k-1) (r-1) + L.card * (k*r-1-(k-1)).choose r := by
    exact_mod_cast large
  have gap := mul_lt_mul_of_pos_right less hS
  have hL : (0:ℝ) < L.card * (k*r-1-(k-1)).choose r := by linarith only [cast,gap]
  let c : ℝ := (((k*r-1).choose r:ℝ) * Twin.star (k*r-1) (k-1) (r-1) -
    G.card * Twin.star (k*r-1) (k-1) (r-1)) / (L.card * (k*r-1-(k-1)).choose r)
  have c0 : 0 < c := div_pos (by linarith only [gap]) hL
  have c1 : c ≤ 1 := (div_le_one hL).mpr (by linarith only [cast])
  have ce : c * (L.card * (k*r-1-(k-1)).choose r) =
      ((k*r-1).choose r:ℝ) * Twin.star (k*r-1) (k-1) (r-1) -
        G.card * Twin.star (k*r-1) (k-1) (r-1) := div_mul_cancel₀ _ hL.ne'
  have ul : ∀ X ∈ L, X.card = r-1 := fun _ h => Twin.in_layer.mp (mem_filter.mp (sub h)).1
  refine ⟨fun Y => c * ind L Y,⟨⟨pair_scale sh ug sl sub c0 c1,?_,miss,
    exterior_of_uncovered (by omega) unc⟩,⟨c,c0,c1,?_⟩⟩⟩
  · rw [balance_iff hk hr rfl ug,← mul_sum,count_sum ul]
    linarith only [ce]
  intro Y hy
  have h := pos_of_mul_pos_right hy c0.le
  have e : ind L Y = 1 := by
    unfold ind at h ⊢
    split_ifs at h ⊢ <;> simp_all
  rw [e,mul_one]
theorem chord_of_none {m : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) (h : NoScaledCounterexample m r) :
    LSStatement (m+1) r := by
  have hk : 2 ≤ m+1 := by omega
  intro G sh ug
  by_contra! large
  have part : G ≠ Twin.layer ((m+1)*r-1) r := by
    rintro rfl
    rw [show Twin.eligible (m+1) r (Twin.layer ((m+1)*r-1) r) = ∅ from full_empty hr,
      card_empty,zero_mul,add_zero,Twin.layer_size] at large
    exact large.false
  have unc : ¬ Covered (m+1) G := by
    intro c
    have a := covered_small c ug
    have b := ChordCut.to_star hk hr rfl ug (Subset.refl (Twin.eligible (m+1) r G)) a
    apply large.not_ge
    refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ a) (Nat.mul_le_mul_right _ b)) ?_
    rw [Nat.mul_comm (Twin.star _ _ (r-1)),← Nat.add_mul,Twin.star_split]
  obtain ⟨H,p⟩ := scaled_pair hk hr sh ug (Twin.eligible_shifted sh) Subset.rfl large.le part unc
  exact h G H p
theorem sharp_of_none {m : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) (h : NoScaledCounterexample m r) :
    Rigidity.TightChord (m+1) r ((m+1)*r-1) := by
  have hk : 2 ≤ m+1 := by omega
  intro G L sh ug sl sub eq
  by_cases part : G = Twin.layer ((m+1)*r-1) r
  · exact .inl part
  right
  by_cases c : Covered (m+1) G
  · apply c.full ug
    by_contra! less
    have a := ChordCut.to_star hk hr rfl ug sub less.le
    have S : 0 < Twin.star ((m+1)*r-1) (m+1-1) (r-1) := by
      have t := target_pos hk hr
      have b : (0:ℝ) < ((m+1)*r-1).choose (r-1) := by
        have := ChordCut.room hk hr (rfl : (m+1)*r-1 = _)
        exact_mod_cast Nat.choose_pos (show r-1 ≤ (m+1)*r-1 by omega)
      exact_mod_cast (div_pos_iff_of_pos_right b).mp t
    have u := Nat.mul_lt_mul_of_pos_right (show G.card < Twin.star _ _ r from less) S
    have v := Nat.mul_le_mul_right (((m+1)*r-1-(m+1-1)).choose r) a
    have w := congrArg (· * Twin.star ((m+1)*r-1) (m+1-1) (r-1))
      (Twin.star_split ((m+1)*r-1) (m+1-1) r)
    rw [Nat.add_mul,Nat.mul_comm (Nat.choose _ _)] at w
    omega
  obtain ⟨H,p⟩ := scaled_pair hk hr sh ug sl sub eq.ge part c
  exact (h G H p).elim
def Step : Prop :=
  ∀ m r : ℕ, 2 ≤ m → 3 ≤ r → LSStatement m r → LSStatement (m+1) (r-1) →
    LSStatement m (r-1) → NoScaledCounterexample m r
theorem Step.chord (h : Step) (k r : ℕ) (hk : 2 ≤ k) (hr : 2 ≤ r) : LSStatement k r := by
  suffices general : ∀ d k r : ℕ, k + r ≤ d → 2 ≤ k → 2 ≤ r → LSStatement k r from
    general (k+r) k r le_rfl hk hr
  intro d
  induction d with
  | zero => intro k r _ _ _; omega
  | succ d ih =>
    intro k r _ hk hr
    by_cases rank : r = 2
    · subst r
      exact ls_graph _ hk
    by_cases two : k = 2
    · subst k
      exact LS3Hall.ls_two _ (by omega)
    obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
    exact chord_of_none (by omega) hr (h m r (by omega) (by omega) (ih _ _ (by omega)
      (by omega) hr) (ih _ _ (by omega) hk (by omega)) (ih _ _ (by omega) (by omega) (by omega)))
theorem Step.none (h : Step) (m r : ℕ) (hm : 2 ≤ m) (hr : 3 ≤ r) : NoScaledCounterexample m r :=
  h m r hm hr (h.chord _ _ hm (by omega)) (h.chord _ _ (by omega) (by omega))
    (h.chord _ _ hm (by omega))
theorem Step.input (h : Step) : AnalyticInput := by
  refine input_equivalence.mpr fun k r hk hr => ?_
  obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  exact ⟨h.chord _ _ (by omega) (by omega),
    sharp_of_none (by omega) (by omega) (h.none m r (by omega) hr)⟩
private theorem single (n r : ℕ) (hr : 1 ≤ r) : f n r 1 = emcBound n r 1 := by
  have zero : f n r 1 = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold f Hypergraph.extremalNumber
    refine Finset.sup_le_iff.mpr fun F h => ?_
    have free := (@mem_filter _ _ (_) _ _).mp h |>.2
    rw [Nat.le_zero,card_eq_zero,eq_empty_iff_forall_notMem]
    exact fun X hX => free ⟨{X},singleton_subset_iff.mpr hX,by simp,by simp⟩
  rw [zero,emcBound,Nat.mul_one,Nat.choose_eq_zero_of_lt (by omega : r-1 < r),
    Nat.sub_eq_zero_of_le (Nat.choose_le_choose r (by omega : n ≤ n - 1 + 1)),max_self]
theorem Step.statement (h : Step) : Statement := by
  intro r hr n k hk hn
  by_cases one : k = 1
  · subst k
    exact single n r (by omega)
  exact h.input.matching r k (by omega) (by omega) n hn
theorem Step.equality (h : Step) {n k r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  h.input.equality hk hr pop
theorem statement_of_none (h : ∀ m r, 2 ≤ m → 3 ≤ r → NoScaledCounterexample m r) :
    Statement :=
  Step.statement fun m r hm hr _ _ _ => h m r hm hr
theorem equality_of_none (h : ∀ m r, 2 ≤ m → 3 ≤ r → NoScaledCounterexample m r)
    {n k r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  Step.equality (fun m r hm hr _ _ _ => h m r hm hr) hk hr pop
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.FixedLayerScoreBox
section
noncomputable section
namespace Erdos1020.FixedLayer.Score.Box
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f k) (Nat.succ n)
def forceInt {α : Type} (z : ℤ) (f : ℤ → α) : α :=
  Int.rec (motive := fun _ => α) (fun n => force n fun n => f (Int.ofNat n))
    (fun n => force n fun n => f (Int.negSucc n)) z
theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := rfl
theorem forceInt_eq {α : Type} (z : ℤ) (f : ℤ → α) : forceInt z f = f z := by
  cases z <;> rfl
def leq {α : Type} (a b : ℤ) (u v : α) : α :=
  Int.rec (motive := fun _ => α) (fun _ => u) (fun _ => v) (Int.sub b a)
theorem leq_eq {α : Type} (a b : ℤ) (u v : α) : leq a b u v = if a ≤ b then u else v := by
  unfold leq
  change Int.rec (motive := fun _ => α) (fun _ => u) (fun _ => v) (b-a) = _
  rcases h : b-a with k | k
  · have : (0:ℤ) ≤ b-a := by rw [h]; exact Int.natCast_nonneg k
    split_ifs with c
    · rfl
    omega
  · have : b-a < 0 := by rw [h]; exact Int.negSucc_lt_zero k
    split_ifs with c
    · omega
    rfl
def low (a b : ℤ) : ℤ := leq a b a b
def high (a b : ℤ) : ℤ := leq a b b a
theorem low_eq (a b : ℤ) : low a b = min a b := by rw [low,leq_eq,min_def]
theorem high_eq (a b : ℤ) : high a b = max a b := by rw [high,leq_eq,max_def]
def one : ℤ := 1152921504606846976
theorem one_pos : (0:ℝ) < (one:ℝ) := by norm_num [one]
theorem one_pos' : (0:ℤ) < one := by norm_num [one]
def down (a b : ℤ) : ℤ := Int.ediv a b
def up (a b : ℤ) : ℤ := Int.neg (Int.ediv (Int.neg a) b)
theorem down_le {a b : ℤ} (hb : 0 < b) : ((down a b : ℤ):ℝ)*b ≤ a := by
  have := Int.ediv_mul_le a hb.ne'
  unfold down
  exact_mod_cast this
theorem le_up {a b : ℤ} (hb : 0 < b) : (a:ℝ) ≤ (up a b : ℤ)*b := by
  have := Int.ediv_mul_le (-a) hb.ne'
  have e : up a b = -((-a)/b) := rfl
  rw [e]
  have t : a ≤ -((-a)/b)*b := by linarith
  exact_mod_cast t
structure I where
  lo : ℤ
  hi : ℤ
def I.Mem (p : I) (v : ℝ) : Prop := (p.lo:ℝ) ≤ v*one ∧ v*one ≤ p.hi
def make (a b : ℤ) : Option I := forceInt a fun a => forceInt b fun b => some ⟨a,b⟩
theorem make_eq (a b : ℤ) : make a b = some ⟨a,b⟩ := by unfold make; rw [forceInt_eq,forceInt_eq]
def bind (p : Option I) (f : ℤ → ℤ → Option I) : Option I :=
  Option.rec (motive := fun _ => Option I) none (fun p => I.rec (motive := fun _ => Option I) f p) p
theorem bind_some {p : Option I} {f : ℤ → ℤ → Option I} {q : I} (h : bind p f = some q) :
    ∃ a b, p = some ⟨a,b⟩ ∧ f a b = some q := by
  rcases p with _ | ⟨a,b⟩
  · cases h
  exact ⟨a,b,rfl,h⟩
def newton : ℕ → ℕ → ℕ → ℕ
  | 0, _, s => s
  | k+1, v, s => force (Nat.div (Nat.add s (Nat.div v s)) 2) (newton k v)
def root (v : ℕ) : ℕ := newton 9 v (Nat.pow 2 (Nat.succ (Nat.div (Nat.log2 v) 2)))
inductive T
  | var (i : ℕ)
  | num (n : ℤ) (d : ℕ)
  | add (a b : T)
  | sub (a b : T)
  | mul (a b : T)
  | div (a b : T)
  | max (a b : T)
  | min (a b : T)
  | sqrt (a : T)
namespace T
instance : Add T := ⟨T.add⟩
instance : Sub T := ⟨T.sub⟩
instance : Mul T := ⟨T.mul⟩
instance : Div T := ⟨T.div⟩
instance (n : ℕ) : OfNat T n := ⟨T.num (Int.ofNat n) 1⟩
def real (ρ : ℕ → ℝ) : T → ℝ
  | var i => ρ i
  | num n d => (n:ℝ)/(d:ℝ)
  | add a b => a.real ρ+b.real ρ
  | sub a b => a.real ρ-b.real ρ
  | mul a b => a.real ρ*b.real ρ
  | div a b => a.real ρ/b.real ρ
  | max a b => Max.max (a.real ρ) (b.real ρ)
  | min a b => Min.min (a.real ρ) (b.real ρ)
  | sqrt a => √(a.real ρ)
def box (f : ℕ → Option I) : T → Option I
  | var i => f i
  | num n d => Nat.rec none (fun _ _ => make (down (Int.mul n one) d) (up (Int.mul n one) d)) d
  | add a b => bind (box f a) fun l h => bind (box f b) fun l' h' =>
      make (Int.add l l') (Int.add h h')
  | sub a b => bind (box f a) fun l h => bind (box f b) fun l' h' =>
      make (Int.sub l h') (Int.sub h l')
  | mul a b => bind (box f a) fun l h => bind (box f b) fun l' h' =>
      forceInt (Int.mul l l') fun p => forceInt (Int.mul h h') fun q =>
      forceInt (Int.mul l h') fun r => forceInt (Int.mul h l') fun s =>
      make (down (low (low p q) (low r s)) one) (up (high (high p q) (high r s)) one)
  | div a b => bind (box f a) fun l h => bind (box f b) fun l' h' =>
      leq l' 0 none (make (leq 0 l (down (Int.mul l one) h') (down (Int.mul l one) l'))
        (leq 0 h (up (Int.mul h one) l') (up (Int.mul h one) h')))
  | max a b => bind (box f a) fun l h => bind (box f b) fun l' h' => make (high l l') (high h h')
  | min a b => bind (box f a) fun l h => bind (box f b) fun l' h' => make (low l l') (low h h')
  | sqrt a => bind (box f a) fun l h =>
      force (root (Int.toNat (Int.mul l one))) fun s =>
      force (Nat.succ (root (Int.toNat (Int.mul h one)))) fun t =>
      leq (Int.mul h one) (Int.ofNat (Nat.mul t t))
        (make (leq (Int.ofNat (Nat.mul s s)) (Int.mul l one) (Int.ofNat s) 0) (Int.ofNat t)) none
theorem mul_box {l h l' h' : ℤ} {u v : ℝ} (a : I.Mem ⟨l,h⟩ u) (b : I.Mem ⟨l',h'⟩ v) :
    I.Mem ⟨down (low (low (l*l') (h*h')) (low (l*h') (h*l'))) one,
      up (high (high (l*l') (h*h')) (high (l*h') (h*l'))) one⟩ (u*v) := by
  obtain ⟨a1,a2⟩ := a
  obtain ⟨b1,b2⟩ := b
  dsimp only at a1 a2 b1 b2
  have o := one_pos
  generalize hU : u*one = U at a1 a2
  generalize hV : v*one = V at b1 b2
  have e : u*v*one*one = U*V := by rw [← hU,← hV]; ring
  have cut (p q : ℝ) (x : ℝ) (hp : p ≤ x) (hq : x ≤ q) (t : ℝ) :
      Min.min (p*t) (q*t) ≤ x*t ∧ x*t ≤ Max.max (p*t) (q*t) := by
    rcases le_total 0 t with s | s
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hp s),
        (mul_le_mul_of_nonneg_right hq s).trans (le_max_right _ _)⟩
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hq s),
      (mul_le_mul_of_nonpos_right hp s).trans (le_max_left _ _)⟩
  have x1 := cut l h U a1 a2 V
  have x2 := cut l' h' V b1 b2 l
  have x3 := cut l' h' V b1 b2 h
  constructor
  · dsimp only
    refine le_of_mul_le_mul_right ((down_le one_pos').trans ?_) o
    rw [e,low_eq,low_eq,low_eq]
    push_cast
    refine le_trans ?_ x1.1
    refine le_min ?_ ?_
    · rw [mul_comm (l:ℝ) V]
      refine le_trans (le_min ?_ ?_) x2.1
      · exact (min_le_left _ _).trans ((min_le_left _ _).trans (mul_comm _ _).le)
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans (mul_comm _ _).le)
    · rw [mul_comm (h:ℝ) V]
      refine le_trans (le_min ?_ ?_) x3.1
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (mul_comm _ _).le)
      · exact (min_le_left _ _).trans ((min_le_right _ _).trans (mul_comm _ _).le)
  · dsimp only
    refine le_of_mul_le_mul_right (le_trans ?_ (le_up one_pos')) o
    rw [e,high_eq,high_eq,high_eq]
    push_cast
    refine x1.2.trans (max_le ?_ ?_)
    · rw [mul_comm (l:ℝ) V]
      refine x2.2.trans (max_le ?_ ?_)
      · exact (mul_comm _ _).le.trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (mul_comm _ _).le.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [mul_comm (h:ℝ) V]
      refine x3.2.trans (max_le ?_ ?_)
      · exact (mul_comm _ _).le.trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (mul_comm _ _).le.trans ((le_max_right _ _).trans (le_max_left _ _))
theorem div_box {l h l' h' : ℤ} {u v : ℝ} (a : I.Mem ⟨l,h⟩ u) (b : I.Mem ⟨l',h'⟩ v)
    (pos : 0 < l') :
    I.Mem ⟨if 0 ≤ l then down (l*one) h' else down (l*one) l',
      if 0 ≤ h then up (h*one) l' else up (h*one) h'⟩ (u/v) := by
  obtain ⟨a1,a2⟩ := a
  obtain ⟨b1,b2⟩ := b
  dsimp only at a1 a2 b1 b2
  have o := one_pos
  have p : (0:ℝ) < l' := by exact_mod_cast pos
  have V0 : 0 < v*one := p.trans_le b1
  have v0 : 0 < v := pos_of_mul_pos_left V0 o.le
  have q : (0:ℝ) < h' := V0.trans_le b2
  have q' : 0 < h' := by exact_mod_cast q
  have e : u/v*one = u*one*one/(v*one) := by field_simp
  constructor
  · dsimp only
    rw [e,le_div_iff₀ V0]
    have up1 : (l:ℝ)*one ≤ u*one*one := mul_le_mul_of_nonneg_right a1 o.le
    refine le_trans ?_ up1
    split_ifs with s
    · have t := down_le (a := l*one) q'
      have nn : (0:ℝ) ≤ down (l*one) h' := by
        have : 0 ≤ (l*one)/h' := Int.ediv_nonneg (mul_nonneg s one_pos'.le) q'.le
        exact_mod_cast this
      push_cast at t
      exact (mul_le_mul_of_nonneg_left b2 nn).trans t
    · have t := down_le (a := l*one) pos
      have nn : ((down (l*one) l' : ℤ):ℝ) ≤ 0 := by
        have : (l*one)/l' < 0 := Int.ediv_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (not_le.mp s) one_pos') pos
        exact_mod_cast this.le
      push_cast at t
      exact (mul_le_mul_of_nonpos_left b1 nn).trans t
  · dsimp only
    rw [e,div_le_iff₀ V0]
    have up1 : u*one*one ≤ (h:ℝ)*one := mul_le_mul_of_nonneg_right a2 o.le
    refine up1.trans ?_
    split_ifs with s
    · have t := le_up (a := h*one) pos
      push_cast at t
      have nn : (0:ℝ) ≤ up (h*one) l' := by
        refine nonneg_of_mul_nonneg_left (le_trans ?_ t) p
        exact mul_nonneg (by exact_mod_cast s) o.le
      exact t.trans (mul_le_mul_of_nonneg_left b1 nn)
    · have t := le_up (a := h*one) q'
      push_cast at t
      have nn : ((up (h*one) h' : ℤ):ℝ) ≤ 0 := by
        have : 0 ≤ (-(h*one))/h' := Int.ediv_nonneg (by nlinarith [one_pos']) q'.le
        have e : up (h*one) h' = -((-(h*one))/h') := rfl
        rw [e]
        exact_mod_cast neg_nonpos.mpr this
      exact t.trans (mul_le_mul_of_nonpos_left b2 nn)
theorem sqrt_box {l h : ℤ} {s t : ℕ} {u : ℝ} (a : I.Mem ⟨l,h⟩ u)
    (ht : h*one ≤ ((t*t : ℕ):ℤ)) :
    I.Mem ⟨if ((s*s : ℕ):ℤ) ≤ l*one then (s:ℤ) else 0,(t:ℤ)⟩ (√u) := by
  obtain ⟨a1,a2⟩ := a
  dsimp only at a1 a2
  have o := one_pos
  have e : √u*one = √(u*one*one) := by
    rw [mul_assoc,mul_comm u,Real.sqrt_mul (mul_self_nonneg _),Real.sqrt_mul_self o.le,mul_comm]
  constructor
  · dsimp only
    rw [e]
    split_ifs with c
    · refine Real.le_sqrt_of_sq_le ?_
      have c' : (s:ℝ)*s ≤ l*one := by exact_mod_cast c
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right a1 o.le]
    · push_cast
      exact Real.sqrt_nonneg _
  · dsimp only
    rw [e]
    push_cast
    refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,?_⟩
    have c' : (h:ℝ)*one ≤ t*t := by exact_mod_cast ht
    nlinarith [mul_le_mul_of_nonneg_right a2 o.le]
theorem box_mem {f : ℕ → Option I} {ρ : ℕ → ℝ} (hf : ∀ i p, f i = some p → p.Mem (ρ i)) :
    ∀ (t : T) (p : I), box f t = some p → p.Mem (t.real ρ)
  | var i, p, e => hf i p e
  | num n d, p, e => by
    rcases d with _ | d
    · cases e
    change make _ _ = _ at e
    rw [make_eq] at e
    cases e
    have pos : (0:ℤ) < ((d+1 : ℕ):ℤ) := by positivity
    have o := one_pos
    have dp : (0:ℝ) < ((d+1 : ℕ):ℝ) := by positivity
    have a := down_le (a := n*one) pos
    have b := le_up (a := n*one) pos
    unfold real
    rw [Int.cast_natCast] at a b
    push_cast at a b dp ⊢
    constructor
    · dsimp only
      rw [div_mul_eq_mul_div,le_div_iff₀ dp]
      exact a
    · dsimp only
      rw [div_mul_eq_mul_div,div_le_iff₀ dp]
      exact b
  | add a b, p, e => by
    obtain ⟨l,h,ea,e⟩ := bind_some e
    obtain ⟨l',h',eb,e⟩ := bind_some e
    rw [make_eq] at e
    cases e
    obtain ⟨a1,a2⟩ := box_mem hf a _ ea
    obtain ⟨b1,b2⟩ := box_mem hf b _ eb
    dsimp only at a1 a2 b1 b2
    constructor
    · change ((l+l' : ℤ):ℝ) ≤ (_+_)*_
      push_cast; linarith
    · change (_+_)*_ ≤ ((h+h' : ℤ):ℝ)
      push_cast; linarith
  | sub a b, p, e => by
    obtain ⟨l,h,ea,e⟩ := bind_some e
    obtain ⟨l',h',eb,e⟩ := bind_some e
    rw [make_eq] at e
    cases e
    obtain ⟨a1,a2⟩ := box_mem hf a _ ea
    obtain ⟨b1,b2⟩ := box_mem hf b _ eb
    dsimp only at a1 a2 b1 b2
    constructor
    · change ((l-h' : ℤ):ℝ) ≤ (_-_)*_
      push_cast; linarith
    · change (_-_)*_ ≤ ((h-l' : ℤ):ℝ)
      push_cast; linarith
  | mul a b, p, e => by
    obtain ⟨l,h,ea,e⟩ := bind_some e
    obtain ⟨l',h',eb,e⟩ := bind_some e
    simp only [forceInt_eq,make_eq] at e
    cases e
    exact mul_box (box_mem hf a _ ea) (box_mem hf b _ eb)
  | div a b, p, e => by
    obtain ⟨l,h,ea,e⟩ := bind_some e
    obtain ⟨l',h',eb,e⟩ := bind_some e
    simp only [make_eq,leq_eq] at e
    split at e
    · cases e
    · rename_i c
      cases e
      exact div_box (box_mem hf a _ ea) (box_mem hf b _ eb) (not_le.mp c)
  | max a b, p, e => by
    obtain ⟨l,h,ea,e⟩ := bind_some e
    obtain ⟨l',h',eb,e⟩ := bind_some e
    rw [make_eq] at e
    cases e
    obtain ⟨a1,a2⟩ := box_mem hf a _ ea
    obtain ⟨b1,b2⟩ := box_mem hf b _ eb
    dsimp only at a1 a2 b1 b2
    have o := one_pos.le
    unfold real
    constructor <;> dsimp only <;> rw [high_eq,max_mul_of_nonneg _ _ o] <;> push_cast
    · exact max_le_max a1 b1
    · exact max_le_max a2 b2
  | min a b, p, e => by
    obtain ⟨l,h,ea,e⟩ := bind_some e
    obtain ⟨l',h',eb,e⟩ := bind_some e
    rw [make_eq] at e
    cases e
    obtain ⟨a1,a2⟩ := box_mem hf a _ ea
    obtain ⟨b1,b2⟩ := box_mem hf b _ eb
    dsimp only at a1 a2 b1 b2
    have o := one_pos.le
    unfold real
    constructor <;> dsimp only <;> rw [low_eq,min_mul_of_nonneg _ _ o] <;> push_cast
    · exact min_le_min a1 b1
    · exact min_le_min a2 b2
  | sqrt a, p, e => by
    obtain ⟨l,h,ea,e⟩ := bind_some e
    simp only [force_eq,make_eq,leq_eq] at e
    split at e
    · rename_i c
      cases e
      exact sqrt_box (s := root (Int.toNat (Int.mul l one))) (box_mem hf a _ ea) c
    · cases e
end T
structure Step where
  eqs : List T
  lows : List T := []
  highs : List T := []
def nth : List I → ℕ → Option I
  | [], _ => none
  | p :: _, 0 => some p
  | _ :: s, k+1 => nth s k
def look (n : ℕ) (env : List I) (i : ℕ) : Option I :=
  Nat.rec (motive := fun _ => Option I) none (fun k _ => nth env k) (Nat.sub n i)
def cutLow (f : ℕ → Option I) : List T → ℤ → ℤ → Option I
  | [], a, b => some ⟨a,b⟩
  | t :: s, a, b => Option.rec (motive := fun _ => Option I) (cutLow f s a b)
      (fun p => forceInt (high a p.lo) fun a => cutLow f s a b) (t.box f)
def cutHigh (f : ℕ → Option I) : List T → ℤ → ℤ → Option I
  | [], a, b => some ⟨a,b⟩
  | t :: s, a, b => Option.rec (motive := fun _ => Option I) (cutHigh f s a b)
      (fun p => forceInt (low b p.hi) fun b => cutHigh f s a b) (t.box f)
def cutEq (f : ℕ → Option I) : List T → ℤ → ℤ → Option I
  | [], a, b => some ⟨a,b⟩
  | t :: s, a, b => Option.rec (motive := fun _ => Option I) (cutEq f s a b)
      (fun p => forceInt (high a p.lo) fun a => forceInt (low b p.hi) fun b => cutEq f s a b)
      (t.box f)
def first (f : ℕ → Option I) : List T → Option I
  | [] => none
  | t :: s => Option.rec (motive := fun _ => Option I) (first f s) some (t.box f)
def Step.box (f : ℕ → Option I) (s : Step) : Option I :=
  bind (Option.rec (motive := fun _ => Option I)
      (bind (first f s.lows) fun a _ => bind (first f s.highs) fun _ b => some ⟨a,b⟩) some
      (first f s.eqs)) fun a b =>
    bind (cutEq f s.eqs a b) fun a b => bind (cutLow f s.lows a b) fun a b =>
      cutHigh f s.highs a b
def Step.Ok (ρ : ℕ → ℝ) (s : Step) (v : ℝ) : Prop :=
  (∀ t ∈ s.eqs, v = t.real ρ) ∧ (∀ t ∈ s.lows, t.real ρ ≤ v) ∧ ∀ t ∈ s.highs, v ≤ t.real ρ
section
variable {f : ℕ → Option I} {ρ : ℕ → ℝ} (hf : ∀ i p, f i = some p → p.Mem (ρ i))
include hf
theorem cutLow_mem {v : ℝ} : ∀ (ts : List T) (a b : ℤ) (p : I), (∀ t ∈ ts, t.real ρ ≤ v) →
    I.Mem ⟨a,b⟩ v → cutLow f ts a b = some p → p.Mem v
  | [], a, b, p, _, m, e => by cases e; exact m
  | t :: s, a, b, p, h, m, e => by
    unfold cutLow at e
    rcases c : t.box f with _ | q <;> rw [c] at e
    · exact cutLow_mem s a b p (fun t ht => h t (by simp [ht])) m e
    dsimp only at e
    rw [forceInt_eq] at e
    refine cutLow_mem s (high a q.lo) b p (fun t ht => h t (by simp [ht])) ⟨?_,m.2⟩ e
    dsimp only
    rw [high_eq]
    push_cast
    exact max_le m.1 ((T.box_mem hf t q c).1.trans
      (mul_le_mul_of_nonneg_right (h t (by simp)) one_pos.le))
theorem cutHigh_mem {v : ℝ} : ∀ (ts : List T) (a b : ℤ) (p : I), (∀ t ∈ ts, v ≤ t.real ρ) →
    I.Mem ⟨a,b⟩ v → cutHigh f ts a b = some p → p.Mem v
  | [], a, b, p, _, m, e => by cases e; exact m
  | t :: s, a, b, p, h, m, e => by
    unfold cutHigh at e
    rcases c : t.box f with _ | q <;> rw [c] at e
    · exact cutHigh_mem s a b p (fun t ht => h t (by simp [ht])) m e
    dsimp only at e
    rw [forceInt_eq] at e
    refine cutHigh_mem s a (low b q.hi) p (fun t ht => h t (by simp [ht])) ⟨m.1,?_⟩ e
    dsimp only
    rw [low_eq]
    push_cast
    exact le_min m.2 ((mul_le_mul_of_nonneg_right (h t (by simp)) one_pos.le).trans
      (T.box_mem hf t q c).2)
theorem cutEq_mem {v : ℝ} : ∀ (ts : List T) (a b : ℤ) (p : I), (∀ t ∈ ts, v = t.real ρ) →
    I.Mem ⟨a,b⟩ v → cutEq f ts a b = some p → p.Mem v
  | [], a, b, p, _, m, e => by cases e; exact m
  | t :: s, a, b, p, h, m, e => by
    unfold cutEq at e
    rcases c : t.box f with _ | q <;> rw [c] at e
    · exact cutEq_mem s a b p (fun t ht => h t (by simp [ht])) m e
    dsimp only at e
    rw [forceInt_eq,forceInt_eq] at e
    have w := T.box_mem hf t q c
    rw [← h t (by simp)] at w
    refine cutEq_mem s (high a q.lo) (low b q.hi) p (fun t ht => h t (by simp [ht])) ⟨?_,?_⟩ e <;> dsimp only
    · rw [high_eq]; push_cast; exact max_le m.1 w.1
    · rw [low_eq]; push_cast; exact le_min m.2 w.2
theorem first_mem : ∀ (ts : List T) (p : I), first f ts = some p → ∃ t ∈ ts, p.Mem (t.real ρ)
  | [], p, e => by cases e
  | t :: s, p, e => by
    unfold first at e
    rcases c : t.box f with _ | q <;> rw [c] at e
    · obtain ⟨u,hu,m⟩ := first_mem s p e
      exact ⟨u,by simp [hu],m⟩
    cases e
    exact ⟨t,by simp,T.box_mem hf t _ c⟩
theorem Step.box_mem {s : Step} {v : ℝ} (ok : s.Ok ρ v) {p : I} (e : s.box f = some p) :
    p.Mem v := by
  obtain ⟨h1,h2,h3⟩ := ok
  obtain ⟨a,b,e1,e⟩ := bind_some e
  obtain ⟨a',b',e2,e⟩ := bind_some e
  obtain ⟨a'',b'',e3,e⟩ := bind_some e
  have start : I.Mem ⟨a,b⟩ v := by
    rcases c : first f s.eqs with _ | q <;> rw [c] at e1
    · obtain ⟨l,l',g1,e1⟩ := bind_some e1
      obtain ⟨u',u,g2,e1⟩ := bind_some e1
      cases e1
      obtain ⟨t,ht,m⟩ := first_mem hf _ _ g1
      obtain ⟨t',ht',m'⟩ := first_mem hf _ _ g2
      exact ⟨m.1.trans (mul_le_mul_of_nonneg_right (h2 t ht) one_pos.le),
        (mul_le_mul_of_nonneg_right (h3 t' ht') one_pos.le).trans m'.2⟩
    · cases e1
      obtain ⟨t,ht,m⟩ := first_mem hf _ _ c
      rwa [← h1 t ht] at m
  exact cutHigh_mem hf _ _ _ _ h3 (cutLow_mem hf _ _ _ _ h2 (cutEq_mem hf _ _ _ _ h1 start e2) e3) e
end
def allPos (f : ℕ → Option I) : List T → Bool
  | [] => true
  | t :: s => Option.rec (motive := fun _ => Bool) false
      (fun p => leq p.lo 0 false (allPos f s)) (t.box f)
def run (checks : List T) : List Step → ℕ → List I → Bool
  | [], n, env => allPos (look n env) checks
  | s :: ss, n, env => Option.rec (motive := fun _ => Bool) false
      (fun p => run checks ss (Nat.succ n) (p :: env)) (s.box (look n env))
def Valid (ρ : ℕ → ℝ) : ℕ → List Step → Prop
  | _, [] => True
  | n, s :: ss => s.Ok ρ (ρ n) ∧ Valid ρ (n+1) ss
theorem allPos_sound {f : ℕ → Option I} {ρ : ℕ → ℝ}
    (hf : ∀ i p, f i = some p → p.Mem (ρ i)) :
    ∀ ts, allPos f ts = true → ∀ t ∈ ts, 0 < t.real ρ
  | [], _, t, ht => by simp at ht
  | t :: s, e, u, hu => by
    unfold allPos at e
    rcases c : t.box f with _ | q <;> rw [c] at e
    · cases e
    dsimp only at e
    rw [leq_eq] at e
    split_ifs at e with g
    rcases List.mem_cons.mp hu with rfl | hu
    · have m := (T.box_mem hf u q c).1
      have : (0:ℝ) < q.lo := by exact_mod_cast not_le.mp g
      exact pos_of_mul_pos_left (this.trans_le m) one_pos.le
    · exact allPos_sound hf s e u hu
def Env (ρ : ℕ → ℝ) (n : ℕ) (env : List I) : Prop :=
  ∀ i p, look n env i = some p → p.Mem (ρ i)
theorem env_nil (ρ : ℕ → ℝ) : Env ρ 0 [] := by
  intro i p e
  unfold look at e
  rw [show Nat.sub 0 i = 0 from Nat.zero_sub i] at e
  cases e
theorem env_cons {ρ : ℕ → ℝ} {n : ℕ} {env : List I} {p : I} (h : Env ρ n env)
    (m : p.Mem (ρ n)) : Env ρ (n+1) (p :: env) := by
  intro i q e
  unfold look at e
  change Nat.rec (motive := fun _ => Option I) none (fun k _ => nth (p :: env) k) ((n+1)-i) =
    _ at e
  rcases lt_trichotomy i n with lt | rfl | gt
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt lt
    rw [show n+1-i = k+1+1 by omega] at e
    refine h i q ?_
    unfold look
    change Nat.rec (motive := fun _ => Option I) none (fun k _ => nth env k) (n-i) = _
    rw [show n-i = k+1 by omega]
    exact e
  · rw [show i+1-i = 0+1 by omega] at e
    cases e
    exact m
  · rw [show n+1-i = 0 by omega] at e
    cases e
theorem run_sound {ρ : ℕ → ℝ} {checks : List T} : ∀ (ss : List Step) (n : ℕ) (env : List I),
    Env ρ n env → Valid ρ n ss → run checks ss n env = true → ∀ t ∈ checks, 0 < t.real ρ
  | [], n, env, h, _, e => allPos_sound h checks e
  | s :: ss, n, env, h, ⟨v,w⟩, e => by
    unfold run at e
    rcases c : s.box (look n env) with _ | p <;> rw [c] at e
    · cases e
    exact run_sound ss (n+1) (p :: env) (env_cons h (Step.box_mem h v c)) w e
end Erdos1020.FixedLayer.Score.Box
end
end

-- Erdos1020General.FixedLayerScoreProgram
section
noncomputable section
namespace Erdos1020.FixedLayer.Score.Box.P
abbrev x : T := .var 0
abbrev y : T := .var 1
abbrev E : T := .var 2
abbrev F : T := .var 3
abbrev φ : T := .var 4
abbrev ψ : T := .var 5
abbrev g : T := .var 6
abbrev R : T := .var 7
abbrev d : T := .var 8
abbrev n₀ : T := .var 9
abbrev b : T := .var 10
abbrev B : T := .var 11
abbrev a : T := .var 12
abbrev A : T := .var 13
abbrev δ : T := .var 14
abbrev z : T := .var 15
abbrev σ : T := .var 16
abbrev w : T := .var 17
abbrev f : T := .var 18
abbrev ρ₂ : T := .var 19
abbrev ρ₃ : T := .var 20
abbrev c : T := .var 21
abbrev v : T := .var 22
abbrev θ : T := .var 23
abbrev κ : T := .var 24
abbrev ω : T := .var 25
abbrev e₀ : T := .var 26
abbrev q : T := .var 27
def base : List Step := [
  {eqs := [1-y]},
  {eqs := [1-x*y]},
  {eqs := [1+x*R]},
  {eqs := [R*E/(1-y*E)]},
  {eqs := [R*F/(1-y*F)]},
  {eqs := [1-b]},
  {eqs := [1-B]},
  {eqs := [B-b],
    lows := [0]},
  {eqs := [δ/x],
    lows := [b*x/(2*(1+x))],
    highs := [R*F*x/(2*(1-x)*(1-y*F)*(1-y*E))]},
  {eqs := [1-B*(x*y)]},
  {eqs := [E*σ/(1+x)]},
  {eqs := [1+(.num 13 100)*δ/(E*σ)]},
  {eqs := [x*R/(1-2*(x*y))]},
  {eqs := [ρ₂*(x*(1-2*y))/(1-3*(x*y))]},
  {eqs := [d*(A*A)*(1-x/d*ρ₂)/(1-x)]},
  {eqs := [d/(n₀*(n₀-x*y))]},
  {eqs := [y/n₀]},
  {eqs := [B*B*(1-R*d)*a]},
  {eqs := [(δ-B*a*y*n₀)/(R*E*σ)]},
  {eqs := [y*E]},
  {eqs := [g*(w*f/(b*(.min (A/a) (B*d/b))))]}]
def common : List T := [
  1-ρ₃,
  c*(.num 59 100)+(1-b-δ*(.num 59 100))*d*z-(a*b+δ*δ*(.num 59 100)-κ*(b+a*(.num 59 100))),
  c*1+(1-b-δ*1)*d*z-(a*b+δ*δ*1-κ*(b+a*1)),
  a*b+δ*δ-κ,
  b*(a-κ)-δ*δ,
  c-δ*d*z-ρ₃*(δ*δ),
  (.num 7 4)-(.num 2 5)*x-(.num 1 2)*y-θ-(1-e₀)*(a*b+δ*δ*e₀-κ*(b+a*e₀))*v/(w*w),
  θ+(1-θ)*(1+ω*0)/f-(A*(1-n₀*(a*(1-e₀-0)))+B*d*R)/(n₀*(w*f))+1,
  θ+(1-θ)*(1+ω*(.num 13 100))/f-(A*(1-n₀*(a*(1-e₀-(.num 13 100))))+B*d*R)/(n₀*(w*f))+1,
  (.num 11 10)-(θ+(1-θ)*(1+ω*(.num 13 100))/1),
  (.num 11 10)-(θ+(1-θ)*(1+ω*((.num 59 100)-e₀))/1),
  θ+(1-θ)*(1+ω*(.num 13 100))/1-(A*(1-n₀*(a*(1-e₀-(.num 13 100))))+B*d*R)/(n₀*(w*1))+(.num 131
      100),
  θ+(1-θ)*(1+ω*((.num 59 100)-e₀))/1-(A*(1-n₀*(a*(1-e₀-((.num 59 100)-e₀))))+B*d*R)/(n₀*(w*1))+
      (.num 131 100)]
def two : List T := [
  θ+(1-θ)*(1+ω*0)/f-(A*(1-n₀*(a*(1-e₀-0)))+B*d*R)/(n₀*(w*f))+(.num 1 2),
  θ+(1-θ)*(1+ω*(.num 13 100))/f-(A*(1-n₀*(a*(1-e₀-(.num 13 100))))+B*d*R)/(n₀*(w*f))+(.num 1 2)]
def wmin : List T := [
  (1-e₀)*(c*e₀+(1-b-δ*e₀)*d*z-ρ₃*(a*b+δ*δ*e₀-κ*(b+a*e₀)))*v/((1-ρ₃)*(w*f*(w*f)))-(.num 3 100),
  (1-(.num 59 100))*(c*(.num 59 100)+(1-b-δ*(.num 59 100))*d*z-ρ₃*(a*b+δ*δ*(.num 59 100)-κ*(b+
      a*(.num 59 100))))*v/((1-ρ₃)*(w*f*(w*f)))-(.num 3 100)]
def corner : List T := [
  b*b*(.num 1 16)*v-(.num 3 100)*(w*f*(w*f))]
namespace Few
abbrev Z : T := .var 28
abbrev s : T := .var 29
abbrev β : T := .var 30
abbrev T₀ : T := .var 31
abbrev T₁ : T := .var 32
abbrev D₀ : T := .var 33
abbrev p₀ : T := .var 34
abbrev h₀ : T := .var 35
abbrev k₀ : T := .var 36
abbrev j₀ : T := .var 37
abbrev l₀ : T := .var 38
abbrev o₀ : T := .var 39
abbrev p₁ : T := .var 40
abbrev h₁ : T := .var 41
abbrev k₁ : T := .var 42
abbrev j₁ : T := .var 43
abbrev l₁ : T := .var 44
abbrev o₁ : T := .var 45
def steps : List Step := [
  {eqs := [R*(1/x+1)]},
  {eqs := [Z-1]},
  {eqs := [ψ*(1-2*y)/(1-y-y*ψ)]},
  {eqs := [(1-E)/R]},
  {eqs := [E*(R/(R+x*y))]},
  {eqs := [ψ*(1-2*y)/R]},
  {eqs := [.sqrt (R/(s*(Z-R)))]},
  {eqs := [.sqrt ((1-y)*(R-y)/((s-y)*(Z-R-y)))]},
  {eqs := [p₀*h₀]},
  {eqs := [k₀*(s*(s-y)/(1-y))]},
  {eqs := [(p₀-k₀)/(s*p₀+j₀)]},
  {eqs := [k₀+l₀*j₀]},
  {eqs := [.sqrt ((R-y)/(s*(Z-(R-y))))]},
  {eqs := [.sqrt ((1-y)*(R-y-y)/((s-y)*(Z-(R-y)-y)))]},
  {eqs := [p₁*h₁]},
  {eqs := [k₁*(s*(s-y)/(1-y))]},
  {eqs := [(p₁-k₁)/(s*p₁+j₁)]},
  {eqs := [k₁+l₁*j₁]}]
def checks : List T := [
  1-h₀,
  1-h₁,
  β-q*(.max ((1-β)*((1+l₀)*(.max 1 (D₀/x)))/T₀) (β*((1+l₁)*(.max 1 (ψ/x)))/T₁))-(.sqrt ((1-
      β)*(1-β)*(o₀*o₀*(.max 1 (D₀*D₀/x)))/T₀+β*β*(o₁*o₁*(.max 1 (ψ*ψ/x)))/T₁))]
end Few
namespace Many
abbrev D : T := .var 28
abbrev ξ : T := .var 29
abbrev h : T := .var 30
abbrev k : T := .var 31
abbrev j : T := .var 32
abbrev M : T := .var 33
abbrev α₂ : T := .var 34
abbrev α₃ : T := .var 35
abbrev N : T := .var 36
abbrev L : T := .var 37
abbrev ν : T := .var 38
abbrev χ : T := .var 39
abbrev K : T := .var 40
abbrev p : T := .var 41
abbrev Q : T := .var 42
abbrev Y : T := .var 43
def steps : List Step := [
  {eqs := [(1-2*y)*φ/R]},
  {eqs := [(1-y*F)/R]},
  {eqs := [R-x*y]},
  {eqs := [(1-F)*(1-x/R)/(1-E)]},
  {eqs := [(1-(1-x)*F)/(1-E)],
    lows := [1+(E-(1-x)*F)/(1-E)],
    highs := [1+(E-(1-x)*F)/(1-E)]},
  {eqs := [(1/B-1+x*ξ)*j]},
  {eqs := [x*R/(R-2*(x*y))]},
  {eqs := [α₂*(x*(1-2*y)/(R-3*(x*y)))]},
  {eqs := [(1+x)*R]},
  {eqs := [(N-x*y)/h*(.max 1 ((1+x)*((.max (R*(1/D-1)) (1/E-1))+e₀)-1))]},
  {eqs := [3*R*(1-x*y/h)*N*(N-x*y)/((N-2*(x*y))*(N-3*(x*y)))-1]},
  {eqs := [.max 0 (1-6*x*R*(h-x*y)/((N-2*(x*y))*(N-3*(x*y))))]},
  {eqs := [1+(.num 43 100)*(.num 43 100)*M]},
  {eqs := [1+(.num 43 100)*j]},
  {eqs := [q*p+(.sqrt (ν*q*(K-q*p*p)))]},
  {eqs := [(.sqrt (ν*q*K))*χ*(L*L)*q/(2*ν)]}]
def checks : List T := [
  ν,
  K-2*(q*(p*p)),
  K-(1+ν)*(q*(p*p)),
  1-q/(1-E),
  h*(ξ-ξ*q/(1-E))+(α₂-α₃)/2*k*(1-q)-(α₂+α₃)/2*(.sqrt (k*k+M))-(1-α₃)*(k*Q/2+(.sqrt ((k*k+
      j/(.num 43 100))*(Q*Q/4+Y))))]
end Many
end Erdos1020.FixedLayer.Score.Box.P
end
end

-- Erdos1020General.FixedLayerScoreTree
section
noncomputable section
namespace Erdos1020.FixedLayer.Score.Box
def limit (k : ℕ) : ℕ × ℕ := (Nat.pow (Nat.sub k 1) (Nat.sub k 1),Nat.pow k (Nat.sub k 1))
def share (k r : ℕ) : ℕ × ℕ :=
  (Nat.descFactorial (Nat.mul (Nat.sub k 1) r) (Nat.sub k 1),
    Nat.descFactorial (Nat.sub (Nat.mul k r) 1) (Nat.sub k 1))
def ends (k r : ℕ) : ℕ × ℕ :=
  Nat.rec (Nat.rec (367879441,1000000000) (fun _ _ => limit r) r)
    (fun _ _ => Nat.rec (limit k) (fun _ _ => share k r) r) k
def floorOf (p : ℕ × ℕ) : ℤ := Int.ofNat (Nat.div (Nat.mul p.1 1152921504606846976) p.2)
def ceilOf (p : ℕ × ℕ) : ℤ := Int.ofNat (Nat.succ (Nat.div (Nat.mul p.1 1152921504606846976) p.2))
def recip (a b : ℕ) (k : I → Bool) : Bool :=
  forceInt (Nat.rec 0 (fun _ _ => floorOf (1,b)) b) fun l =>
    forceInt (ceilOf (1,a)) fun h => k ⟨l,h⟩
def frac (p q : ℕ × ℕ) (k : I → Bool) : Bool :=
  forceInt (floorOf p) fun l => forceInt (ceilOf q) fun h => k ⟨l,h⟩
def next (i : ℕ) : ℕ := Nat.rec 0 (fun i _ => i+2) i
def prev (i : ℕ) : ℕ := Nat.sub i 1
structure Rect where
  m₀ : ℕ
  m₁ : ℕ
  r₀ : ℕ
  r₁ : ℕ
def start (p : Rect) (g : ℕ) (k : List I → Bool) : Bool :=
  Rect.rec (motive := fun _ => Bool) (fun m m' r r' =>
    recip m m' fun x => recip r r' fun y =>
    frac (ends (next m') r') (ends (next m) r) fun E => frac (ends m' r') (ends m r) fun F =>
    frac (ends (next m') (prev r')) (ends (next m) (prev r)) fun φ =>
    frac (ends m' (prev r')) (ends m (prev r)) fun ψ =>
    frac (g,100) (g,100) fun g => k [g,ψ,φ,F,E,y,x]) p
inductive Tree
  | leaf
  | m (k : ℕ) (a b : Tree)
  | r (k : ℕ) (a b : Tree)
def check (prog : List Step) (goals : List T) (g : ℕ) : Tree → Rect → Bool
  | .leaf, p => start p g (run goals prog 7)
  | .m k a b, p => Rect.rec (motive := fun _ => Bool) (fun m m' r r' =>
      and (Nat.ble m k) (and (check prog goals g a ⟨m,k,r,r'⟩)
        (check prog goals g b ⟨Nat.succ k,m',r,r'⟩))) p
  | .r k a b, p => Rect.rec (motive := fun _ => Bool) (fun m m' r r' =>
      and (Nat.ble r k) (and (check prog goals g a ⟨m,m',r,k⟩)
        (check prog goals g b ⟨m,m',Nat.succ k,r'⟩))) p
def few : List Step := P.base++P.Few.steps
def many : List Step := P.base++P.Many.steps
def fewTwo : List T := P.common++(P.two++P.Few.checks)
def fewMore : List T := P.common++(P.wmin++P.Few.checks)
def manyMore : List T := P.common++(P.wmin++P.Many.checks)
def manyCorner : List T := P.common++(P.corner++P.Many.checks)
end Erdos1020.FixedLayer.Score.Box
end
end

-- Erdos1020General.FixedLayerScoreTargets
section
open Finset EMC
noncomputable section
namespace Erdos1020.FixedLayer
open Slice
variable {n : ℕ}
def lowerFail (k r : ℕ) := 1-target k r
def spread (m r : ℕ) := upWeight m r + lowWeight m r*wide m r
def farScale (m r : ℕ) := lowerFail (m+1) r*spread m r/((m:ℝ)+1)
def boost (m r : ℕ) :=
  1+13/100*(lowWeight m r-lowWeight (m+1) r)/(lowerFail (m+1) r*spread m r)
def nearScale (m r : ℕ) := boost m r*farScale m r
def gapOf (m r : ℕ) : ℝ :=
  if m ≤ 5 ∧ 5 ≤ r then 1/10 else if r = 3 then 3/50 else if r ≤ 6 then 7/100 else 2/25
def above (m r : ℕ) (G : Family n) (H : Row n → ℝ) := excess r G H-eMin (m+1) r
def SecondMoment (m r : ℕ) (G : Family n) (H : Row n → ℝ) (h : ℝ) : Prop :=
  (m:ℝ)/n+(if 3 ≤ m then 3/100 else 0) ≤ moment m r G H h 2 ∧
    moment m r G H h 2 ≤ 7/4-2/5*(1/(m:ℝ))-1/2*(1/(r:ℝ))
def PrefixGap (m r : ℕ) (G : Family n) (H : Row n → ℝ) (h : ℝ) : Prop :=
  (∑ i ∈ univ.filter (fun i : Fin n => i.val < m), mark m r G H h i)/(m:ℝ) ≤ 1-gapOf m r
def Threshold (m r : ℕ) (G : Family n) (H : Row n → ℝ) (h : ℝ) : Prop :=
  2*moment m r G H h 3-moment m r G H h 5 ≤
    (1-gapOf m r)*max 1 (2*moment m r G H h 2-moment m r G H h 4)
structure ScoreBounds (m r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop where
  small : excess r G H < 59/100
  farMoment : 13/100 ≤ above m r G H → SecondMoment m r G H (farScale m r)
  farRange : 13/100 ≤ above m r G H → ∀ i,
    -(131/100) ≤ mark m r G H (farScale m r) i ∧ mark m r G H (farScale m r) i ≤ 11/10
  nearMoment : above m r G H ≤ 13/100 → SecondMoment m r G H (nearScale m r)
  nearRange : above m r G H ≤ 13/100 → ∀ i,
    (if m = 2 then -(1/2) else -1) ≤ mark m r G H (nearScale m r) i ∧
      mark m r G H (nearScale m r) i ≤ 1
  gap : above m r G H ≤ 13/100 → PrefixGap m r G H (nearScale m r)
  threshold : above m r G H ≤ 13/100 → Threshold m r G H (nearScale m r)
def ScoreBoundsTarget : Prop := ∀ m r : ℕ, 2 ≤ m → 3 ≤ r →
  LSStatement m r → LSStatement (m+1) (r-1) → LSStatement m (r-1) →
  ∀ (G : Family ((m+1)*r-1)) (H : Row ((m+1)*r-1) → ℝ),
    Scaled (m+1) r G H → ScoreBounds m r G H
def PrefixGapTarget : Prop := ∀ m r : ℕ, 2 ≤ m → 3 ≤ r →
  LSStatement m r → LSStatement (m+1) (r-1) → LSStatement m (r-1) →
  ∀ (G : Family ((m+1)*r-1)) (H : Row ((m+1)*r-1) → ℝ),
    Scaled (m+1) r G H → above m r G H ≤ 13/100 → PrefixGap m r G H (nearScale m r)
end Erdos1020.FixedLayer
end
end

-- Erdos1020General.FixedLayerScoreLaw
section
open Finset EMC EMC.Spec Erdos1020.K5M2
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n p q s r i j m : ℕ} {M T : Row n}
def chance (s m p i : ℕ) :=
  ((m.choose i:ℝ) * (p.choose (s-i):ℝ))/(m+p).choose s
def avoid (s m p : ℕ) := (p.choose s:ℝ)/(m+p).choose s
def block (s i : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) :=
  avg (layer i M) fun J => avg (layer (s-i) T) fun Y => f (J ∪ Y)
def hits (s p : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) :=
  ∑ i ∈ Icc 1 (min s M.card), chance s M.card p i*block s i M f T
theorem chance_nn (s m p i : ℕ) : 0 ≤ chance s m p i := by
  unfold chance
  positivity
theorem avg_swap {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β → ℝ) :
    (avg A fun x => avg B (f x)) = avg B (fun y => avg A fun x => f x y) := by
  simp only [avg,← sum_div,div_div]
  rw [sum_comm,mul_comm]
theorem block_marginal (hs : s ≤ r) (ht : r ≤ T.card) (M : Row n) (i : ℕ)
    (f : Row n → ℝ) : avg (layer r T) (block s i M f) = block s i M f T := by
  unfold block
  rw [avg_swap]
  exact avg_congr fun J _ => avg_inc_marginal ht (show s-i ≤ r by omega) (fun Y => f (J ∪ Y))
theorem hits_marginal (hs : s ≤ r) (ht : r ≤ T.card) (p : ℕ)
    (M : Row n) (f : Row n → ℝ) :
    avg (layer r T) (hits s p M f) = hits s p M f T := by
  unfold hits
  rw [avg_sum_fn]
  exact sum_congr rfl fun i _ => by rw [avg_mul_left,block_marginal hs ht]
theorem sum_block (M T : Row n) (s i : ℕ) (f : Row n → ℝ) :
    (∑ J ∈ layer i M, if J.card ≤ s then ∑ Y ∈ layer (s-J.card) T, f (J ∪ Y) else 0) =
      if i ≤ s then (M.card.choose i:ℝ)*(T.card.choose (s-i):ℝ)*block s i M f T else 0 := by
  by_cases hi : i ≤ s
  · rw [ite_eq_left hi,block,← card_powersetCard,← card_powersetCard,mul_comm
      ((M.powersetCard i).card:ℝ),mul_assoc,← sum_eq_card_mul_avg, mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    rw [(mem_powersetCard.mp hJ).2,ite_eq_left hi,sum_eq_card_mul_avg]
  rw [ite_eq_right hi]
  exact sum_eq_zero fun J hJ => by rw [(mem_powersetCard.mp hJ).2,ite_eq_right hi]
theorem sampling (hd : Disjoint M T) (s : ℕ) (f : Row n → ℝ) :
    avg (layer s (M ∪ T)) f =
      avoid s M.card T.card * avg (layer s T) f + hits s T.card M f T := by
  rw [avg,card_powersetCard,card_union_of_disjoint hd,sum_layer_union hd,
    ← sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 0 M.card)
    (fun J hJ => mem_Icc.mpr ⟨Nat.zero_le _,card_le_card (mem_powerset.mp hJ)⟩)]
  simp only [← powersetCard_eq_filter]
  simp_rw [← show ∀ i, layer i M = M.powersetCard i from fun _ => rfl]
  simp_rw [sum_block]
  rw [← sum_filter]
  have z : ((Icc 0 M.card).filter fun i => i ≤ s) =
      insert 0 (Icc 1 (min s M.card)) := by ext i; simp; omega
  rw [z,sum_insert (by simp),add_div,sum_div]
  congr 1
  · simp [avoid,block,layer,powersetCard_zero,avg]
    ring
  exact sum_congr rfl fun i _ => by rw [chance,div_mul_eq_mul_div]
theorem total (hd : Disjoint M T) (hs : s ≤ T.card) :
    (∑ i ∈ Icc 1 (min s M.card), chance s M.card T.card i) = 1-avoid s M.card T.card := by
  have a := sampling hd s (fun _ => 1)
  have size := card_le_card (subset_union_right (s₁ := M) (s₂ := T))
  rw [avg_const (powersetCard_nonempty.mpr (hs.trans size)),
    avg_const (powersetCard_nonempty.mpr hs),mul_one] at a
  rw [eq_sub_iff_add_eq,add_comm]
  refine Eq.trans ?_ a.symm
  unfold hits
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h := le_min_iff.mp (mem_Icc.mp hi).2
  rw [block,avg_const (powersetCard_nonempty.mpr (show s-i ≤ T.card by omega)),
    avg_const (powersetCard_nonempty.mpr h.2),mul_one]
theorem binom_order (h : p ≤ q) (e : i ≤ j) :
    p.choose j * q.choose i ≤ p.choose i * q.choose j := by
  apply (Nat.mul_le_mul_right_iff (Nat.choose_pos e)).mp
  calc
    _ = p.choose i * q.choose i * (p-i).choose (j-i) := by
      rw [mul_right_comm,Nat.choose_mul e]; ring
    _ ≤ p.choose i * q.choose i * (q-i).choose (j-i) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right h i))
    _ = _ := by rw [mul_assoc (p.choose i),← Nat.choose_mul e]; ring
theorem chance_order (h : p ≤ q) (s m : ℕ) (e : i ≤ j) :
    chance s m p i * chance s m q j ≤ chance s m q i * chance s m p j := by
  have t : (p.choose (s-i):ℝ) * q.choose (s-j) ≤ q.choose (s-i) * (p.choose (s-j):ℝ) := by
    rw [mul_comm (q.choose (s-i):ℝ)]
    exact_mod_cast binom_order h (Nat.sub_le_sub_left e s)
  unfold chance
  rw [div_mul_div_comm,div_mul_div_comm,mul_comm ((m+q).choose s:ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left t (by positivity :
    0 ≤ (m.choose i:ℝ)*m.choose j)]
theorem opposite (I : Finset ℕ) (a b f : ℕ → ℝ)
    (ord : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → a i*b j ≤ b i*a j)
    (dec : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → f j ≤ f i) :
    (∑ i ∈ I, a i*f i)*(∑ j ∈ I, b j) ≤ (∑ i ∈ I, b i*f i)*(∑ j ∈ I, a j) := by
  have pair (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      a i*f i*b j + b i*(a j*f j) ≤ b i*f i*a j + a i*(b j*f j) := by
    rcases le_total i j with u | u
    · linarith only [mul_nonneg (sub_nonneg.mpr (ord i hi j hj u))
        (sub_nonneg.mpr (dec i hi j hj u))]
    linarith only [mul_nonneg (sub_nonneg.mpr (ord j hj i hi u))
      (sub_nonneg.mpr (dec j hj i hi u))]
  have t := sum_le_sum (s := I) fun i hi => sum_le_sum (s := I) fun j hj => pair i hi j hj
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at t
  linarith only [t]
theorem hits_order (hp : s ≤ p) (hq : p ≤ T.card) (hd : Disjoint M T)
    (f : Row n → ℝ)
    (dec : ∀ i ∈ Icc 1 (min s M.card), ∀ j ∈ Icc 1 (min s M.card), i ≤ j →
      block s j M f T ≤ block s i M f T) :
    hits s p M f T * (1-avoid s M.card T.card) ≤
      hits s T.card M f T * (1-avoid s M.card p) := by
  obtain ⟨U,mem⟩ := powersetCard_nonempty.mpr hq
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp mem
  have t := total (hd.mono_right sub) (show s ≤ U.card by omega)
  rw [sz] at t
  rw [← total hd (hp.trans hq),← t]
  exact opposite _ _ _ (fun j => block s j M f T)
    (fun _ _ _ _ h => chance_order hq s M.card h) dec
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreShift
section
open Finset EMC EMC.Spec Erdos1020.K5M2
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n s p i j r : ℕ} {M T A B X Y : Row n} {f : Row n → ℝ}
def Earlier (M T : Row n) := ∀ i ∈ M, ∀ j ∈ T, i < j
theorem Earlier.disjoint (h : Earlier M T) : Disjoint M T :=
  disjoint_left.mpr fun i hi ht => (lt_irrefl i) (h i hi i ht)
theorem one_more (sub : A ⊆ B) (size : B.card = A.card+1) :
    ∃ i ∈ B, i ∉ A ∧ insert i A = B := by
  have ne : ¬ B ⊆ A := fun v => by have := card_le_card v; omega
  obtain ⟨i,hi,off⟩ := not_subset.mp ne
  exact ⟨i,hi,off,eq_of_subset_of_card_le (insert_subset hi sub)
    (by rw [card_insert_of_notMem off,size])⟩
theorem exchange (h : Earlier M T) (dec : Decreasing f)
    (bm : B ⊆ M) (xt : X ⊆ T) (ab : A ⊆ B) (yx : Y ⊆ X)
    (sb : B.card = A.card+1) (sx : X.card = Y.card+1) :
    f (A ∪ X) ≤ f (B ∪ Y) := by
  obtain ⟨u,hu,ua,rfl⟩ := one_more ab sb
  obtain ⟨v,hv,vy,rfl⟩ := one_more yx sx
  have ux : u ∉ insert v Y := fun t => disjoint_left.mp h.disjoint (bm hu) (xt t)
  have va : v ∉ A := fun t =>
    disjoint_left.mp h.disjoint (bm (mem_insert_of_mem t)) (xt hv)
  have e := dec (A ∪ insert v Y) u v (h u (bm hu) v (xt hv))
    (mem_union_right _ hv) (fun t => (mem_union.mp t).elim ua ux)
  have t : (A ∪ insert v Y).erase v = A ∪ Y := by
    rw [union_insert,erase_insert (by simp [va,vy])]
  rwa [t,← insert_union] at e
theorem block_next (h : Earlier M T) (dec : Decreasing f) (ht : s ≤ T.card)
    (hi : i+1 ≤ s) (hm : i+1 ≤ M.card) :
    block s (i+1) M (fun X => 1-f X) T ≤ block s i M (fun X => 1-f X) T := by
  unfold block
  rw [← avg_inc_marginal hm (Nat.le_succ i)
    (fun A => avg (layer (s-i) T) fun X => 1 - f (A ∪ X))]
  refine avg_mono fun B hb => ?_
  obtain ⟨bm,sb⟩ := mem_powersetCard.mp hb
  have ne : (layer i B).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne (avg (layer (s-(i+1)) T) _)]
  refine avg_mono fun A ha => ?_
  obtain ⟨ab,sa⟩ := mem_powersetCard.mp ha
  rw [← avg_inc_marginal (show s-i ≤ T.card by omega) (show s-(i+1) ≤ s-i by omega)]
  refine avg_mono fun X hx => ?_
  obtain ⟨xt,sx⟩ := mem_powersetCard.mp hx
  have ne' : (layer (s-(i+1)) X).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne' (1-f (A ∪ X))]
  refine avg_mono fun Y hy => sub_le_sub_left ?_ 1
  obtain ⟨yx,sy⟩ := mem_powersetCard.mp hy
  exact exchange h dec bm xt ab yx (by omega) (by omega)
theorem monotone_failure (h : Earlier M T) (dec : Decreasing f) (ht : s ≤ T.card)
    (e : i ≤ j) (hj : j ≤ min s M.card) :
    block s j M (fun X => 1-f X) T ≤ block s i M (fun X => 1-f X) T := by
  induction j,e using Nat.le_induction with
  | base => exact le_rfl
  | succ a _ ih => exact (block_next h dec ht (by omega) (by omega : a+1 ≤ M.card)).trans (ih (by omega))
theorem shift_loss (h : Earlier M T) (dec : Decreasing f) (hs : s ≤ p) (hp : p ≤ T.card) :
    hits s p M (fun X => 1-f X) T * (1-avoid s M.card T.card) ≤
      hits s T.card M (fun X => 1-f X) T * (1-avoid s M.card p) :=
  hits_order hs hp h.disjoint _ fun _ _ _ hj e =>
    monotone_failure h dec (hs.trans hp) e (mem_Icc.mp hj).2
def loss (s p : ℕ) (M : Row n) (f : Row n → ℝ) :=
  hits s p M (fun X => 1-f X)
theorem block_range (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (M T : Row n) (s i : ℕ) :
    0 ≤ block s i M (fun X => 1-f X) T ∧ block s i M (fun X => 1-f X) T ≤ 1 :=
  avg_range fun A _ => avg_range fun B _ =>
    ⟨sub_nonneg.mpr (h (A ∪ B)).2,sub_le_self _ (h (A ∪ B)).1⟩
theorem loss_nn (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (M T : Row n) (s p : ℕ) :
    0 ≤ loss s p M f T := by
  unfold loss hits
  exact sum_nonneg fun i _ => mul_nonneg (chance_nn _ _ _ _) (block_range h M T s i).1
theorem loss_cap (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (hd : Disjoint M T)
    (hs : s ≤ p) (hp : p ≤ T.card) (X : Row n) :
    loss s p M f X ≤ 1-avoid s M.card p := by
  obtain ⟨U,hu⟩ := powersetCard_nonempty.mpr hp
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hu
  have t := total (hd.mono_right sub) (show s ≤ U.card by omega)
  rw [sz] at t
  rw [← t,loss,hits]
  exact sum_le_sum fun i _ =>
    mul_le_of_le_one_right (chance_nn _ _ _ _) (block_range h M X s i).2
theorem singleton_cost (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (hm : 1 ≤ M.card)
    (hs : 1 ≤ s) (T : Row n) :
    chance s M.card T.card 1*block s 1 M (fun X => 1-f X) T ≤ loss s T.card M f T :=
  single_le_sum (f := fun i => chance s M.card T.card i * block s i M (fun X => 1-f X) T)
    (fun i _ => mul_nonneg (chance_nn _ _ _ _) (block_range h M T s i).1)
    (mem_Icc.mpr ⟨le_rfl,le_min hs hm⟩)
theorem loss_eq (hd : Disjoint M T) (hs : s ≤ T.card) (f : Row n → ℝ) :
    loss s T.card M f T = (1-avoid s M.card T.card) +
      avoid s M.card T.card * avg (layer s T) f - avg (layer s (M ∪ T)) f := by
  have a := sampling hd s (fun X => 1-f X)
  have size := card_le_card (subset_union_right (s₁ := M) (s₂ := T))
  rw [avg_sub,avg_sub,avg_const (powersetCard_nonempty.mpr (hs.trans size)),
    avg_const (powersetCard_nonempty.mpr hs)] at a
  unfold loss
  linarith only [a]
theorem off_loss (hd : Disjoint M T) {X : Row n} (hx : X ∈ layer r T)
    (hs : s ≤ r) (ht : 2*r ≤ T.card) (f : Row n → ℝ) :
    K r T (loss s (T.card-r) M f) X =
      1-avoid s M.card (T.card-r) + avoid s M.card (T.card-r)*K s T f X -
        K s (M ∪ T) f X := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have size : (T \ X).card = T.card-r := by rw [card_sdiff_of_subset sub,sz]
  have e : (M ∪ T) \ X = M ∪ (T \ X) := by
    rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (hd.mono_right sub)]
  have l := loss_eq (hd.mono_right (show T \ X ⊆ T from sdiff_subset))
    (s := s) (by omega) f
  rw [size] at l
  unfold K
  rw [e,loss,hits_marginal hs (show r ≤ (T \ X).card by omega)]
  exact l
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreFrame
section
open Finset EMC EMC.Spec Erdos1020.K5M2
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n m r s q : ℕ} {M T : Row n}
def ext (n k : ℕ) : Row n := univ.filter (fun i => k-1 ≤ i.val)
structure Frame (m r : ℕ) (M T : Row n) : Prop where
  hm : 2 ≤ m
  hr : 3 ≤ r
  order : Earlier M T
  all : M ∪ T = univ
  size : M.card = m
  pop : T.card = (m+1)*(r-1)
theorem Frame.total (p : Frame m r M T) : M.card+T.card = (m+1)*r-1 := by
  have a := p.hr
  rw [p.size,p.pop,Nat.mul_sub,Nat.mul_one]
  have z := Nat.mul_le_mul_left (m+1) (show 1 ≤ r by omega)
  rw [Nat.mul_one] at z
  omega
theorem Frame.ground (p : Frame m r M T) : n = (m+1)*r-1 := by
  rw [← p.total,← card_union_of_disjoint p.order.disjoint,p.all,card_univ,Fintype.card_fin]
theorem Frame.room (p : Frame m r M T) : 2*r ≤ T.card := by
  have a := p.hr
  have h := p.hm
  rw [p.pop]
  exact (show 2*r ≤ 3*(r-1) by omega).trans
    (Nat.mul_le_mul_right _ (show 3 ≤ m+1 by omega))
theorem Frame.after (p : Frame m r M T) :
    T.card-r+1 = m*(r-1) ∧ M.card+(T.card-r) = m*r-1 := by
  have a := p.hr
  have t := p.total
  rw [Nat.succ_mul] at t
  have v := p.pop
  rw [Nat.succ_mul] at v
  have u := p.room
  omega
def marks (n m : ℕ) := (ext n (m+1))ᶜ
theorem initial (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    Frame m r (marks n m) (ext n (m+1)) := by
  have h := Nat.mul_le_mul_left (m+1) hr
  have room : m < n := by omega
  have e : marks n m = Iio (⟨m,room⟩ : Fin n) := by
    ext i
    simp [marks,ext,Fin.lt_def]
  have a : (marks n m).card = m := by rw [e,Fin.card_Iio]
  have u : marks n m ∪ ext n (m+1) = univ := by
    ext i
    simp only [marks,mem_union,mem_compl,mem_univ]
    tauto
  have ord : Earlier (marks n m) (ext n (m+1)) := by
    rw [e]
    intro i hi j hj
    exact (mem_Iio.mp hi).trans_le (show (⟨m,room⟩ : Fin n) ≤ j by
      simpa [ext,Fin.le_def] using (mem_filter.mp hj).2)
  refine ⟨hm,hr,ord,u,a,?_⟩
  have v := congrArg Finset.card u
  rw [card_union_of_disjoint ord.disjoint,a,card_univ,Fintype.card_fin] at v
  rw [Nat.mul_sub,Nat.mul_one]
  omega
theorem lower_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowerFail m r = (((m*r-1)-(m-1)).choose (r-1):ℝ)/(m*r-1).choose (r-1) := by
  rw [lowerFail,target_eq hm hr rfl,sub_sub_cancel,ChordCut.avoidance]
  push_cast
  rfl
theorem fail_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    Slice.failure m r = (1-1/(r:ℝ))*lowerFail m r := by
  unfold lowerFail
  have a := failure_ratio hm hr
  unfold eMin at a
  linarith only [a]
theorem Frame.old (p : Frame m r M T) :
    avoid r M.card T.card = Slice.failure (m+1) r ∧
    avoid (r-1) M.card T.card = lowerFail (m+1) r := by
  have h := p.hm
  have t := p.hr
  rw [lower_eq (by omega) (by omega),Slice.failure,← p.total,Nat.add_sub_cancel,
    ← p.size,Nat.add_sub_cancel_left]
  exact ⟨rfl,rfl⟩
theorem reduce_pop (hs : s ≤ q+1) :
    (q.choose s:ℝ) = (1-(s:ℝ)/((q:ℝ)+1))*(q+1).choose s := by
  have eq : (q.choose s:ℝ)*((q:ℝ)+1) = ((q+1).choose s:ℝ)*((q:ℝ)+1-s) := by
    have a := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq q s)
    simpa [Nat.cast_sub hs] using a
  field_simp
  linarith only [eq]
theorem Frame.before (p : Frame m r M T) :
    ((T.card-r+1).choose r:ℝ)/(m*r-1).choose r = Slice.failure m r ∧
    ((T.card-r+1).choose (r-1):ℝ)/(m*r-1).choose (r-1) = lowerFail m r := by
  have h := p.hm
  have t := p.hr
  have u := p.after
  have e : T.card-r+1 = m*r-1-(m-1) := by
    have a := p.size
    omega
  rw [Slice.failure,lower_eq (by omega) (by omega),e]
  exact ⟨rfl,rfl⟩
theorem Frame.after_real (p : Frame m r M T) :
    ((T.card-r:ℕ):ℝ)+1 = (m:ℝ)*(r-1) := by
  have h := p.hr
  have t := congrArg (fun z : ℕ => (z:ℝ)) p.after.1
  simpa [Nat.cast_sub (show 1 ≤ r by omega)] using t
theorem Frame.fresh (p : Frame m r M T) :
    avoid r M.card (T.card-r) = (1-1/(r:ℝ)-xParam m)*lowerFail m r ∧
    avoid (r-1) M.card (T.card-r) = (1-xParam m)*lowerFail m r := by
  have h := p.hm
  have t := p.hr
  have room := p.room
  have rp : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have a := p.before.1
  rw [fail_eq (by omega) (by omega)] at a
  unfold avoid xParam
  rw [p.after.2,reduce_pop (show r ≤ T.card-r+1 by omega),
    reduce_pop (show r-1 ≤ T.card-r+1 by omega),p.after_real,mul_div_assoc,mul_div_assoc,
    p.before.2,a,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  constructor <;> field_simp
theorem singleton_ratio (hs : 1 ≤ s) (hq : s ≤ q) (m : ℕ) :
    chance s m q 1 = ((m:ℝ)*s/((q:ℝ)-s+1))*avoid s m q := by
  have t : (q.choose s:ℝ)*s = (q.choose (s-1):ℝ)*((q:ℝ)-s+1) := by
    have e := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq q (s-1))
    rw [Nat.sub_add_cancel hs,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show s-1 ≤ q by omega),
      Nat.cast_sub hs,Nat.cast_one] at e
    rw [sub_sub_eq_add_sub,add_sub_right_comm] at e
    exact e
  have a : 0 < (q:ℝ)-s+1 := by linarith only [show (s:ℝ) ≤ q by exact_mod_cast hq]
  rw [chance,Nat.choose_one_right,avoid,← mul_div_assoc]
  congr 1
  field_simp
  linarith only [congrArg ((m:ℝ) * ·) t]
def retention (m r : ℕ) := (m:ℝ)*(r-1)/((m:ℝ)*(r-1)+1)
theorem Frame.singles (p : Frame m r M T) :
    chance r M.card T.card 1 = lowerFail (m+1) r ∧
    chance (r-1) M.card T.card 1 = retention m r * lowerFail (m+1) r := by
  have h := p.hm
  have t := p.hr
  have a := p.room
  have rp : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have e := p.after_real
  rw [Nat.cast_sub (show r ≤ T.card by omega)] at e
  rw [singleton_ratio (by omega) (by omega),singleton_ratio (by omega) (by omega),
    p.old.1,p.old.2,fail_eq (by omega) (by omega),e,Nat.cast_sub (show 1 ≤ r by omega),
    Nat.cast_one,p.size,retention,show (T.card:ℝ)-(r-1)+1=(m:ℝ)*(r-1)+1 by linarith only [e]]
  refine ⟨?_,rfl⟩
  field_simp
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreWeights
section
open Finset EMC EMC.Spec Erdos1020.K5M2
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n m r s i k : ℕ} {M T : Row n}
theorem star_quarter (hk : 2 ≤ k) (hr : 2 ≤ r) : 1/4 ≤ 1-target k r := by
  have a := failure_ratio hk hr
  have z : 0 ≤ eMin k r := by
    rw [eMin,target_eq hk hr rfl,sub_sub_cancel,ChordCut.avoidance]
    positivity
  have f := failure_pos hk hr
  have q : 1/Slice.failure k r ≤ 4 := by
    have h := Weights.inv_b hk hr
    have t := Weights.third hk hr
    have u : 1/lowWeight k r ≤ 3 := (div_le_iff₀ (low_pos hk hr)).mpr (by linarith only [t])
    have v : 1/((r:ℝ)-1) ≤ 1 := by
      have w : (2:ℝ) ≤ r := by exact_mod_cast hr
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith only [h,u,v]
  rw [div_le_iff₀ f] at q
  linarith only [a,z,q]
theorem lower_pos (hm : 2 ≤ m) (hr : 2 ≤ r) : 0 < lowerFail m r := by
  unfold lowerFail
  linarith only [star_quarter hm hr]
theorem lower_lt (hm : 2 ≤ m) (hr : 2 ≤ r) : lowerFail m r < 1 :=
  sub_lt_self _ (target_pos hm hr)
theorem weight_lower (hm : 2 ≤ m) (hr : 2 ≤ r) : lowWeight m r ≤ lowerFail m r := by
  have pos := add_pos (target_pos hm hr) (failure_pos hm hr)
  have f := lower_pos hm hr
  have a : Slice.failure m r ≤ lowerFail m r := by
    rw [fail_eq hm hr]
    exact mul_le_of_le_one_left f.le (sub_le_self _ (by positivity))
  rw [lowWeight,div_le_iff₀ pos]
  have z := mul_le_mul_of_nonneg_right a (target_pos hm hr).le
  unfold lowerFail at *
  linarith only [z]
theorem lower_third (hm : 2 ≤ m) (hr : 2 ≤ r) : 1/3 ≤ lowerFail m r :=
  (Weights.third hm hr).trans (weight_lower hm hr)
theorem lower_drop (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowerFail (m+1) r ≤ lowerFail m r := by
  have b := Weights.ratio_low hm hr
  have z : 1 ≤ Slice.failure m r / Slice.failure (m+1) r :=
    le_of_sub_nonneg ((by positivity : 0 ≤ 1/(2*(m:ℝ)*(m+1))).trans b)
  rw [le_div_iff₀ (failure_pos (by omega) hr),one_mul,fail_eq hm hr,fail_eq (by omega) hr] at z
  exact le_of_mul_le_mul_left z
    (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by simpa using (show (1:ℝ) < r by exact_mod_cast (show 1 < r by omega)))))
def factor (m r i : ℕ) := (((m:ℝ)+1)*r-1-i)/((m:ℝ)*r-i)
theorem inv_lower (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/lowerFail (m+1) r = ∏ i ∈ range m, factor m r i := by
  have size : m+(r-1) ≤ (m+1)*r-1 := by
    have := Nat.mul_le_mul_left m hr
    rw [Nat.succ_mul]
    omega
  rw [lower_eq (by omega) hr,div_div_eq_mul_div,one_mul,Nat.add_sub_cancel,
    Weights.exchange size,Weights.desc]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have b : (m+1)*r-1-(r-1) = m*r := by rw [Nat.succ_mul]; omega
  rw [b,Nat.cast_sub (show i ≤ (m+1)*r-1 by omega),Nat.cast_sub (show i ≤ m*r by omega),
    Nat.cast_sub (show 1 ≤ (m+1)*r by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_mul,factor]
theorem factor_den (hr : 2 ≤ r) (hi : i < m) : 0 < (m:ℝ)*r-i := by
  have p := Nat.mul_le_mul_left m hr
  exact sub_pos.mpr (by exact_mod_cast (show i < m*r by omega))
theorem factor_pos (hr : 2 ≤ r) (hi : i < m) : 0 ≤ factor m r i := by
  unfold factor
  exact div_nonneg (by linarith only [factor_den hr hi,show (2:ℝ) ≤ r by exact_mod_cast hr])
    (factor_den hr hi).le
theorem lower_mono (hm : 2 ≤ m) (hr : 2 ≤ r) (h : r ≤ s) :
    lowerFail m s ≤ lowerFail m r := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have t := hr.trans h
  rw [← one_div_le_one_div (lower_pos hm hr) (lower_pos hm t),
    inv_lower (by omega) hr,inv_lower (by omega) t]
  refine prod_le_prod₀ (fun i hi => factor_pos hr (mem_range.mp hi)) ?_
  intro i hi
  have ik := mem_range.mp hi
  rw [factor,factor,div_le_div_iff₀ (factor_den hr ik) (factor_den t ik)]
  linarith only [mul_nonneg (sub_nonneg.mpr (show (r:ℝ) ≤ s by exact_mod_cast h))
    (sub_nonneg.mpr (show (i:ℝ) ≤ m by exact_mod_cast ik.le))]
theorem lower_limit (hm : 1 ≤ m) (hr : 2 ≤ r) :
    1/Weights.power m ≤ lowerFail (m+1) r := by
  have h := lower_pos (show 2 ≤ m+1 by omega) hr
  rw [← one_div_le_one_div h (one_div_pos.mpr (Weights.power_pos m)),one_div_one_div,inv_lower hm hr]
  rw [Weights.power,← card_range m,← prod_const,card_range]
  refine prod_le_prod₀ (fun i hi => factor_pos hr (mem_range.mp hi)) ?_
  intro i hi
  have t := mem_range.mp hi
  rw [factor,div_le_iff₀ (factor_den hr t)]
  field_simp
  linarith only [show (i:ℝ) ≤ m by exact_mod_cast t.le]
def dOff (m r : ℕ) := (1-1/(r:ℝ)-xParam m)*lowerFail m r
def eOff (m r : ℕ) := (1-xParam m)*lowerFail m r
def fee (m r : ℕ) := xParam m * ((1-1/(r:ℝ)*lowerFail m r)/(1-1/(r:ℝ)))
def keep (m r : ℕ) :=
  (1-lowerFail m r)*(1-xParam m/(1-1/(r:ℝ)))/(1-lowerFail (m+1) r)
def adj (m r : ℕ) := (1-eOff m r)/(1-lowerFail (m+1) r)
theorem weight_identity (hm : 2 ≤ m) (hr : 2 ≤ r) :
    upWeight m r * Slice.failure m r = lowWeight m r * (1-lowerFail m r) := by
  rw [lowerFail,sub_sub_cancel,up_eq hm hr,lowWeight]
  ring
theorem denom (hr : 3 ≤ r) : 2/3 ≤ 1-1/(r:ℝ) := by
  have t := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3)
    (show (3:ℝ) ≤ r by exact_mod_cast hr)
  linarith only [t]
theorem keep_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    upWeight m r*dOff m r = lowWeight m r * keep m r * (1-lowerFail (m+1) r) := by
  have a := weight_identity hm (show 2 ≤ r by omega)
  have e : 0 < 1-lowerFail (m+1) r := sub_pos.mpr (lower_lt (by omega) (by omega))
  have t : 0 < 1-1/(r:ℝ) := lt_of_lt_of_le (by norm_num) (denom hr)
  have u := congrArg (· * (1-xParam m/(1-1/(r:ℝ)))) a
  rw [fail_eq hm (by omega)] at u
  rw [dOff,keep,← mul_div_assoc,div_mul_cancel₀ _ e.ne']
  rw [← mul_assoc (lowWeight m r),← u]
  generalize 1/(r:ℝ) = y at t ⊢
  field_simp
theorem adj_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    adj m r * (1-lowerFail (m+1) r) = 1-eOff m r :=
  div_mul_cancel₀ _ (sub_pos.mpr (lower_lt (by omega) hr)).ne'
theorem adj_diff (hm : 2 ≤ m) (hr : 3 ≤ r) :
    (adj m r-keep m r)*(1-lowerFail (m+1) r) = fee m r := by
  have e : 0 < 1-lowerFail (m+1) r := sub_pos.mpr (lower_lt (by omega) (by omega))
  have t : 0 < 1-1/(r:ℝ) := lt_of_lt_of_le (by norm_num) (denom hr)
  rw [sub_mul,adj_eq hm (by omega),keep,div_mul_cancel₀ _ e.ne',eOff,fee]
  generalize 1/(r:ℝ) = y at t ⊢
  field_simp
  ring
theorem budget_eq (hm : 2 ≤ m) (hr : 3 ≤ r) :
    upWeight m r*dOff m r + lowWeight m r*eOff m r =
      lowWeight m r*(1-fee m r) := by
  have a := adj_diff hm hr
  rw [sub_mul,adj_eq hm (by omega)] at a
  rw [keep_eq hm hr]
  linarith only [congrArg (lowWeight m r * ·) a]
theorem keep_range (hm : 2 ≤ m) (hr : 3 ≤ r) :
    0 ≤ keep m r ∧ keep m r ≤ 1 ∧ keep m r*lowerFail (m+1) r ≤ eOff m r := by
  have t := show 0 < 1-1/(r:ℝ) from lt_of_lt_of_le (by norm_num) (denom hr)
  have s : 2 ≤ m := by omega
  have b : 2 ≤ r := by omega
  have e := lower_drop s b
  have p := lower_pos s b
  have u := lower_lt s b
  have x := x_half s
  have z := (x_pos s).le
  have l : 0 ≤ 1-xParam m/(1-1/(r:ℝ)) :=
    sub_nonneg.mpr ((div_le_iff₀ t).mpr (by linarith only [x,denom hr]))
  have q : 1-xParam m/(1-1/(r:ℝ)) ≤ 1-xParam m :=
    sub_le_sub_left ((le_div_iff₀ t).mpr
      (mul_le_of_le_one_right z (sub_le_self _ (by positivity)))) _
  have bound : keep m r ≤ 1-xParam m := by
    rw [keep,div_le_iff₀ (by linarith only [e,u])]
    rw [mul_comm (1-xParam m)]
    exact mul_le_mul (sub_le_sub_left e 1) q l (by linarith only [e,u])
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr u.le) l) (by linarith only [e,u]),
    bound.trans (sub_le_self _ z),?_⟩
  exact mul_le_mul bound e (lower_pos (by omega) b).le (by linarith only [x])
theorem Frame.fee_eq (p : Frame m r M T) :
    fee m r = rate T.card r * ((1-xParam m/((r:ℝ)-1))*(1-lowerFail m r/r)) := by
  have h := p.hm
  have t := p.hr
  have q := p.room
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have v : 0 < ((T.card-r:ℕ):ℝ) := by exact_mod_cast (show 0 < T.card-r by omega)
  have e := p.after_real
  have d : 0 < (m:ℝ)*(r-1)-1 := by linarith only [v,e]
  rw [fee,xParam,rate,show ((T.card-r:ℕ):ℝ) = (m:ℝ)*(r-1)-1 by linarith only [e]]
  field_simp
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreEnds
section
open Finset
noncomputable section
namespace Erdos1020.FixedLayer.Score.Box
open Slice
variable {k l r s m : ℕ}
theorem desc_cast {n j : ℕ} (h : j ≤ n) :
    ((n.descFactorial j : ℕ):ℝ) = ∏ i ∈ range j, ((n:ℝ)-i) := by
  rw [Nat.descFactorial_eq_prod_range]
  push_cast
  refine prod_congr rfl fun i hi => ?_
  rw [Nat.cast_sub ((mem_range.mp hi).le.trans h)]
theorem desc_pos {n j : ℕ} (h : j ≤ n) : (0:ℝ) < (n.descFactorial j : ℕ) := by
  exact_mod_cast Nat.descFactorial_pos.mpr h
theorem lower_share (hk : 2 ≤ k) (hr : 2 ≤ r) :
    lowerFail k r = ((share k r).1:ℝ)/(share k r).2 := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  have a : m ≤ m*r := Nat.le_mul_of_pos_right m (by omega)
  have b : m ≤ (m+1)*r-1 := by rw [Nat.succ_mul]; omega
  have e := inv_lower (by omega : 1 ≤ m) hr
  change _ = (((m*r).descFactorial m : ℕ):ℝ)/(((m+1)*r-1).descFactorial m : ℕ)
  have t : ∏ i ∈ range m, factor m r i =
      (((m+1)*r-1).descFactorial m : ℕ)/((m*r).descFactorial m : ℕ) := by
    rw [desc_cast a,desc_cast b,← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [factor,Nat.cast_sub (by rw [Nat.succ_mul]; omega : 1 ≤ (m+1)*r)]
    push_cast
    rfl
  rw [t] at e
  rw [← one_div_div,← e,one_div_one_div]
theorem lower_comm (hk : 2 ≤ k) (hr : 2 ≤ r) : lowerFail k r = lowerFail r k := by
  rw [lower_share hr hk,lowerFail,target_eq hk hr rfl,sub_sub_cancel,ChordCut.avoidance]
  obtain ⟨j,rfl⟩ : ∃ j, r = j+1 := ⟨r-1,by omega⟩
  have e : k*(j+1)-1-(k-1) = j*k := by rw [Nat.mul_succ,Nat.mul_comm k j]; omega
  have b : j ≤ k*(j+1)-1 := by
    have := Nat.mul_le_mul_right (j+1) hk
    omega
  rw [e]
  change _ = (((j*k).descFactorial j : ℕ):ℝ)/(((j+1)*k-1).descFactorial j : ℕ)
  rw [Nat.mul_comm (j+1) k,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  have f : (0:ℝ) < (j.factorial : ℕ) := by exact_mod_cast j.factorial_pos
  push_cast
  rw [mul_div_mul_left _ _ f.ne']
theorem lower_anti (hk : 2 ≤ k) (hr : 2 ≤ r) (h : k ≤ l) : lowerFail l r ≤ lowerFail k r := by
  induction h with
  | refl => exact le_rfl
  | step h i => exact (lower_drop (hk.trans h) hr).trans i
theorem power_limit (hk : 2 ≤ k) : 1/Weights.power (k-1) = ((limit k).1:ℝ)/(limit k).2 := by
  obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  change 1/Weights.power m = (((m^m : ℕ)):ℝ)/((m+1)^m : ℕ)
  rw [Weights.power]
  push_cast
  rw [← div_pow,← one_div_pow]
  congr 1
  field_simp
theorem limit_left (hk : 2 ≤ k) (hr : 2 ≤ r) :
    ((limit k).1:ℝ)/(limit k).2 ≤ lowerFail k r := by
  have a := lower_limit (m := k-1) (r := r) (by omega) hr
  rwa [power_limit hk,Nat.sub_add_cancel (by omega : 1 ≤ k)] at a
theorem limit_both (hk : 2 ≤ k) (hr : 2 ≤ r) :
    ((367879441:ℕ):ℝ)/(1000000000:ℕ) ≤ lowerFail k r := by
  have a := lower_limit (m := k-1) (r := r) (by omega) hr
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at a
  refine le_trans ?_ a
  have mp : (0:ℝ) < (k-1:ℕ) := by exact_mod_cast (show 0 < k-1 by omega)
  have p : Weights.power (k-1) ≤ Real.exp 1 := by
    have t := Real.add_one_le_exp (1/((k-1:ℕ):ℝ))
    have u := pow_le_pow_left₀ (by positivity) t (k-1)
    rw [← Real.exp_nat_mul,mul_one_div_cancel mp.ne',add_comm] at u
    exact u
  have pos : 0 < Weights.power (k-1) := by unfold Weights.power; positivity
  have q := p.trans (Real.exp_bound' (x := 1) (n := 14) (by norm_num) (by norm_num) (by norm_num))
  rw [le_div_iff₀ pos]
  norm_num [sum_range_succ,Nat.factorial] at q ⊢
  linarith only [q]
theorem ends_low (hk : 2 ≤ k) (hr : 2 ≤ r) (hl : l = 0 ∨ k ≤ l) (hs : s = 0 ∨ r ≤ s) :
    ((ends l s).1:ℝ)/(ends l s).2 ≤ lowerFail k r := by
  rcases hl with rfl | hl <;> rcases hs with rfl | hs
  · exact limit_both hk hr
  · obtain ⟨j,rfl⟩ : ∃ j, s = j+1 := ⟨s-1,by omega⟩
    change ((limit (j+1)).1:ℝ)/(limit (j+1)).2 ≤ _
    refine (limit_left (by omega) hk).trans ?_
    rw [← lower_comm hk (by omega)]
    exact lower_mono hk hr hs
  · obtain ⟨j,rfl⟩ : ∃ j, l = j+1 := ⟨l-1,by omega⟩
    exact (limit_left (by omega) hr).trans (lower_anti hk hr hl)
  · obtain ⟨j,rfl⟩ : ∃ j, l = j+1 := ⟨l-1,by omega⟩
    obtain ⟨i,rfl⟩ : ∃ i, s = i+1 := ⟨s-1,by omega⟩
    change ((share (j+1) (i+1)).1:ℝ)/(share (j+1) (i+1)).2 ≤ _
    rw [← lower_share (by omega) (by omega)]
    exact (lower_anti (by omega) (by omega) hl).trans (lower_mono hk hr hs)
theorem ends_high (hk : 2 ≤ k) (hr : 2 ≤ r) (hl : k ≤ l) (hs : r ≤ s) :
    lowerFail l s ≤ ((ends k r).1:ℝ)/(ends k r).2 := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  obtain ⟨i,rfl⟩ : ∃ i, r = i+1 := ⟨r-1,by omega⟩
  change _ ≤ ((share (j+1) (i+1)).1:ℝ)/(share (j+1) (i+1)).2
  rw [← lower_share hk hr]
  exact (lower_anti (by omega) (by omega) hl).trans (lower_mono hk hr hs)
theorem ends_pos (hk : k = 0 ∨ 2 ≤ k) (hr : r = 0 ∨ 2 ≤ r) : 0 < (ends k r).2 := by
  have p (k : ℕ) (hk : 2 ≤ k) : 0 < (limit k).2 := by
    change 0 < k^(k-1)
    positivity
  rcases hk with rfl | hk <;> rcases hr with rfl | hr
  · change 0 < 1000000000; norm_num
  · obtain ⟨i,rfl⟩ : ∃ i, r = i+1 := ⟨r-1,by omega⟩
    exact p _ hr
  · obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    exact p _ hk
  · obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    obtain ⟨i,rfl⟩ : ∃ i, r = i+1 := ⟨r-1,by omega⟩
    refine Nat.descFactorial_pos.mpr ?_
    change j ≤ (j+1)*(i+1)-1
    have := Nat.mul_le_mul_left (j+1) hr
    omega
theorem frac_mem {p q : ℕ × ℕ} {v : ℝ} {f : I → Bool} (hp : 0 < p.2) (hq : 0 < q.2)
    (a : (p.1:ℝ)/p.2 ≤ v) (b : v ≤ (q.1:ℝ)/q.2) (e : frac p q f = true) :
    ∃ i, I.Mem i v ∧ f i = true := by
  unfold frac at e
  rw [forceInt_eq,forceInt_eq] at e
  refine ⟨_,?_,e⟩
  have p0 : (0:ℝ) < p.2 := by exact_mod_cast hp
  have q0 : (0:ℝ) < q.2 := by exact_mod_cast hq
  have o := one_pos
  have oe : ((1152921504606846976:ℕ):ℝ) = (one:ℝ) := by norm_num [one]
  constructor
  · change (((p.1*1152921504606846976/p.2 : ℕ):ℤ):ℝ) ≤ _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right a o.le)
    rw [Int.cast_natCast,div_mul_eq_mul_div,le_div_iff₀ p0,← oe]
    exact_mod_cast Nat.div_mul_le_self _ _
  · change _ ≤ (((q.1*1152921504606846976/q.2+1 : ℕ):ℤ):ℝ)
    refine le_trans (mul_le_mul_of_nonneg_right b o.le) ?_
    rw [Int.cast_natCast,div_mul_eq_mul_div,div_le_iff₀ q0,← oe]
    have : q.1*1152921504606846976 < (q.1*1152921504606846976/q.2+1)*q.2 := by
      linarith only [Nat.lt_mul_div_succ (q.1*1152921504606846976) hq]
    exact_mod_cast this.le
theorem recip_mem {a b : ℕ} {f : I → Bool} (ha : 0 < a) (h : a ≤ m) (h' : b = 0 ∨ m ≤ b)
    (e : recip a b f = true) : ∃ i, I.Mem i (1/(m:ℝ)) ∧ f i = true := by
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  have hi : 1/(m:ℝ) ≤ ((1:ℕ):ℝ)/(a:ℕ) := by
    rw [Nat.cast_one]
    exact one_div_le_one_div_of_le a0 (by exact_mod_cast h)
  rcases h' with rfl | h'
  · refine frac_mem (p := (0,1)) (q := (1,a)) (by norm_num) ha (by simp) hi ?_
    simpa [recip,frac,floorOf,force_eq] using e
  · obtain ⟨j,rfl⟩ : ∃ j, b = j+1 := ⟨b-1,by omega⟩
    refine frac_mem (p := (1,j+1)) (q := (1,a)) (by omega) ha ?_ hi e
    have : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    dsimp only
    rw [Nat.cast_one]
    exact one_div_le_one_div_of_le this (by exact_mod_cast h')
def In (m a b : ℕ) : Prop := a ≤ m ∧ (b = 0 ∨ m ≤ b)
theorem start_sound {ρ : ℕ → ℝ} {p : Rect} {g : ℕ} {f : List I → Bool} (h2 : 2 ≤ p.m₀)
    (h3 : 3 ≤ p.r₀) (hm : In m p.m₀ p.m₁) (hr : In r p.r₀ p.r₁)
    (e0 : ρ 0 = 1/(m:ℝ)) (e1 : ρ 1 = 1/(r:ℝ)) (e2 : ρ 2 = lowerFail (m+1) r)
    (e3 : ρ 3 = lowerFail m r) (e4 : ρ 4 = lowerFail (m+1) (r-1))
    (e5 : ρ 5 = lowerFail m (r-1)) (e6 : ρ 6 = (g:ℝ)/(100:ℕ))
    (e : start p g f = true) : ∃ env, Env ρ 7 env ∧ f env = true := by
  obtain ⟨a,a',b,b'⟩ := p
  obtain ⟨m1,m2⟩ := hm
  obtain ⟨r1,r2⟩ := hr
  dsimp only at h2 h3 m1 m2 r1 r2
  have n (i : ℕ) (hi : 2 ≤ i) : next i = i+1 := by
    obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
    rfl
  have n' : next a' = 0 ∨ m+1 ≤ next a' := by
    rcases m2 with rfl | t
    · exact Or.inl rfl
    · rw [n _ (by omega)]; omega
  have q' : prev b' = 0 ∨ r-1 ≤ prev b' := by
    change b'-1 = 0 ∨ r-1 ≤ b'-1
    omega
  have low {k s l t : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) (u : l = 0 ∨ k ≤ l) (w : t = 0 ∨ s ≤ t) :=
    And.intro (ends_pos (k := l) (r := t) (by omega) (by omega)) (ends_low hk hs u w)
  unfold start at e
  dsimp only at e
  rw [n a h2] at e
  change recip a a' (fun x => recip b b' fun y => _) = true at e
  obtain ⟨x,hx,e⟩ := recip_mem (by omega) m1 m2 e
  obtain ⟨y,hy,e⟩ := recip_mem (by omega) r1 r2 e
  have c := low (by omega : 2 ≤ m+1) (by omega : 2 ≤ r) n' r2
  obtain ⟨E,hE,e⟩ := frac_mem c.1 (ends_pos (by omega) (by omega)) c.2
    (ends_high (by omega) (by omega) (by omega : a+1 ≤ m+1) r1) e
  have c := low (by omega : 2 ≤ m) (by omega : 2 ≤ r) m2 r2
  obtain ⟨F,hF,e⟩ := frac_mem c.1 (ends_pos (by omega) (by omega)) c.2
    (ends_high (by omega) (by omega) m1 r1) e
  have c := low (by omega : 2 ≤ m+1) (by omega : 2 ≤ r-1) n' q'
  obtain ⟨φ,hφ,e⟩ := frac_mem c.1 (ends_pos (by omega) (Or.inr (by change 2 ≤ b-1; omega))) c.2
    (ends_high (by omega) (by change 2 ≤ b-1; omega) (by omega : a+1 ≤ m+1)
      (by change b-1 ≤ r-1; omega)) e
  have c := low (by omega : 2 ≤ m) (by omega : 2 ≤ r-1) m2 q'
  obtain ⟨ψ,hψ,e⟩ := frac_mem c.1 (ends_pos (by omega) (Or.inr (by change 2 ≤ b-1; omega))) c.2
    (ends_high (by omega) (by change 2 ≤ b-1; omega) m1 (by change b-1 ≤ r-1; omega)) e
  have hundred : 0 < ((g,100) : ℕ × ℕ).2 := Nat.succ_pos 99
  have gap : (((g,100) : ℕ × ℕ).1:ℝ)/((g,100) : ℕ × ℕ).2 = (g:ℝ)/(100:ℕ) := rfl
  obtain ⟨g',hg,e⟩ := frac_mem (p := (g,100)) (q := (g,100)) hundred hundred gap.le gap.ge e
  refine ⟨_,?_,e⟩
  rw [← e0] at hx
  rw [← e1] at hy
  rw [← e2] at hE
  rw [← e3] at hF
  rw [← e4] at hφ
  rw [← e5] at hψ
  rw [← e6] at hg
  exact env_cons (env_cons (env_cons (env_cons (env_cons (env_cons (env_cons (env_nil ρ)
    hx) hy) hE) hF) hφ) hψ) hg
structure Values (ρ : ℕ → ℝ) (m r g : ℕ) : Prop where
  x : ρ 0 = 1/(m:ℝ)
  y : ρ 1 = 1/(r:ℝ)
  E : ρ 2 = lowerFail (m+1) r
  F : ρ 3 = lowerFail m r
  φ : ρ 4 = lowerFail (m+1) (r-1)
  ψ : ρ 5 = lowerFail m (r-1)
  g : ρ 6 = (g:ℝ)/(100:ℕ)
theorem check_sound {ρ : ℕ → ℝ} {g : ℕ} {prog : List Step} {goals : List T}
    (v : Values ρ m r g) (ok : Valid ρ 7 prog) : ∀ (t : Tree) (p : Rect), 2 ≤ p.m₀ → 3 ≤ p.r₀ →
    In m p.m₀ p.m₁ → In r p.r₀ p.r₁ → check prog goals g t p = true →
      ∀ u ∈ goals, 0 < u.real ρ
  | .leaf, p, h2, h3, hm, hr, e => by
    obtain ⟨env,h,e⟩ := start_sound h2 h3 hm hr v.x v.y v.E v.F v.φ v.ψ v.g e
    exact run_sound _ _ _ h ok e
  | .m k a b, ⟨m₀,m₁,r₀,r₁⟩, h2, h3, hm, hr, e => by
    obtain ⟨l,e⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨ea,eb⟩ := Bool.and_eq_true_iff.mp e
    have l := Nat.le_of_ble_eq_true l
    dsimp only at h2 h3 hm hr
    by_cases c : m ≤ k
    · exact check_sound v ok a ⟨m₀,k,r₀,r₁⟩ h2 h3 ⟨hm.1,Or.inr c⟩ hr ea
    · exact check_sound v ok b ⟨Nat.succ k,m₁,r₀,r₁⟩ (h2.trans (l.trans k.le_succ)) h3
        ⟨not_le.mp c,hm.2⟩ hr eb
  | .r k a b, ⟨m₀,m₁,r₀,r₁⟩, h2, h3, hm, hr, e => by
    obtain ⟨l,e⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨ea,eb⟩ := Bool.and_eq_true_iff.mp e
    have l := Nat.le_of_ble_eq_true l
    dsimp only at h2 h3 hm hr
    by_cases c : r ≤ k
    · exact check_sound v ok a ⟨m₀,m₁,r₀,k⟩ h2 h3 hm ⟨hr.1,Or.inr c⟩ ea
    · exact check_sound v ok b ⟨m₀,m₁,Nat.succ k,r₁⟩ h2 (h3.trans (l.trans k.le_succ)) hm
        ⟨not_le.mp c,hr.2⟩ eb
end Erdos1020.FixedLayer.Score.Box
end
end

-- Erdos1020General.FixedLayerScoreMass
section
open Finset EMC EMC.Spec Erdos1020.K5M2
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n m r p : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}
def gain (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  blend r G H (1-lowerFail (m+1) r) (lowerFail (m+1) r)
def mass (m r : ℕ) (G : Family n) (H : Row n → ℝ) (T : Row n) :=
  avg (layer r T) (gain m r G H)
def charge (k r p : ℕ) (M : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  Score k r (loss r p M (ind G) X) (loss (r-1) p M H X)
def deficit (m r p : ℕ) (M : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  charge m r p M G H X / lowWeight m r
theorem gain_mean (ht : r ≤ T.card) (m : ℕ) (G : Family n) (H : Row n → ℝ) :
    mass m r G H T = (1-lowerFail (m+1) r)*avg (layer r T) (ind G) +
      lowerFail (m+1) r*avg (layer (r-1) T) H := by
  unfold mass gain blend nested
  rw [avg_add,avg_mul_left,avg_mul_left,avg_inc_marginal ht (Nat.sub_le r 1)]
theorem in_space (h : X ∈ layer r T) : X ∈ space r (Fin n) :=
  mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩
theorem Frame.gain_range (p : Frame m r M T) (o : Pair (m+1) r G H)
    (hx : X ∈ layer r T) :
    0 ≤ gain m r G H X ∧ gain m r G H X ≤ ind G X := by
  have r0 := p.hr
  have m0 := p.hm
  have a := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have b := lower_lt (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have h := o.lift (by omega) (in_space hx)
  unfold gain blend
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr b.le) (ind_range G X).1)
    (mul_nonneg a.le h.1),by linarith only [mul_le_mul_of_nonneg_left h.2 a.le]⟩
theorem Frame.mass_pos (p : Frame m r M T) (o : Pair (m+1) r G H)
    (hit : ∃ X ∈ G, X ⊆ T) : 0 < mass m r G H T := by
  obtain ⟨X,hx,sub⟩ := hit
  have a : X ∈ layer r T := mem_powersetCard.mpr ⟨sub,o.uniform _ hx⟩
  have r0 := p.hr
  have m0 := p.hm
  have b := lower_lt (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have z := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  refine div_pos (sum_pos' (fun Y hy => (p.gain_range o hy).1) ⟨X,a,?_⟩)
    (by exact_mod_cast card_pos.mpr (show (layer r T).Nonempty from ⟨X,a⟩))
  unfold gain blend
  simp only [ind,hx,↓reduceIte,mul_one]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr b) (mul_nonneg z.le (o.lift (by omega) (in_space a)).1)
theorem Frame.balance (p : Frame m r M T) (o : Balanced (m+1) r G H) :
    charge (m+1) r T.card M G H T = lowWeight (m+1) r*mass m r G H T := by
  have a := p.room
  have hm := p.hm
  have hr := p.hr
  have b := o.balance
  unfold Score mean space at b
  rw [charge,Score,loss_eq p.order.disjoint (by omega : r ≤ T.card),
    loss_eq p.order.disjoint (by omega : r-1 ≤ T.card),p.old.1,p.old.2,p.all,
    gain_mean (by omega : r ≤ T.card)]
  have t := weight_identity (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  linarith only [t,congrArg (· * avg (layer r T) (ind G)) t,b]
theorem Frame.mean_deficit (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (q : ℕ) :
    avg (layer r T) (deficit m r q M G H) = deficit m r q M G H T := by
  have h := p.room
  unfold deficit charge Score loss
  simp only [div_eq_mul_inv,avg_mul_right,avg_add,avg_mul_left]
  rw [hits_marginal le_rfl (by omega : r ≤ T.card),
    hits_marginal (Nat.sub_le r 1) (by omega : r ≤ T.card)]
def price (m r : ℕ) := upWeight m r / lowWeight m r
theorem price_pos (hm : 2 ≤ m) (hr : 2 ≤ r) : 0 < price m r :=
  div_pos (up_pos hm hr) (low_pos hm hr)
theorem normalized (hm : 2 ≤ m) (hr : 2 ≤ r) :
    deficit m r p M G H T = price m r*loss r p M (ind G) T + loss (r-1) p M H T := by
  rw [deficit,charge,Score,add_div,mul_div_cancel_left₀ _ (low_pos hm hr).ne',
    price,div_mul_eq_mul_div]
theorem price_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    price m r * Slice.failure m r = 1-lowerFail m r := by
  rw [price,div_mul_eq_mul_div,weight_identity hm hr,mul_div_cancel_left₀ _ (low_pos hm hr).ne']
theorem compare_cost (hm : 2 ≤ m) (hr : 3 ≤ r) :
    price m r * (1-dOff m r) ≤ adj m r*price (m+1) r*(1-Slice.failure (m+1) r) := by
  have b : 2 ≤ m := by omega
  have s : 2 ≤ r := by omega
  have k : 2 ≤ m+1 := by omega
  have ef := lower_drop b s
  have ff := lower_lt b s
  have e := lower_pos k s
  have t := (x_pos b).le
  have z : 0 ≤ 1-eOff m r := by
    unfold eOff
    exact sub_nonneg.mpr ((mul_le_of_le_one_left (lower_pos b s).le
      (sub_le_self _ t)).trans ff.le)
  have f : lowerFail (m+1) r*(1-lowerFail m r)*(1-dOff m r) ≤
      lowerFail m r*(1-eOff m r)*(1-Slice.failure (m+1) r) := by
    have q := mul_nonneg (sub_nonneg.mpr ef) z
    unfold dOff eOff at *
    rw [fail_eq k s]
    linarith only [q,mul_nonneg (mul_nonneg (mul_nonneg e.le t)
      (show 0 ≤ 1/(r:ℝ) by positivity)) (sq_nonneg (lowerFail m r))]
  have e1 := price_eq b s
  have e2 := price_eq k s
  have t1 := adj_eq b s
  apply le_of_mul_le_mul_right _ (mul_pos (failure_pos b s) (failure_pos k s))
  calc
    _ = (1-lowerFail m r)*(1-dOff m r)*Slice.failure (m+1) r := by
      rw [← e1]; ring
    _ ≤ (1-eOff m r)*(1-Slice.failure (m+1) r)*Slice.failure m r := by
      rw [fail_eq k s,fail_eq b s] at *
      linarith only [mul_le_mul_of_nonneg_left f
        (show 0 ≤ 1-1/(r:ℝ) by linarith only [denom hr])]
    _ = _ := by rw [← t1,← e2]; ring
theorem Frame.deficit_bound (p : Frame m r M T) (o : Balanced (m+1) r G H) :
    deficit m r (T.card-r) M G H T ≤ adj m r * mass m r G H T := by
  have hr := p.hr
  have hm := p.hm
  have h := p.room
  have b : 2 ≤ m := by omega
  have s : 2 ≤ r := by omega
  have k : 2 ≤ m+1 := by omega
  have g : loss r (T.card-r) M (ind G) T * (1-avoid r M.card T.card) ≤
      loss r T.card M (ind G) T * (1-avoid r M.card (T.card-r)) :=
    shift_loss p.order (decreasing_ind o.shifted) (by omega) (by omega)
  have l : loss (r-1) (T.card-r) M H T * (1-avoid (r-1) M.card T.card) ≤
      loss (r-1) T.card M H T * (1-avoid (r-1) M.card (T.card-r)) :=
    shift_loss p.order o.dec (by omega) (by omega)
  rw [p.old.1,p.fresh.1,← dOff] at g
  rw [p.old.2,p.fresh.2,← eOff,← adj_eq b s] at l
  have e : deficit (m+1) r T.card M G H T = mass m r G H T := by
    rw [deficit,p.balance o,mul_div_cancel_left₀ _ (low_pos k s).ne']
  rw [← e,normalized b s,normalized k s,mul_add]
  apply add_le_add
  · have a : 0 < 1-Slice.failure (m+1) r := by
      have u := lower_lt k s
      have f := lower_pos k s
      rw [fail_eq k s]
      exact sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_left f.le
        (sub_le_self _ (by positivity))) u)
    apply le_of_mul_le_mul_right _ a
    linarith only [mul_le_mul_of_nonneg_left g (price_pos b s).le,
      mul_le_mul_of_nonneg_right (compare_cost hm hr) (loss_nn (ind_range G) M T r T.card)]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (lower_lt k s))
  linarith only [l]
theorem K_gain (h : r ≤ (T \ X).card) (m : ℕ) (G : Family n) (H : Row n → ℝ) :
    K r T (gain m r G H) X =
      (1-lowerFail (m+1) r)*K r T (ind G) X + lowerFail (m+1) r*K (r-1) T H X := by
  unfold K
  exact gain_mean h m G H
theorem K_deficit (m r q : ℕ) (M T X : Row n) (G : Family n) (H : Row n → ℝ) :
    K r T (deficit m r q M G H) X =
      Score m r (K r T (loss r q M (ind G)) X) (K r T (loss (r-1) q M H) X) /
        lowWeight m r := by
  unfold K deficit charge Score
  simp only [div_eq_mul_inv,avg_mul_right,avg_add,avg_mul_left]
theorem Frame.local_test (p : Frame m r M T) (o : Pair (m+1) r G H)
    (ls : LSStatement m r) (hx : X ∈ layer r T) (pos : 0 < gain m r G H X) :
    fee m r + keep m r*K r T (gain m r G H) X ≤
      K r T (deficit m r (T.card-r) M G H) X := by
  have hr := p.hr
  have hm := p.hm
  have h := p.room
  have b : 2 ≤ m := by omega
  have s : 2 ≤ r := by omega
  have v := low_pos b s
  have selected : X ∈ G := by
    have e := pos.trans_le (p.gain_range o hx).2
    by_contra miss
    simp [ind,miss] at e
  have score := (o.off_upper b s p.ground ls selected).1
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have size : r ≤ (T \ X).card := by rw [card_sdiff_of_subset sub,sz]; omega
  have size' : r ≤ Xᶜ.card := by
    rw [card_compl,Fintype.card_fin,sz]
    have room := (off_size b s p.ground).2.2
    omega
  rw [K_test size',Score] at score
  have u := (avg_range (S := layer (r-1) (T \ X)) (fun Y _ => o.range Y)).1
  change 0 ≤ K (r-1) T H X at u
  have cost := mul_le_mul_of_nonneg_right (keep_range hm hr).2.2 u
  rw [K_deficit,le_div_iff₀ v,Score,K_gain size,
    off_loss p.order.disjoint hx le_rfl h,
    off_loss p.order.disjoint hx (Nat.sub_le r 1) h,p.all,p.fresh.1,p.fresh.2,
    ← dOff,← eOff]
  linarith only [score,weight_sum m r,budget_eq b hr,
    mul_le_mul_of_nonneg_left cost v.le,congrArg (· * K r T (ind G) X) (keep_eq b hr)]
end Erdos1020.FixedLayer.Score
end
end

-- Erdos1020General.FixedLayerScoreMap
section
open Finset EMC EMC.Spec Erdos1020.K5M2
noncomputable section
namespace Erdos1020.FixedLayer.Score
open Slice
variable {n m q k r s : ℕ} {M T Y : Row n} {e : Fin q ↪ Fin n}
  {G : Family n} {H f : Row n → ℝ} {i : Fin n}
def atLabel (i : Fin n) (X : Row n) : ℝ := if i ∈ X then 1 else 0
def site (r : ℕ) (f : Row n → ℝ) (i : Fin n) := ip r f (atLabel i)
def extensions (n r : ℕ) := (n:ℝ)-r+1
theorem atLabel_lin (i : Fin n) : atLabel i = lin (fun j => if j=i then 1 else 0) := by
  ext X
  simp [lin,atLabel]
theorem extensions_pos (hn : r ≤ n) : 0 < extensions n r := by
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (by exact_mod_cast hn)) zero_lt_one
theorem site_range (p : Probability r f) (hn : r ≤ n) (i : Fin n) :
    0 ≤ site r f i ∧ site r f i ≤ (r:ℝ)/n := by
  have t := avg_coord (show r ≤ Fintype.card (Fin n) by simpa) i
  rw [Fintype.card_fin] at t
  refine ⟨div_nonneg (sum_nonneg fun X hx => mul_nonneg (p X hx).1 ?_) (Nat.cast_nonneg _),?_⟩
  · unfold atLabel
    split <;> norm_num
  rw [← t]
  refine avg_mono fun X hx => ?_
  unfold atLabel
  split
  · simpa using (p X hx).2
  simp
theorem site_eq (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) (i : Fin n) :
    site r f i = (r:ℝ)/n * mean r f + kap n r * coeff r f i := by
  simpa only [site,ip,dot,space,atLabel,mean,Fintype.card_fin] using
    avg_mul_coord hr (show r < Fintype.card (Fin n) by simpa) f i
theorem extend_label (hr : 1 ≤ r) (hn : r ≤ n) (hY : Y.card = r-1) (i : Fin n) :
    extend Y (atLabel i) = atLabel i Y + (1-atLabel i Y)/extensions n r := by
  have h : 1 ≤ Yᶜ.card := by rw [card_compl,Fintype.card_fin,hY]; omega
  have t : (Yᶜ.card:ℝ) = extensions n r := by
    rw [card_compl,Fintype.card_fin,hY,Nat.cast_sub (show r-1 ≤ n by omega),
      Nat.cast_sub hr,Nat.cast_one,extensions]
    ring
  have e : atLabel i Yᶜ = 1-atLabel i Y := by by_cases a : i ∈ Y <;> simp [atLabel,a]
  rw [atLabel_lin,extend_lin h,t,← atLabel_lin,e]
theorem site_lift (hr : 1 ≤ r) (hn : r ≤ n) (H : Row n → ℝ) (i : Fin n) :
    site r (nested (r-1) H) i = site (r-1) H i +
      (mean (r-1) H - site (r-1) H i)/extensions n r := by
  unfold site
  rw [adj_extend hr hn]
  unfold ip dot mean
  rw [← avg_sub,div_eq_mul_inv,← avg_mul_right,← avg_add]
  refine avg_congr fun Y hy => ?_
  dsimp only
  rw [extend_label hr hn (mem_powersetCard.mp hy).2]
  ring
def siteMean (r : ℕ) (f : Row n → ℝ) (i : Fin n) :=
  site r f i / ((r:ℝ)/n)
theorem siteMean_range (p : Probability r f) (hr : 1 ≤ r) (hn : r ≤ n) (i : Fin n) :
    0 ≤ siteMean r f i ∧ siteMean r f i ≤ 1 := by
  have a : 0 < n := by omega
  have h := site_range p hn i
  exact ⟨div_nonneg h.1 (by positivity), (div_le_iff₀ (by positivity)).mpr (by simpa using h.2)⟩
def pull (e : Fin q ↪ Fin n) (f : Row n → ℝ) (X : Row q) := f (X.map e)
def link (r : ℕ) (f : Row n → ℝ) (T : Row n) (i : Fin n) :=
  avg (layer (r-1) (T.erase i)) (fun A => f (insert i A))
theorem image_mem (im : univ.map e = T) (i : Fin q) : e i ∈ T := by
  rw [← im]
  exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
theorem image_row (im : univ.map e = T) {X : Row q} (h : X ∈ space r (Fin q)) :
    X.map e ∈ layer r T := by
  rw [← im,layer,mem_powersetCard,map_subset_map,card_map]
  exact mem_powersetCard.mp h
theorem mean_pull (im : univ.map e = T) (r : ℕ) (f : Row n → ℝ) :
    mean r (pull e f) = avg (layer r T) f := by
  rw [← im,K5M2.avg_layer_map]
  rfl
theorem nested_pull (e : Fin q ↪ Fin n) (r : ℕ) (f : Row n → ℝ) :
    pull e (nested r f) = nested r (pull e f) := by
  ext X
  exact K5M2.avg_layer_map X e r f
theorem K_pull (im : univ.map e = T) (r : ℕ) (f : Row n → ℝ) (X : Row q) :
    K r univ (pull e f) X = K r T f (X.map e) := by
  rw [← im,K,K,← Finset.map_sdiff,K5M2.avg_layer_map]
  rfl
theorem link_pull (im : univ.map e = T) (r : ℕ) (f : Row n → ℝ) (i : Fin q) :
    link r (pull e f) univ i = link r f T (e i) := by
  rw [← im,link,link,← map_erase,K5M2.avg_layer_map]
  simp only [pull,map_insert]
theorem condition {i : Fin n} (hi : i ∈ T) (hr : 1 ≤ r) (f : Row n → ℝ) :
    avg (layer r T) f = ((r:ℝ)/T.card)*link r f T i +
      (1-(r:ℝ)/T.card)*avg (layer r (T.erase i)) f := by
  have a := avg_insert (T.erase i) i (notMem_erase i T) r hr f
  have g : ((T.erase i).card:ℝ)+1 = T.card := by
    exact_mod_cast card_erase_add_one hi
  rw [insert_erase hi,g] at a
  exact a
theorem siteMean_link (hr : 1 ≤ r) (f : Row n → ℝ) (i : Fin n) :
    siteMean r f i = link r f univ i := by
  have nz : 0 < n := i.pos
  have pos : 0 < (r:ℝ)/n := by positivity
  have t := condition (mem_univ i) hr (fun X => f X * atLabel i X)
  have empty : avg (layer r (univ.erase i)) (fun X => f X * atLabel i X) = 0 := by
    rw [avg,sum_eq_zero,zero_div]
    intro X hx
    have miss : i ∉ X := fun h => notMem_erase i univ ((mem_powersetCard.mp hx).1 h)
    simp [atLabel,miss]
  rw [empty,mul_zero,add_zero,card_univ,Fintype.card_fin] at t
  rw [siteMean,site,ip,EMC.Spec.dot,space,t,mul_div_cancel_left₀ _ pos.ne']
  simp [link,atLabel]
theorem Frame.lower_mean (p : Frame m r M T) (o : Pair (m+1) r G H) :
    avg (layer (r-1) T) H ≤ avg (layer r T) (ind G) := by
  have h := p.room
  have hr := p.hr
  rw [← avg_inc_marginal (show r ≤ T.card by omega) (Nat.sub_le r 1)]
  exact avg_mono fun X hx => (o.lift (by omega) (in_space hx)).2
def single (s : ℕ) (M : Row n) (f : Row n → ℝ) :=
  block s 1 M (fun X => 1-f X)
theorem Frame.singletons (p : Frame m r M T) (o : Balanced (m+1) r G H) :
    price (m+1) r*lowerFail (m+1) r*single r M (ind G) T +
      retention m r*lowerFail (m+1) r*single (r-1) M H T ≤ mass m r G H T := by
  have a := p.hm
  have t := p.hr
  have g : 1 ≤ M.card := by rw [p.size]; omega
  have v : 2 ≤ m+1 := by omega
  have b : 2 ≤ r := by omega
  have l := singleton_cost (ind_range G) g (by omega : 1 ≤ r) T
  have u := singleton_cost o.range g (by omega : 1 ≤ r-1) T
  rw [p.singles.1] at l
  rw [p.singles.2] at u
  have z : deficit (m+1) r T.card M G H T = mass m r G H T := by
    rw [deficit,p.balance o,mul_div_cancel_left₀ _ (low_pos v b).ne']
  rw [normalized v b] at z
  rw [mul_assoc,← z]
  exact add_le_add (mul_le_mul_of_nonneg_left l (price_pos v b).le) u
theorem single_omit (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (hi : i ∈ T)
    (hs : 2 ≤ s) (M : Row n) :
    (1-((s-1:ℕ):ℝ)/T.card)*single s M f (T.erase i) ≤ single s M f T := by
  unfold single block
  rw [← avg_mul_left]
  refine avg_mono fun J _ => ?_
  dsimp only
  rw [condition hi (by omega : 1 ≤ s-1) (fun Y => 1-f (J ∪ Y))]
  refine le_add_of_nonneg_left (mul_nonneg (by positivity) ?_)
  exact (avg_range fun Y _ => ⟨sub_nonneg.mpr (h _).2,sub_le_self _ (h _).1⟩).1
theorem Frame.omission (p : Frame m r M T) :
    (1+xParam m)*(1-((r-1:ℕ):ℝ)/T.card) = 1 ∧
    (1+xParam m)*retention m r*(1-((r-1-1:ℕ):ℝ)/T.card) = 1 := by
  have h := p.hm
  have t := p.hr
  have mp : 0 < (m:ℝ) := by positivity
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [xParam,retention,p.pop,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (show 1 ≤ r-1 by omega),Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  constructor <;> field_simp <;> ring
theorem Frame.omit_price (p : Frame m r M T) (o : Balanced (m+1) r G H) (hi : i ∈ T) :
    price (m+1) r*lowerFail (m+1) r*single r M (ind G) (T.erase i) +
      lowerFail (m+1) r*single (r-1) M H (T.erase i) ≤ (1+xParam m)*mass m r G H T := by
  have hm := p.hm
  have hr := p.hr
  have a := single_omit (ind_range G) hi (by omega : 2 ≤ r) M
  have b := single_omit o.range hi (by omega : 2 ≤ r-1) M
  have x := x_pos (by omega : 2 ≤ m)
  have z := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have c := price_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have u : 0 ≤ retention m r := by unfold retention; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.singletons o) (by positivity))
  rw [mul_add]
  apply add_le_add
  · have l := mul_le_mul_of_nonneg_left a
      (show 0 ≤ (1+xParam m)*(price (m+1) r*lowerFail (m+1) r) by positivity)
    linarith only [l,congrArg (· * (price (m+1) r*lowerFail (m+1) r*single r M (ind G)
      (T.erase i))) p.omission.1]
  have l := mul_le_mul_of_nonneg_left b
    (show 0 ≤ (1+xParam m)*(retention m r*lowerFail (m+1) r) by positivity)
  linarith only [l,congrArg (· * (lowerFail (m+1) r*single (r-1) M H (T.erase i))) p.omission.2]
def dropRate (m r : ℕ) := (1+xParam m)/r
theorem siteMean_nested (hr : 2 ≤ r) (hn : r ≤ n) (H : Row n → ℝ) (i : Fin n) :
    let a := (n:ℝ)/(r*extensions n r)
    siteMean r (nested (r-1) H) i =
      (1-a)*siteMean (r-1) H i + a*mean (r-1) H := by
  have v := extensions_pos hn
  have h : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have g : 0 < n := by omega
  dsimp only [siteMean]
  rw [site_lift (by omega) hn,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  field_simp
  unfold extensions
  ring
theorem Frame.drop_rate (p : Frame m r M T) :
    (T.card:ℝ)/(r*extensions T.card r) = dropRate m r := by
  have hm := p.hm
  have hr := p.hr
  have u := p.room
  have e := p.after_real
  rw [Nat.cast_sub (by omega : r ≤ T.card)] at e
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [extensions,e,p.pop,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,dropRate,xParam]
  field_simp
theorem Frame.link_nested (p : Frame m r M T) (hi : i ∈ T) (H : Row n → ℝ) :
    link r (nested (r-1) H) T i =
      (1-dropRate m r)*link (r-1) H T i + dropRate m r*avg (layer (r-1) T) H := by
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have im : univ.map e = T := map_orderEmbOfFin_univ _ _
  obtain ⟨j,_,rfl⟩ := mem_map.mp (show i ∈ univ.map e from im.symm ▸ hi)
  have hr := p.hr
  have g := p.room
  have a := siteMean_nested (by omega : 2 ≤ r) (by omega : r ≤ T.card) (pull e H) j
  dsimp only at a
  rw [siteMean_link (by omega),siteMean_link (by omega),← nested_pull,
    link_pull im,link_pull im,mean_pull im,p.drop_rate] at a
  exact a
theorem Frame.link_gain (p : Frame m r M T) (hi : i ∈ T) (G : Family n) (H : Row n → ℝ) :
    link r (gain m r G H) T i =
      (1-lowerFail (m+1) r)*link r (ind G) T i +
      lowerFail (m+1) r*((1-dropRate m r)*link (r-1) H T i +
        dropRate m r*avg (layer (r-1) T) H) := by
  rw [← p.link_nested hi H]
  unfold gain blend link
  rw [avg_add,avg_mul_left,avg_mul_left]
theorem Frame.mass_floor (p : Frame m r M T) (o : Pair (m+1) r G H) :
    avg (layer (r-1) T) H ≤ mass m r G H T := by
  have a := p.hm
  have b := p.hr
  have u := p.room
  have e := lower_lt (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  rw [gain_mean (by omega)]
  linarith only [mul_le_mul_of_nonneg_left (p.lower_mean o) (sub_nonneg.mpr e.le)]
theorem Frame.relax_link (p : Frame m r M T) (o : Pair (m+1) r G H) (hi : i ∈ T) :
    link r (gain m r G H) T i ≤
      (1-lowerFail (m+1) r)*link r (ind G) T i +
      lowerFail (m+1) r*link (r-1) H T i +
      lowerFail (m+1) r*dropRate m r*mass m r G H T := by
  have a := p.hm
  have b := p.hr
  have e := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have x := x_pos (by omega : 2 ≤ m)
  have g : 0 ≤ link (r-1) H T i := (avg_range fun Y _ => o.range _).1
  have z : 0 ≤ lowerFail (m+1) r*dropRate m r := by unfold dropRate; positivity
  rw [p.link_gain hi]
  linarith only [mul_le_mul_of_nonneg_left (p.mass_floor o) z,mul_nonneg z g]
end Erdos1020.FixedLayer.Score
end
end

