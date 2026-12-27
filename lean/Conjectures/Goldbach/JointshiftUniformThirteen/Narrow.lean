import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Complement

/-!
SPDX-License-Identifier: Apache-2.0
This tightens the mesh and the volume error of the window switch for arbitrary
fixed interior intervals. Adapted from Goldbach-Proofs contributors,
SynthTwf5over8CompressedWindowParityReduction/Rectangle.lean and
Complement.lean at ca30c38203, including the refinements of
PortWangRefinedExcludedSemiprimeUpper/BrickAuxTile* by @gfhdhytghd.
-/

noncomputable section
namespace J13.Panes

open Finset Filter Goldbach.Dyadic2k.HighModulus
open EXBrick (Brick val brPrice segment)
open BB.Blocks (Site)
open Wang2.Pack (Weight save)
open Compressed.Switch Compressed.Switch.Micro
open scoped Classical Topology

variable {k L r H n : ℕ} {δ : ℝ}

lemma fine_widths (r : ℕ) :
    ∃ (δ : ℝ) (n : ℕ), 0 < δ ∧ δ < 1/2 ∧ 0 < n ∧
      2 ≤ 1 + (n:ℝ)*δ ∧ (1+2*δ)^r ≤ 1.000000000005 := by
  have ht : Tendsto (fun x : ℝ => (1+2*x)^r) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    simpa using ((show Continuous (fun x : ℝ => (1+2*x)^r) by fun_prop).continuousWithinAt
      (x:=0) (s:=Set.Ioi (0:ℝ))).tendsto
  have h₁ : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have h₂ : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1/2 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,hδ',hr⟩ := (h₁.and (h₂.and
    (ht.eventually (eventually_le_nhds (by norm_num : (1:ℝ)<1.000000000005))))).exists
  change 0 < δ at hδ
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  exact ⟨δ,n,hδ,hδ', Nat.cast_pos.mp (lt_trans (by positivity) hn),
    by linarith [(div_lt_iff₀ hδ).mp hn],hr⟩

structure Slice (H : ℕ) (b : Brick r) : Prop where
  ge : ∀ j, (H:ℝ)^(0.00002:ℝ) ≤ b.lo j
  ord : ∀ j, b.lo j ≤ b.hi j
  twice : ∀ j, b.hi j ≤ 2*b.lo j
  le : ∀ j, b.hi j ≤ H
  med : Medium H b
  ratio : (val b.hi : ℝ) ≤ 1.000000000005 * (val b.lo:ℝ)

lemma fine_cells (hd : 0 < δ) (hd' : δ < 1/2) (hn : 0 < n)
    (hscale : 2 ≤ 1 + (n:ℝ) * δ) (hp : (1+2*δ)^r ≤ 1.000000000005) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ∀ S : Fin r → Finset ℕ, Box L S → ∀ t : Fin r → ℕ,
      ((tile n S t).points L).Nonempty → Slice (2^k) (tile n S t) := by
  have hlarge : ∀ᶠ L : ℕ in atTop, 4+2/δ ≤ (L:ℝ)^(0.00002:ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00002)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  filter_upwards [WangSieve.eventually_on_block hlarge, BB.Blocks.logs.eventually_ge_atTop 1]
    with k hk hlog L s S hs t hne
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast s.pos
  have hr := hk L s.low
  have h4 : 4 ≤ (L:ℝ)^(0.00002:ℝ) := by linarith [show 0 < 2/δ by positivity]
  have hH : 0 < ((2^k:ℕ):ℝ) := by positivity
  obtain ⟨q,hq⟩ := hne
  let T (j : Fin r) := row n (S j) (t j)
  have he (j : Fin r) : (T j).Nonempty :=
    ⟨q j,(mem_segment_row (hs.sides j)).mp (Fintype.mem_piFinset.mp hq j)⟩
  let a (j : Fin r) := (T j).min' (he j)
  let b (j : Fin r) := (T j).max' (he j)
  have ha (j : Fin r) : a j ∈ S j ∧ slot n (a j) = t j :=
    mem_filter.mp ((T j).min'_mem (he j))
  have hb (j : Fin r) : b j ∈ S j ∧ slot n (b j) = t j :=
    mem_filter.mp ((T j).max'_mem (he j))
  have ha' (j : Fin r) := (hs.sides j).mem _ (ha j).1
  have hb' (j : Fin r) := (hs.sides j).mem _ (hb j).1
  have hlo (j : Fin r) : (tile n S t).lo j = a j - 1 :=
    dite_eq_left (he j)
  have hhi (j : Fin r) : (tile n S t).hi j = b j :=
    dite_eq_left (he j)
  have hh (j : Fin r) :
      ((tile n S t).hi j:ℝ) ≤ (1+2*δ) * ((tile n S t).lo j:ℝ) := by
    have hraw := log_ratio hd (ha' j).1.pos hn hscale ((hb j).2.trans (ha j).2.symm)
    have haL : 4+2/δ ≤ (a j:ℝ) :=
      hr.trans ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num :
       (0.00002:ℝ) ≤ 0.00004)).trans (ha' j).2.2.1)
    have hpay := (div_le_iff₀ hd).mp (by linarith only [haL] : 2/δ ≤ (a j:ℝ)-4)
    rw [hhi,hlo,Nat.cast_sub (ha' j).1.pos,Nat.cast_one]
    linarith only [hraw,hpay,hd]
  refine ⟨fun j => ?_,fun j => ?_,fun j => ?_,fun j => ?_,?_,?_⟩
  · rw [hlo]
    apply lower s h4 (by norm_num) (by norm_num)
    rw [show (0.00002:ℝ)+0.00002 = 0.00004 by norm_num]
    exact (ha' j).2.2.1
  · rw [hlo,hhi]
    exact (Nat.sub_le _ _).trans (min'_le (T j) _ ((T j).max'_mem (he j)))
  · have hu := (hh j).trans (mul_le_mul_of_nonneg_right (by linarith : 1+2*δ ≤ 2)
      (Nat.cast_nonneg _))
    exact_mod_cast hu
  · rw [hhi]
    exact (hb' j).2.2.2.trans s.high
  · obtain ⟨j,hj⟩ := hs.mid
    obtain ⟨h₁,h₂⟩ := hj _ (ha j).1
    have h₃ := lower (a:=a j) (x:=0.08) s h4 (by norm_num) (by norm_num)
      ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.08:ℝ)+0.00002 ≤ 0.0801)).trans h₁)
    have h₄ : (((a j)-1:ℕ):ℝ) ≤ ((2^k:ℕ):ℝ)^(0.33334:ℝ) := by
      refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (h₂.trans ?_)
      exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (0.24:ℝ)≤0.33334)).trans
        (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr s.high) (by norm_num))
    have hlog' : 0 < Real.log ((2^k:ℕ):ℝ) := zero_lt_one.trans_le hlog
    refine ⟨j,?_⟩
    rw [hlo]
    constructor
    · apply (le_div_iff₀ hlog').mpr
      have h := Real.log_le_log (Real.rpow_pos_of_pos hH _) h₃
      rwa [Real.log_rpow hH] at h
    · apply (div_le_iff₀ hlog').mpr
      have h := Real.log_le_log ((Real.rpow_pos_of_pos hH _).trans_le h₃) h₄
      rwa [Real.log_rpow hH] at h
  · unfold EXBrick.val
    rw [Nat.cast_prod,Nat.cast_prod]
    have hh' := prod_le_prod₀ (s:=univ) (fun j _ => Nat.cast_nonneg (α:=ℝ) ((tile n S t).hi j))
      (fun j _ => hh j)
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right hp (by positivity))

def Strip (A B a b C : ℝ) : Prop :=
  0.0011 ≤ A ∧ B ≤ 1 ∧ a*1.000000000005 < A ∧ 1.000000000005*B ≤ b ∧
    (9 ≤ C ∨ (6.7771 ≤ C ∧ B ≤ 0.99898))
lemma local_price {A B a b C : ℝ} (w : Strip A B a b C) (s : Site k L)
    {T : Brick r} (ht : Slice (2^k) T) {q : Fin r → ℕ}
    (hq : q ∈ T.points L) (hq' : A*L ≤ val q ∧ (val q:ℝ) ≤ B*L) :
    T.WideValid (2^k) ∧ (9 ≤ C ∨ (6.7771 ≤ C ∧ T.Central (2^k) L ∧ Medium (2^k) T)) ∧
    ∀ p ∈ T.points L, a*L < val p ∧ (val p:ℝ) ≤ b*L := by
  obtain ⟨hA,hB,ha,hb,hC⟩ := w
  have hl : (0:ℝ) < L := by exact_mod_cast s.pos
  have hs : (L:ℝ) ≤ ((2^k:ℕ):ℝ) := Nat.cast_le.mpr s.high
  have ht' : ((2^k:ℕ):ℝ) ≤ 2*L := by exact_mod_cast s.low
  obtain ⟨h₁,h₂⟩ := Compressed.Switch.Micro.band hq
  obtain ⟨hq₁,hq₂⟩ := hq'
  have h₃ := ht.ratio
  have h₄ := mul_le_mul_of_nonneg_right hB hl.le
  refine ⟨⟨ht.ge,ht.ord,ht.twice,ht.le,?_⟩,?_,?_⟩
  · have h : (val T.hi:ℝ) ≤ 2*((2^k:ℕ):ℝ) := by
      linarith only [h₃,h₁,hq₂,h₄,hs,hl]
    exact_mod_cast h
  · rcases hC with h|⟨hc,he⟩
    · exact Or.inl h
    refine Or.inr ⟨hc,⟨?_,?_⟩,ht.med⟩
    · have h : ((2^k:ℕ):ℝ) ≤ 400000 * (val T.lo:ℝ) := by
        linarith only [h₂,h₃,hq₁,hl,mul_le_mul_of_nonneg_right hA hl.le,ht']
      exact_mod_cast h
    · have h : 1000 * (val T.hi:ℝ) ≤ 999*(L:ℝ) := by
        linarith only [h₃,h₁,hq₂,mul_le_mul_of_nonneg_right he hl.le,hl]
      exact_mod_cast h
  · intro p hp
    obtain ⟨hp₁,hp₂⟩ := Compressed.Switch.Micro.band hp
    constructor
    · linarith only [hp₁,h₂,h₃,hq₁,mul_lt_mul_of_pos_right ha hl]
    · linarith only [hp₂,h₁,h₃,hq₂,mul_le_mul_of_nonneg_right hb hl.le]

theorem tile_count (r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Even L → ∀ S : Fin r → Finset ℕ, Box L S →
    ∀ {A B a b C : ℝ}, Strip A B a b C →
    ((rect L S A B).card:ℝ) ≤
      C * brPrice L * ((spread L S a b).card:ℝ) + ε * WangSieve.H L := by
  obtain ⟨δ,n,hd,hd',hn,hsc,hp⟩ := fine_widths r
  apply WangSieve.eventually_of_block
  filter_upwards [fine_cells hd hd' hn hsc hp, per_box r (3+2*r), labels_error r n he,
    WangSieve.eventually_on_block (eventually_ge_atTop 8)] with k hf hper hpay hbig L hl hu hev
    S hs A B a b C w
  have s : Site k L := ⟨hev,hl,hu,hbig L hl⟩
  let T := (labels r k n).filter fun t =>
    ∃ q ∈ rect L S A B, q ∈ (tile n S t).points L
  have hsub : rect L S A B ⊆ T.biUnion (fun t => (tile n S t).candidates L) := by
    intro q hq
    obtain ⟨hq',_,_,hm⟩ := mem_filter.mp hq
    let t := fun j => Micro.slot n (q j)
    have hm' : q ∈ (tile n S t).points L := (mem_tile hs).mpr ⟨hq',rfl⟩
    have ht : t ∈ T := mem_filter.mpr ⟨cover n hs s hq',q,hq,hm'⟩
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hm',hm⟩⟩
  have hd : (T : Set (Fin r → ℕ)).PairwiseDisjoint (fun t => (tile n S t).points L) := by
    intro t _ u _ htu
    exact disjoint_left.mpr fun _ ht hu =>
      htu (((mem_tile hs).mp ht).2.symm.trans ((mem_tile hs).mp hu).2)
  have hlocal (t) (ht : t ∈ T) :
      ((tile n S t).candidates L).card ≤
      C * brPrice L * (((tile n S t).points L).card:ℝ) + save (2^k) (3+2*r) ∧
      (tile n S t).points L ⊆ spread L S a b := by
    obtain ⟨_,q,hq,hq'⟩ := mem_filter.mp ht
    obtain ⟨_,ha,hb,_⟩ := mem_filter.mp hq
    obtain ⟨hv,hc,hh⟩ := local_price w s (hf L s S hs t ⟨q,hq'⟩) hq' ⟨ha,hb⟩
    exact ⟨hper L s _ hv C hc,fun p h => mem_filter.mpr ⟨((mem_tile hs).mp h).1,hh p h⟩⟩
  have hvol : (∑ t ∈ T, (((tile n S t).points L).card:ℝ)) ≤ (spread L S a b).card := by
    have hc := card_le_card (biUnion_subset.mpr fun t ht => (hlocal t ht).2)
    rw [card_biUnion hd] at hc
    exact_mod_cast hc
  have hc : 0 ≤ C := by
    rcases w.2.2.2.2 with h|⟨h,_⟩ <;> linarith
  calc
    _ ≤ ∑ t ∈ T, (((tile n S t).candidates L).card:ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ t ∈ T, (C * brPrice L * (((tile n S t).points L).card:ℝ) +
        save (2^k) (3+2*r)) := sum_le_sum fun t ht => (hlocal t ht).1
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hvol (mul_nonneg hc (price_nn _)))
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
          (show T ⊆ labels r k n from filter_subset _ _)))
          (BB.Blocks.save_nonneg _ _)).trans (hpay L s))

variable {m : ℕ} {S : Fin m → Finset ℕ} {Z a b A B C ε s y u c : ℝ}
theorem clean_upper (m : ℕ) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Even L → ∀ S : Fin m → Finset ℕ, Box L S →
    ∀ Z : ℝ, (L:ℝ)^(0.00004:ℝ) ≤ Z → ∀ {A B a b C : ℝ}, Strip A B a b C → b ≤ 2 →
    ((clean L S Z A B).card:ℝ) ≤
      C * brPrice L * ((volume L S Z a b).card:ℝ) + ε * WangSieve.H L := by
  let R := range 25001
  have he' : 0 < ε/25001 := by positivity
  have hready : ∀ᶠ L : ℕ in atTop, ∀ r ∈ R, Even L →
      ∀ S : Fin (m+r) → Finset ℕ, Box L S → ∀ {A B a b C : ℝ}, Strip A B a b C →
      ((rect L S A B).card:ℝ) ≤ C * brPrice L * ((spread L S a b).card:ℝ) +
        ε/25001 * WangSieve.H L :=
    (eventually_all_finset R).mpr fun r _ => tile_count (m+r) he'
  filter_upwards [hready,eventually_gt_atTop 1] with L h hL hev S hs Z hz A B a b C w hb
  let U := clean L S Z A B
  let V := volume L S Z a b
  have hc : 0 ≤ C * brPrice L := by
    apply mul_nonneg _ (price_nn _)
    rcases w.2.2.2.2 with h|⟨h,_⟩ <;> linarith
  have herr := mul_nonneg he'.le (scale_nn L)
  have hr (r) (hr : r ∈ R) :
      ((U.filter fun x => rank x = r).card:ℝ) ≤
      C * brPrice L * ((V.filter fun x => rank x = r).card:ℝ) +
        ε/25001 * WangSieve.H L := by
    let M := (Nat.factorial r : ℝ)
    have hM : 1 ≤ M := Nat.one_le_cast.mpr (Nat.factorial_pos r)
    have h₁ : M * ((U.filter fun x => rank x = r).card:ℝ) ≤
        (rect L (join S r L Z) A B).card := by
      unfold M U
      exact_mod_cast clear_cost L S Z A B r
    have h₂ := h r hr hev _ (hs.join hz r) w
    have h₃ : ((spread L (join S r L Z) a b).card:ℝ) ≤
        M * ((V.filter fun x => rank x = r).card:ℝ) := by
      unfold M V
      exact_mod_cast wide_cost hs hb a Z r
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hM)
    rw [mul_add,mul_left_comm M]
    exact (h₁.trans h₂).trans (add_le_add (mul_le_mul_of_nonneg_left h₃ hc)
      (le_mul_of_one_le_left herr hM))
  have hidx : (U : Set (Point m)).MapsTo rank R := by
    intro x hx
    obtain ⟨hm,hu,_⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_product.mp hm).2
    exact mem_range.mpr (rank_limit hL hz h₁ h₂ hu)
  change (U.card:ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise hidx,Nat.cast_sum]
  refine (sum_le_sum hr).trans ?_
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,
    sum_const,nsmul_eq_mul,show R.card = 25001 from card_range _,Nat.cast_ofNat]
  refine add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
    (filter_subset _ _))) hc) ?_
  linarith

theorem volume_upper (h : Residual s y u c) (m : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2) :
    ∀ᶠ L : ℕ in atTop, ∀ S : Fin m → Finset ℕ, Box L S → Capped L S s →
    brPrice L * ((volume L S ((L:ℝ)^y) a b).card:ℝ) ≤
      ((b-a)*c+0.00000000001)/y * fee S * WangSieve.H L := by
  filter_upwards [h.interval_bound ha hab hb (by norm_num : (0:ℝ)<0.00000000001)]
    with L hw S hs hd
  have hmap : (volume L S ((L:ℝ)^y) a b : Set (Point m)).MapsTo Prod.fst
      (Fintype.piFinset S) :=
    fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1
  rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  calc
    _ ≤ brPrice L * ∑ x ∈ Fintype.piFinset S,
          ((b-a)*c+0.00000000001)/y * ((L:ℝ)/Real.log L) * (1/(EXBrick.val x:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (price_nn _)
      exact sum_le_sum fun x hx => (Nat.cast_le.mpr (volume_fiber ha hs hx)).trans
        (hw _ (Nat.one_le_cast.mpr (val_pos hs hx)) (hd x hx))
    _ = _ := by
      rw [← mul_sum,fee,EXBrick.brPrice,WangSieve.H]
      ring

lemma double_upper (m : ℕ) (hy : 0 < y) :
    ∀ᶠ L : ℕ in atTop, ∀ S : Fin m → Finset ℕ, Box L S →
    ∀ Z : ℝ, (L:ℝ)^(0.00004:ℝ) ≤ Z →
    ((doubles L S Z).card:ℝ) ≤ 0.00000000002/y * fee S * WangSieve.H L := by
  filter_upwards [repeated_small (by positivity : 0 < 0.00000000001/y)] with L h S hs Z hz
  have hmap : (doubles L S Z : Set (Point m)).MapsTo Prod.fst (Fintype.piFinset S) :=
    fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1
  rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  calc
    _ ≤ ∑ x ∈ Fintype.piFinset S, 0.00000000001/y * ((L:ℝ)/Real.log L ^ 2) *
        (1/(EXBrick.val x:ℝ)) := by
      refine sum_le_sum fun x hx => (Nat.cast_le.mpr (double_fiber hs hx)).trans
        ((h Z hz _).trans ?_)
      have hv : 0 < (EXBrick.val x:ℝ) := Nat.cast_pos.mpr (val_pos hs hx)
      have he : ((L / EXBrick.val x : ℕ):ℝ) ≤ (L:ℝ) / EXBrick.val x := by
        rw [le_div_iff₀ hv]
        exact_mod_cast Nat.div_mul_le_self L (EXBrick.val x)
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 0.00000000001/y)) (sq_nonneg _)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      change _ * fee S ≤ _
      refine le_trans (le_of_eq (show _ =
        0.00000000002/y * fee S * ((1/2)*(L:ℝ)/Real.log L ^ 2) by ring)) ?_
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (WangSieve.sing_half L) (Nat.cast_nonneg _)) (sq_nonneg _))
        (mul_nonneg (by positivity) (fee_nn _))

lemma separate (L : ℕ) (S : Fin m → Finset ℕ) (Z A B : ℝ) :
    ((counted L S Z A B).card:ℝ) ≤
      ((clean L S Z A B).card:ℝ) + ((doubles L S Z).card:ℝ) := by
  have hs : counted L S Z A B ⊆ clean L S Z A B ∪ doubles L S Z := by
    intro x hx
    by_cases he : Squarefree x.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,he⟩)
    obtain ⟨hm,hu,_,_,_,ht⟩ := mem_filter.mp hx
    exact mem_union_right _ (mem_filter.mpr ⟨hm,hu,ht.1.le,he⟩)
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

theorem count_upper (h : Residual s y 2 0.569) (m : ℕ)
    (hA : 0.0011 ≤ A) (hB : B ≤ 0.99898) (hw : 0.000001 ≤ B - A) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Even L → ∀ S : Fin m → Finset ℕ, Box L S → Capped L S s →
      ((counted L S ((L:ℝ)^y) A B).card:ℝ) ≤
        (3.859*(B-A)/y) * fee S * WangSieve.H L + ε * WangSieve.H L := by
  let a := A - 0.00000000001
  let b := B + 0.00000000001
  have ha : 0 < a := by unfold a; linarith
  have hab : a ≤ b := by unfold a b; linarith
  have hb : b ≤ 2 := by unfold b; linarith
  have hstrip : Strip A B a b 6.7771 := by
    refine ⟨hA, by linarith, ?_, ?_, Or.inr ⟨le_rfl,hB⟩⟩
    · unfold a
      linarith
    · unfold b
      linarith
  filter_upwards [volume_upper h m ha hab hb, clean_upper m he,
    double_upper m h.yp, eventually_ge_atTop 1] with L hv hl hd h1 hev S hs hcap
  have hlow := h.low h1
  have hclean := hl hev S hs _ hlow hstrip hb
  have hmass := mul_le_mul_of_nonneg_left (hv S hs hcap) (by norm_num : (0:ℝ) ≤ 6.7771)
  have hcost :
      6.7771 * ((b-a)*0.569+0.00000000001) + 0.00000000002 ≤ 3.859*(B-A) := by
    unfold a b
    linarith only [hw]
  have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hcost h.yp.le) (fee_nn S)) (scale_nn L)
  have hr := hd S hs _ hlow
  refine (separate L S ((L:ℝ)^y) A B).trans ?_
  simp only [div_eq_mul_inv] at hmass ht hr hclean ⊢
  linarith only [hclean,hmass,hr,ht]

end J13.Panes
end
