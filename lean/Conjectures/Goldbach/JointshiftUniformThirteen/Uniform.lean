import Conjectures.Goldbach.JointshiftUniformThirteen.Switch
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.Uniform
import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.ClosePairs

/-!
Transport the signed recursion to each reflected interval.
The numerical grid and all its certificates are independent of the interval.

Adapted under Apache-2.0 from vege114514 and Goldbach-Proofs contributors,
SynthTwf5over8CompressedWindowParityReduction, ea9979e591f37e44d600f4aecd85e29d1fb0379c.
This includes estimates based on @gfhdhytghd, PortWangSieveSbbSameBandPairLowerPremise
(b2a343c18a578b18e8350e71caf5dbe8dd171e4b), WeakChenLi2026S2SieveLower
(64cc7901a8629e7d3865e45143b165b6924d9e6c) and logtrusoul's work on
RoughSemiprimeJointTenth (535756d182695a46dcc52db63def774131db933d).
-/
noncomputable section
open Finset Filter WangSieve
open WuChen.Mesh
open WuChen.Ideal (plus minus plus_small minus_first)
open scoped Classical
open Compressed (bottom bottom_pos edge_bottom signed path massPath penalty penalty_nn)
open Compressed.Price
open Compressed.Switch (Marked cost)
open J13.WinCount (pool)
namespace J13.WindowSieve.Price
variable {g : Grid} {m n j k i d : ℕ} {xs : List ℕ} {R z l ε δ C E K : ℝ}
  {f : Mode} {F : ℕ → ℝ} {v : Band}

lemma Node.small (v : Band) (p : Node n xs R z) (hn : Precise n) (hr : R ≤ 3*bottom) :
    Bound v n xs true z 0 (plus R z) := by
  let u := min bottom (R/2)
  have hu : 1/100000 ≤ u := by
    have hh := p.space
    unfold u
    apply le_min (by norm_num [bottom])
    unfold bottom at hh
    linarith
  have h₂ : 2*u ≤ R := by linarith only [show u ≤ R/2 from min_le_right bottom (R/2)]
  have h₃ : R ≤ 3*u := by
    unfold u
    rcases le_total bottom (R/2) with h|h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]
      linarith only [p.rp]
  have h := (Leaf.up v (p.leaf hn hu (min_le_left _ _) h₂)).smaller
    ((min_le_left bottom (R/2)).trans p.low)
  rw [plus_small h₃] at h
  rwa [plus_small (show R ≤ 3*z by linarith only [p.low,hr])]

lemma Fit.lower (hn : Fit n ε) (hg : Sound g m)
    (hx : ∀ i ∈ xs, bottom ≤ bot n i) (hl : Edge n l) (hz : Edge n z)
    (h₀ : bottom ≤ l) (h₁ : l ≤ z) (h₂ : z ≤ 0.21) (hR : 2*z ≤ R) (hr : R ≤ 1)
    (hj : j ≤ m) (hj' : level g j ≤ R/z) (hc : 0 ≤ C)
    (hp : Bound v n xs false l 0 (minus R l + E))
    (hs : ∀ i ∈ cells n l z, Bound v n (xs++[i]) true (bot n i) C
      (plusTerm g m f n R i + F i + ε)) :
    Bound v n xs false z (20000*C+1) (minusCharge g f j R z + E +
      (∑ i ∈ cells n l z, wt n i * F i) + 20001*ε) := by
  have hzu : z ≤ WuChen.a := h₂.trans (by norm_num [WuChen.a])
  have h1 := hzu.trans a_one.le
  have hR' : 0 < R := by linarith only [hR,h₀,h₁,bottom_pos]
  have hh (i) (hi : i ∈ cells n l z) := lower_cell hn.thin hl h₀ hR hr hj' hi
  have hgrid := weighted_charge hg f hj hR' (fun i hi => (hh i hi).1) (fun i hi => (hh i hi).2)
  have hcap := mul_le_mul_of_nonneg_right (Compressed.Approx.grid_weight_cap hl h₀ h₁ h1) hn.pos.le
  rw [show 1/bottom = 20000 by norm_num [bottom]] at hcap
  refine (from_lower hl hz h₀ h₁ hzu hc hp hs).relax hx (by linarith) ?_
  simp only [plusTerm,minusCharge,mul_add,sum_add_distrib,← sum_mul]
  linarith only [hgrid,hcap,hn.down R z l hl h₀ hR hr h₁ h1]

lemma Fit.upper (hn : Fit n ε) (hg : Sound g m)
    (hx : ∀ i ∈ xs, bottom ≤ bot n i) (h₀ : bottom ≤ z) (h₁ : z ≤ 0.21)
    (hR : 3*bottom ≤ R) (hr : R ≤ 1) (hj : j ≤ m)
    (hj' : level g j ≤ max 3 (R/z)) (hc : 0 ≤ C)
    (hp : Bound v n xs true bottom 0 (plus R bottom))
    (hs : ∀ i ∈ cells n bottom (min z (R/3)), Bound v n (xs++[i]) false (bot n i) C
      (minusTerm g m f n R i + F i + ε)) :
    Bound v n xs true z (20000*C+1) (plusCharge g f j R z +
      (∑ i ∈ cells n bottom (min z (R/3)), wt n i * F i) + 20001*ε) := by
  have hzu : z ≤ WuChen.a := h₁.trans (by norm_num [WuChen.a])
  have h1 := hzu.trans a_one.le
  have hR' : 0 < R := by linarith only [hR,bottom_pos]
  have hh (i) (hi : i ∈ cells n bottom (min z (R/3))) := upper_cell hn.thin hr hj' hi
  have hgrid := weighted_charge hg f hj hR' (fun i hi => (hh i hi).1) (fun i hi => (hh i hi).2)
  have hcap := mul_le_mul_of_nonneg_right (Compressed.Approx.grid_weight_cap (edge_bottom n) le_rfl
    (le_min h₀ (by linarith : bottom ≤ R/3)) ((min_le_left _ _).trans h1)) hn.pos.le
  rw [show 1/bottom = 20000 by norm_num [bottom]] at hcap
  refine (from_upper ((min_le_left z (R/3)).trans hzu) (min_le_left _ _) h₀ hc hp hs).relax
    hx le_rfl ?_
  simp only [minusTerm,plusCharge,mul_add,sum_add_distrib,← sum_mul]
  linarith only [hgrid,hcap,hn.up R z hR hr h₀ h1]

lemma Located.debit (h : Located g (which g m n R i) n i R)
    (ht : 3*top n i ≤ R) (hf : f = .laterUpper ∨ f = .first)
    (hx : ∀ j ∈ xs, bottom ≤ bot n j) (hc : 0 ≤ C) (he : 0 ≤ E)
    (hb : Bound v n xs false (bot n i) C
      (minusCharge g (nextMode f) (g (which g m n R i)).back (R-top n i) (bot n i) + E)) :
    Bound v n xs false (bot n i) C (minusTerm g m f n R i + E) := by
  have ha : min 0 (minusCharge g (nextMode f) (g (which g m n R i)).back
      (R-top n i) (bot n i)) ≤ minusTerm g m f n R i := h.upper ht hf
  rcases le_total 0 (minusCharge g (nextMode f) (g (which g m n R i)).back
      (R-top n i) (bot n i)) with hz|hz
  · rw [min_eq_left hz] at ha
    exact (Bound.empty v n xs (bot n i)).relax hx hc (add_nonneg ha he)
  · rw [min_eq_right hz] at ha
    exact hb.relax hx le_rfl (add_le_add_left ha E)

lemma Located.credit (h : Located g (which g m n R i) n i R)
    (hf : f = .second ∨ f = .initial ∨ f = .laterLower ∧ 3*top n i ≤ R)
    (hx : ∀ j ∈ xs, bottom ≤ bot n j)
    (hb : Bound v n xs true (bot n i) C
      (plusCharge g (nextMode f) (g (which g m n R i)).back (R-top n i) (bot n i) + E)) :
    Bound v n xs true (bot n i) C (plusTerm g m f n R i + E) := by
  exact hb.relax hx le_rfl (add_le_add_left (add_le_add_right (h.regular hf) _) _)

structure Later (v : Band) (g : Grid) (m n d : ℕ) (C ε : ℝ) : Prop where
  down : ∀ {xs R z j}, Node n xs R z → R ≤ (d:ℝ)*bottom → 2*z ≤ R →
    j ≤ m → level g j ≤ R/z →
    Bound v n xs false z C (minusCharge g .laterLower j R z + ε)
  up : ∀ {xs R z j}, Node n xs R z → R ≤ (d:ℝ)*bottom →
    j ≤ m → level g j ≤ max 3 (R/z) →
    Bound v n xs true z C (plusCharge g .laterUpper j R z + ε)

lemma Later.to_lower (q : Later v g m n d C ε) (hg : Sound g m) (hn : Fit n ε)
    (hc : 0 ≤ C) (p : Node n xs R z) (hd : R ≤ ((d+1:ℕ):ℝ)*bottom)
    (hj : j ≤ m) (hv : level g j ≤ max 3 (R/z))
    (hi : i ∈ cells n bottom (min z (R/3))) :
    Bound v n (xs++[i]) false (bot n i) C (minusTerm g m .laterUpper n R i + ε) := by
  obtain ⟨hh,hl⟩ := upper_cell hn.thin p.cap hv hi
  obtain ⟨hk,h⟩ := hh.locate hg hj hl
  obtain ⟨hi',_,_,hu⟩ := mem_cells.mp hi
  obtain ⟨ht,hr⟩ := le_min_iff.mp hu
  have ht₃ : 3*top n i ≤ R := by linarith
  have ht₂ : 2*bot n i ≤ R-top n i := by linarith only [ht₃,bot_lt n i]
  have p' := p.follow hi' hh.low ht (show bottom ≤ R-top n i by
    linarith only [ht₂,hh.low,hh.bp]) le_rfl (by linarith [hh.tp]) (by linarith)
  exact Located.debit h ht₃ (.inl rfl) p'.marks.hx hc hn.pos.le
    (q.down p' (drops hd hh.low le_rfl) ht₂ (h.back_lt hk) (h.child_index ht₃))

lemma Node.flip (v : Band) (p : Node n xs R z) (hb : bottom ≤ bot n i)
    (ht : top n i ≤ z) (hl : 2*top n i ≤ R) :
    Bound v n (xs++[i]) true (bot n i) 0 (3.861/bot n i) := by
  apply J13.WindowSieve.Switch.Marked.switch v (p.extend hb ht) hb
  rw [charge_next]
  linarith only [p.budget,hl,bot_lt n i,ht,p.up]

lemma Later.to_upper (q : Later v g m n d C ε) (hg : Sound g m) (hn : Fit n ε)
    (hc : 0 ≤ C) (p : Node n xs R z) (hd : R ≤ ((d+1:ℕ):ℝ)*bottom)
    (hR : 2*z ≤ R) (hj : j ≤ m) (hv : level g j ≤ R/z)
    (hi : i ∈ cells n bottom z) :
    Bound v n (xs++[i]) true (bot n i) C (plusTerm g m .laterLower n R i + ε) := by
  obtain ⟨hh,hl⟩ := lower_cell hn.thin (edge_bottom n) le_rfl hR p.cap hv hi
  obtain ⟨hk,h⟩ := hh.locate hg hj hl
  obtain ⟨hi',_,_,ht⟩ := mem_cells.mp hi
  have hp := hh.low.trans (bot_lt n i).le
  rcases lt_or_ge R (2.75*top n i) with hu|hu
  · exact (Node.flip v p hh.low ht h.lower).relax (p.extend hh.low ht).hx hc
      (le_add_of_le_of_nonneg (h.switched hu) hn.pos.le)
  rcases lt_or_ge R (3*top n i) with hv'|hv'
  · have p' := p.follow hi' hh.low ht (show bottom ≤ 2*R-4*top n i by
      linarith only [hp,hu,hh.tp]) (by linarith) hu le_rfl
    have hb := q.up p' (drops hd hh.low (by linarith)) (Nat.zero_le m)
      (by rw [hg.zero]; exact le_max_of_le_left (by norm_num))
    exact hb.relax p'.marks.hx le_rfl (add_le_add_left (h.trimmed hv' hu) ε)
  · have p' := p.follow hi' hh.low ht (show bottom ≤ R-top n i by
      linarith only [hp,h.lower]) le_rfl hu (by linarith)
    exact Located.credit h (.inr (.inr ⟨rfl,hv'⟩)) p'.marks.hx
      (q.up p' (drops hd hh.low le_rfl) (h.back_lt hk) (h.child_upper hg))


lemma advance_depth (hg : Sound g m) (q : Later v g m n d C ε)
    (hc : 0 ≤ C) (hn : Fit n ε) : Later v g m n (d+1) (20000*C+1) (20001*ε) := by
  constructor
  · intro xs R z j p hd hr hj hv
    have hs := Leaf.down v (p.at_bottom hn.thin (by linarith [p.low]))
    have hb := Fit.lower (v:=v) hn (f := .laterLower) (E := 0) (F := fun _ => 0)
      hg p.marks.hx (edge_bottom n) p.hz le_rfl p.low p.up hr p.cap hj hv hc
      (by simpa only [add_zero] using hs)
      (fun i hi => by simpa only [add_zero] using q.to_upper hg hn hc p hd hr hj hv hi)
    simpa only [mul_zero,sum_const_zero,add_zero] using hb
  · intro xs R z j p hd hj hv
    rcases le_total R (3*bottom) with hr|hr
    · refine (Node.small v p hn.thin hr).relax p.marks.hx (by positivity) ?_
      exact le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (mul_nonneg (div_nonneg (by norm_num) p.rp.le)
          (charge_nn _ _ _))) (mul_nonneg (by norm_num) hn.pos.le)
    have hs := Leaf.up v (p.at_bottom hn.thin (by linarith [bottom_pos]))
    have hb := Fit.upper (v:=v) hn (f := .laterUpper) (F := fun _ => 0)
      hg p.marks.hx p.low p.up hr p.cap hj hv hc hs
      (fun i hi => by simpa only [add_zero] using q.to_lower hg hn hc p hd hj hv hi)
    simpa only [mul_zero,sum_const_zero,add_zero] using hb

theorem uniform (v : Band) (hg : Sound g m) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Later v g m n d C ε := by
  induction d with
  | zero =>
    refine ⟨0,le_rfl,fun ε _ => Eventually.of_forall fun n => ⟨?_,?_⟩⟩
    · intro xs R z j p hd
      exact False.elim (p.rp.not_ge (by simpa using hd))
    · intro xs R z j p hd
      exact False.elim (p.rp.not_ge (by simpa using hd))
  | succ d ih =>
    obtain ⟨C,hc,h⟩ := ih
    refine ⟨20000*C+1,by positivity,?_⟩
    intro ε he
    have hp : 0 < ε/20001 := by positivity
    filter_upwards [fit hp,h _ hp] with n hn q
    simpa only [show 20001*(ε/20001) = ε by ring] using advance_depth hg q hc hn

end J13.WindowSieve.Price

open Dyadic2k.RI
open WuChen.Peel (I)
namespace J13.WindowSieve
variable (v : Band) {n L : ℕ} {z ε C M : ℝ}

theorem debt_root (n : ℕ) (he : Even L) :
    debt v n L [] ≤ ratio v L * WuChen.closeWindow n L := by
  have hs : pool v L ⊆ (Ico 1 L).filter Odd := by
    intro p hp
    obtain ⟨_,hh,hu⟩ := J13.WinCount.mem_pool.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hh.pos,J13.WinCount.pool_lt hp⟩,
      Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp he) hu.symm)⟩
  unfold debt weigh
  apply mul_le_mul_of_nonneg_left _ (ratio_nn v _)
  trans ∑ m ∈ (Ico 1 L).filter Odd, ArithmeticFunction.vonMangoldt m * penalty n L (L-m)
  · refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hs
      (fun m _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (penalty_nn n L (L-m))))
    refine sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (J13.WinCount.mem_pool.mp hp).2.1]
    simp [path]
  exact le_of_eq (sum_congr rfl fun p _ => (mul_assoc _ _ _).symm)

theorem debt_small (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L : ℕ in atTop, Even L → debt v n L [] ≤ ε * base L := by
  filter_upwards [WuChen.closeWindow_small Compressed.zerosOnLine
    (by positivity : 0 < ε/2000000)] with n hn
  filter_upwards [hn,ratio_limit v,eventually_gt_atTop 1] with L hL hv hp he
  refine (debt_root v n he).trans ((mul_le_mul_of_nonneg_left (hL he) (ratio_nn v L)).trans ?_)
  exact (mul_le_mul_of_nonneg_right hv
    (mul_nonneg (by positivity) (base_pos universal_half hp).le)).trans_eq (by ring)

theorem at_root {b : Bool} {K : ℝ} (hC : 0 ≤ C) (hlt : M < K)
    (h : ∀ᶠ n : ℕ in atTop, Bound v n [] b z C M) :
    ∀ᶠ L : ℕ in atTop, Even L → signed b (weigh v L (fun m => I L m z)) ≤ K * base L := by
  let e := (K-M) / (2*(C+1))
  have he : 0 < e := div_pos (sub_pos.mpr hlt) (by positivity)
  obtain ⟨n,hn,hpen⟩ := (h.and (debt_small v he)).exists
  filter_upwards [hn e he,hpen,eventually_gt_atTop 1] with L ht hp hL hev
  have hh := ht hev
  simp only [target,path,massPath,List.map_nil,List.prod_nil,one_mul,mul_one] at hh
  have hsum : e * (C+1) ≤ K-M := by
    unfold e
    field_simp
    linarith
  linarith only [hh,mul_le_mul_of_nonneg_left (hp hev) hC,
    mul_le_mul_of_nonneg_right hsum (base_pos universal_half hL).le]

end J13.WindowSieve
end
