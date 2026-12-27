import Conjectures.Goldbach.JointshiftUniformThirteen.Distribution

/-!
Windowed branch bounds with the original mesh penalty and its multiplicity estimate.

Adapted under Apache-2.0 from vege114514 and Goldbach-Proofs contributors,
SynthTwf5over8CompressedWindowParityReduction, ea9979e591f37e44d600f4aecd85e29d1fb0379c.
This includes estimates based on @gfhdhytghd, PortWangSieveSbbSameBandPairLowerPremise
(b2a343c18a578b18e8350e71caf5dbe8dd171e4b), WeakChenLi2026S2SieveLower
(64cc7901a8629e7d3865e45143b165b6924d9e6c) and logtrusoul's work on
RoughSemiprimeJointTenth (535756d182695a46dcc52db63def774131db933d).
-/

open Compressed (Leaf path path_nonneg massPath ascend penalty penalty_nn incident
  bottom bottom_pos max_hits positive mass_next mass_nn path_next cells_sub Below signed)

open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (cost tagWeight liftSeed Bounded Length block_half block_cost mass)
open WangS1 (bin)
open WuChen.Mesh
open scoped Classical
noncomputable section
namespace J13.WindowSieve
variable (v : Band)
open BB.WinBlocks (Site)
open Wang2.Pack (Weight save)
open J13.WinCount (pool revenue volume)
open BB.WinCount (Price)
variable {k n L : ℕ} {d z η ε : ℝ} {xs : List ℕ}

open WuChen (hits)
open WuChen.Peel (I X)

def weigh (L : ℕ) (f : ℕ → ℝ) : ℝ :=
  ratio v L * ∑ p ∈ pool v L, Real.log p * f (L-p)

def target (n L : ℕ) (xs : List ℕ) (z : ℝ) :=
  weigh v L fun m => path n L xs m * I L m z

variable {v} in
theorem weigh_mono {f g : ℕ → ℝ} (h : ∀ p ∈ pool v L, f (L-p) ≤ g (L-p)) :
    weigh v L f ≤ weigh v L g :=
  mul_le_mul_of_nonneg_left
    (sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p hp) (Real.log_natCast_nonneg _))
    (ratio_nn v L)

variable {v} in
theorem weigh_nonneg {f : ℕ → ℝ} (h : ∀ p ∈ pool v L, 0 ≤ f (L-p)) : 0 ≤ weigh v L f :=
  mul_nonneg (ratio_nn v L)
    (sum_nonneg fun p hp => mul_nonneg (Real.log_natCast_nonneg _) (h p hp))

lemma target_nn (n L : ℕ) (xs : List ℕ) (z : ℝ) : 0 ≤ target v n L xs z :=
  weigh_nonneg fun _ _ => mul_nonneg (path_nonneg ..) (WuChen.Peel.I_nn ..)

lemma Leaf.sandwich {e : ℝ} {x y : Weight} (a : Leaf n xs d z) (hL : 1 ≤ L)
    (hη : η ≤ z) (hs : SeedPair η e L x y) (hD : 1 < ⌊(L:ℝ)^d⌋₊)
    (hcut : ∀ p ∈ band η z L, p < ⌊(L:ℝ)^d⌋₊) :
    ratio v L * revenue v L (leafLower n L xs η z d x y) ≤ target v n L xs z ∧
      target v n L xs z ≤ ratio v L * revenue v L (leafUpper n L xs η z d y) := by
  constructor
  · exact weigh_mono (f:=fun m => divisorSum (leafLower n L xs η z d x y) m)
      (g:=fun m => path n L xs m * I L m z) fun _ hp =>
      (leaf_pointwise hL a.hn a.hx hη hs hcut hD
        (Nat.sub_ne_zero_of_lt (J13.WinCount.pool_lt hp))).1
  exact weigh_mono (f:=fun m => path n L xs m * I L m z)
    (g:=fun m => divisorSum (leafUpper n L xs η z d y) m) fun _ hp =>
    (leaf_pointwise hL a.hn a.hx hη hs hcut hD
      (Nat.sub_ne_zero_of_lt (J13.WinCount.pool_lt hp))).2

open WuChen.Ideal (plus minus)
open WuChen.Leaf (normalize upper_closed lower_closed level_ready)

theorem Leaf.upper (a : Leaf n xs d z) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Even L →
      target v n L xs z ≤ (plus d z * massPath n xs + ε) * base L := by
  obtain ⟨δ,hδ,hfinal⟩ := normalize a.zpos a.hx a.ht (plus d z) hε
  obtain ⟨e,he,hmain⟩ := upper_closed a.zpos (by linarith only [a.hz']) a.hd
    (by linarith only [a.hd']) hδ
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair he
  have hz := hη'.trans_le a.hz
  apply ascend
  filter_upwards [eventually_on_block hfinal,
    eventually_on_block (hmain e he le_rfl η hη (lt_min hz hη')),eventually_on_block hseed,
    eventually_on_block (level_ready a.zpos a.hd),
    Leaf.progression v a hη hz.le true (half_pos hε)]
    with k hf hm hs hd hb L h
  obtain ⟨x,y,hpair⟩ := hs L h.low
  have hD := hd L h.low
  have hp := (Leaf.sandwich v a h.pos hz.le hpair hD.1 (hD.2 η)).2
  have he₁ := (abs_le.mp (hb L h y hpair.upper)).2
  unfold delta at he₁
  change ratio v L * revenue v L (leafUpper n L xs η z d y) -
    (L:ℝ) * Price k (leafUpper n L xs η z d y) ≤ _ at he₁
  refine hp.trans ((sub_le_iff_le_add'.mp he₁).trans ?_)
  rw [Price,leafUpper_mass_of_le h.pos a.hn a.hx hz.le hpair (a.level h)]
  exact hf L h.low _ (hm L h.low x y hpair _ le_rfl)

theorem Leaf.lower (a : Leaf n xs d z) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Even L →
      -target v n L xs z ≤ (minus d z * massPath n xs + ε) * base L := by
  obtain ⟨δ,hδ,hfinal⟩ := normalize a.zpos a.hx a.ht (minus d z) hε
  obtain ⟨e,he,hmain⟩ := lower_closed a.zpos (by linarith only [a.hz']) a.hd
    (by linarith only [a.hd']) hδ
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair he
  have hz := hη'.trans_le a.hz
  apply ascend
  filter_upwards [eventually_on_block hfinal,
    eventually_on_block (hmain e he le_rfl η hη (lt_min hz hη')),eventually_on_block hseed,
    eventually_on_block (level_ready a.zpos a.hd),
    Leaf.lower_progression v a hη hz.le (half_pos hε)]
    with k hf hm hs hd hb L h
  obtain ⟨x,y,hpair⟩ := hs L h.low
  have hD := hd L h.low
  have hp := (Leaf.sandwich v a h.pos hz.le hpair hD.1 (hD.2 η)).1
  have he₁ := hb L h x y hpair.lower hpair.upper
  have ht : -target v n L xs z ≤ (L:ℝ) * -Price k (leafLower n L xs η z d x y) +
      ε/2 * base L := by unfold delta at he₁; linarith only [he₁,hp]
  refine ht.trans ?_
  rw [Price,leafLower_mass_of_le h.pos a.hn a.hx hz.le hpair (a.level h),← mul_neg]
  have hu := hm L h.low x y hpair _ le_rfl
  rw [show -minus d z - δ = -(minus d z + δ) by ring,neg_mul,neg_div] at hu
  exact hf L h.low _ (neg_le.mp hu)

end J13.WindowSieve
end

section
open Finset Filter WangSieve Dyadic2k.RI
open WuChen.Mesh
open WuChen.Peel (I X I_nn I_mono X_nn)
open J13.WinCount (pool)
open scoped Classical
noncomputable section
namespace J13.WindowSieve
variable (v : Band)
variable {n L i : ℕ} {d l u z s ε C M : ℝ} {xs : List ℕ}

def debt (n L : ℕ) (xs : List ℕ) :=
  weigh v L fun m => path n L xs m * penalty n L m

lemma debt_nn (n L : ℕ) (xs : List ℕ) : 0 ≤ debt v n L xs :=
  weigh_nonneg fun _ _ => mul_nonneg (path_nonneg ..) (penalty_nn ..)

variable {v} in
lemma pool_range {p : ℕ} (hp : p ∈ pool v L) : 0 < L-p ∧ L-p < L :=
  ⟨Nat.sub_pos_of_lt (J13.WinCount.pool_lt hp),Nat.sub_lt (Nat.zero_lt_of_lt
    (J13.WinCount.pool_lt hp)) (J13.WinCount.mem_pool.mp hp).2.1.pos⟩

lemma weigh_sum {α : Type*} (L : ℕ) (S : Finset α) (f : α → ℕ → ℝ) :
    weigh v L (fun m => ∑ i ∈ S, f i m) = ∑ i ∈ S, weigh v L (f i) := by
  simp only [weigh,mul_sum]
  rw [sum_comm]

lemma weigh_add (L : ℕ) (f g : ℕ → ℝ) :
    weigh v L (fun m => f m + g m) = weigh v L f + weigh v L g := by
  simp only [weigh,mul_add,sum_add_distrib]

lemma weigh_neg (L : ℕ) (f : ℕ → ℝ) : weigh v L (fun m => -f m) = -weigh v L f := by
  simp only [weigh,mul_neg,sum_neg_distrib]

lemma weigh_scale (L : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    weigh v L (fun m => c * f m) = c * weigh v L f := by
  simp only [weigh,mul_sum]
  exact sum_congr rfl fun p _ => by ring

lemma debt_next (hL : 1 < L) (hl : bottom ≤ l) (hu : u ≤ WuChen.a) :
    (∑ i ∈ cells n l u, debt v n L (xs++[i])) ≤ 20000 * debt v n L xs := by
  unfold debt
  rw [← weigh_sum,← weigh_scale]
  refine weigh_mono fun p hp => ?_
  have hm := pool_range hp
  have ht := (sum_le_sum_of_subset_of_nonneg (f:=X n L (L-p)) (cells_sub hl hu)
    (fun i _ _ => X_nn ..)).trans (max_hits hL hm.1 hm.2 n)
  simp only [path_next,← sum_mul,← mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (path_nonneg ..))
    (penalty_nn ..)).trans_eq (by ring)

lemma target_mono (hL : 1 ≤ L) (h : l ≤ z) : target v n L xs z ≤ target v n L xs l :=
  weigh_mono fun _ _ => mul_le_mul_of_nonneg_left (I_mono hL h _) (path_nonneg ..)

lemma lower_step (hL : 1 ≤ L) (hl : Edge n l) (he : Edge n z)
    (h₀ : bottom ≤ l) (hz : l ≤ z) (hu : z ≤ 1) :
    -target v n L xs z ≤ -target v n L xs l + ∑ i ∈ cells n l z, target v n L (xs++[i]) (bot n i) := by
  unfold target
  rw [← weigh_neg,← weigh_neg,← weigh_sum,← weigh_add]
  refine weigh_mono fun p _ => ?_
  let m := L-p
  have hh := sum_le_sum (s:=cells n l z) (fun i hi =>
    (incident hL (h₀.trans (bot_ge hl hi)) m).1)
  rw [sum_neg_distrib,WuChen.Peel.telescope hl he (bottom_pos.le.trans h₀) hz hu] at hh
  have hh' : -I L m z ≤ -I L m l + ∑ i ∈ cells n l z, X n L m i * I L m (bot n i) := by
    linarith only [hh]
  simpa only [mul_add,mul_neg,mul_sum,path_next,mul_assoc] using
    mul_le_mul_of_nonneg_left hh' (path_nonneg n L xs m)

lemma upper_step (hL : 1 ≤ L) (hu : u ≤ WuChen.a) (huz : u ≤ z) (hz : bottom ≤ z) :
    target v n L xs z ≤ target v n L xs bottom +
      (∑ i ∈ cells n bottom u, -target v n L (xs++[i]) (bot n i)) + debt v n L xs := by
  unfold target debt
  simp_rw [← weigh_neg]
  rw [← weigh_sum,← weigh_add,← weigh_add]
  refine weigh_mono fun p _ => ?_
  simpa only [mul_add,mul_neg,mul_sum,path_next,mul_assoc] using
    mul_le_mul_of_nonneg_left (positive hL n (L-p) hu huz hz) (path_nonneg n L xs (L-p))


def Bound (n : ℕ) (xs : List ℕ) (b : Bool) (z C M : ℝ) : Prop :=
  Below (fun L => signed b (target v n L xs z))
    (fun L => M * massPath n xs * base L + C * debt v n L xs)

variable {v} in
lemma Bound.relax {b : Bool} {C' M' : ℝ} (h : Bound v n xs b z C M)
    (hx : ∀ i ∈ xs, bottom ≤ bot n i) (hc : C ≤ C') (hm : M ≤ M') :
    Bound v n xs b z C' M' := by
  refine Compressed.Below.transfer h (fun _ _ _ => le_rfl) fun L hL _ => ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (mass_nn hx))
    (base_pos universal_half hL).le) (mul_le_mul_of_nonneg_right hc (debt_nn ..))

variable {v} in
lemma Bound.smaller (h : Bound v n xs true l C M) (hz : l ≤ z) : Bound v n xs true z C M :=
  Compressed.Below.transfer h (fun _ hL _ => target_mono v (by omega) hz) (fun _ _ _ => le_rfl)

lemma Bound.empty (n : ℕ) (xs : List ℕ) (z : ℝ) :
    Bound v n xs false z 0 0 := by
  refine Compressed.Below.of_le fun L _ _ => ?_
  simpa [signed] using neg_nonpos.mpr (target_nn v n L xs z)

lemma Leaf.up (h : Leaf n xs d z) : Bound v n xs true z 0 (WuChen.Ideal.plus d z) := by
  intro ε hε
  filter_upwards [Leaf.upper v h hε] with L hl he
  simpa only [signed,ite_true,zero_mul,add_zero,add_mul] using hl he

lemma Leaf.down (h : Leaf n xs d z) : Bound v n xs false z 0 (WuChen.Ideal.minus d z) := by
  intro ε hε
  filter_upwards [Leaf.lower v h hε] with L hl he
  simpa [signed,add_mul] using hl he

variable {v}

theorem children {b : Bool} {m : ℕ → ℝ} (hc : 0 ≤ C)
    (hl : bottom ≤ l) (hu : u ≤ WuChen.a)
    (h : ∀ i ∈ cells n l u, Bound v n (xs++[i]) b (bot n i) C (m i)) :
    Below (fun L => ∑ i ∈ cells n l u, signed b (target v n L (xs++[i]) (bot n i)))
      (fun L => (∑ i ∈ cells n l u, wt n i * m i) * massPath n xs * base L +
        20000 * C * debt v n L xs) := by
  let S := cells n l u
  have h' := Compressed.Below.sum S (fun i L => signed b (target v n L (xs++[i]) (bot n i)))
    (fun i L => m i * massPath n (xs++[i]) * base L + C * debt v n L (xs++[i])) h
  refine h'.transfer (fun _ _ _ => le_rfl) fun L hL _ => ?_
  rw [sum_add_distrib,← mul_sum, mul_comm 20000, mul_assoc C]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (debt_next v hL hl hu) hc)
  rw [sum_mul,sum_mul]
  exact le_of_eq (sum_congr rfl fun i _ => by rw [mass_next]; ring)

theorem from_lower {K : ℝ} {m : ℕ → ℝ}
    (hl : Edge n l) (he : Edge n z) (h₀ : bottom ≤ l) (hz : l ≤ z)
    (hu : z ≤ WuChen.a) (hc : 0 ≤ C)
    (h : Bound v n xs false l 0 K)
    (h' : ∀ i ∈ cells n l z, Bound v n (xs++[i]) true (bot n i) C (m i)) :
    Bound v n xs false z (20000*C) (K + ∑ i ∈ cells n l z, wt n i * m i) := by
  refine (Compressed.Below.add h (children hc h₀ hu h')).transfer (fun L hL _ => ?_) (fun L _ _ => ?_)
  · exact lower_step v (by omega) hl he h₀ hz (hu.trans a_one.le)
  · exact le_of_eq (by ring)

theorem from_upper {K : ℝ} {m : ℕ → ℝ}
    (hu : u ≤ WuChen.a) (huz : u ≤ z) (hz : bottom ≤ z) (hc : 0 ≤ C)
    (h : Bound v n xs true bottom 0 K)
    (h' : ∀ i ∈ cells n bottom u, Bound v n (xs++[i]) false (bot n i) C (m i)) :
    Bound v n xs true z (20000*C+1) (K + ∑ i ∈ cells n bottom u, wt n i * m i) := by
  have hd : Below (fun L => debt v n L xs) (fun L => debt v n L xs) :=
    Compressed.Below.of_le fun _ _ _ => le_rfl
  refine ((Compressed.Below.add h (children hc le_rfl hu h')).add hd).transfer
    (fun L hL _ => ?_) (fun L _ _ => ?_)
  · exact upper_step v (by omega) hu huz hz
  · exact le_of_eq (by ring)

end J13.WindowSieve

end
end
