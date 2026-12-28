import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdQuantile
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.WalkInput
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdClass

section FileOrdMean

/-! Means of the ordinary column and its distance from the primes. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares MeasureTheory
open scoped Classical Topology
noncomputable section

abbrev WeightFamily := ∀ k : ℕ, ℕ → (Fin k → ℕ) → ℝ

def absolute (F : WeightFamily) : WeightFamily := fun k X p => |F k X p|

def obeys (s C : ℝ) (cs : List Column) (F : WeightFamily) : Prop :=
  0 ≤ C ∧ ∀ d ∈ Icc 1 8, (∀ᶠ X in atTop, ∀ p, |F (d+1) X p| ≤ C) ∧
    stableWeight s (F (d+1)) (score cs)

def arithmetic (X : ℕ) (s : ℝ) (F : WeightFamily) (n : ℕ) : ℝ :=
  atom n + ∑ d ∈ Icc 1 8, packetWeight X s (F (d+1) X) n

def signedMean (s : ℝ) (cs : List Column) : ℝ :=
  1 + ∑ d ∈ Icc 1 8, simplexMean (d := d) s (score cs)

def normalized (X W : ℕ) (V : ℕ → ℝ) (x : ℤ) : ℝ :=
  (W.totient : ℝ) / W * Real.log X * V x.natAbs

variable {s C K : ℝ} {cs : List Column} {F : WeightFamily}

theorem signedMean_lower (hs : 0 ≤ s) (cs : List Column) :
    1 - total s cs ≤ signedMean s cs := by
  have h (d : ℕ) : |simplexMean (d := d) s (score cs)| ≤ Shares.mass s cs d := by
    unfold simplexMean Shares.mass
    refine abs_integral_le_integral_abs.trans ?_
    apply le_of_eq
    apply setIntegral_congr_fun (measurableSet_domain _ _)
    intro z hz
    simp only [abs_div]
    exact congrArg (fun t => |score cs (complete z)| / t) (abs_of_nonneg
      (Finset.prod_nonneg (fun i _ => hs.trans (hz.2 i).le)))
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d (_ : d ∈ Icc 1 8) => h d))
  unfold total signedMean
  linarith [abs_le.mp hs]

theorem packet_degree {X k n : ℕ} {W : (Fin k → ℕ) → ℝ}
    (h : packetWeight X s W n ≠ 0) : k = n.primeFactorsList.length := by
  obtain ⟨p,hp,_⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [← packet_ofFn hp,List.length_ofFn]

theorem arithmetic_gap (X : ℕ) (s : ℝ) (F : WeightFamily) (n : ℕ) :
    |arithmetic X s F n - atom n| =
      ∑ d ∈ Icc 1 8, packetWeight X s (absolute F (d+1) X) n := by
  rw [arithmetic,add_sub_cancel_left]
  have hz (d : ℕ) (hd : d ≠ n.primeFactorsList.length - 1) :
      packetWeight X s (F (d+1) X) n = 0 :=
    Classical.byContradiction fun h => hd (by have := packet_degree h; omega)
  have he (d : ℕ) : packetWeight X s (absolute F (d+1) X) n =
      |packetWeight X s (F (d+1) X) n| := (abs_packet_weight _ _).symm
  simp_rw [he]
  by_cases h : n.primeFactorsList.length - 1 ∈ Icc 1 8
  · rw [sum_eq_single_of_mem _ h (fun d _ hn => hz d hn),
      sum_eq_single_of_mem _ h (fun d _ hn => by rw [hz d hn,abs_zero])]
  · have hh := fun d (hd : d ∈ Icc 1 8) => hz d (fun he => h (he ▸ hd))
    rw [sum_eq_zero hh,abs_zero,sum_eq_zero (fun d hd => by rw [hh d hd,abs_zero])]

theorem arithmetic_bound (h : obeys s C cs F) :
    ∀ᶠ X : ℕ in atTop, ∀ n, |arithmetic X s F n| ≤ 1+8*C := by
  have hh := (eventually_all_finset (Icc (1:ℕ) 8)).mpr
    (fun d hd => (h.2 d hd).1)
  filter_upwards [hh] with X hX
  intro n
  have ha : |atom n| ≤ 1 := by unfold atom; split <;> norm_num
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum
    (fun d hd => packet_weight_bound (X := X) (s := s) h.1 (hX d hd) n))).trans ?_
  norm_num [sum_const,Nat.card_Icc]

theorem arithmetic_rough {X n : ℕ} (hn : (X:ℝ)^s < n)
    (h : arithmetic X s F n ≠ 0) {r : ℕ} (hr : r.Prime) (hrn : r ∣ n) : (X:ℝ)^s < r := by
  by_cases hp : n.Prime
  · exact (show n = r from ((Nat.prime_dvd_prime_iff_eq hr hp).mp hrn).symm) ▸ hn
  rw [arithmetic,atom,ite_eq_right hp,zero_add] at h
  obtain ⟨d,_,hd⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨p,hp,_⟩ := exists_ne_zero_of_sum_ne_zero hd
  exact packet_rough hp hr hrn

theorem rough_threshold (hs : s < 1) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^s < X/8 := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hs)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_gt_atTop 8,eventually_gt_atTop (0:ℕ)] with X hh hx
  change 8 < (X:ℝ)^(1 - s) at hh
  rw [Real.rpow_sub (by positivity),Real.rpow_one,lt_div_iff₀ (by positivity)] at hh
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 8),mul_comm]
  exact hh

theorem normalized_rough (hs : s < 1) (hF : obeys s C cs F) :
    ∀ᶠ X in atTop, Walk.RoughCol X (wheel X) s (1+8*C)
      (normalized X (wheel X) (arithmetic X s F)) := by
  filter_upwards [arithmetic_bound hF,rough_threshold hs] with X hX h
  intro x hx _
  have hxn : 0 ≤ x := by omega
  have h0 : 0 ≤ ((wheel X).totient:ℝ) / wheel X * Real.log X :=
    mul_nonneg (by positivity) (Real.log_natCast_nonneg X)
  constructor
  · rw [normalized,abs_mul,abs_of_nonneg h0,mul_comm]
    exact mul_le_mul_of_nonneg_right (hX _) h0
  · intro hv p hp hle hd
    have hv' : arithmetic X s F x.natAbs ≠ 0 :=
      fun hh => hv (by rw [normalized,hh,mul_zero])
    have hd' : p ∣ x.natAbs := by
      exact_mod_cast (show (p:ℤ) ∣ (x.natAbs:ℤ) by rwa [Int.natCast_natAbs,abs_of_nonneg hxn])
    have hx' : (X:ℝ)/8 ≤ x.natAbs := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 8)]
      exact_mod_cast (show X ≤ x.natAbs*8 by omega)
    exact (arithmetic_rough (h.trans_le hx') hv' hp hd').not_ge hle

theorem normalized_atom (X W : ℕ) : normalized X W atom = Walk.primeCol X W := by
  ext x
  simp [normalized,atom,Walk.primeCol,mul_ite]

theorem normSum_add {X q : ℕ} (u : ZMod q) (a b : ℝ) (V V' : ℕ → ℝ) :
    normSum X u a b (fun n => V n + V' n) = normSum X u a b V + normSum X u a b V' := by
  rw [normSum,normSum,normSum,sum_add_distrib,mul_add]

theorem normSum_finset {X q : ℕ} (u : ZMod q) (a b : ℝ) {ι : Type*}
    (I : Finset ι) (V : ι → ℕ → ℝ) :
    normSum X u a b (fun n => ∑ i ∈ I, V i n) = ∑ i ∈ I, normSum X u a b (V i) := by
  unfold normSum
  rw [sum_comm,mul_sum]

section Means

variable {a b : ℕ → ℝ} {q : ℕ → ℕ} {u : ∀ X, ZMod (q X)}

theorem arithmetic_lim (hs : 1/10 ≤ s) (hK : 0 < K) (hT : TwistBound K)
    (hF : obeys s C cs F) (hab : ∀ᶠ X in atTop, segment X (a X) (b X))
    (hq : ∀ᶠ X in atTop, q X ∣ wheel X ∧ IsUnit (u X)) :
    Tendsto (fun X => normSum X (u X) (a X) (b X) (arithmetic X s F)) atTop
      (𝓝 (signedMean s cs)) := by
  have hl := tendsto_finsetSum (s := Icc (1:ℕ) 8) fun d hd =>
    packet_limit (show 0 < d from (mem_Icc.mp hd).1) hs hK hT hab hq hF.1
      (hF.2 d hd).1 (hF.2 d hd).2
  refine ((atom_limit hK hT hab hq).add hl).congr' (Eventually.of_forall fun X => ?_)
  unfold arithmetic normSum packetWeight
  simp only [sum_add_distrib,mul_add]
  congr 1
  rw [sum_comm (s := numClass (u X) (a X) (b X)),mul_sum]

theorem arithmetic_gap_lim (hs : 1/10 ≤ s) (hK : 0 < K) (hT : TwistBound K)
    (hF : obeys s C cs F) (hab : ∀ᶠ X in atTop, segment X (a X) (b X))
    (hq : ∀ᶠ X in atTop, q X ∣ wheel X ∧ IsUnit (u X)) :
    Tendsto (fun X => normSum X (u X) (a X) (b X) (fun n => |arithmetic X s F n - atom n|))
      atTop (𝓝 (total s cs)) := by
  have hl := tendsto_finsetSum (s := Icc (1:ℕ) 8) fun d hd =>
    packet_limit (W := absolute F (d+1)) (show 0 < d from (mem_Icc.mp hd).1) hs hK hT hab hq
      hF.1 ((hF.2 d hd).1.mono fun X h p => by simpa [absolute] using h p) (hF.2 d hd).2.abs
  refine hl.congr' (Eventually.of_forall fun X => ?_)
  simp_rw [arithmetic_gap]
  exact (normSum_finset _ _ _ _ (fun d => packetWeight X s (absolute F (d+1) X))).symm

end Means

def UniformMean (V : ℕ → ℕ → ℝ) (m : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ q : ℕ, q ∣ wheel X → ∀ u : ZMod q, IsUnit u →
    ∀ a b : ℝ, segment X a b → |normSum X u a b (V X) - m| ≤ ε

def SequenceMean (V : ℕ → ℕ → ℝ) (m : ℝ) : Prop :=
  ∀ (a b : ℕ → ℝ) (q : ℕ → ℕ) (u : ∀ X, ZMod (q X)),
    (∀ᶠ X in atTop, segment X (a X) (b X)) →
    (∀ᶠ X in atTop, q X ∣ wheel X ∧ IsUnit (u X)) →
    Tendsto (fun X => normSum X (u X) (a X) (b X) (V X)) atTop (𝓝 m)

theorem segment_default :
    ∀ᶠ X : ℕ in atTop, segment X ((X:ℝ)/2) X := by
  filter_upwards [eventually_gt_atTop (0:ℕ),scale_lim.eventually_ge_atTop 1] with X hx hs
  have h : 0 < (X:ℝ) := by exact_mod_cast hx
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [show (X:ℝ) - X/2 = X/2 by ring]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hs)

theorem uniform_of_sequence {V : ℕ → ℕ → ℝ} {m : ℝ} (h : SequenceMean V m) :
    UniformMean V m := by
  intro ε hε
  let Bad (X : ℕ) := ∃ (q : ℕ) (u : ZMod q) (a b : ℝ), q ∣ wheel X ∧ IsUnit u ∧
    segment X a b ∧ ε < |normSum X u a b (V X) - m|
  have sel (X : ℕ) : ∃ (q : ℕ) (u : ZMod q) (a b : ℝ), q ∣ wheel X ∧ IsUnit u ∧
      (segment X ((X:ℝ)/2) X → segment X a b) ∧
      (Bad X → ε < |normSum X u a b (V X) - m|) := by
    by_cases hX : Bad X
    · obtain ⟨q,u,a,b,hq,hu,hs,hb⟩ := hX
      exact ⟨q,u,a,b,hq,hu,fun _ => hs,fun _ => hb⟩
    · exact ⟨1,1,(X:ℝ)/2,X,one_dvd _,isUnit_one,id,fun hh => (hX hh).elim⟩
  choose q u a b hh using sel
  have hl := h a b q u (segment_default.mono fun X hX => (hh X).2.2.1 hX)
    (Eventually.of_forall fun X => ⟨(hh X).1,(hh X).2.1⟩)
  filter_upwards [(Metric.tendsto_nhds.mp hl) ε hε] with X hX
  intro q' hq u' hu a' b' hs
  rw [Real.dist_eq] at hX
  exact le_of_not_gt fun hn =>
    ((hh X).2.2.2 ⟨q',u',a',b',hq,hu,hs,hn⟩).not_ge hX.le

theorem uniform_atom (hK : 0 < K) (hT : TwistBound K) : UniformMean (fun _ => atom) 1 :=
  uniform_of_sequence fun _ _ _ _ => atom_limit hK hT

theorem uniform_arithmetic (hs : 1/10 ≤ s) (hK : 0 < K) (hT : TwistBound K)
    (hF : obeys s C cs F) :
    UniformMean (fun X => arithmetic X s F) (signedMean s cs) :=
  uniform_of_sequence fun _ _ _ _ => arithmetic_lim hs hK hT hF

theorem uniform_gap (hs : 1/10 ≤ s) (hK : 0 < K) (hT : TwistBound K)
    (hF : obeys s C cs F) :
    UniformMean (fun X n => |arithmetic X s F n - atom n|) (total s cs) :=
  uniform_of_sequence fun _ _ _ _ => arithmetic_gap_lim hs hK hT hF

end
end AdjacentPair.Ord

end FileOrdMean

section FileOrdGrid

/-! Localized ordinary means on the wheel grid. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox
open scoped Classical Topology
noncomputable section

variable {X q : ℕ} {a b c ε m : ℝ} {u : ZMod q} {V : ℕ → ℝ}

def errSum (X : ℕ) {q : ℕ} (u : ZMod q) (V : ℕ → ℝ) (m a b : ℝ) :=
  (q.totient:ℝ) * Real.log X * (∑ n ∈ numClass u a b, V n) - m*(b-a)

def wideSegment (X : ℕ) (a b : ℝ) : Prop :=
  (X:ℝ)/16 ≤ a ∧ b ≤ 4*X ∧ X/5 ≤ b-a

theorem errSum_add (hab : a ≤ b) (hbc : b ≤ c) :
    errSum X u V m a c = errSum X u V m a b + errSum X u V m b c := by
  have hu : numClass u a c = numClass u a b ∪ numClass u b c := by
    have h1 := Nat.floor_mono hab
    have h2 := Nat.floor_mono hbc
    ext n
    simp only [numClass,mem_filter,mem_Ioc,mem_union]
    by_cases h : (n:ZMod q) = u <;> simp [h]
    omega
  have hd : Disjoint (numClass u a b) (numClass u b c) := by
    rw [disjoint_left]
    intro n h h'
    exact (mem_Ioc.mp (mem_filter.mp h').1).1.not_ge (mem_Ioc.mp (mem_filter.mp h).1).2
  unfold errSum
  rw [hu,sum_union hd]
  ring

theorem errSum_segment (hab : segment X a b)
    (h : |normSum X u a b V - m| ≤ ε) : |errSum X u V m a b| ≤ ε*(b-a) := by
  have h0 := sub_pos.mpr hab.2.2.1
  have he : errSum X u V m a b = (normSum X u a b V - m)*(b-a) := by
    unfold errSum normSum primeScale
    field_simp
  rw [he,abs_mul,abs_of_pos h0]
  exact mul_le_mul_of_nonneg_right h h0.le

theorem errSum_split (hX : 0 < X) (he : 40 ≤ scale X)
    (h : ∀ a b : ℝ, segment X a b → |normSum X u a b V - m| ≤ ε)
    (k : ℕ) (ha : (X:ℝ)/16 ≤ a) (hb : b ≤ 4*X)
    (hl : (X:ℝ)/320 * 2^k ≤ b-a) (hu : b-a ≤ (X:ℝ)/16 * 2^k) :
    |errSum X u V m a b| ≤ ε*(b-a) := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero,mul_one] at hl hu
    have ht : 0 < (X:ℝ) := by exact_mod_cast hX
    have hs : segment X a b := by
      refine ⟨ha,hb,by linarith,by linarith,?_⟩
      have hscale : 1280 ≤ scale X ^ 2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hscale (by linarith : 0 ≤ b-a)]
    exact errSum_segment hs (h a b hs)
  | succ k ih =>
    rw [pow_succ] at hl hu
    have h0 : 0 ≤ (X:ℝ)/320 * 2 * 2^k := by positivity
    have h1 : a ≤ (a+b)/2 := by linarith
    have h2 : (a+b)/2 ≤ b := by linarith
    rw [errSum_add h1 h2]
    refine (abs_add_le _ _).trans ?_
    calc
      _ ≤ ε*((a+b)/2-a) + ε*(b-(a+b)/2) := add_le_add
        (ih ha (h2.trans hb) (by linarith) (by linarith))
          (ih (ha.trans h1) hb (by linarith) (by linarith))
      _ = _ := by ring

theorem errSum_wide (hX : 0 < X) (he : 40 ≤ scale X)
    (h : ∀ a b : ℝ, segment X a b → |normSum X u a b V - m| ≤ ε)
    (hw : wideSegment X a b) : |errSum X u V m a b| ≤ ε*(b-a) := by
  obtain ⟨ha,hb,hl⟩ := hw
  exact errSum_split hX he h 6 ha hb (by linarith) (by linarith)

variable {r l z : ℤ}

def gridA (l : ℤ) := (l-1).natAbs
def gridB (r : ℤ) := r.natAbs

theorem int_unit {q : ℕ} (hz : Int.gcd z q = 1) : IsUnit (z : ZMod q) := by
  have hh : IsUnit ((z.natAbs:ℕ) : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    simpa [Int.gcd,Nat.Coprime] using hz
  rw [← Int.cast_natCast,Int.natCast_natAbs] at hh
  rcases le_total 0 z with h|h
  · rwa [abs_of_nonneg h] at hh
  · rw [abs_of_nonpos h,Int.cast_neg] at hh
    simpa using hh.neg

theorem grid_eq (hl : 1 ≤ l) (hr : 0 ≤ r) :
    Walk.grid q z l r =
      (numClass (z:ZMod q) (gridA l) (gridB r)).map Nat.castEmbedding := by
  ext x
  simp only [Walk.grid,numClass,mem_filter,mem_Icc,Finset.mem_map,mem_Ioc,Nat.floor_natCast,
    Nat.castEmbedding_apply,gridA,gridB]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    have hx : 0 ≤ x := by omega
    refine ⟨x.natAbs,⟨⟨by omega,by omega⟩,?_⟩,Int.natAbs_of_nonneg hx⟩
    rwa [← Int.cast_natCast,Int.natAbs_of_nonneg hx,ZMod.intCast_eq_intCast_iff]
  · rintro ⟨n,⟨⟨h1,h2⟩,h3⟩,rfl⟩
    exact ⟨⟨by omega,by omega⟩,by rwa [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]⟩

theorem grid_wide (hX : 16 ≤ X) (h : Walk.Endpoints X q z l r) :
    1 ≤ l ∧ 0 ≤ r ∧ gridA l ≤ gridB r ∧ wideSegment X (gridA l) (gridB r) := by
  obtain ⟨hl,hr,hw,_⟩ := h
  refine ⟨by omega,by omega,by unfold gridA gridB; omega,?_,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 16)]
    exact_mod_cast (show X ≤ gridA l*16 by unfold gridA; omega)
  · exact_mod_cast (show gridB r ≤ 4*X by unfold gridB; omega)
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5),← Nat.cast_sub (show gridA l ≤ gridB r by
      unfold gridA gridB; omega)]
    exact_mod_cast (show X ≤ (gridB r - gridA l)*5 by unfold gridA gridB; omega)

theorem numClass_card {A B : ℕ} (hq : 0 < q) (hAB : A ≤ B) :
    |(q:ℝ) * (numClass u A B).card - ((B:ℝ)-A)| ≤ q := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hs : numClass u A B = (Ioc A B).filter fun n => n ≡ u.val [MOD q] := by
    ext n
    simp only [numClass,mem_filter,Nat.floor_natCast,
      ← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  rw [hs]
  have h := mul_le_mul_of_nonneg_left (card_modEq_Ioc_sub_abs_le A B q u.val hq hAB)
    (Nat.cast_nonneg q : 0 ≤ (q:ℝ))
  rw [mul_one] at h
  have he : (B:ℝ)-A = (q:ℝ)*(((B:ℝ)-A)/q) := (mul_div_cancel₀ _ (by positivity)).symm
  rw [he,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg q)]
  exact h

theorem wheel_mul_bound (C : ℝ) : ∀ᶠ X : ℕ in atTop, C * wheel X ≤ (X:ℝ) := by
  have h := (tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [wheel_small (show (0:ℝ) < 1/2 by norm_num),h.eventually_ge_atTop C,
    eventually_gt_atTop (0:ℕ)] with X hX hX' hx
  change C ≤ (X:ℝ)^(1/2:ℝ) at hX'
  refine (mul_le_mul hX' hX (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [← Real.rpow_add (by positivity)]
  norm_num

theorem normalized_grid_eq (hl : 1 ≤ l) (hr : 0 ≤ r) :
    Walk.avg (Walk.grid q z l r) (normalized X q V) =
      ((q.totient:ℝ) * Real.log X * (∑ n ∈ numClass (z:ZMod q) (gridA l) (gridB r), V n)) /
        ((q:ℝ) * (numClass (z:ZMod q) (gridA l) (gridB r)).card) := by
  rw [Walk.avg,grid_eq hl hr,card_map,sum_map]
  simp only [normalized,Nat.castEmbedding_apply,Int.natAbs_natCast,← mul_sum]
  ring

theorem grid_ratio_bound {X Q D N A : ℝ} (hX : 0 < X)
    (hD : X/5 ≤ D) (hQ : 10*Q ≤ X) (hm : 20*|m| * Q ≤ ε*X)
    (hε : 0 < ε) (hN : |N-D| ≤ Q) (hA : |A - m*D| ≤ ε/4 * D) :
    |A/N-m| ≤ ε := by
  have hN' := abs_le.mp hN
  have hN0 : 0 < N := by linarith
  rw [div_sub' hN0.ne',abs_div,abs_of_pos hN0,div_le_iff₀ hN0]
  calc
    _ = |(A - m*D) - m*(N-D)| := by ring_nf
    _ ≤ |A-m*D| + |m*(N-D)| := by exact abs_sub _ _
    _ ≤ ε/4 * D + |m| * Q := by
      rw [abs_mul]
      exact add_le_add hA (mul_le_mul_of_nonneg_left hN (abs_nonneg _))
    _ ≤ _ := by nlinarith only [hm,mul_le_mul_of_nonneg_left hD hε.le,
      mul_le_mul_of_nonneg_left hQ hε.le,mul_le_mul_of_nonneg_left hN'.1 hε.le]

theorem grid_mean {F : ℕ → ℕ → ℝ} (h : UniformMean F m) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ z l r : ℤ, Walk.Endpoints X (wheel X) z l r →
      |Walk.avg (Walk.grid (wheel X) z l r) (normalized X (wheel X) (F X)) - m| ≤ ε := by
  filter_upwards [h (ε/4) (by positivity),eventually_ge_atTop (16:ℕ),
    scale_lim.eventually_ge_atTop 40,wheel_mul_bound 10,wheel_mul_bound (20*|m|/ε)]
      with X hh hx he hw hm
  intro z l r hs
  obtain ⟨hl,hr,hAB,hseg⟩ := grid_wide hx hs
  have hu := int_unit hs.2.2.2
  have hA := errSum_wide (by omega : 0 < X) he (hh _ (dvd_refl _) _ hu) hseg
  rw [normalized_grid_eq hl hr]
  rw [div_mul_eq_mul_div,div_le_iff₀ hε,mul_comm (X:ℝ) ε] at hm
  exact grid_ratio_bound (by exact_mod_cast (show 0 < X by omega) : 0 < (X:ℝ))
    hseg.2.2 hw hm hε (numClass_card (wheel_pos X) hAB) hA

theorem normalized_gap (X W : ℕ) (V : ℕ → ℝ) :
    normalized X W (fun n => |V n - atom n|) =
      (fun x => |normalized X W V x - Walk.primeCol X W x|) := by
  rw [← normalized_atom]
  ext x
  have h0 : 0 ≤ (W.totient:ℝ)/W * Real.log X :=
    mul_nonneg (by positivity) (Real.log_natCast_nonneg _)
  simp only [normalized,← mul_sub,abs_mul,abs_of_nonneg h0]

theorem arithmetic_O5 {s K C : ℝ} {cs : List Shares.Column} {F : WeightFamily}
    (hs : 1/10 ≤ s) (hK : 0 < K) (hT : TwistBound K)
    (hF : obeys s C cs F) (hc : Shares.total s cs < 1) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Walk.O5 X (wheel X) ((1 - Shares.total s cs)/2)
      (signedMean s cs) ε (normalized X (wheel X) (arithmetic X s F)) := by
  filter_upwards [grid_mean (uniform_atom hK hT) hε,
    grid_mean (uniform_arithmetic hs hK hT hF) hε,
    grid_mean (uniform_gap hs hK hT hF) (half_pos (sub_pos.mpr hc))] with X hp hv hg
  intro a l r h
  have hp' := hp a l r h
  have hg' := hg a l r h
  rw [normalized_atom] at hp'
  rw [normalized_gap] at hg'
  exact ⟨hp',hv a l r h,by linarith [(abs_le.mp hg').2]⟩

end
end AdjacentPair.Ord

end FileOrdGrid

section FileOrdPeriodic

/-! Complete periods and conditional means of the reduced residue density. -/
namespace AdjacentPair.Ord
open Finset
open scoped Classical
noncomputable section

def roll (q : ℕ) (F : ℤ → ℂ) (z : ℤ) : ℂ := ∑ j ∈ range q, F (z + j)

theorem roll_add (q r : ℕ) (F : ℤ → ℂ) (z : ℤ) :
    roll (q + r) F z = roll q F z + roll r F (z + q) := by
  simp only [roll, sum_range_add, Nat.cast_add, add_assoc]

theorem roll_eq {q : ℕ} {F : ℤ → ℂ} (hf : Function.Periodic F (q : ℤ)) (z : ℤ) :
    roll q F z = roll q F 0 := by
  have he : Function.Periodic (roll q F) 1 := by
    intro y
    have h := roll_add q 1 F y
    rw [Nat.add_comm,roll_add] at h
    simp only [roll, sum_range_one, Nat.cast_zero, add_zero, Nat.cast_one, hf y] at h
    exact add_left_cancel (h.trans (add_comm _ _))
  simpa using he.int_mul_eq z

theorem roll_mul {q : ℕ} {F : ℤ → ℂ} (hf : Function.Periodic F (q : ℤ))
    (z : ℤ) (k : ℕ) : roll (q * k) F z = k * roll q F 0 := by
  induction k with
  | zero => simp [roll]
  | succ k ih =>
    rw [Nat.mul_succ, roll_add, ih, roll_eq hf (z + ↑(q*k)), Nat.cast_succ, add_mul, one_mul]

theorem roll_zero_bound {q : ℕ} {F : ℤ → ℂ} {B : ℝ} (hq : 0 < q)
    (hf : Function.Periodic F (q : ℤ)) (hz : roll q F 0 = 0) (hF : ∀ z, ‖F z‖ ≤ B)
    (N : ℕ) (z : ℤ) : ‖roll N F z‖ ≤ q * B := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hF 0)
  conv_lhs => rw [← Nat.div_add_mod N q, roll_add, roll_mul hf, hz, mul_zero, zero_add]
  unfold roll
  refine (norm_sum_le _ _).trans ((sum_le_sum fun _ _ => hF _).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt N hq).le) hb

theorem period_dvd {α : Type*} {q r : ℕ} {F : ℤ → α} (hf : Function.Periodic F (q : ℤ))
    (h : q ∣ r) : Function.Periodic F (r : ℤ) := by
  obtain ⟨j,rfl⟩ := h
  rw [Nat.cast_mul, mul_comm]
  exact hf.nat_mul j

theorem period_gcd {α : Type*} {q r : ℕ} {F : ℤ → α} (hf : Function.Periodic F (q : ℤ))
    (hr : Function.Periodic F (r : ℤ)) : Function.Periodic F (Nat.gcd q r : ℤ) := by
  rw [Nat.gcd_eq_gcd_ab, mul_comm (q : ℤ), mul_comm (r : ℤ)]
  exact (hf.int_mul _).add_period (hr.int_mul _)

theorem period_congr {α : Type*} {q : ℕ} {F : ℤ → α} (hf : Function.Periodic F (q : ℤ))
    {a b : ℤ} (he : (a : ZMod q) = b) : F a = F b := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp he)
  have h : b = a + k * q := by linarith
  rw [h]
  simpa using (hf.int_mul k a).symm

theorem range_zmod {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ j ∈ range q, f j = ∑ j : ZMod q, f j := by
  refine sum_bij (fun j _ => (j : ZMod q)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro j hj k hk h
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hj), ZMod.val_natCast_of_lt (mem_range.mp hk)]
      using congrArg ZMod.val h
  · intro u _
    exact ⟨u.val,mem_range.mpr (ZMod.val_lt _),ZMod.natCast_zmod_val _⟩

def pCell (q : ℕ) (z : ℤ) : ℂ :=
  if IsUnit (z : ZMod q) then (q : ℂ) / q.totient else 0

theorem pCell_nat (q n : ℕ) : pCell q n = unitDensity q n := by
  simp [pCell,unitDensity,ZMod.isUnit_iff_coprime]

theorem pCell_period (q : ℕ) : Function.Periodic (pCell q) (q : ℤ) := by
  intro z
  simp [pCell]

theorem pCell_bound (q : ℕ) (z : ℤ) : ‖pCell q z‖ ≤ (q : ℝ) / q.totient := by
  unfold pCell
  split
  · rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  · rw [norm_zero]; positivity

theorem pCell_sum {q : ℕ} (hq : 0 < q) : roll q (pCell q) 0 = (q : ℂ) := by
  have hp : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
  simp only [roll,zero_add,pCell_nat,unitDensity,Nat.coprime_comm (m := q)]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (q.totient : ℂ) * (q / q.totient) = q
  field_simp

def stepTotal (q d : ℕ) (z : ℤ) := ∑ i ∈ range q, pCell q (z + (d : ℤ) * i)

theorem step_period {q d : ℕ} : Function.Periodic (stepTotal q d) (Nat.gcd q d : ℤ) := by
  apply period_gcd
  · intro z
    unfold stepTotal
    exact sum_congr rfl fun i _ => by rw [add_right_comm,pCell_period q]
  · intro z
    have hp : Function.Periodic (fun k : ℤ => pCell q (z + (d : ℤ)*k)) (q : ℤ) := by
      intro k
      dsimp only
      rw [mul_add, ← add_assoc, (pCell_period q).nat_mul d]
    simpa only [roll, zero_add, mul_add, mul_one, ← add_assoc, stepTotal] using roll_eq hp 1

theorem step_zmod {q : ℕ} [NeZero q] (d : ℕ) (z : ℤ) :
    stepTotal q d z = ∑ x : ZMod q,
      if IsUnit ((z : ZMod q) + d*x) then (q : ℂ) / q.totient else 0 := by
  rw [← range_zmod]
  simp [stepTotal, pCell]

theorem step_unit {q : ℕ} [NeZero q] (d : ℕ) (z : ℤ) (hz : IsUnit (z : ZMod q)) :
    stepTotal q d z = stepTotal q d 1 := by
  rw [step_zmod, step_zmod]
  symm
  refine Fintype.sum_equiv hz.unit.mulLeft _ _ fun x => ?_
  change (if IsUnit ((↑(1:ℤ) : ZMod q) + d * x) then _ else _) =
    (if IsUnit ((z : ZMod q) + d * ((z : ZMod q) * x)) then _ else _)
  rw [Int.cast_one, show (z : ZMod q) + d * ((z : ZMod q) * x) =
    (z : ZMod q) * (1 + d * x) by ring]
  simp only [IsUnit.mul_iff, and_iff_right hz]

theorem step_branch {q : ℕ} [NeZero q] (d : ℕ) (z : ℤ) :
    stepTotal q d z =
      if IsUnit (z : ZMod (Nat.gcd q d)) then stepTotal q d 1 else 0 := by
  let g := Nat.gcd q d
  have hg : g ∣ q := Nat.gcd_dvd_left _ _
  let R := ZMod.castHom hg (ZMod g)
  split
  next hz =>
    obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective hg hz.unit
    obtain ⟨k,hk⟩ := ZMod.intCast_surjective (u : ZMod q)
    have hr : (k : ZMod g) = z := by
      rw [← map_intCast R, hk]
      exact congrArg Units.val hu
    rw [← period_congr step_period hr, step_unit d k (by rw [hk]; exact u.isUnit)]
  next hz =>
    apply sum_eq_zero
    intro i hi
    unfold pCell
    apply ite_eq_right
    intro hh
    have hs : IsUnit (R ((z + (d : ℤ)*i : ℤ) : ZMod q)) := hh.map R
    have he : (d : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_right _ _)
    apply hz
    rw [map_intCast] at hs
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,he,zero_mul,add_zero] using hs

theorem step_mean {q : ℕ} (hq : 0 < q) (d : ℕ) (z : ℤ) :
    stepTotal q d z = q * pCell (Nat.gcd q d) z := by
  have : NeZero q := ⟨hq.ne'⟩
  let g := Nat.gcd q d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  let c := stepTotal q d 1 * ((g.totient : ℂ) / g)
  have hc (x : ℤ) : stepTotal q d x = c * pCell g x := by
    have hp : (g.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hg).ne'
    have hg' : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    rw [step_branch]
    unfold pCell c
    split
    · field_simp
    · rw [mul_zero]
  have hg₀ : roll q (pCell g) 0 = (q : ℂ) := by
    obtain ⟨k,hk⟩ : g ∣ q := Nat.gcd_dvd_left q d
    conv_lhs => arg 1; rw [hk]
    rw [roll_mul (pCell_period g), pCell_sum hg, mul_comm, ← Nat.cast_mul, ← hk]
  have hq₀ : roll q (stepTotal q d) 0 = (q : ℂ) * q := by
    unfold roll stepTotal
    rw [sum_comm]
    have e (j : ℕ) : (∑ i ∈ range q, pCell q (0 + (i:ℤ) + (d:ℤ)*j)) = (q : ℂ) := by
      simpa only [roll, zero_add, add_zero, add_comm] using
        (roll_eq (pCell_period q) ((d:ℤ)*j)).trans (pCell_sum hq)
    simp_rw [e]
    rw [sum_const,card_range,nsmul_eq_mul]
  have h : c = q := by
    unfold roll at hq₀
    simp_rw [hc,← mul_sum] at hq₀
    rw [show (∑ i ∈ range q, pCell g (0 + i)) = (q:ℂ) from hg₀] at hq₀
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hq.ne') hq₀
  rw [hc,h]

theorem step_mean_mul {q Q : ℕ} (hq : 0 < q) (h : q ∣ Q) (d : ℕ) (z : ℤ) :
    (∑ i ∈ range Q, pCell q (z + (d : ℤ)*i)) = Q * pCell (Nat.gcd q d) z := by
  have hp : Function.Periodic (fun k : ℤ => pCell q (z + (d : ℤ)*k)) (q : ℤ) := by
    intro k
    dsimp only
    rw [mul_add, ← add_assoc, (pCell_period q).nat_mul d]
  obtain ⟨k,rfl⟩ := h
  have he := roll_mul hp 0 k
  simp only [roll,zero_add] at he
  rw [he,show (∑ i ∈ range q, pCell q (z + (d : ℤ)*i)) = _ from step_mean hq d z,
    ← mul_assoc, mul_comm (k:ℂ), Nat.cast_mul]

theorem pCell_conj (q : ℕ) (z : ℤ) : (starRingEnd ℂ) (pCell q z) = pCell q z := by
  unfold pCell
  split <;> simp

end
end AdjacentPair.Ord

end FileOrdPeriodic

section FileOrdModel

/-! A finite model of the reduced residue weights. The divisor projections
commute with averaging along any progression of step divisible by the wheel. -/
namespace AdjacentPair.Ord
open Finset ArithmeticFunction
open scoped Classical
noncomputable section

def component (W r : ℕ) (z : ℤ) : ℂ :=
  ∑ j ∈ r.divisors, (moebius (r/j) : ℂ) * pCell (W*j) z

def model (W U : ℕ) (z : ℤ) : ℂ := ∑ r ∈ Icc 1 U, component W r z

theorem component_inversion (W : ℕ) (z : ℤ) {r : ℕ} (hr : 0 < r) :
    ∑ j ∈ r.divisors, component W j z = pCell (W*r) z := by
  refine (sum_eq_iff_sum_mul_moebius_eq (f := fun j => component W j z)
    (g := fun j => pCell (W*j) z)).mpr (fun n _ => ?_) r hr
  exact Nat.sum_divisorsAntidiagonal' (fun i j => (moebius i : ℂ) * pCell (W*j) z)

theorem component_gcd (W : ℕ) (z : ℤ) {r : ℕ} (hr : 0 < r) (q : ℕ) :
    (∑ j ∈ r.divisors, (moebius (r/j) : ℂ) * pCell (W*Nat.gcd j q) z) =
      if r ∣ q then component W r z else 0 := by
  rw [← Nat.sum_divisorsAntidiagonal' (fun i j => (moebius i : ℂ) * pCell (W*Nat.gcd j q) z)]
  refine (sum_eq_iff_sum_mul_moebius_eq (f := fun j => if j ∣ q then component W j z else 0)
    (g := fun j => pCell (W*Nat.gcd j q) z)).mp (fun n hn => ?_) r hr
  have hg := Nat.gcd_pos_of_pos_left q hn
  have he : n.divisors.filter (fun j => j ∣ q) = (Nat.gcd n q).divisors := by
    ext j
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hg.ne',hn.ne']
  rw [← sum_filter,he,component_inversion W z hg]

theorem component_period (W r : ℕ) : Function.Periodic (component W r) ((W*r : ℕ) : ℤ) := by
  intro z
  refine sum_congr rfl fun j hj => ?_
  rw [period_dvd (pCell_period (W*j)) (Nat.mul_dvd_mul_left W (Nat.dvd_of_mem_divisors hj))]

theorem pCell_simple {q : ℕ} (hq : 0 < q) (z : ℤ) : ‖pCell q z‖ ≤ (q : ℝ) := by
  have ht := Nat.totient_pos.mpr hq
  exact (pCell_bound _ _).trans (div_le_self (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr ht))

theorem component_bound {W r : ℕ} (hW : 0 < W) (z : ℤ) :
    ‖component W r z‖ ≤ (W : ℝ) * r^2 := by
  unfold component
  refine (norm_sum_le _ _).trans ?_
  have h (j : ℕ) (hj : j ∈ r.divisors) :
      ‖(moebius (r/j) : ℂ) * pCell (W*j) z‖ ≤ (W : ℝ) * r := by
    have hm : ‖(moebius (r/j) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (abs_moebius_le_one (n := r/j))
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hm).trans
      ((pCell_simple (Nat.mul_pos hW (Nat.pos_of_mem_divisors hj)) z).trans ?_)
    exact_mod_cast Nat.mul_le_mul_left W (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hj).2) (Nat.dvd_of_mem_divisors hj))
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.card_divisors_le_self r))
    (by positivity)).trans_eq ?_
  ring

theorem component_conj (W r : ℕ) (z : ℤ) :
    (starRingEnd ℂ) (component W r z) = component W r z := by
  simp [component,pCell_conj]

theorem component_mean {W r : ℕ} (hW : 0 < W) (hr : 0 < r) (q : ℕ) (z : ℤ) :
    (∑ i ∈ range (W*r), component W r (z + ((W*q : ℕ) : ℤ)*i)) =
      (W*r : ℕ) * (if r ∣ q then component W r z else 0) := by
  rw [← component_gcd W z hr q]
  unfold component
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum,
    step_mean_mul (Nat.mul_pos hW (Nat.pos_of_mem_divisors hj))
      (Nat.mul_dvd_mul_left W (Nat.dvd_of_mem_divisors hj)),
    Nat.gcd_mul_left, mul_left_comm]

theorem component_partial {W r : ℕ} (hW : 0 < W) (hr : 0 < r) {q : ℕ} (h : ¬ r ∣ q)
    (z : ℤ) (N : ℕ) :
    ‖∑ i ∈ range N, component W r (z + ((W*q : ℕ) : ℤ)*i)‖ ≤
      (W : ℝ)^2 * r^3 := by
  let F (k : ℤ) := component W r (z + ((W*q : ℕ) : ℤ)*k)
  have hp : Function.Periodic F ((W*r : ℕ) : ℤ) := by
    intro k
    unfold F
    rw [mul_add,← add_assoc,(component_period W r).nat_mul (W*q)]
  have hz : roll (W*r) F 0 = 0 := by
    simp only [roll, F, zero_add, component_mean hW hr q z, h, ite_false, mul_zero]
  have he := roll_zero_bound (Nat.mul_pos hW hr) hp hz (fun _ => component_bound hW _) N 0
  simp only [roll,F,zero_add,Nat.cast_mul] at he
  exact he.trans_eq (by ring)

theorem model_diff {q U : ℕ} (hq : 0 < q) (hU : q ≤ U) (W : ℕ) (z : ℤ) :
    model W U z - pCell (W*q) z =
      ∑ r ∈ (Icc 1 U).filter (fun r => ¬ r ∣ q), component W r z := by
  have h : (Icc 1 U).filter (fun r => r ∣ q) = q.divisors := by
    ext r
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hq.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hq,
      (Nat.le_of_dvd hq h.1).trans hU⟩,h.1⟩⟩
  have he := sum_filter_add_sum_filter_not (Icc 1 U) (fun r => r ∣ q) (fun r => component W r z)
  rw [h, component_inversion W z hq] at he
  rw [model, ← he, add_sub_cancel_left]

theorem model_partial {W U q : ℕ} (hW : 0 < W) (hq : 0 < q) (hU : q ≤ U)
    (z : ℤ) (N : ℕ) :
    ‖∑ i ∈ range N, (model W U (z + ((W*q : ℕ) : ℤ)*i) -
      pCell (W*q) (z + ((W*q : ℕ) : ℤ)*i))‖ ≤ (W : ℝ)^2 * U^4 := by
  simp_rw [model_diff hq hU]
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ?_
  have h (r : ℕ) (hr : r ∈ (Icc 1 U).filter (fun r => ¬ r ∣ q)) :
      ‖∑ i ∈ range N, component W r (z + ((W*q : ℕ) : ℤ)*i)‖ ≤ (W : ℝ)^2 * U^3 := by
    obtain ⟨hr₁,hr₂⟩ := mem_filter.mp hr
    obtain ⟨hr₃,hr₄⟩ := mem_Icc.mp hr₁
    exact (component_partial hW hr₃ hr₂ z N).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hr₄) _) (sq_nonneg _))
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : ((Icc 1 U).filter (fun r => ¬ r ∣ q)).card ≤ U :=
    (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans_eq (by ring)

def modelPrimitive (W U q n : ℕ) : ℂ :=
  ∑ i ∈ range (n / (W*q)), (model W U ((n % (W*q) : ℕ) + ((W*q : ℕ) : ℤ)*i) -
      pCell (W*q) ((n % (W*q) : ℕ) + ((W*q : ℕ) : ℤ)*i))

theorem primitive_bound {W U q : ℕ} (hW : 0 < W) (hq : 0 < q) (hU : q ≤ U) (n : ℕ) :
    ‖modelPrimitive W U q n‖ ≤ (W : ℝ)^2 * U^4 :=
  model_partial hW hq hU _ _

theorem primitive_diff {W q : ℕ} (hW : 0 < W) (hq : 0 < q) (U n : ℕ) :
    modelPrimitive W U q (n + W*q) - modelPrimitive W U q n =
      model W U n - pCell (W*q) n := by
  unfold modelPrimitive
  rw [Nat.add_mod_right, Nat.add_div_right _ (Nat.mul_pos hW hq), sum_range_succ, add_sub_cancel_left]
  rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div]

end
end AdjacentPair.Ord

end FileOrdModel
