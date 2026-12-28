import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdClass
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesMass
import Mathlib

section FileOrdQuantile

/-! Logarithmic cells of exact prime reciprocal mass. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Erdos970.Mertens MeasureTheory
open scoped Classical Topology
noncomputable section


def pEdge (X : ℕ) (t : ℝ) : ℝ :=
  Real.exp (recip 0 t - (Real.log (Real.log X) + M))

theorem pEdge_pos (X : ℕ) (t : ℝ) : 0 < pEdge X t := Real.exp_pos _

theorem pEdge_mono (X : ℕ) : Monotone (pEdge X) := by
  intro t u htu
  apply Real.exp_le_exp.mpr
  apply sub_le_sub_right
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨h, h0, h1⟩ := mem_primesIn.mp hp
    exact mem_primesIn.mpr ⟨h,h0,h1.trans htu⟩
  · exact fun p _ _ => by positivity

theorem pEdge_floor (X : ℕ) {t : ℝ}  : pEdge X ⌊t⌋₊ = pEdge X t := by
  simp [pEdge,recip,primesIn_eq_filter le_rfl]

theorem pEdge_lim {s : ℝ} (hs : 0 < s) :
    Tendsto (fun X : ℕ => pEdge X ((X:ℝ)^s)) atTop (𝓝 s) := by
  have he := mertens_error.comp ((tendsto_rpow_atTop hs).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h := (tendsto_const_nhds (x := Real.log s) |>.add he).rexp
  rw [add_zero,Real.exp_log hs] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with X hX
  have h1 : 1 < (X:ℝ) := by exact_mod_cast hX
  unfold pEdge recip
  rw [primesIn_eq_filter le_rfl,Nat.floor_zero,sum_prime_div_eq,
    Real.log_rpow (by linarith : 0 < (X:ℝ)),Real.log_mul hs.ne' (Real.log_pos h1).ne']
  simp only [Function.comp_apply]
  congr 1
  ring

def pCellSet (X p : ℕ) := Set.Ioc (pEdge X ((p - 1 : ℕ) : ℝ)) (pEdge X p)

theorem pCell_unique {X p q : ℕ} {z : ℝ} (hp : z ∈ pCellSet X p)
    (hq : z ∈ pCellSet X q) : p = q := by
  rcases lt_trichotomy p q with h|h|h
  · exact False.elim (hq.1.not_ge (hp.2.trans (pEdge_mono X
      (by exact_mod_cast (show p ≤ q - 1 by omega)))))
  · exact h
  · exact False.elim (hp.1.not_ge (hq.2.trans (pEdge_mono X
      (by exact_mod_cast (show q ≤ p - 1 by omega)))))

theorem pEdge_step (X p : ℕ) :
    Real.log (pEdge X p) - Real.log (pEdge X ((p - 1 : ℕ) : ℝ)) =
      if p.Prime then 1 / (p:ℝ) else 0 := by
  have hp : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  have he : primesIn ((p-1:ℕ):ℝ) p = if p.Prime then {p} else ∅ := by
    ext n
    rw [mem_primesIn]
    split_ifs with h
    · rw [mem_singleton]
      constructor
      · intro ⟨_,h1,h2⟩
        norm_cast at h1 h2
        omega
      · rintro rfl
        exact ⟨h,by exact_mod_cast (show n-1 < n from Nat.sub_lt h.pos one_pos),le_rfl⟩
    · simp only [notMem_empty,iff_false]
      rintro ⟨hn,h1,h2⟩
      norm_cast at h1 h2
      exact h (by rwa [show p = n by omega])
  have hr := recip_eq hp
  unfold recip at hr
  unfold pEdge recip
  rw [Real.log_exp,Real.log_exp,primesIn_eq_filter le_rfl,primesIn_eq_filter le_rfl,
    Nat.floor_zero,sum_prime_div_eq,sum_prime_div_eq]
  rw [← show (if p.Prime then 1/(p:ℝ) else 0) =
      ∑ n ∈ primesIn ((p-1:ℕ):ℝ) p, 1/(n:ℝ) by rw [he]; split <;> simp] at hr
  linarith

theorem pCell_prime {X p : ℕ} {z : ℝ} (hz : z ∈ pCellSet X p) : p.Prime := by
  by_contra h
  have h1 := pEdge_step X p
  simp only [h, ↓reduceIte] at h1
  exact (Real.log_lt_log (pEdge_pos _ _) (hz.1.trans_le hz.2)).ne (sub_eq_zero.mp h1).symm

theorem pCell_exists {X : ℕ} {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : pEdge X a < z) (h₂ : z ≤ pEdge X b) :
    ∃ p ∈ primesIn a b, z ∈ pCellSet X p := by
  have h : z ≤ pEdge X ⌊b⌋₊ := by rwa [pEdge_floor X]
  have he : ∃ n : ℕ, z ≤ pEdge X n := ⟨_,h⟩
  let p := Nat.find he
  have hp : z ≤ pEdge X p := Nat.find_spec he
  have hpa : a < p := lt_of_not_ge fun h' => h₁.not_ge (hp.trans (pEdge_mono X h'))
  have hpb := Nat.find_min' he h
  have hpos : 0 < p := by exact_mod_cast ha.trans_lt hpa
  have hmem : z ∈ pCellSet X p := ⟨lt_of_not_ge
    (Nat.find_min he (show p-1 < p from Nat.sub_lt hpos one_pos)),hp⟩
  exact ⟨p,mem_primesIn.mpr ⟨pCell_prime hmem,hpa,(Nat.le_floor_iff hb).mp hpb⟩,hmem⟩

def pQuant (X : ℕ) (z : ℝ) : ℕ :=
  if h : ∃ p, z ∈ pCellSet X p then h.choose else 0

theorem pQuant_eq {X p : ℕ} {z : ℝ} (hz : z ∈ pCellSet X p) : pQuant X z = p := by
  have h : ∃ p, z ∈ pCellSet X p := ⟨p,hz⟩
  simp only [pQuant, h, ↓reduceDIte]
  exact pCell_unique h.choose_spec hz

theorem pQuant_between {z a b : ℝ} (ha : 0 < a) (ha' : a < z) (hb : z < b) :
    ∀ᶠ X : ℕ in atTop, pQuant X z ∈ primesIn ((X:ℝ)^a) ((X:ℝ)^b) ∧
      z ∈ pCellSet X (pQuant X z) := by
  filter_upwards [(pEdge_lim ha).eventually (gt_mem_nhds ha'),
    (pEdge_lim (ha.trans (ha'.trans hb))).eventually (lt_mem_nhds hb)] with X h1 h2
  obtain ⟨p,hp,h⟩ := pCell_exists (by positivity) (by positivity) h1 (le_of_lt h2)
  rwa [pQuant_eq h, and_iff_left h]

def share (X p : ℕ) : ℝ := Real.log p / Real.log X

theorem share_lt {X p : ℕ} {a : ℝ} (hX : 1 < X) (hp : 0 < p) :
    a < share X p ↔ (X:ℝ)^a < p := by
  have h : (1:ℝ) < X := by exact_mod_cast hX
  rw [share, lt_div_iff₀ (Real.log_pos h),
    ← Real.log_rpow (by linarith : (0:ℝ) < X),Real.log_lt_log_iff (by positivity) (by positivity)]

theorem share_le {X p : ℕ} {a : ℝ} (hX : 1 < X) (hp : 0 < p) :
    share X p ≤ a ↔ (p:ℝ) ≤ (X:ℝ)^a := by
  exact le_iff_le_iff_lt_iff_lt.mpr (share_lt hX hp)

theorem share_quant_lim {z : ℝ} (hz : 0 < z) :
    Tendsto (fun X : ℕ => share X (pQuant X z)) atTop (𝓝 z) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hz0 : 0 < max (z/2) a := (show 0 < z/2 by linarith).trans_le (le_max_left _ _)
    filter_upwards [pQuant_between hz0 (max_lt (by linarith) ha) (lt_add_one z),
      eventually_gt_atTop (1:ℕ)] with X h hX
    obtain ⟨hp,hp',_⟩ := mem_primesIn.mp h.1
    exact (le_max_right _ _).trans_lt ((share_lt hX hp.pos).mpr hp')
  · intro b hb
    obtain ⟨a,hza,hab⟩ := exists_between hb
    filter_upwards [pQuant_between (show 0 < z/2 by linarith) (by linarith : z/2 < z) hza,
      eventually_gt_atTop (1:ℕ)] with X h hX
    obtain ⟨hp,_,hp'⟩ := mem_primesIn.mp h.1
    exact ((share_le hX hp.pos).mpr hp').trans_lt hab

def pTile (X p : ℕ) : ℝ → ℝ := (pCellSet X p).indicator fun z => z⁻¹

theorem integrable_pTile (X p : ℕ) : Integrable (pTile X p) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  apply IntegrableOn.mono_set _ Set.Ioc_subset_Icc_self
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_inv₀.mono fun t ht => (show t ≠ 0 from
    ((pEdge_pos _ _).trans_le ht.1).ne')

theorem integral_pTile (X : ℕ) {p : ℕ} (hp : p.Prime) :
    ∫ z, pTile X p z = 1/(p:ℝ) := by
  have hs := pEdge_step X p
  simp only [hp, ↓reduceIte] at hs
  rw [pTile,pCellSet,integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le
      (pEdge_mono X (show ((p-1:ℕ):ℝ) ≤ p by exact_mod_cast Nat.sub_le p 1)),
    integral_inv_of_pos (pEdge_pos _ _) (pEdge_pos _ _),
    Real.log_div (pEdge_pos _ _).ne' (pEdge_pos _ _).ne']
  exact hs

variable {d : ℕ}

def pTiles (X : ℕ) (p : Fin d → ℕ) (z : Fin d → ℝ) := ∏ i, pTile X (p i) (z i)

theorem integrable_pTiles (X : ℕ) (p : Fin d → ℕ) : Integrable (pTiles X p) :=
  Integrable.fintype_prod (μ := fun _ => volume) (f := fun i => pTile X (p i))
    fun i => integrable_pTile X (p i)

theorem integral_pTiles (X : ℕ) {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) :
    ∫ z, pTiles X p z = (∏ i, (p i:ℝ))⁻¹ := by
  unfold pTiles
  rw [integral_fintype_prod_volume_eq_prod (f := fun i => pTile X (p i))]
  simp_rw [fun i => integral_pTile X (hp i), one_div, Finset.prod_inv_distrib]

def primeTuples (X : ℕ) (a b : ℝ) (d : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ => primesIn ((X:ℝ)^a) ((X:ℝ)^b)

def tileSum (X : ℕ) (a b : ℝ) (F : (Fin d → ℕ) → ℝ) (z : Fin d → ℝ) : ℝ :=
  ∑ p ∈ primeTuples X a b d, pTiles X p z * F p

theorem integral_tileSum (X : ℕ) (a b : ℝ) (F : (Fin d → ℕ) → ℝ) :
    ∫ z, tileSum X a b F z = ∑ p ∈ primeTuples X a b d, F p / (∏ i, (p i:ℝ)) := by
  unfold tileSum
  rw [integral_finsetSum _ (fun p _ => (integrable_pTiles X p).mul_const (F p))]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_mul_const,integral_pTiles X
    (fun i => (mem_primesIn.mp (Fintype.mem_piFinset.mp hp i)).1),div_eq_mul_inv,mul_comm]


def shareBox (s : ℝ) (d : ℕ) : Set (Fin d → ℝ) :=
  Set.Icc (fun _ => s/2) (fun _ => 3)

def sample (X : ℕ) (s : ℝ) (F : (Fin d → ℕ) → ℝ) (z : Fin d → ℝ) : ℝ :=
  if pQuant X ∘ z ∈ primeTuples X s 2 d then F (pQuant X ∘ z) else 0

theorem pQuant_spec {X : ℕ} {z : ℝ} (hp : (pQuant X z).Prime) :
    z ∈ pCellSet X (pQuant X z) := by
  unfold pQuant at *
  split_ifs at * with h
  · exact h.choose_spec
  · exact (Nat.not_prime_zero hp).elim

theorem tileSum_sample (X : ℕ) (s : ℝ) (F : (Fin d → ℕ) → ℝ) (z : Fin d → ℝ) :
    tileSum X s 2 F z = sample X s F z / ∏ i, z i := by
  unfold tileSum sample
  have hneq (p : Fin d → ℕ) (hp : p ≠ pQuant X ∘ z) :
      pTiles X p z * F p = 0 := by
    have hn : ¬ ∀ i, z i ∈ pCellSet X (p i) :=
      fun h => hp (funext fun i => (pQuant_eq (h i)).symm)
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    unfold pTiles
    rw [prod_eq_zero (mem_univ i) (by exact Set.indicator_of_notMem hi _),zero_mul]
  split_ifs with h
  · rw [sum_eq_single_of_mem _ h (fun p _ hp => hneq p hp)]
    have hmem (i : Fin d) : z i ∈ pCellSet X ((pQuant X ∘ z) i) :=
      pQuant_spec (mem_primesIn.mp (Fintype.mem_piFinset.mp h i)).1
    unfold pTiles pTile
    simp_rw [fun i => Set.indicator_of_mem (hmem i) (fun t : ℝ => t⁻¹),
      Finset.prod_inv_distrib,div_eq_mul_inv]
    rw [mul_comm]
  · rw [zero_div]
    exact sum_eq_zero (fun p hp => hneq p (fun he => h (he ▸ hp)))

theorem sample_support {X : ℕ} {s : ℝ} (hl : s/2 < pEdge X ((X:ℝ)^s))
    (hu : pEdge X ((X:ℝ)^(2:ℝ)) < 3) (F : (Fin d → ℕ) → ℝ)
    (z : Fin d → ℝ) (hz : z ∉ shareBox s d) : sample X s F z = 0 := by
  unfold sample
  split_ifs with h
  swap
  · rfl
  exfalso
  apply hz
  have hs (i : Fin d) := mem_primesIn.mp (Fintype.mem_piFinset.mp h i)
  constructor
  · intro i
    have hlt := (Nat.floor_lt (by positivity)).mpr (hs i).2.1
    have hn : ⌊(X:ℝ)^s⌋₊ ≤ (pQuant X ∘ z) i - 1 := by omega
    have hh : pEdge X ((X:ℝ)^s) ≤ pEdge X ((((pQuant X ∘ z) i - 1 : ℕ)) : ℝ) := by
      rw [← pEdge_floor X (t := (X:ℝ)^s)]
      exact pEdge_mono X (by exact_mod_cast hn)
    exact (hl.trans_le hh).le.trans (pQuant_spec (z := z i) (hs i).1).1.le
  · intro i
    exact ((pQuant_spec (z := z i) (hs i).1).2.trans (pEdge_mono X (hs i).2.2)).trans hu.le

theorem sample_integrable (X : ℕ) (s : ℝ) (F : (Fin d → ℕ) → ℝ) :
    Integrable (fun z => sample X s F z / ∏ i, z i) := by
  simp_rw [← tileSum_sample]
  exact integrable_finsetSum _ fun p _ => (integrable_pTiles X p).mul_const (F p)

theorem tendsto_primeTuples {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    {F : ℕ → (Fin d → ℕ) → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hF : ∀ᶠ X : ℕ in atTop, ∀ p ∈ primeTuples X s 2 d, |F X p| ≤ C)
    (hf : ∀ᵐ z ∂volume.restrict (shareBox s d),
      Tendsto (fun X => sample X s (F X) z) atTop (𝓝 (f z))) :
    Tendsto (fun X : ℕ => ∑ p ∈ primeTuples X s 2 d, F X p / (∏ i, (p i:ℝ))) atTop
      (𝓝 (∫ z in shareBox s d, f z / ∏ i, z i)) := by
  have hmem := ae_restrict_mem (μ := volume)
    (show MeasurableSet (shareBox s d) from measurableSet_Icc)
  have h1 : Tendsto (fun X : ℕ => ∫ z in shareBox s d, sample X s (F X) z / ∏ i, z i) atTop
      (𝓝 (∫ z in shareBox s d, f z / ∏ i, z i)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C / (s/2)^d)
    · exact Eventually.of_forall fun X =>
        (sample_integrable X s (F X)).integrableOn.aestronglyMeasurable
    · filter_upwards [hF] with X hX
      filter_upwards [hmem] with z hz
      have hup : |sample X s (F X) z| ≤ C := by
        unfold sample
        split_ifs with h
        · exact hX _ h
        · rwa [abs_zero]
      have hlo : (s/2)^d ≤ ∏ i, z i := by
        simpa only [prod_const,card_univ,Fintype.card_fin] using Finset.prod_le_prod₀ (s := (univ : Finset (Fin d)))
          (f := fun _ => s/2) (g := z) (fun _ _ => by positivity) (fun i _ => hz.1 i)
      have hpos : 0 < (s/2)^d := by positivity
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (hpos.trans_le hlo)]
      exact div_le_div₀ hC hup hpos hlo
    · exact integrableOn_const (show volume (shareBox s d) ≠ ⊤ from
        isCompact_Icc.measure_lt_top.ne)
    · filter_upwards [hf] with z hz
      exact hz.div_const _
  apply h1.congr'
  filter_upwards [(pEdge_lim hs).eventually (lt_mem_nhds (show s/2 < s by linarith)),
    (pEdge_lim (show (0:ℝ) < 2 by norm_num)).eventually
      (gt_mem_nhds (show (2:ℝ) < 3 by norm_num))] with X hl hu
  rw [← integral_indicator (show MeasurableSet (shareBox s d) from measurableSet_Icc),
    ← integral_tileSum]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  rw [tileSum_sample]
  by_cases hz : z ∈ shareBox s d
  · exact Set.indicator_of_mem hz _
  · rw [Set.indicator_of_notMem hz,sample_support hl hu _ _ hz,zero_div]

end
end AdjacentPair.Ord

end FileOrdQuantile

section FileOrdWalls

/-! Null walls and stability of the marked prime shares. -/
namespace AdjacentPair.Ord
open Finset Filter MeasureTheory Shares
open scoped Classical Topology
noncomputable section

variable {d k : ℕ}


def flat (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (c : ℝ) (x y z : Fin d → ℝ), f (c • (x - y) + z) = c * (f x - f y) + f z

theorem flat_ae_ne {f g : (Fin d → ℝ) → ℝ} (hf : flat f) (hg : flat g)
    (hn : ∃ z, f z ≠ g z) : ∀ᵐ z, f z ≠ g z := by
  let A : AffineSubspace ℝ (Fin d → ℝ) :=
    { carrier := {x | f x = g x}
      smul_vsub_vadd_mem' := by
        intro c x y z hx hy hz
        change f x = g x at hx
        change f y = g y at hy
        change f z = g z at hz
        rw [vsub_eq_sub,vadd_eq_add]
        exact (hf c x y z).trans (by rw [hx,hy,hz,hg]) }
  have hA : A ≠ ⊤ := by
    obtain ⟨z,hz⟩ := hn
    intro h
    have : z ∈ A := by rw [h]; trivial
    exact hz this
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_affineSubspace volume A hA

theorem flat_complete (i : Fin (d+1)) : flat (fun z : Fin d → ℝ => complete z i) := by
  intro c x y z
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [complete,sum_add_distrib,sum_sub_distrib,← mul_sum]
    ring
  · simp [complete]

theorem complete_corners (hd : 0 < d) (i : Fin (d+1)) :
    (∃ z, complete z i = 0) ∧ (∃ z, complete z i = 1) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ⟨⟨Pi.single ⟨0,hd⟩ 1,by simp [complete,Pi.single_apply]⟩,
      ⟨0,by simp [complete]⟩⟩
  · exact ⟨⟨0,by simp [complete]⟩,⟨1,by simp [complete]⟩⟩

theorem complete_separates {i j : Fin (d+1)} (h : i ≠ j) :
    ∃ z, complete z i ≠ complete z j := by
  revert h
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun h => (h rfl).elim
    · exact fun _ => ⟨0,by simp [complete]⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun _ => ⟨0,by simp [complete]⟩
    · intro h
      have hh : j ≠ i := fun he => h (congrArg Fin.castSucc he.symm)
      exact ⟨Pi.single i 1,by simp [complete,Pi.single_apply,hh]⟩

theorem ae_complete_ne (hd : 0 < d) (i : Fin (d+1)) (a : ℝ) :
    ∀ᵐ z : Fin d → ℝ, complete z i ≠ a := by
  apply flat_ae_ne (g := fun _ => a) (flat_complete i) (by intro c x y z; ring)
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := complete_corners hd i
  by_cases ha : a = 0
  · exact ⟨y,by simp [hy,ha]⟩
  · exact ⟨x,by simp [hx,Ne.symm ha]⟩

def regular (s : ℝ) (x : Fin k → ℝ) : Prop :=
  Function.Injective x ∧ (∀ i, x i ≠ s) ∧ ∀ i (q : ℚ), x i ≠ q

theorem ae_regular (hd : 0 < d) (s : ℝ) :
    ∀ᵐ z : Fin d → ℝ, regular s (complete z) := by
  have hi : ∀ᵐ z : Fin d → ℝ, ∀ i j, i ≠ j → complete z i ≠ complete z j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    · exact (flat_ae_ne (flat_complete i) (flat_complete j)
        (complete_separates h)).mono fun _ hz _ => hz
  have hs : ∀ᵐ z : Fin d → ℝ, ∀ i, complete z i ≠ s :=
    ae_all_iff.mpr fun i => ae_complete_ne hd i s
  have hq : ∀ᵐ z : Fin d → ℝ, ∀ i (q : ℚ), complete z i ≠ q :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun q => ae_complete_ne hd i q
  filter_upwards [hi,hs,hq] with z h1 h2 h3
  exact ⟨fun i j h => Classical.byContradiction fun hn => h1 i j hn h,h2,h3⟩

theorem regular_mono {s : ℝ} {x : Fin k → ℝ} (hx : regular s x) :
    ∀ᶠ y in 𝓝 x, StrictMono y ↔ StrictMono x := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i j, i < j → (y i < y j ↔ x i < x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    swap
    · exact Eventually.of_forall fun _ h => (hij h).elim
    rcases lt_or_gt_of_ne (hx.1.ne hij.ne) with h | h
    · filter_upwards [(continuousAt_apply i x).eventually_lt (continuousAt_apply j x) h]
        with y hy using fun _ => iff_of_true hy h
    · filter_upwards [(continuousAt_apply j x).eventually_lt (continuousAt_apply i x) h]
        with y hy using fun _ => iff_of_false hy.not_gt h.not_gt
  filter_upwards [h] with y hy
  exact ⟨fun hh _ _ h' => (hy _ _ h').mp (hh h'),fun hh _ _ h' => (hy _ _ h').mpr (hh h')⟩

theorem regular_rough {s : ℝ} {x : Fin k → ℝ} (hx : regular s x) :
    ∀ᶠ y in 𝓝 x, (∀ i, s < y i) ↔ ∀ i, s < x i := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i, s < y i ↔ s < x i := by
    refine eventually_all.mpr fun i => ?_
    rcases lt_or_gt_of_ne (hx.2.1 i) with h | h
    · filter_upwards [(continuousAt_apply i x).eventually (gt_mem_nhds h)]
        with y hy using iff_of_false hy.not_gt h.not_gt
    · filter_upwards [(continuousAt_apply i x).eventually (lt_mem_nhds h)]
        with y hy using iff_of_true hy h
  exact h.mono fun _ hy => forall_congr' hy

theorem regular_contains {s : ℝ} {x : Fin k → ℝ} (hx : regular s x)
    (c : Column) (t : Fin c.n → Fin k) :
    ∀ᶠ y in 𝓝 x, c.contains (y ∘ t) ↔ c.contains (x ∘ t) := by
  have h (i : Fin c.n) : ∀ᶠ y in 𝓝 x,
      (↑(c.lo i) ≤ y (t i) ∧ y (t i) ≤ ↑(c.hi i)) ↔
      (↑(c.lo i) ≤ x (t i) ∧ x (t i) ≤ ↑(c.hi i)) := by
    have hu := continuousAt_apply (t i) x
    rcases lt_or_gt_of_ne (hx.2.2 (t i) (c.lo i)) with hl|hl
    · filter_upwards [hu.eventually (gt_mem_nhds hl)] with y hy
      simp [hy.not_ge,hl.not_ge]
    rcases lt_or_gt_of_ne (hx.2.2 (t i) (c.hi i)) with hr|hr
    · filter_upwards [hu.eventually (lt_mem_nhds hl),hu.eventually (gt_mem_nhds hr)]
        with y hy hz
      simp [hy.le,hz.le,hl.le,hr.le]
    · filter_upwards [hu.eventually (lt_mem_nhds hr)] with y hy
      simp [hy.not_ge,hr.not_ge]
  exact (eventually_all.mpr h).mono fun _ hy => forall_congr' hy

theorem regular_marks {s : ℝ} {x : Fin k → ℝ} (hx : regular s x) (c : Column) :
    ∀ᶠ y in 𝓝 x, marks c y = marks c x := by
  filter_upwards [eventually_all.mpr (fun t : Fin c.n ↪o Fin k =>
    regular_contains hx c t)] with y hy
  exact sum_congr rfl fun t _ => by rw [hy t]

theorem regular_score {s : ℝ} {x : Fin k → ℝ} (hx : regular s x) (cs : List Column) :
    ∀ᶠ y in 𝓝 x, score cs y = score cs x := by
  induction cs with
  | nil => exact Eventually.of_forall fun _ => by simp [score_nil]
  | cons c cs ih =>
    filter_upwards [ih,regular_marks hx c] with y hy hz
    rw [score_cons,score_cons,hy,hz]

def shell (s : ℝ) (x : Fin k → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, s < x i

theorem regular_shell {s : ℝ} {x : Fin k → ℝ} (hx : regular s x) :
    ∀ᶠ y in 𝓝 x, shell s y ↔ shell s x := by
  filter_upwards [regular_mono hx,regular_rough hx] with y hm hr
  exact and_congr hm hr

def stableWeight (s : ℝ) (W : ℕ → (Fin k → ℕ) → ℝ) (f : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ x : Fin k → ℝ, regular s x →
    ∃ U ∈ 𝓝 x, ∀ᶠ X : ℕ in atTop, ∀ p, share X ∘ p ∈ U → W X p = f x

theorem stableWeight.abs {s : ℝ} {W : ℕ → (Fin k → ℕ) → ℝ} {f : (Fin k → ℝ) → ℝ}
    (h : stableWeight s W f) :
    stableWeight s (fun X p => |W X p|) (fun x => |f x|) := by
  intro x hx
  obtain ⟨U,hU,h⟩ := h x hx
  exact ⟨U,hU,h.mono fun _ h' p hp => congrArg (fun t : ℝ => |t|) (h' p hp)⟩

theorem score_stable (s : ℝ) (cs : List Column) :
    stableWeight s (fun X p => score cs (share X ∘ p : Fin k → ℝ)) (score cs) := by
  intro x hx
  exact ⟨{y | score cs y = score cs x},regular_score hx cs,Eventually.of_forall fun _ _ hp => hp⟩

end
end AdjacentPair.Ord

end FileOrdWalls

section FileOrdWheel

/-! The primorial used for the ordinary columns and the endpoint walks. -/
namespace AdjacentPair.Ord
open Filter

noncomputable def wheel (X : ℕ) : ℕ :=
  primorial ⌊Real.log X / (Real.log (Real.log X)) ^ 2⌋₊

theorem wheel_pos (X : ℕ) : 0 < wheel X := primorial_pos _

theorem wheel_sqfree (X : ℕ) : Squarefree (wheel X) := squarefree_primorial _

theorem wheel_mem (X : ℕ) {p : ℕ} (hp : p.Prime) :
    p ∣ wheel X ↔ (p : ℝ) ≤ Real.log X / (Real.log (Real.log X)) ^ 2 := by
  unfold wheel
  exact hp.dvd_primorial_iff.trans (Nat.le_floor_iff (by positivity))

theorem wheel_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (wheel X : ℝ) ≤ (X : ℝ) ^ δ := by
  have hl := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [hl.eventually_ge_atTop 1,
    hl.eventually_ge_atTop (Real.log 4 / δ), eventually_ge_atTop 1] with X h₁ h₂ hx
  change 1 ≤ Real.log (Real.log X) at h₁
  change Real.log 4 / δ ≤ Real.log (Real.log X) at h₂
  let y := Real.log X / (Real.log (Real.log X)) ^ 2
  have hpos : 0 < (X : ℝ) := by exact_mod_cast hx
  have hw : 0 < (wheel X : ℝ) := by exact_mod_cast wheel_pos X
  have hprim : (wheel X : ℝ) ≤ (4 : ℝ) ^ ⌊y⌋₊ := by
    exact_mod_cast primorial_le_four_pow ⌊y⌋₊
  apply (Real.log_le_log_iff hw (by positivity)).mp
  rw [Real.log_rpow hpos]
  refine (Real.log_le_log hw hprim).trans ?_
  rw [Real.log_pow]
  have hlog : Real.log 4 ≤ δ * (Real.log (Real.log X)) ^ 2 := by
    have hh := (div_le_iff₀ hδ).mp h₂
    nlinarith only [hh, mul_le_mul_of_nonneg_left
      (show Real.log (Real.log X) ≤ Real.log (Real.log X) ^ 2 by nlinarith) hδ.le]
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ y by unfold y; positivity))
    (show 0 ≤ Real.log 4 by positivity)).trans ?_
  unfold y
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < (Real.log (Real.log X)) ^ 2)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hlog (Real.log_natCast_nonneg X)]

end AdjacentPair.Ord

end FileOrdWheel

section FileOrdTerminal

/-! Uniform counts for the last prime of a rough word. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox
open scoped Classical Topology
noncomputable section

def scale (X : ℕ) : ℝ := (X:ℝ) ^ (1 / 1000 : ℝ)

def primeAP {q : ℕ} (z : ZMod q) (a b : ℝ) : Finset ℕ :=
  (primesIn a b).filter fun p : ℕ => (p : ZMod q) = z

def primeScale (X q : ℕ) (a b : ℝ) :=
  (q.totient:ℝ) * Real.log X / (b-a)

def primeRatio (X : ℕ) {q : ℕ} (z : ZMod q) (a b : ℝ) :=
  primeScale X q a b * (primeAP z a b).card

def segment (X : ℕ) (a b : ℝ) : Prop :=
  (X:ℝ)/16 ≤ a ∧ b ≤ 4*X ∧ a < b ∧ b ≤ 2*a ∧ a ≤ (b-a) * scale X ^ 2

theorem scale_lim : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).comp tendsto_natCast_atTop_atTop

theorem scale_inv_lim : Tendsto (fun X => (scale X)⁻¹) atTop (𝓝 0) :=
  scale_lim.inv_tendsto_atTop

theorem log_le_scale : ∀ᶠ X : ℕ in atTop, 4 * Real.log X ≤ scale X := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).def
    (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop (1:ℕ)]
    with X hX hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hx)),abs_of_nonneg (by positivity)] at hX
  unfold scale
  linarith

theorem prime_log_bound {X q : ℕ} {a : ℝ} (hX : 32 ≤ X) (hq : 0 < q)
    (hq1 : (q:ℝ) ≤ scale X) (ha : 2 ≤ a) (ha1 : a ≤ 4*X) :
    0 ≤ Real.log (8*q*a) ∧ Real.log (8*q*a) ≤ 4 * Real.log X := by
  have hx : (32:ℝ) ≤ X := by exact_mod_cast hX
  have hx1 : (1:ℝ) ≤ X := by linarith
  have hq0 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqX : (q:ℝ) ≤ X := by
    refine hq1.trans ?_
    simpa [scale] using Real.rpow_le_rpow_of_exponent_le hx1 (show (1/1000:ℝ) ≤ 1 by norm_num)
  have hp : 1 ≤ 8*(q:ℝ)*a := by nlinarith
  have hpow : 8*(q:ℝ)*a ≤ (X:ℝ)^4 := by
    calc
      _ ≤ 8 * (X:ℝ) * (4*X) := by gcongr
      _ = 32 * (X:ℝ)^2 := by ring
      _ ≤ (X:ℝ)^2 * (X:ℝ)^2 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (X:ℝ)^4 := by ring
  refine ⟨Real.log_nonneg hp, ?_⟩
  simpa [Real.log_pow] using Real.log_le_log (by linarith : 0 < 8*(q:ℝ)*a) hpow

theorem scale20 (X : ℕ) : scale X ^ 20 = (X:ℝ) ^ (1/50 : ℝ) := by
  rw [scale,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem ratio_error_bound {e a b u v l : ℝ} (he : 1 ≤ e)
    (ha : e^20 ≤ a) (hab : a < b) (hr : a ≤ (b-a) * e^2)
    (hu : u ≤ e^2) (hv : v ≤ e) (hl : l ≤ e)
    (hv0 : 0 ≤ v) (hl0 : 0 ≤ l) :
    u / (b-a) * (v * Real.sqrt a * l^2) ≤ e⁻¹ := by
  have he0 : 0 < e := by linarith
  have hab0 := sub_pos.mpr hab
  calc
    _ ≤ e^2 / (b-a) * (e * Real.sqrt a * e^2) := by gcongr
    _ = e^5 * Real.sqrt a / (b-a) := by ring
    _ ≤ e⁻¹ := by
      rw [← one_div,div_le_div_iff₀ hab0 he0,one_mul]
      apply (mul_le_mul_iff_left₀ (pow_pos he0 2)).mp
      have h8 : e^8 ≤ Real.sqrt a := Real.le_sqrt_of_sq_le (by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ he (by decide : 8*2 ≤ 20)).trans ha)
      calc
        _ = e^8 * Real.sqrt a := by ring
        _ ≤ Real.sqrt a * Real.sqrt a := mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg _)
        _ = a := Real.mul_self_sqrt ((by positivity : 0 ≤ e^20).trans ha)
        _ ≤ _ := hr

def RatioControl (X : ℕ) : Prop :=
  ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ scale X → ∀ {z : ZMod q}, IsUnit z →
    ∀ {a b : ℝ}, scale X ^ 20 ≤ a → b ≤ 4*X → a < b → b ≤ 2*a →
      a ≤ (b-a)*scale X^2 →
      Real.log X / Real.log b - (scale X)⁻¹ ≤ primeRatio X z a b ∧
      primeRatio X z a b ≤ Real.log X / Real.log a + (scale X)⁻¹

theorem ratio_control {K : ℝ} (hK : 0 < K) (hT : TwistBound K) :
    ∀ᶠ X in atTop, RatioControl X := by
  filter_upwards [eventually_ge_atTop 32,scale_lim.eventually_ge_atTop (9*K+5),log_le_scale]
    with X hx hKX hlog
  intro q hq hq1 z hz a b ha hb hab hb' hr
  have he : 2 ≤ scale X := by linarith
  have ha' : 2 ≤ a := he.trans ((le_self_pow₀ (by linarith) (by decide : (20:ℕ) ≠ 0)).trans ha)
  have h0 := Real.log_natCast_nonneg X
  have hp := prime_log_bound hx hq hq1 ha' (hab.le.trans hb)
  have hu : (q.totient:ℝ) * Real.log X ≤ scale X^2 := by
    rw [sq]
    exact mul_le_mul ((show (q.totient:ℝ) ≤ q by exact_mod_cast Nat.totient_le q).trans hq1)
      (by linarith) h0 (by linarith)
  have hcost := ratio_error_bound (by linarith : 1 ≤ scale X) ha hab hr hu hKX
    (hp.2.trans hlog) (by positivity) hp.1
  let _ : NeZero q := ⟨hq.ne'⟩
  have hw : 0 ≤ primeScale X q a b := by
    unfold primeScale
    exact div_nonneg (by positivity) (by linarith)
  have hh := (mul_le_mul_of_nonneg_left (prime_class_bound hK hT hz ha' hab.le hb')
    hw).trans hcost
  rw [← abs_of_nonneg hw,← abs_mul,abs_le] at hh
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hba := sub_pos.mpr hab
  have heq : primeScale X q a b * (primeInt a b / q.totient) =
      Real.log X / (b-a) * primeInt a b := by
    unfold primeScale
    field_simp
  rw [mul_sub,heq] at hh
  have hh1 := primeInt_bounds (by linarith : 1 < a) hab.le
  have ht : 0 ≤ Real.log X / (b-a) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hh1.1 ht
  have h2 := mul_le_mul_of_nonneg_left hh1.2 ht
  have cancel (t : ℝ) : Real.log X / (b-a) * ((b-a)/t) = Real.log X / t := by
    field_simp
  rw [cancel] at h1 h2
  unfold primeRatio primeAP
  constructor <;> linarith

theorem primeRatio_le {X q : ℕ} {a b : ℝ} {z : ZMod q}
    (hx : 1 < X) (he : 1 ≤ scale X) (ha : scale X ^ 20 ≤ a)
    (h : primeRatio X z a b ≤ Real.log X / Real.log a + (scale X)⁻¹) :
    primeRatio X z a b ≤ 51 := by
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have h0 := Real.log_pos hx'
  have h1 := Real.log_le_log (by positivity : 0 < (X:ℝ)^(1/50:ℝ))
    ((scale20 X).symm.le.trans ha)
  rw [Real.log_rpow (by linarith : 0 < (X:ℝ))] at h1
  have h2 : Real.log X / Real.log a ≤ 50 := by
    rw [div_le_iff₀ (by linarith : 0 < Real.log a)]
    linarith
  linarith [inv_le_one_of_one_le₀ he]

theorem segment.divide {X : ℕ} {a b m : ℝ} (h : segment X a b) (hm : 1 ≤ m) :
    b/m ≤ 4*X ∧ a/m < b/m ∧ b/m ≤ 2 * (a/m) ∧
      a/m ≤ (b/m - a/m) * scale X^2 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  have hm0 : 0 < m := by linarith
  refine ⟨(div_le_self (by linarith : 0 ≤ b) hm).trans h₂,
    div_lt_div_of_pos_right h₃ hm0,?_,?_⟩
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₄ hm0.le
  · rw [← sub_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h₅ hm0.le

theorem scale20_le_of_near {s : ℝ} {X : ℕ} {a b : ℝ}
    (hs : 1/10 ≤ s) (hx : 1 < X) (he : 2 ≤ scale X)
    (hb : b ≤ 2*a) (h : (X:ℝ)^s < b) : scale X^20 ≤ a := by
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast hx.le
  have hi : scale X ^ 21 ≤ (X:ℝ)^s := by
    rw [scale,← Real.rpow_mul_natCast (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    norm_num
    linarith
  rw [pow_succ] at hi
  nlinarith [mul_le_mul_of_nonneg_left he (pow_nonneg (by linarith : 0 ≤ scale X) 20)]

theorem wheel_prime_coprime {s : ℝ} (hs : 1/10 ≤ s) :
    ∀ᶠ X : ℕ in atTop, ∀ p : ℕ, p.Prime → (X:ℝ)^s < p → Nat.Coprime p (wheel X) := by
  have h₁ := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop (1:ℕ),log_le_scale,h₁.eventually_ge_atTop 1]
    with X hx hlog hh
  intro p hp h
  rw [hp.coprime_iff_not_dvd,wheel_mem X hp]
  apply not_le_of_gt
  have hl := Real.log_natCast_nonneg X
  have hm : scale X ≤ (X:ℝ)^s := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hx) (by linarith)
  have hb : Real.log X/(Real.log (Real.log X))^2 ≤ Real.log X :=
    div_le_self hl (one_le_pow₀ hh)
  linarith


structure PrimeData (X : ℕ) (s : ℝ) : Prop where
  large : 1 < X
  lower : 2 ≤ scale X
  wheel_le : (wheel X:ℝ) ≤ scale X
  cop : ∀ p : ℕ, p.Prime → (X:ℝ)^s < p → Nat.Coprime p (wheel X)
  ctrl : RatioControl X

theorem primeData_eventually {s K : ℝ} (hs : 1/10 ≤ s) (hK : 0 < K) (hT : TwistBound K) :
    ∀ᶠ X in atTop, PrimeData X s := by
  filter_upwards [eventually_gt_atTop (1:ℕ),scale_lim.eventually_ge_atTop 2,
    wheel_small (show (0:ℝ) < 1/1000 by norm_num),wheel_prime_coprime hs,
    ratio_control hK hT] with X h1 h2 h3 h4 h5 using ⟨h1,h2,h3,h4,h5⟩

variable {d : ℕ}

def pref (p : Fin d → ℕ) : ℕ := ∏ i, p i

def terminalClass {q : ℕ} (z : ZMod q) (p : Fin d → ℕ) : ZMod q :=
  (pref p : ZMod q)⁻¹ * z

def weightShell (X : ℕ) (s : ℝ) (W : (Fin (d+1) → ℕ) → ℝ)
    (p : Fin (d+1) → ℕ) : ℝ := if shell s (share X ∘ p) then W p else 0

def terminal (X : ℕ) (s : ℝ) {q : ℕ} (z : ZMod q) (a b : ℝ)
    (W : (Fin (d+1) → ℕ) → ℝ) (p : Fin d → ℕ) : ℝ :=
  primeScale X q (a/pref p) (b/pref p) *
    ∑ r ∈ primeAP (terminalClass z p) (a/pref p) (b/pref p), weightShell X s W (Fin.snoc p r)

theorem pref_pos {X : ℕ} {s : ℝ} {p : Fin d → ℕ} (hp : p ∈ primeTuples X s 2 d) :
    0 < pref p := Finset.prod_pos fun i _ =>
      (mem_primesIn.mp (Fintype.mem_piFinset.mp hp i)).1.pos

theorem pref_unit {X q : ℕ} {s : ℝ} (hh : PrimeData X s) (hq : q ∣ wheel X)
    {p : Fin d → ℕ} (hp : p ∈ primeTuples X s 2 d) : IsUnit (pref p : ZMod q) := by
  rw [ZMod.isUnit_iff_coprime,pref,Nat.coprime_prod_left_iff]
  intro i _
  obtain ⟨h1,h2,_⟩ := mem_primesIn.mp (Fintype.mem_piFinset.mp hp i)
  exact Nat.Coprime.of_dvd_right hq (hh.cop _ h1 h2)

theorem terminalClass_unit {q : ℕ} {p : Fin d → ℕ} {z : ZMod q}
    (hp : IsUnit (pref p : ZMod q)) (hz : IsUnit z) :
    IsUnit (terminalClass z p) := by
  refine IsUnit.mul ?_ hz
  generalize (pref p : ZMod q) = t at hp ⊢
  obtain ⟨u,rfl⟩ := hp
  rw [ZMod.inv_coe_unit]
  exact (u⁻¹).isUnit

theorem terminalClass_iff {q : ℕ} {p : Fin d → ℕ} {z : ZMod q} {r : ℕ}
    (hp : IsUnit (pref p : ZMod q)) :
    (r:ZMod q) = terminalClass z p ↔ ((pref p * r : ℕ) : ZMod q) = z := by
  rw [Nat.cast_mul,terminalClass,← hp.mul_right_inj,← mul_assoc,ZMod.mul_inv_of_unit _ hp,one_mul]

theorem terminal_bound {X q : ℕ} {s C a b : ℝ} {p : Fin d → ℕ}
    {W : (Fin (d+1) → ℕ) → ℝ} (hs : 1/10 ≤ s) (hC : 0 ≤ C)
    (hW : ∀ t, |W t| ≤ C) (hh : PrimeData X s) (hq : q ∣ wheel X)
    {z : ZMod q} (hz : IsUnit z) (hab : segment X a b) (hp : p ∈ primeTuples X s 2 d) :
    |terminal X s z a b W p| ≤ 51 * C := by
  have hm : (1:ℝ) ≤ pref p := by exact_mod_cast pref_pos hp
  obtain ⟨hb,hab',hb',hr⟩ := hab.divide hm
  have hw : 0 ≤ primeScale X q (a/pref p) (b/pref p) := by
    unfold primeScale
    exact div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (by linarith)
  have hsum (r : ℕ) (_hr : r ∈ primeAP (terminalClass z p) (a/pref p) (b/pref p)) :
      |weightShell X s W (Fin.snoc p r)| ≤ C := by
    unfold weightShell
    split_ifs
    · exact hW _
    · rwa [abs_zero]
  by_cases hlo : (X:ℝ)^s < b/pref p
  · have ha := scale20_le_of_near hs hh.large hh.lower hb' hlo
    have hq0 := Nat.pos_of_dvd_of_pos hq (wheel_pos X)
    have hq1 : (q:ℝ) ≤ scale X :=
      (show (q:ℝ) ≤ wheel X by exact_mod_cast Nat.le_of_dvd (wheel_pos X) hq).trans hh.wheel_le
    have hh' := hh.ctrl hq0 hq1 (terminalClass_unit (pref_unit hh hq hp) hz) ha hb hab' hb' hr
    have ht := primeRatio_le hh.large (by linarith [hh.lower]) ha hh'.2
    unfold terminal
    rw [abs_mul, abs_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_left
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hsum)) hw).trans ?_
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht hC
  · have hsum0 (r : ℕ) (hr : r ∈ primeAP (terminalClass z p) (a/pref p) (b/pref p)) :
        weightShell X s W (Fin.snoc p r) = 0 := by
      unfold weightShell
      split_ifs with h
      swap
      · rfl
      obtain ⟨hp',_,hu⟩ := mem_primesIn.mp (mem_filter.mp hr).1
      have ht := h.2 (Fin.last d)
      simp only [Function.comp_apply,Fin.snoc_last] at ht
      exact (hlo (((share_lt hh.large hp'.pos).mp ht).trans_le hu)).elim
    rw [terminal,sum_eq_zero hsum0,mul_zero,abs_zero]
    positivity

end
end AdjacentPair.Ord

end FileOrdTerminal

section FileOrdLimit

/-! Passage from the terminal prime estimate to the continuous simplex. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares MeasureTheory
open scoped Classical Topology
noncomputable section

variable {d : ℕ} {s K : ℝ} {a b : ℕ → ℝ}

def rShare (X : ℕ) (t : ℝ) := Real.log t / Real.log X

theorem rShare_mono {X : ℕ} {u v : ℝ} (hu : 0 < u) (h : u ≤ v) :
    rShare X u ≤ rShare X v :=
  div_le_div_of_nonneg_right (Real.log_le_log hu h) (Real.log_natCast_nonneg _)

theorem const_share_lim {c : ℝ} (hc : 0 < c) :
    Tendsto (fun X : ℕ => rShare X (c*X)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := Real.log c)).div_atTop
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hh := h.add_const 1
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with X hx
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  rw [rShare,Real.log_mul hc.ne' (by positivity),add_div,div_self (Real.log_pos hx').ne']
  rfl

theorem segment_share_lim {u : ℕ → ℝ}
    (hu : ∀ᶠ X : ℕ in atTop, (X:ℝ)/16 ≤ u X ∧ u X ≤ 4*X) :
    Tendsto (fun X : ℕ => rShare X (u X)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (const_share_lim (by norm_num : (0:ℝ) < 1/16)) (const_share_lim (by norm_num : (0:ℝ) < 4)) ?_ ?_
  · filter_upwards [hu,eventually_gt_atTop (0:ℕ)] with X h hx
    exact rShare_mono (by positivity) (by linarith [h.1])
  · filter_upwards [hu,eventually_gt_atTop (0:ℕ)] with X h hx
    exact rShare_mono ((by positivity : 0 < (X:ℝ)/16).trans_le h.1) h.2

theorem quant_share_lim {z : Fin d → ℝ} (hz : ∀ i, 0 < z i) :
    Tendsto (fun X => share X ∘ pQuant X ∘ z) atTop (𝓝 z) :=
  tendsto_pi_nhds.mpr fun i => share_quant_lim (hz i)

theorem quant_pos {z : Fin d → ℝ} (hz : ∀ i, 0 < z i) :
    ∀ᶠ X : ℕ in atTop, ∀ i, 0 < pQuant X (z i) := by
  apply eventually_all.mpr
  intro i
  have hi := hz i
  filter_upwards [pQuant_between (half_pos hi) (half_lt_self hi) (lt_add_one (z i))]
    with X h using (mem_primesIn.mp h.1).1.pos

theorem quot_share_lim {z : Fin d → ℝ} (hz : ∀ i, 0 < z i) {u : ℕ → ℝ}
    (hu : ∀ᶠ X : ℕ in atTop, (X:ℝ)/16 ≤ u X ∧ u X ≤ 4*X) :
    Tendsto (fun X : ℕ => rShare X (u X / pref (pQuant X ∘ z))) atTop
      (𝓝 (1 - ∑ i, z i)) := by
  have hs := tendsto_finsetSum (s := univ) fun i _ => share_quant_lim (hz i)
  refine ((segment_share_lim hu).sub hs).congr' ?_
  filter_upwards [hu,quant_pos hz,eventually_gt_atTop (0:ℕ)] with X h hq hx
  have hu0 := (by positivity : 0 < (X:ℝ)/16).trans_le h.1
  have hn : ∀ i ∈ univ, (pQuant X (z i) : ℝ) ≠ 0 :=
    fun i _ => by exact_mod_cast (hq i).ne'
  simp only [rShare,pref,Function.comp_apply,Nat.cast_prod,share]
  rw [Real.log_div hu0.ne' (Finset.prod_ne_zero_iff.mpr hn),Real.log_prod hn,
    sub_div,Finset.sum_div]

theorem quot_end_lim {z : Fin d → ℝ} (hz : ∀ i, 0 < z i)
    (hab : ∀ᶠ X in atTop, segment X (a X) (b X)) :
    Tendsto (fun X => rShare X (a X / pref (pQuant X ∘ z))) atTop (𝓝 (1 - ∑ i, z i)) ∧
    Tendsto (fun X => rShare X (b X / pref (pQuant X ∘ z))) atTop (𝓝 (1 - ∑ i, z i)) :=
  ⟨quot_share_lim hz (hab.mono fun _ h => ⟨h.1,h.2.2.1.le.trans h.2.1⟩),
   quot_share_lim hz (hab.mono fun _ h => ⟨h.1.trans h.2.2.1.le,h.2.1⟩)⟩

theorem snoc_cont :
    Continuous (fun t : (Fin d → ℝ) × ℝ => (Fin.snoc t.1 t.2 : Fin (d+1) → ℝ)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using (continuous_snd :
      Continuous (fun t : (Fin d → ℝ) × ℝ => t.2))
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp continuous_fst

theorem quot_mem {z : Fin d → ℝ} (hz : ∀ i, 0 < z i)
    (hab : ∀ᶠ X in atTop, segment X (a X) (b X))
    {U : Set (Fin (d+1) → ℝ)} (hU : U ∈ 𝓝 (complete z)) :
    ∀ᶠ X in atTop, ∀ r : ℕ, a X / pref (pQuant X ∘ z) < r →
      (r:ℝ) ≤ b X / pref (pQuant X ∘ z) →
      share X ∘ Fin.snoc (pQuant X ∘ z) r ∈ U := by
  have hb : (fun t : (Fin d → ℝ) × ℝ => (Fin.snoc t.1 t.2 : Fin (d+1) → ℝ)) ⁻¹' U ∈
      𝓝 (z,1 - ∑ i, z i) := snoc_cont.continuousAt.preimage_mem_nhds hU
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp hb
  obtain ⟨l,u,_,hlu,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hB
  obtain ⟨h1,h2⟩ := quot_end_lim hz hab
  filter_upwards [(quant_share_lim hz).eventually hA,h1.eventually hlu,h2.eventually hlu,
    hab,quant_pos hz,eventually_gt_atTop (0:ℕ)] with X hq ha hb h hp hx
  intro r hr hr'
  have hp' : 0 < pref (pQuant X ∘ z) := Finset.prod_pos fun i _ => hp i
  have ha' : 0 < a X / pref (pQuant X ∘ z) :=
    div_pos ((by positivity : 0 < (X:ℝ)/16).trans_le h.1) (by positivity)
  rw [Fin.comp_snoc]
  exact hAB (a := (share X ∘ pQuant X ∘ z,share X r))
    ⟨hq,hsub ⟨ha.1.trans (rShare_mono ha' hr.le),
      (rShare_mono (ha'.trans hr) hr').trans hb.2⟩⟩

variable {q : ℕ → ℕ} {u : ∀ X, ZMod (q X)}
    {W : ℕ → (Fin (d+1) → ℕ) → ℝ} {f : (Fin (d+1) → ℝ) → ℝ}

theorem terminal_eq {z : Fin d → ℝ} (hz : ∀ i, 0 < z i) (hreg : regular s (complete z))
    (hab : ∀ᶠ X in atTop, segment X (a X) (b X)) (hW : stableWeight s W f) :
    ∀ᶠ X in atTop,
      terminal X s (u X) (a X) (b X) (W X) (pQuant X ∘ z) =
        if shell s (complete z) then
          primeRatio X (terminalClass (u X) (pQuant X ∘ z))
            (a X / pref (pQuant X ∘ z)) (b X / pref (pQuant X ∘ z)) * f (complete z)
        else 0 := by
  obtain ⟨U,hU,hweight⟩ := hW _ hreg
  have hV : {x | shell s x ↔ shell s (complete z)} ∈ 𝓝 (complete z) := regular_shell hreg
  filter_upwards [quot_mem hz hab (inter_mem hU hV),hweight] with X hmem hww
  have heq (r : ℕ) (hr : r ∈ primeAP (terminalClass (u X) (pQuant X ∘ z))
      (a X / pref (pQuant X ∘ z)) (b X / pref (pQuant X ∘ z))) :
      weightShell X s (W X) (Fin.snoc (pQuant X ∘ z) r) =
        if shell s (complete z) then f (complete z) else 0 := by
    obtain ⟨_,h1,h2⟩ := mem_primesIn.mp (mem_filter.mp hr).1
    have h := hmem r h1 h2
    have h' : shell s (share X ∘ Fin.snoc (pQuant X ∘ z) r) ↔ shell s (complete z) := h.2
    rw [weightShell,h',hww _ h.1]
  rw [terminal,sum_congr rfl heq,sum_const,nsmul_eq_mul]
  split_ifs
  · rw [primeRatio,mul_assoc]
  · rw [mul_zero,mul_zero]

theorem shell_tuple {z : Fin d → ℝ} (hs : 0 < s) (hz : shell s (complete z)) :
    ∀ᶠ X in atTop, pQuant X ∘ z ∈ primeTuples X s 2 d := by
  have hh : ∀ i, s < z i := fun i => by
    simpa [complete] using hz.2 i.castSucc
  have hm := mem_domain_box hs.le (show z ∈ domain s d from hz)
  have h (i : Fin d) : ∀ᶠ X : ℕ in atTop, pQuant X (z i) ∈ primesIn ((X:ℝ)^s) ((X:ℝ)^(2:ℝ)) :=
    (pQuant_between hs (hh i) (show z i < 2 by exact (hm.2 i).trans_lt (by change (1:ℝ) < 2; norm_num))).mono fun _ h => h.1
  exact (eventually_all.mpr h).mono fun _ hX => Fintype.mem_piFinset.mpr hX

theorem shell_terminal_lim {z : Fin d → ℝ} (hs : 1/10 ≤ s) (hz : shell s (complete z))
    (hab : ∀ᶠ X in atTop, segment X (a X) (b X))
    (hh : ∀ᶠ X in atTop, PrimeData X s)
    (hq : ∀ᶠ X in atTop, q X ∣ wheel X ∧ IsUnit (u X)) :
    Tendsto (fun X =>
      primeRatio X (terminalClass (u X) (pQuant X ∘ z))
        (a X / pref (pQuant X ∘ z)) (b X / pref (pQuant X ∘ z))) atTop (𝓝 (1 - ∑ i, z i)⁻¹) := by
  have hs' : 0 < s := by linarith
  have hz' : ∀ i, 0 < z i := fun i => hs'.trans (by
    simpa [complete] using hz.2 i.castSucc)
  have hlast : s < 1 - ∑ i, z i := by simpa [complete] using hz.2 (Fin.last d)
  obtain ⟨h1,h2⟩ := quot_end_lim hz' hab
  have hl := h1.eventually (lt_mem_nhds hlast)
  have h₁ := (h2.inv₀ (hs'.trans hlast).ne').sub scale_inv_lim
  have h₂ := (h1.inv₀ (hs'.trans hlast).ne').add scale_inv_lim
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  have H : ∀ᶠ X in atTop,
      (rShare X (b X / pref (pQuant X ∘ z)))⁻¹ - (scale X)⁻¹ ≤
        primeRatio X (terminalClass (u X) (pQuant X ∘ z))
          (a X / pref (pQuant X ∘ z)) (b X / pref (pQuant X ∘ z)) ∧
      primeRatio X (terminalClass (u X) (pQuant X ∘ z))
          (a X / pref (pQuant X ∘ z)) (b X / pref (pQuant X ∘ z)) ≤
        (rShare X (a X / pref (pQuant X ∘ z)))⁻¹ + (scale X)⁻¹ := by
    filter_upwards [hl,hab,hh,hq,shell_tuple hs' hz] with X hla habX hX hqX hp
    have hm : (1:ℝ) ≤ pref (pQuant X ∘ z) := by exact_mod_cast pref_pos hp
    obtain ⟨hbu,hab',hb',hr⟩ := habX.divide hm
    have hx1 : (1:ℝ) < X := by exact_mod_cast hX.large
    have ha0 : 0 < a X / pref (pQuant X ∘ z) :=
      div_pos ((by positivity : (0:ℝ) < X/16).trans_le habX.1) (by linarith)
    have ha : scale X^20 ≤ a X / pref (pQuant X ∘ z) := by
      rw [scale20]
      apply (Real.log_le_log_iff (by positivity) ha0).mp
      rw [Real.log_rpow (by linarith : 0 < (X:ℝ))]
      exact (mul_le_mul_of_nonneg_right (by linarith : 1/50 ≤ s) (Real.log_pos hx1).le).trans
        ((lt_div_iff₀ (Real.log_pos hx1)).mp hla).le
    have hq1 : (q X:ℝ) ≤ scale X :=
      (show (q X:ℝ) ≤ wheel X by exact_mod_cast Nat.le_of_dvd (wheel_pos X) hqX.1).trans hX.wheel_le
    simp only [rShare,inv_div]
    exact hX.ctrl (Nat.pos_of_dvd_of_pos hqX.1 (wheel_pos X)) hq1
      (terminalClass_unit (pref_unit hX hqX.1 hp) hqX.2) ha hbu hab' hb' hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    (H.mono fun _ h => h.1) (H.mono fun _ h => h.2)

theorem sample_terminal_lim {z : Fin d → ℝ} (hs : 1/10 ≤ s)
    (hz : ∀ i, 0 < z i) (hreg : regular s (complete z))
    (hab : ∀ᶠ X in atTop, segment X (a X) (b X))
    (hh : ∀ᶠ X in atTop, PrimeData X s) (hq : ∀ᶠ X in atTop, q X ∣ wheel X ∧ IsUnit (u X))
    (hW : stableWeight s W f) :
    Tendsto (fun X => sample X s (terminal X s (u X) (a X) (b X) (W X)) z) atTop
      (𝓝 ((domain s d).indicator (fun z => (1 - ∑ i, z i)⁻¹ * f (complete z)) z)) := by
  have hte := terminal_eq (u := u) hz hreg hab hW
  by_cases hd : z ∈ domain s d
  · rw [Set.indicator_of_mem hd]
    have h := shell_terminal_lim hs hd hab hh hq
    refine (h.mul_const (f (complete z))).congr' ?_
    filter_upwards [hte,shell_tuple (by linarith : 0 < s) hd] with X ht hp
    simp only [sample,hp,↓reduceIte,ht,show shell s (complete z) from hd]
  · rw [Set.indicator_of_notMem hd]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hte] with X ht
    have hn : ¬shell s (complete z) := hd
    simp only [sample,ht,hn,↓reduceIte,ite_self]

def simplexMean (s : ℝ) (f : (Fin (d+1) → ℝ) → ℝ) :=
  ∫ z : Fin d → ℝ in domain s d, f (complete z) / ∏ i, complete z i

theorem simplexMean_eq (hs : 0 < s) (f : (Fin (d+1) → ℝ) → ℝ) :
    simplexMean s f = ∫ z in shareBox s d, (domain s d).indicator
      (fun z => (1 - ∑ i, z i)⁻¹ * f (complete z)) z / ∏ i, z i := by
  have hsub : domain s d ⊆ shareBox s d := by
    intro z hz
    have hh := mem_domain_box hs.le hz
    constructor
    · intro i
      have hi : s < z i := by simpa [complete] using hz.2 i.castSucc
      change s/2 ≤ z i
      linarith
    · intro i
      exact (hh.2 i).trans (by change (1:ℝ) ≤ 3; norm_num)
  have he (z : Fin d → ℝ) : (domain s d).indicator
      (fun z => (1 - ∑ i, z i)⁻¹ * f (complete z)) z / ∏ i, z i =
      (domain s d).indicator (fun z => f (complete z) / ∏ i, complete z i) z := by
    by_cases h : z ∈ domain s d
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,Fin.prod_univ_castSucc]
      simp only [complete,Fin.snoc_last,Fin.snoc_castSucc,div_eq_mul_inv,mul_inv_rev]
      ring
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h,zero_div]
  simp_rw [he]
  rw [setIntegral_indicator (measurableSet_domain s d),Set.inter_eq_self_of_subset_right hsub]
  rfl

theorem terminal_limit {C : ℝ} (hd : 0 < d) (hs : 1/10 ≤ s)
    (hK : 0 < K) (hT : TwistBound K)
    (hab : ∀ᶠ X in atTop, segment X (a X) (b X))
    (hq : ∀ᶠ X in atTop, q X ∣ wheel X ∧ IsUnit (u X))
    (hC : 0 ≤ C) (hw : ∀ᶠ X in atTop, ∀ t, |W X t| ≤ C) (hW : stableWeight s W f) :
    Tendsto (fun X => ∑ p ∈ primeTuples X s 2 d,
      terminal X s (u X) (a X) (b X) (W X) p / ∏ i, (p i:ℝ)) atTop
      (𝓝 (simplexMean s f)) := by
  have hh := primeData_eventually hs hK hT
  rw [simplexMean_eq (by linarith : 0 < s)]
  apply tendsto_primeTuples (by linarith) (by positivity : 0 ≤ 51*C)
  · filter_upwards [hh,hq,hab,hw] with X hX hqX habX hwX
    exact fun _ hp => terminal_bound hs hC hwX hX hqX.1 hqX.2 habX hp
  · filter_upwards [ae_restrict_of_ae (ae_regular hd s),ae_restrict_mem
      (show MeasurableSet (shareBox s d) from measurableSet_Icc)] with z hreg hz
    exact sample_terminal_lim hs (fun i => (by linarith : 0 < s/2).trans_le (hz.1 i))
      hreg hab hh hq hW

theorem primeRatio_limit (hK : 0 < K) (hT : TwistBound K)
    (hab : ∀ᶠ X in atTop, segment X (a X) (b X))
    (hq : ∀ᶠ X in atTop, q X ∣ wheel X ∧ IsUnit (u X)) :
    Tendsto (fun X => primeRatio X (u X) (a X) (b X)) atTop (𝓝 1) := by
  have ha := segment_share_lim (u := a) (hab.mono fun _ h => ⟨h.1,h.2.2.1.le.trans h.2.1⟩)
  have hb := segment_share_lim (u := b) (hab.mono fun _ h => ⟨h.1.trans h.2.2.1.le,h.2.1⟩)
  have h₁ := (hb.inv₀ one_ne_zero).sub scale_inv_lim
  have h₂ := (ha.inv₀ one_ne_zero).add scale_inv_lim
  rw [inv_one,sub_zero] at h₁
  rw [inv_one,add_zero] at h₂
  have h : ∀ᶠ X in atTop, (rShare X (b X))⁻¹ - (scale X)⁻¹ ≤ primeRatio X (u X) (a X) (b X) ∧
      primeRatio X (u X) (a X) (b X) ≤ (rShare X (a X))⁻¹ + (scale X)⁻¹ := by
    filter_upwards [ratio_control hK hT,hq,hab,ha.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)/50 < 1)),eventually_gt_atTop (1:ℕ),
      wheel_small (by norm_num : (0:ℝ) < 1/1000)] with X hc hqX h hx h1 hw
    have hx1 : (1:ℝ) < X := by exact_mod_cast h1
    have hq1 : (q X:ℝ) ≤ scale X :=
      (show (q X:ℝ) ≤ wheel X by exact_mod_cast Nat.le_of_dvd (wheel_pos X) hqX.1).trans hw
    have ha0 : 0 < a X := (by positivity : (0:ℝ) < X/16).trans_le h.1
    have hL : scale X^20 ≤ a X := by
      rw [scale20]
      apply (Real.log_le_log_iff (by positivity) ha0).mp
      rw [Real.log_rpow (by linarith : 0 < (X:ℝ))]
      exact ((lt_div_iff₀ (Real.log_pos hx1)).mp hx).le
    simp only [rShare,inv_div]
    exact hc (Nat.pos_of_dvd_of_pos hqX.1 (wheel_pos X)) hq1 hqX.2 hL h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
    (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)

end
end AdjacentPair.Ord

end FileOrdLimit

section FileOrdPacket

/-! Reindexing the prime tuples by the represented integer. -/
namespace AdjacentPair.Ord
open Finset Filter Goldbach.DSBox Shares
open scoped Classical Topology
noncomputable section

variable {d k X q : ℕ} {s a b : ℝ}

def numClass {q : ℕ} (u : ZMod q) (a b : ℝ) :=
  (Ioc ⌊a⌋₊ ⌊b⌋₊).filter fun n : ℕ => (n : ZMod q) = u

def packet (X : ℕ) (s : ℝ) (k n : ℕ) :=
  (primeTuples X s 2 k).filter fun p => StrictMono p ∧ pref p = n

def packetWeight (X : ℕ) (s : ℝ) (W : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ packet X s k n, W p

def normSum (X : ℕ) {q : ℕ} (u : ZMod q) (a b : ℝ) (V : ℕ → ℝ) :=
  primeScale X q a b * ∑ n ∈ numClass u a b, V n

theorem mem_numClass {u : ZMod q} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    n ∈ numClass u a b ↔ a < n ∧ (n : ℝ) ≤ b ∧ (n : ZMod q) = u := by
  simp only [numClass,mem_filter,mem_Ioc,Nat.floor_lt ha,Nat.le_floor_iff hb,and_assoc]

theorem mem_packet {n : ℕ} {p : Fin k → ℕ} :
    p ∈ packet X s k n ↔ (∀ i, p i ∈ primesIn ((X:ℝ)^s) ((X:ℝ)^(2:ℝ))) ∧
      StrictMono p ∧ pref p = n := by
  rw [packet,mem_filter,primeTuples,Fintype.mem_piFinset]

theorem shell_tuple_iff {p : Fin k → ℕ} (hx : 1 < X) (hp : ∀ i, (p i).Prime) :
    shell s (share X ∘ p) ↔ StrictMono p ∧ ∀ i, (X:ℝ)^s < p i := by
  have hx1 : (1:ℝ) < X := by exact_mod_cast hx
  have hm (i j : Fin k) : share X (p i) < share X (p j) ↔ p i < p j := by
    rw [share,share,div_lt_div_iff_of_pos_right (Real.log_pos hx1),
      Real.log_lt_log_iff (by exact_mod_cast (hp i).pos) (by exact_mod_cast (hp j).pos)]
    exact Nat.cast_lt
  constructor
  · intro h
    exact ⟨fun i j hij => (hm i j).mp (h.1 hij), fun i => (share_lt hx (hp i).pos).mp (h.2 i)⟩
  · intro h
    exact ⟨fun i j hij => (hm i j).mpr (h.1 hij), fun i => (share_lt hx (hp i).pos).mpr (h.2 i)⟩

theorem packet_ofFn {n : ℕ} {p : Fin k → ℕ} (hp : p ∈ packet X s k n) :
    List.ofFn p = n.primeFactorsList := by
  obtain ⟨h,hmono,heq⟩ := mem_packet.mp hp
  have hperm : (List.ofFn p).Perm n.primeFactorsList :=
    Nat.primeFactorsList_unique (by rw [Fin.prod_ofFn]; exact heq) (by
      intro v hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      exact (mem_primesIn.mp (h i)).1)
  exact hperm.eq_of_sortedLE hmono.monotone.sortedLE_ofFn (Nat.primeFactorsList_sorted n)

theorem packet_card_le (X : ℕ) (s : ℝ) (k n : ℕ) : (packet X s k n).card ≤ 1 :=
  card_le_one.mpr fun _ hp _ hq =>
    List.ofFn_injective ((packet_ofFn hp).trans (packet_ofFn hq).symm)

theorem packet_weight_bound {C : ℝ} (hC : 0 ≤ C) {W : (Fin k → ℕ) → ℝ}
    (h : ∀ p, |W p| ≤ C) (n : ℕ) : |packetWeight X s W n| ≤ C := by
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun p _ => h p))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left hC (by exact_mod_cast packet_card_le X s k n)

theorem packet_rough {n : ℕ} {p : Fin k → ℕ} (hp : p ∈ packet X s k n)
    {r : ℕ} (hr : r.Prime) (hrn : r ∣ n) : (X:ℝ)^s < r := by
  obtain ⟨h,_,heq⟩ := mem_packet.mp hp
  have hn : n ≠ 0 := heq ▸ (pref_pos (Fintype.mem_piFinset.mpr h)).ne'
  have hmem : r ∈ List.ofFn p := by
    rw [packet_ofFn hp]
    exact (Nat.mem_primeFactorsList hn).mpr ⟨hr,hrn⟩
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hmem
  exact (mem_primesIn.mp (h i)).2.1

theorem tuple_snoc_sum (X : ℕ) (s : ℝ) (W : (Fin (d+1) → ℕ) → ℝ) :
    ∑ p ∈ primeTuples X s 2 (d+1), W p =
      ∑ p ∈ primeTuples X s 2 d,
        ∑ r ∈ primesIn ((X:ℝ)^s) ((X:ℝ)^(2:ℝ)), W (Fin.snoc p r) := by
  have hs := filter_piFinset_eq_map_snocEquiv (α := fun _ : Fin (d+1) => ℕ)
    (fun _ => primesIn ((X:ℝ)^s) ((X:ℝ)^(2:ℝ))) (fun _ => True)
  simp only [filter_true_of_mem (fun _ _ => trivial)] at hs
  unfold primeTuples
  rw [hs,sum_map,sum_product,sum_comm]
  rfl

theorem sum_packet_tuple (hx : 1 < X) (S : Finset ℕ)
    (W : (Fin (d+1) → ℕ) → ℝ) :
    ∑ n ∈ S, packetWeight X s W n =
      ∑ p ∈ primeTuples X s 2 (d+1),
        if pref p ∈ S then weightShell X s W p else 0 := by
  unfold packetWeight packet
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hh (i : Fin (d+1)) := mem_primesIn.mp (Fintype.mem_piFinset.mp hp i)
  rw [weightShell,shell_tuple_iff hx (fun i => (hh i).1),
    and_iff_left (show ∀ i, (X:ℝ)^s < p i from fun i => (hh i).2.1)]
  by_cases hm : StrictMono p
  · simp [hm]
  · simp [hm]

theorem pref_snoc (p : Fin d → ℕ) (r : ℕ) : pref (Fin.snoc p r) = pref p * r := by
  simp [pref,Fin.prod_univ_castSucc]

theorem terminal_mem_iff {u : ZMod q} {p : Fin d → ℕ} {r : ℕ}
    (hp : 0 < pref p) (hpu : IsUnit (pref p : ZMod q))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r.Prime) :
    pref (Fin.snoc p r) ∈ numClass u a b ↔
      r ∈ primeAP (terminalClass u p) (a/pref p) (b/pref p) := by
  rw [pref_snoc,mem_numClass ha hb,primeAP,mem_filter,mem_primesIn,
    terminalClass_iff hpu,div_lt_iff₀ (by positivity : 0 < (pref p:ℝ)),
    le_div_iff₀ (by positivity : 0 < (pref p:ℝ)),Nat.cast_mul,mul_comm (pref p:ℝ)]
  simp [hr,and_assoc]

theorem terminal_inner {u : ZMod q} {p : Fin d → ℕ}
    (hx : 4 ≤ X) (hp : 0 < pref p) (hpu : IsUnit (pref p : ZMod q))
    (hab : segment X a b) (W : (Fin (d+1) → ℕ) → ℝ) :
    (∑ r ∈ primesIn ((X:ℝ)^s) ((X:ℝ)^(2:ℝ)),
      if pref (Fin.snoc p r) ∈ numClass u a b then weightShell X s W (Fin.snoc p r) else 0) =
      ∑ r ∈ primeAP (terminalClass u p) (a/pref p) (b/pref p), weightShell X s W (Fin.snoc p r) := by
  have ha := (by positivity : 0 ≤ (X:ℝ)/16).trans hab.1
  have hb := ha.trans hab.2.2.1.le
  rw [← sum_filter]
  refine sum_subset ?_ ?_
  · intro r hr
    obtain ⟨h1,h2⟩ := mem_filter.mp hr
    exact (terminal_mem_iff hp hpu ha hb (mem_primesIn.mp h1).1).mp h2
  · intro r hr hn
    have hh := mem_primesIn.mp (mem_filter.mp hr).1
    unfold weightShell
    split_ifs with h
    swap
    · rfl
    exfalso
    apply hn
    have h1 := h.2 (Fin.last d)
    simp only [Function.comp_apply,Fin.snoc_last] at h1
    have h2 := (share_lt (by omega : 1 < X) hh.1.pos).mp h1
    have h3 : (r:ℝ) ≤ (X:ℝ)^(2:ℝ) := by
      have hm : (1:ℝ) ≤ pref p := by exact_mod_cast hp
      refine hh.2.2.trans ((div_le_self hb hm).trans (hab.2.1.trans ?_))
      rw [Real.rpow_two]
      nlinarith [show (4:ℝ) ≤ X by exact_mod_cast hx]
    exact mem_filter.mpr ⟨mem_primesIn.mpr ⟨hh.1,h2,h3⟩,
      (terminal_mem_iff hp hpu ha hb hh.1).mpr hr⟩

theorem normSum_packet {u : ZMod q} (hx : 4 ≤ X) (hh : PrimeData X s)
    (hq : q ∣ wheel X) (hab : segment X a b) (W : (Fin (d+1) → ℕ) → ℝ) :
    normSum X u a b (packetWeight X s W) =
      ∑ p ∈ primeTuples X s 2 d, terminal X s u a b W p / ∏ i, (p i:ℝ) := by
  rw [normSum,sum_packet_tuple hh.large,tuple_snoc_sum,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [terminal_inner hx (pref_pos hp) (pref_unit hh hq hp) hab W,terminal,
    primeScale,primeScale,← sub_div,div_div_eq_mul_div]
  have hm : (pref p:ℝ) = ∏ i, (p i:ℝ) := by simp [pref]
  have hpos : 0 < (pref p:ℝ) := by exact_mod_cast pref_pos hp
  rw [← hm]
  field_simp

def atom (n : ℕ) : ℝ := if n.Prime then 1 else 0

theorem normSum_atom {u : ZMod q} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    normSum X u a b atom = primeRatio X u a b := by
  have hs : (numClass u a b).filter Nat.Prime = primeAP u a b := by
    ext p
    rw [mem_filter,mem_numClass ha hb,primeAP,mem_filter,mem_primesIn]
    tauto
  rw [normSum,primeRatio,← hs]
  simp [atom]

theorem packet_limit {a b : ℕ → ℝ} {q : ℕ → ℕ} {u : ∀ X, ZMod (q X)} {K C : ℝ}
    {W : ℕ → (Fin (d+1) → ℕ) → ℝ} {f : (Fin (d+1) → ℝ) → ℝ}
    (hd : 0 < d) (hs : 1/10 ≤ s) (hK : 0 < K) (hT : TwistBound K)
    (hab : ∀ᶠ X in atTop, segment X (a X) (b X))
    (hq : ∀ᶠ X in atTop, q X ∣ wheel X ∧ IsUnit (u X))
    (hC : 0 ≤ C) (hw : ∀ᶠ X in atTop, ∀ t, |W X t| ≤ C) (hW : stableWeight s W f) :
    Tendsto (fun X => normSum X (u X) (a X) (b X) (packetWeight X s (W X))) atTop
      (𝓝 (simplexMean s f)) := by
  refine (terminal_limit hd hs hK hT hab hq hC hw hW).congr' ?_
  filter_upwards [primeData_eventually hs hK hT,hab,hq,eventually_ge_atTop 4]
    with X hh habX hqX hx using (normSum_packet hx hh hqX.1 habX _).symm

theorem atom_limit {a b : ℕ → ℝ} {q : ℕ → ℕ} {u : ∀ X, ZMod (q X)} {K : ℝ}
    (hK : 0 < K) (hT : TwistBound K)
    (hab : ∀ᶠ X in atTop, segment X (a X) (b X))
    (hq : ∀ᶠ X in atTop, q X ∣ wheel X ∧ IsUnit (u X)) :
    Tendsto (fun X => normSum X (u X) (a X) (b X) atom) atTop (𝓝 1) := by
  refine (primeRatio_limit hK hT hab hq).congr' ?_
  filter_upwards [hab] with X h
  have ha := (by positivity : 0 ≤ (X:ℝ)/16).trans h.1
  exact (normSum_atom ha (ha.trans h.2.2.1.le)).symm

theorem abs_packet_weight (W : (Fin k → ℕ) → ℝ) (n : ℕ) :
    |packetWeight X s W n| = packetWeight X s (fun p => |W p|) n := by
  unfold packetWeight
  rcases (packet X s k n).eq_empty_or_nonempty with h|⟨p,hp⟩
  · simp [h]
  · have h : packet X s k n = {p} := by
      ext y
      exact ⟨fun hy => mem_singleton.mpr ((card_le_one.mp (packet_card_le X s k n)) y hy p hp),
        fun hy => by rwa [mem_singleton.mp hy]⟩
    simp [h]

end
end AdjacentPair.Ord

end FileOrdPacket
