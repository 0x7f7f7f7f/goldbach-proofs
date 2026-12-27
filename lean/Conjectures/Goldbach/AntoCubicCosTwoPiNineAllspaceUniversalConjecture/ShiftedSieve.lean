import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.SupplyLaw
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.SievePrelim
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FieldSupply
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.UnitPrimes
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.SmallConductors
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.LocalWave

section

/-! Uniform lattice counts independent of the position and the half-open convention. -/

open MeasureTheory Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic81.Semi

variable {t : ℝ} {M : ℕ}

private def fee (z : ℝ) : ℝ := 3*z + 3*z^2 + z^3

private lemma expand_cost {l : Space} {z L : ℝ} (hz : 0 ≤ z) (hL : 0 ≤ L)
    (hl : ∀ i, 0 ≤ l i) (hu : ∀ i, l i ≤ L) :
    (∏ i, (l i+z)) ≤ (∏ i, l i) + fee z * (L+1)^2 := by
  rw [Fin.prod_univ_three,Fin.prod_univ_three]
  let H := L+1
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hH0 : 0 ≤ H := by linarith
  have h (i) : l i ≤ H := (hu i).trans (le_add_of_nonneg_right zero_le_one)
  have h₁ (i j) : z * (l i * l j) ≤ z * H^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h i) (h j) (hl j) hH0) hz
  have h₂ (i) : z^2 * l i ≤ z^2 * H^2 :=
    mul_le_mul_of_nonneg_left ((h i).trans (by nlinarith)) (sq_nonneg z)
  have h₃ : z^3 ≤ z^3 * H^2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
  change _ ≤ _ + fee z * H^2
  unfold fee
  linarith only [h₁ 0 1, h₁ 0 2, h₁ 1 2, h₂ 0, h₂ 1, h₂ 2, h₃]

private lemma sandwich_cost {l : Space} {z L V : ℝ} (hz : 0 ≤ z) (hL : 0 ≤ L)
    (hl : ∀ i, 0 ≤ l i) (hu : ∀ i, l i ≤ L)
    (h₀ : (∏ i, max (l i-z) 0) ≤ V) (h₁ : V ≤ ∏ i, (l i+z)) :
    |V - (∏ i, l i)| ≤ fee z * (L+1)^2 := by
  apply abs_sub_le_iff.mpr
  constructor
  · exact sub_le_iff_le_add'.mpr (h₁.trans (expand_cost hz hL hl hu))
  let m : Space := fun i => max (l i-z) 0
  have hm (i) : m i ≤ L := max_le (by linarith [hu i]) hL
  have hh : (∏ i, l i) ≤ ∏ i, (m i + z) := by
    apply prod_le_prod₀ (fun _ _ => hl _)
    intro i _
    exact sub_le_iff_le_add.mp (le_max_left (l i-z) _)
  exact sub_le_iff_le_add'.mpr (hh.trans
    ((expand_cost hz hL (fun i => le_max_right _ _) hm).trans (add_le_add_left h₀ _)))

private lemma box_cost (ht : t^3 = 3*t+1) (hM : 0 < M) (x : Residue.Ring M)
    (pos : Fin 3 → Prop) (a b : Space) (L : ℝ)
    (hL : 0 ≤ L) (hab : ∀ i, a i ≤ b i) (hle : ∀ i, b i - a i ≤ L) :
    let s := (points t (box pos a b)).filter fun y => Residue.res M y = x
    |volume.real (cluster t M s) - (∏ i, (b i-a i))| ≤ fee (2*radius ht M)*(L+1)^2 := by
  intro s
  let r := radius ht M
  have hr : 0 < r := radius_pos _ _
  have hc {z : Space} {v : Triple} (h : ‖z-emb t v‖ < r) (i) : |z i-emb t v i| < r := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using lt_of_le_of_lt (norm_le_pi_norm _ i) h
  have ha : Set.Icc (fun i => a i+r) (fun i => b i-r) ⊆ cluster t M s := by
    intro z hz
    apply cluster_lower ht hM x
    intro v hv hd
    refine mem_filter.mpr ⟨(mem_points ht (box_bounded _ _ _)).mpr (mem_box.mpr ?_),hv⟩
    intro i
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (hc hd i)
    have h₃ : a i+r ≤ z i := hz.1 i
    have h₄ : z i ≤ b i-r := hz.2 i
    split <;> constructor <;> linarith
  have hb : cluster t M s ⊆ Set.Icc (fun i => a i-r) (fun i => b i+r) := by
    intro z hz
    obtain ⟨v,hv,hd⟩ := cluster_upper ht hz
    have h := box_sub pos a b
      ((mem_points ht (box_bounded _ _ _)).mp (mem_filter.mp hv).1)
    constructor
    · intro i
      have h₁ := (abs_lt.mp (hc hd i)).1
      linarith [h.1 i]
    · intro i
      have h₁ := (abs_lt.mp (hc hd i)).2
      linarith [h.2 i]
  have hm := measureReal_mono (μ:=volume) ha
    ((isCompact_Icc.isBounded.subset hb).measure_lt_top.ne)
  have hn := measureReal_mono (μ:=volume) hb isCompact_Icc.measure_lt_top.ne
  rw [volume_real_Icc] at hm hn
  refine sandwich_cost (l := fun i => b i - a i) (by exact mul_nonneg (by norm_num) hr.le)
    hL (fun i => sub_nonneg.mpr (hab i)) hle ?_ ?_
  · convert hm using 1
    apply prod_congr rfl
    intro i _
    dsimp [r]
    congr 1
    ring
  · convert hn using 1
    apply prod_congr rfl
    intro i _
    dsimp [r]
    rw [max_eq_left (by dsimp [r] at hr; linarith [hab i])]
    ring

theorem class_box_count {t : ℝ} (ht : t^3 = 3*t+1) {M : ℕ} (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : Residue.Ring M) (pos : Fin 3 → Prop) (a b : Space) (L : ℝ),
      0 ≤ L → (∀ i, a i ≤ b i) → (∀ i, b i - a i ≤ L) →
      |(((points t (box pos a b)).filter fun y => Residue.res M y = x).card : ℝ)
        - (∏ i, (b i-a i))/9/(M:ℝ)^3| ≤ K*(L+1)^2 := by
  have hr := radius_pos ht M
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  refine ⟨fee (2*radius ht M)/9/(M:ℝ)^3, by unfold fee; positivity, ?_⟩
  intro x pos a b L hL hab hle
  let s := (points t (box pos a b)).filter fun y => Residue.res M y = x
  have h := box_cost ht hM x pos a b L hL hab hle
  have hv := vol_cluster ht (s:=s) (x:=x) (fun _ hy => (mem_filter.mp hy).2)
  unfold vol at hv
  change |(s.card : ℝ) - _| ≤ _
  calc
    _ = |volume.real (cluster t M s) - (∏ i, (b i-a i))| / 9 / (M:ℝ)^3 := by
      rw [div_eq_iff (by norm_num : (9:ℝ) ≠ 0)] at hv
      rw [hv, ← abs_of_pos (show (0:ℝ) < 9 by norm_num), ← abs_div, abs_of_pos (show (0:ℝ) < 9 by norm_num)]
      rw [← abs_of_pos (pow_pos hm 3), ← abs_div]
      congr 1
      rw [abs_of_pos (pow_pos hm 3)]
      field_simp
    _ ≤ fee (2*radius ht M)*(L+1)^2 / 9 / (M:ℝ)^3 := by
      gcongr
    _ = _ := by ring

theorem box_count {t : ℝ} (ht : t^3 = 3*t+1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (pos : Fin 3 → Prop) (a b : Space) (L : ℝ),
      0 ≤ L → (∀ i, a i ≤ b i) → (∀ i, b i - a i ≤ L) →
      |((points t (box pos a b)).card : ℝ) - (∏ i, (b i-a i))/9| ≤ K*(L+1)^2 := by
  obtain ⟨K,hK,h⟩ := class_box_count ht (M:=1) (by decide)
  have he (y) : Residue.res 1 y = Residue.res 1 0 := by
    rw [Residue.res_eq]
    simp [Supply.congruent]
  refine ⟨K,hK,?_⟩
  intro pos a b L hL hab hle
  simpa [he] using h (Residue.res 1 0) pos a b L hL hab hle

end Cubic81.Semi

end
end

section

/-!
Every ideal quotient of cardinality at most R³ has a full set of
representatives of norm at most C R. A single short vector in the
kernel suffices, since all its multiples are in the kernel.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic81.Sieve
open Cubic81.Field Supply

private lemma nsmul_length (q : ℕ) (v : Triple) : ‖q • v‖ = (q:ℝ) * ‖v‖ := by
  simp only [Prod.norm_def,Prod.smul_fst,Prod.smul_snd]
  simp only [Int.norm_eq_abs,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast,
    mul_max_of_nonneg _ _ (Nat.cast_nonneg q)]

private lemma small_product :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : Triple, ‖prod x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨C,hC,hu,hl,_⟩ := coordinates_bound
  have hc : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C^3,one_le_pow₀ hC,fun x y => ?_⟩
  apply (hl _).trans
  rw [ofTriple_mul,CMGold.emb_mul]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hc).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (hu x) (hu y) (norm_nonneg _) (by positivity)) hc).trans_eq (by ring)

private lemma short_remainder {C : ℝ} (hC : 1 ≤ C)
    (hc : ∀ x y : Triple, ‖prod x y‖ ≤ C * ‖x‖ * ‖y‖)
    {v : Triple} (hv : v ≠ 0) (x : Triple) :
    ∃ z : Triple, ‖x - prod v z‖ ≤ C * ‖v‖ := by
  let d := nval v
  have hd : 0 < d := Int.natAbs_pos.mpr (norm_ne hv)
  have hdv : (d : O) ∈ principal v := by
    simpa only [d,principal_abs] using Ideal.absNorm_mem (principal v)
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp ((principal v).mul_mem_right (ofTriple x) hdv)
  obtain ⟨y,rfl⟩ := ofTriple_onto u
  obtain ⟨r,z,hr,hy⟩ := small_lift hd y
  have he : d • (x - prod v z) = prod v r := by
    apply ofTriple_inj
    rw [← hy,map_add,map_nsmul,nsmul_eq_mul] at hu
    rw [map_nsmul,map_sub,ofTriple_mul,nsmul_eq_mul,ofTriple_mul]
    linear_combination hu
  refine ⟨z,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  rw [← nsmul_length,he,mul_comm (d:ℝ)]
  exact (hc _ _).trans (mul_le_mul_of_nonneg_left hr
    (mul_nonneg (zero_le_one.trans hC) (norm_nonneg _)))

private lemma short_kernel {G : Type*} [AddCommGroup G] [Fintype G]
    (π : Triple →+ G) {R : ℝ} (hr : 1 ≤ R) (hs : (Fintype.card G:ℝ) ≤ R^3) :
    ∃ v : Triple, v ≠ 0 ∧ π v = 0 ∧ ‖v‖ ≤ 2 * R := by
  have hcard : (univ : Finset G).card < (box3 R).card := by
    rw [card_univ]
    suffices (Fintype.card G:ℝ) < (box3 R).card by exact_mod_cast this
    rw [box_card (zero_le_one.trans hr)]
    exact hs.trans_lt (pow_lt_pow_left₀ (by linarith [Int.lt_floor_add_one R])
      (zero_le_one.trans hr) (by decide))
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := π) (fun _ _ => mem_univ _)
  exact ⟨x-y,sub_ne_zero.mpr hne,by rw [map_sub,he,sub_self],
    (norm_sub_le x y).trans (by linarith [box_mem.mp hx,box_mem.mp hy])⟩

lemma level_mul {M : ℕ} {A : Finset (Ideal O)} (x y : Triple) :
    levelReduce M A (prod x y) = levelReduce M A x * levelReduce M A y := by
  apply Prod.ext
  · exact (congrArg (Ideal.Quotient.mk (modulus M)) (ofTriple_mul x y)).trans
      (map_mul _ _ _)
  · exact funext fun i => (congrArg (Ideal.Quotient.mk i.val) (ofTriple_mul x y)).trans
      (map_mul _ _ _)

lemma near_level :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) (A : Finset (Ideal O)), 0 < M →
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, ¬ P ∣ modulus M) →
      ∀ R : ℝ, 1 ≤ R → (M:ℝ)^3 * period A ≤ R^3 →
      ∀ w, ∃ x : Triple, levelReduce M A x = w ∧ ‖x‖ ≤ C * R := by
  obtain ⟨C,hC,hc⟩ := small_product
  refine ⟨2*C,by linarith,?_⟩
  intro M A hm hp ho R hr hs w
  let _ : Finite (O ⧸ modulus M) :=
    (modulus M).finiteQuotientOfFreeOfNeBot (modulus_ne hm)
  let _ := Fintype.ofFinite (O ⧸ modulus M)
  let _ : ∀ P : A, Fintype (O ⧸ P.val) := residueFintype hp
  obtain ⟨v,hv,hve,hvb⟩ := short_kernel (levelReduce M A) hr
    (by rw [Fintype.card_prod,level_card,residue_card,Nat.cast_mul,Nat.cast_pow]; exact hs)
  obtain ⟨x,rfl⟩ := level_surjective hp ho w
  obtain ⟨z,hz⟩ := short_remainder hC hc hv x
  refine ⟨x - prod v z, by rw [map_sub,level_mul,hve,zero_mul,sub_zero],hz.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hvb (zero_le_one.trans hC)).trans_eq (by ring)

end Cubic81.Sieve

end
end

section

/-!
A uniform discrepancy for simultaneous ideal congruences in a real box.
The radius parameter R is any upper bound for the cube root of the index.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic81.Sieve
open Cubic81.Field Supply Semi

def Window (M Z : ℕ) (s : Finset Triple) (V E : ℝ) : Prop :=
  ∀ q : Finset (Ideal O), (∀ P ∈ q, Prime P) → (∀ P ∈ q, ¬ P ∣ modulus M) →
    period q ≤ Z * Z → ∀ w,
    |(M:ℝ)^3 * period q * ((s.filter (fun x => levelReduce M q x = w)).card:ℝ) - V| ≤ E

private lemma translate_card {G : Type*} [AddCommGroup G] [Fintype G]
    (π : Triple →+ G) (s u : Finset Triple)
    (ht : ∀ g, ∃ z, π z = g ∧ ∀ x ∈ s, x+z ∈ u) (w : G) :
    Fintype.card G * (s.filter fun x => π x = w).card ≤ u.card ∧
    s.card ≤ Fintype.card G * (u.filter fun x => π x = w).card := by
  have hb (v w : G) :
      (s.filter fun x => π x = v).card ≤ (u.filter fun x => π x = w).card := by
    obtain ⟨z,hz,hs⟩ := ht (w-v)
    refine card_le_card_of_injOn (fun x => x+z) ?_ (add_left_injective z).injOn
    intro x hx
    obtain ⟨hxs,hxv⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs x hxs, by rw [map_add,hxv,hz,add_sub_cancel]⟩
  constructor
  · have he := card_eq_sum_card_fiberwise (s:=u) (t:=univ) (f:=π) (fun _ _ => mem_univ _)
    rw [he]
    simpa only [sum_const,card_univ,smul_eq_mul] using
      sum_le_sum (s:=univ) (fun v _ => hb w v)
  have he := card_eq_sum_card_fiberwise (s:=s) (t:=univ) (f:=π) (fun _ _ => mem_univ _)
  rw [he]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s:=univ) (fun v _ => hb v w)

private lemma translate_box {t r : ℝ} (ht : t^3 = 3*t+1) (pos : Fin 3 → Prop)
    (a b a' b' : Space) (ha : ∀ i, a' i = a i - r) (hb : ∀ i, b' i = b i + r)
    {z : Triple} (hz : ‖emb t z‖ ≤ r) (x : Triple) (hx : x ∈ points t (box pos a b)) :
    x+z ∈ points t (box pos a' b') := by
  rw [mem_points ht (box_bounded ..),mem_box] at hx ⊢
  intro i
  specialize hx i
  have hh : |realPlaces t i z| ≤ r := by
    simpa only [Real.norm_eq_abs,emb_apply] using (norm_le_pi_norm (emb t z) i).trans hz
  rw [ha i,hb i,emb_apply,map_add]
  rw [emb_apply] at hx
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  split_ifs at hx ⊢ <;> constructor <;> linarith

private lemma prod_change {l : Space} {L r : ℝ} (hr : 0 ≤ r) (hr' : 2*r ≤ L)
    (hl : ∀ i, 0 ≤ l i) (hu : ∀ i, l i ≤ L) :
    (∏ i, (l i + 2*r))/9 ≤ (∏ i, l i)/9 + 2*L^2*r := by
  rw [Fin.prod_univ_three,Fin.prod_univ_three]
  have hL : 0 ≤ L := by linarith
  have h₁ (i j) : l i * l j * r ≤ L^2 * r := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hu i) (hu j) (hl j) hL) hr
  have h₂ (i) : l i * (2*r) * r ≤ L^2 * r := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hu i) hr' (by positivity) hL) hr
  have h₃ : (2*r)*(2*r)*r ≤ L^2*r := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hr' hr' (by positivity) hL) hr
  linarith only [h₁ 0 1,h₁ 1 2,h₁ 0 2,h₂ 0,h₂ 1,h₂ 2,h₃,show 0 ≤ L^2*r by positivity]


private lemma sandwich {t K : ℝ} (ht : t^3 = 3*t+1) (hK : 0 < K)
    (hc : ∀ (pos : Fin 3 → Prop) (a b : Space) (L : ℝ),
      0 ≤ L → (∀ i, a i ≤ b i) → (∀ i, b i - a i ≤ L) →
      |((points t (box pos a b)).card : ℝ) - (∏ i, (b i-a i))/9| ≤ K*(L+1)^2)
    {G : Type*} [AddCommGroup G] [Fintype G] (π : Triple →+ G)
    (pos : Fin 3 → Prop) (a b : Space) {r L : ℝ} (hr : 1 ≤ r)
    (hl : ∀ i, 2*r ≤ b i - a i) (hu : ∀ i, b i - a i ≤ L)
    (hn : ∀ g, ∃ z, π z = g ∧ ‖emb t z‖ ≤ r) (w : G) :
    |(Fintype.card G:ℝ) * (((points t (box pos a b)).filter (fun x => π x = w)).card:ℝ) -
      (∏ i, (b i-a i))/9| ≤ (9*K+2)*L^2*r := by
  have hr' : 2*r ≤ L := (hl 0).trans (hu 0)
  have hL : 0 ≤ 2*L := by linarith
  have hr₀ : 0 ≤ r := by linarith
  let a₁ : Space := fun i => a i + r
  let b₁ : Space := fun i => b i - r
  let a₂ : Space := fun i => a i - r
  let b₂ : Space := fun i => b i + r
  let s := points t (box pos a b)
  let u := points t (box pos a₁ b₁)
  let v := points t (box pos a₂ b₂)
  have hus : (u.card:ℝ) ≤ (Fintype.card G:ℝ) *
      ((s.filter (fun x => π x = w)).card:ℝ) := by
    norm_cast
    refine (translate_card π u s ?_ w).2
    intro g
    obtain ⟨z,hz,hz'⟩ := hn g
    exact ⟨z,hz,translate_box ht pos a₁ b₁ a b (by simp [a₁]) (by simp [b₁]) hz'⟩
  have hsv : (Fintype.card G:ℝ) * ((s.filter (fun x => π x = w)).card:ℝ) ≤ (v.card:ℝ) := by
    norm_cast
    refine (translate_card π s v ?_ w).1
    intro g
    obtain ⟨z,hz,hz'⟩ := hn g
    exact ⟨z,hz,translate_box ht pos a b a₂ b₂ (by simp [a₂]) (by simp [b₂]) hz'⟩
  have ha : ∀ i, a₁ i ≤ b₁ i := by intro i; dsimp [a₁,b₁]; linarith [hl i]
  have hb : ∀ i, b₁ i - a₁ i ≤ L := by intro i; dsimp [a₁,b₁]; linarith [hu i]
  have hu' := (abs_sub_le_iff.mp (hc pos a₁ b₁ (2*L) hL ha
    (fun i => by linarith [hb i]))).2
  have hv' := (abs_sub_le_iff.mp (hc pos a₂ b₂ (2*L) hL
    (fun i => by dsimp [a₂,b₂]; linarith [hl i])
    (fun i => by dsimp [a₂,b₂]; linarith [hu i]))).1
  have he : K*(2*L+1)^2 ≤ 9*K*L^2*r := by
    have h₁ : (2*L+1)^2 ≤ (3*L)^2 := by gcongr; linarith
    exact (mul_le_mul_of_nonneg_left h₁ hK.le).trans
      ((le_mul_of_one_le_right (by positivity) hr).trans_eq (by ring))
  have hp := prod_change (l:=fun i => b i - a i) hr₀ hr'
    (fun i => by linarith [hl i]) hu
  have hq := prod_change (l:=fun i => b₁ i - a₁ i) hr₀ hr'
    (fun i => sub_nonneg.mpr (ha i)) hb
  have h₁ (i) : b₁ i - a₁ i + 2*r = b i - a i := by dsimp [a₁,b₁]; ring
  have h₂ (i) : b i - a i + 2*r = b₂ i - a₂ i := by dsimp [a₂,b₂]; ring
  simp only [h₁] at hq
  simp only [h₂] at hp
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [hsv,hv',hp,he]
  · linarith only [hus,hu',hq,he]


theorem window_real {t : ℝ} (ht : t^3 = 3*t+1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (M Z : ℕ) (L R : ℝ) (pos : Fin 3 → Prop) (a b : Space),
      0 < M → 1 ≤ R → (M:ℝ)^3 * (Z:ℝ)^2 ≤ R^3 →
      (∀ i, K * R ≤ b i - a i) → (∀ i, b i - a i ≤ L) →
      Window M Z (points t (box pos a b)) ((∏ i, (b i-a i))/9) (K*L^2*R) := by
  obtain ⟨A,hA,hnear⟩ := near_level
  obtain ⟨B,hB,hcount⟩ := box_count ht
  let J := ‖(equiv ht).toContinuousLinearMap‖
  have hJ : 0 ≤ J := norm_nonneg _
  let H := J*A + 1
  let K := (9*B + 2)*H
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hH : 1 ≤ H := le_add_of_nonneg_left (by positivity)
  have hH' : 2*H ≤ K := mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hH)
  refine ⟨K,by linarith,?_⟩
  intro M Z L R pos a b hm hr hs hl hu q hp ho hq w
  let _ : Finite (O ⧸ modulus M) :=
    (modulus M).finiteQuotientOfFreeOfNeBot (modulus_ne hm)
  let _ := Fintype.ofFinite (O ⧸ modulus M)
  let _ : ∀ P : q, Fintype (O ⧸ P.val) := residueFintype hp
  have hs' : (M:ℝ)^3 * period q ≤ R^3 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hs
    rw [sq]
    exact_mod_cast hq
  have hr₀ := zero_le_one.trans hr
  have hn (g) : ∃ z, levelReduce M q z = g ∧ ‖emb t z‖ ≤ H*R := by
    obtain ⟨z,hz,hz'⟩ := hnear M q hm hp ho R hr hs' g
    refine ⟨z,hz,(emb_le_norm ht z).trans ?_⟩
    exact (mul_le_mul_of_nonneg_left hz' hJ).trans (by unfold H; nlinarith)
  have hl' (i) : 2*(H*R) ≤ b i - a i := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hH' hr₀).trans (hl i)
  have hh := sandwich ht hB hcount (levelReduce M q) pos a b
    (one_le_mul_of_one_le_of_one_le hH hr) hl' hu hn w
  rw [Fintype.card_prod,level_card,residue_card,Nat.cast_mul,Nat.cast_pow] at hh
  rw [show (9*B+2)*L^2*(H*R) = K*L^2*R by unfold K; ring] at hh
  convert hh using 1
  congr 5
  ext
  simp

end Cubic81.Sieve

end
end

section

/-!
Total variation of the Ramanujan factors is at most 2 per prime.
This keeps the loss in the short box estimate below any positive power.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic81.Sieve
open Cubic81.Field Supply

private def localRam (p : Ideal O) (u : O ⧸ p) : ℝ :=
  (if u=0 then (p.absNorm:ℝ) else 0)-1

private lemma localRam_sum (p : Ideal O) [Fintype (O ⧸ p)] :
    ∑ u, localRam p u = 0 := by
  simp [localRam,sum_sub_distrib,← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard]

private lemma localRam_abs (p : Ideal O) [Fintype (O ⧸ p)] :
    (∑ u, |localRam p u|) ≤ 2*(p.absNorm:ℝ) := by
  refine (sum_le_sum fun u _ => abs_sub (if u=0 then (p.absNorm:ℝ) else 0) (1:ℝ)).trans ?_
  simp [sum_add_distrib,← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard,two_mul,
    apply_ite abs]

private def liftAtom (q : Finset (Ideal O)) (g : Residues q) : ℝ :=
  ∏ i : q, localRam i.val (g i)

private lemma liftAtom_apply (q : Finset (Ideal O)) (x : Triple) :
    liftAtom q (reduce q x) = ramValue q (ofTriple x) := by
  rw [ramValue,← prod_attach]
  refine prod_congr rfl fun i _ => ?_
  change ((if Ideal.Quotient.mk i.val (ofTriple x) = 0 then (i.val.absNorm:ℝ) else 0) - 1) = _
  simp only [Ideal.Quotient.eq_zero_iff_mem]

private lemma liftAtom_sum (q : Finset (Ideal O)) [∀ P : q, Fintype (O ⧸ P.val)] :
    ∑ g, liftAtom q g = (period q:ℝ) * (if q = ∅ then 1 else 0) := by
  rw [show (∑ g, liftAtom q g) = ∏ i : q, ∑ u, localRam i.val u from
    (Fintype.prod_sum (fun i : q => localRam i.val)).symm]
  by_cases he : q=∅
  · subst q
    simp [period]
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr he
  rw [ite_eq_right he,mul_zero]
  exact prod_eq_zero (mem_univ (⟨p,hp⟩ : q)) (localRam_sum (⟨p,hp⟩ : q).val)

private lemma liftAtom_abs (q : Finset (Ideal O)) [∀ P : q, Fintype (O ⧸ P.val)] :
    (∑ g, |liftAtom q g|) ≤ 2^q.card * (period q:ℝ) := by
  simp only [liftAtom,abs_prod]
  rw [← Fintype.prod_sum (fun i : q => fun u => |localRam i.val u|)]
  refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    (fun i _ => localRam_abs i.val)).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,period,Nat.cast_prod]
  exact congrArg (_ * ·) (prod_coe_sort q (fun p => (p.absNorm:ℝ)))

variable {M Z : ℕ} {s : Finset Triple} {V E : ℝ}

def cellPoints (s : Finset Triple) (r : Residue.Ring M) :=
  s.filter fun x => Residue.res M x = r

theorem Window.ram_estimate (hw : Window M Z s V E) (he : 0 ≤ E) (r : Residue.Ring M)
    (q : Finset (Ideal O)) (hp : ∀ P ∈ q, Prime P) (ho : ∀ P ∈ q, ¬ P ∣ modulus M)
    (hq : period q ≤ Z*Z) :
    |(M:ℝ)^3 * (∑ x ∈ cellPoints s r, ramValue q (ofTriple x)) -
      V * (if q = ∅ then 1 else 0)| ≤ E * 2^q.card := by
  let _ : ∀ P : q, Fintype (O ⧸ P.val) := residueFintype hp
  let u (g) := (cellPoints s r).filter fun x => reduce q x = g
  have hb (g) : |(M:ℝ)^3 * period q * ((u g).card:ℝ) - V| ≤ E := by
    convert hw q hp ho hq (r,g) using 1
    congr 5
    ext x
    simp only [u,cellPoints,mem_filter,and_assoc]
    exact and_congr_right' (Prod.mk.injEq _ _ _ _).symm.to_iff
  have heq : (∑ x ∈ cellPoints s r, ramValue q (ofTriple x)) =
      ∑ g, ((u g).card:ℝ) * liftAtom q g := by
    rw [← sum_fiberwise (cellPoints s r) (reduce q)]
    refine sum_congr rfl fun g _ => ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => (liftAtom_apply q x).symm.trans
      (congrArg (liftAtom q) (mem_filter.mp hx).2)
  have hnorm : 0 < (period q:ℝ) := by exact_mod_cast period_pos hp
  rw [heq]
  apply le_of_mul_le_mul_left _ hnorm
  rw [← abs_of_pos hnorm, ← abs_mul,abs_of_pos hnorm]
  have hsum : (period q:ℝ) * ((M:ℝ)^3 * (∑ g, ((u g).card:ℝ)*liftAtom q g) -
      V * (if q = ∅ then 1 else 0)) =
      ∑ g, ((M:ℝ)^3 * period q * ((u g).card:ℝ) - V) * liftAtom q g := by
    simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    rw [liftAtom_sum]
    ring
  rw [hsum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun g _ => ?_).trans
    (le_trans (le_of_eq (mul_sum _ _ _).symm)
      ((mul_le_mul_of_nonneg_left (liftAtom_abs q) he).trans_eq (by ring)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb g) (abs_nonneg _)

end Cubic81.Sieve

end
end

section

/-! Selberg's square on a window with a uniform index-weighted discrepancy. -/
open Finset NumberField Real Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Cubic81.Sieve
open Cubic81.Field Supply Orders

variable {M Z : ℕ} {s : Finset Triple} {V E : ℝ}

private lemma pack_total (A : Finset (Ideal O)) (Z : ℕ) :
    (∑ q ∈ selPack A Z, (6:ℝ)^q.card / period q) ≤ ∏ P ∈ A, (1 + 6/(P.absNorm:ℝ)) := by
  rw [prod_one_add]
  simp only [prod_div_distrib,prod_const,period,Nat.cast_prod]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

private def weightCost (A : Finset (Ideal O)) : ℝ :=
  (∏ P ∈ A, (1 + 3/(P.absNorm:ℝ))) * ∏ P ∈ A, (1 + 6/(P.absNorm:ℝ))

private lemma coeff_total {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) (hz : 1 ≤ Z) :
    (∑ q ∈ selPack A (Z*Z), |ramCoeff A Z Z q| * 2^q.card) ≤ weightCost A := by
  let B := ∏ P ∈ A, (1 + 3/(P.absNorm:ℝ))
  have hB : 0 ≤ B := prod_nonneg fun _ _ => by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pack_total A (Z*Z)) hB)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  refine (mul_le_mul_of_nonneg_right (ramCoeff_bound hp hz hz (pack_mem.mp hq).1)
    (by positivity : 0 ≤ (2:ℝ)^q.card)).trans_eq ?_
  rw [show (6:ℝ) = 3*2 by norm_num,mul_pow]
  ring

private lemma sum_weight {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (r : Residue.Ring M) (Z : ℕ) :
    (∑ x ∈ cellPoints s r, selWeight A Z (hitPrimes A (ofTriple x)) ^ 2) =
      ∑ q ∈ selPack A (Z*Z), ramCoeff A Z Z q * ∑ x ∈ cellPoints s r, ramValue q (ofTriple x) := by
  simp only [sq,selWeight_expansion hp]
  rw [sum_comm]
  exact sum_congr rfl fun q hq => by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => congrArg (_ * ·) (ram_hit (pack_mem.mp hq).1 _)

private lemma Window.weight_bound (hw : Window M Z s V E) (he : 0 ≤ E) (r : Residue.Ring M)
    (hz : 1 ≤ Z) {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (ho : ∀ P ∈ A, ¬ P ∣ modulus M) :
    (M:ℝ)^3 * (∑ x ∈ cellPoints s r, selWeight A Z (hitPrimes A (ofTriple x)) ^ 2) ≤
      V * selCov A Z Z + E * weightCost A := by
  have h₀ : ∅ ∈ selPack A (Z*Z) := pack_mem.mpr
    ⟨empty_subset _,by simpa [period] using Nat.mul_le_mul hz hz⟩
  have hmain : V * selCov A Z Z =
      ∑ q ∈ selPack A (Z*Z), ramCoeff A Z Z q * (V * if q = ∅ then 1 else 0) := by
    rw [sum_eq_single_of_mem ∅ h₀ (by intros; simp_all only [ite_false,mul_zero])]
    rw [ite_eq_left rfl,mul_one,ramCoeff_empty hp,mul_comm]
  rw [sum_weight hp,← sub_le_iff_le_add',hmain,mul_sum,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (coeff_total hp hz) he)
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hs,hz'⟩ := pack_mem.mp hq
  have hb := hw.ram_estimate he r q (fun p h => hp p (hs h)) (fun p h => ho p (hs h)) hz'
  rw [mul_left_comm,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_left_comm E]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

private lemma Window.count_bound (hw : Window M Z s V E) (he : 0 ≤ E) (r : Residue.Ring M)
    (hz : 1 ≤ Z) {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (ho : ∀ P ∈ A, ¬ P ∣ modulus M) (P : Finset Triple)
    (hP : ∀ x ∈ P, x ∈ s ∧ Residue.res M x = r ∧ good x ∧ Z < nval x) :
    (M:ℝ)^3 * P.card ≤ V * selCov A Z Z + E * weightCost A := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hw.weight_bound he r hz hp ho)
  have hs : P ⊆ cellPoints s r := fun x hx =>
    mem_filter.mpr ⟨(hP x hx).1,(hP x hx).2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
  rw [show (P.card:ℝ) = ∑ _ ∈ P, (1:ℝ) by simp]
  exact sum_le_sum fun x hx => by
    rw [selWeight_large hp hz (hP x hx).2.2.1 (hP x hx).2.2.2,one_pow]


private lemma prime_cost {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Z : ℕ in atTop, ∀ A : Finset (Ideal O),
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, P.absNorm ≤ Z) →
      weightCost A * (c * log Z) ≤ B * (Z:ℝ)^(0.000003:ℝ) := by
  have hδ : 0 < (0.000001:ℝ) := by norm_num
  obtain ⟨B,hB,h₁⟩ := singular_power_bound (by norm_num : (0:ℝ) ≤ 3) hδ
  obtain ⟨D,hD,h₂⟩ := singular_power_bound (by norm_num : (0:ℝ) ≤ 6) hδ
  refine ⟨B*D,by positivity,?_⟩
  have hlim : ∀ᶠ x : ℝ in atTop, c * log x ≤ x^(0.000001:ℝ) := by
    filter_upwards [((isLittleO_log_rpow_atTop hδ).const_mul_left c).bound zero_lt_one,
      eventually_gt_atTop (0:ℝ)] with x hx hx'
    change ‖c * log x‖ ≤ 1 * ‖x^(0.000001:ℝ)‖ at hx
    rw [one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ x^(0.000001:ℝ)),Real.norm_eq_abs] at hx
    exact (le_abs_self _).trans hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlim,eventually_ge_atTop 1] with Z hl hz
  intro A hp hA
  have hz' : 1 ≤ (Z:ℝ) := by exact_mod_cast hz
  have hZ := zero_lt_one.trans_le hz'
  have hA' (P) (hP : P ∈ A) : (P.absNorm:ℝ) ≤ Z := by exact_mod_cast hA P hP
  have hcost := mul_le_mul (h₁ Z hz' A hp hA') (h₂ Z hz' A hp hA')
    (prod_nonneg fun _ _ => by positivity) (by positivity)
  refine (mul_le_mul hcost hl (mul_nonneg hc.le (log_nonneg hz')) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm, mul_assoc (B*D),← rpow_add hZ,← rpow_add hZ]
  norm_num

private lemma main_error {m p a d c u v e g b : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hm : m * d = p) (hc : 0 ≤ c) (hv : 0 ≤ v) (he : 0 ≤ e) (hg : 0 ≤ g)
    (hcov : d * c * u ≤ 1) (hcost : g * c ≤ b) (hbound : m * a ≤ v * u + e * g) :
    a * p * c ≤ v + e * b := by
  calc
    _ = m * a * (d*c) := by rw [← hm]; ring
    _ ≤ (v*u + e*g) * (d*c) := mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = v * (d*c*u) + e * (d*(g*c)) := by ring
    _ ≤ v + e * b := add_le_add (mul_le_of_le_one_right hv hcov)
      (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) hd').trans hcost) he)

theorem window_sieve :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Z : ℕ in atTop, ∀ M : ℕ, 0 < M →
      ∀ (s : Finset Triple) (V E : ℝ), 0 ≤ V → 0 ≤ E → Window M Z s V E →
      ∀ (r : Residue.Ring M) (P : Finset Triple),
      (∀ x ∈ P, x ∈ s ∧ Residue.res M x = r ∧ good x ∧ Z < nval x) →
      (P.card:ℝ) * phiK M * (0.999999 * dedekindZeta_residue K * log Z) ≤
        V + E * (B * (Z:ℝ)^(0.000003:ℝ)) := by
  have hk := dedekindZeta_residue_pos K
  have hc : 0 < 0.999999 * dedekindZeta_residue K := by positivity
  obtain ⟨B,hB,hcost⟩ := prime_cost hc
  refine ⟨B,hB,?_⟩
  filter_upwards [hcost,selCov_bound hc (by linarith),eventually_ge_atTop 1] with Z hb hcov hz
  intro M hm s V E hv he hw r P hP
  let A := (idealBall K Z).filter fun p => Prime p ∧ p ∉ primesAbove M
  have hp (p) (h : p ∈ A) : Prime p := (mem_filter.mp h).2.1
  have ho (p) (h : p ∈ A) : ¬ p ∣ modulus M := by
    intro hh
    apply (mem_filter.mp h).2.2
    exact (mem_idealPrimeFactors (modulus_ne hm)).mpr
      ⟨Ideal.isPrime_of_prime (hp _ h),Ideal.dvd_iff_le.mp hh⟩
  have hf (p) (h : p ∈ primesAbove M) : Prime p := Covers.above_prime hm h
  have hh := hcov A (primesAbove M) hp hf
    (disjoint_left.mpr fun _ ha hb => (mem_filter.mp hb).2.2 ha)
    fun p hpn hn => or_iff_not_imp_left.mpr fun hn' =>
      mem_filter.mpr ⟨mem_idealBall.mpr ⟨hpn.ne_zero,hn⟩,hpn,hn'⟩
  have ht := hb A hp fun p h => (mem_idealBall.mp (mem_filter.mp h).1).2
  refine main_error (primeDensity_pos hf).le (primeDensity_le_one hf) ?_
    (mul_nonneg hc.le (log_nonneg (show 1 ≤ (Z:ℝ) by exact_mod_cast hz))) hv he
    (by
      unfold weightCost
      exact mul_nonneg (prod_nonneg fun _ _ => by positivity)
        (prod_nonneg fun _ _ => by positivity))
    hh ht (hw.count_bound he r hz hp ho P hP)
  have hφ : (phiK M:ℝ) / (M:ℝ)^3 = primeDensity (primesAbove M) := Covers.phi_product hm
  rw [← hφ,mul_div_cancel₀ _ (by positivity : (M:ℝ)^3 ≠ 0)]

end Cubic81.Sieve

end
end

section

/-!
A family of short boxes. The exponent μ controls the rational modulus,
β the Selberg level and γ the translation radius. The minimum side
length is Y^d and every side is at most C Y.
-/
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Cubic81.Sieve
open Cubic81.Field Supply Semi

private lemma lower_log {α β : ℝ} (hα : 0 < α) (hab : α < β) :
    ∀ᶠ Y : ℝ in atTop, α * log Y ≤ log (⌊Y^β⌋₊ : ℕ) := by
  filter_upwards [cost_power hab 2,eventually_ge_atTop (1:ℝ)] with Y hY h₁
  have hpos : 0 < Y := zero_lt_one.trans_le h₁
  have hv : 1 ≤ Y^α := one_le_rpow h₁ hα.le
  rw [← log_rpow hpos]
  apply log_le_log (by positivity)
  linarith only [hv,hY,Nat.lt_floor_add_one (Y^β)]

private lemma box_volume_lower {Y d : ℝ} (hy : 0 < Y) (a b : Space)
    (hl : ∀ i, Y^d ≤ b i - a i) :
    Y^(3*d) ≤ ∏ i, (b i - a i) := by
  have hh := prod_le_prod₀ (s:=univ) (fun i _ => by positivity : ∀ i : Fin 3,
    i ∈ univ → 0 ≤ Y^d) (fun i _ => hl i)
  rw [prod_const,card_univ,Fintype.card_fin,← rpow_mul_natCast hy.le] at hh
  simpa only [Nat.cast_ofNat,mul_comm d] using hh

private lemma index_bound {m Y μ β γ : ℝ} (h : 3*μ + 2*β ≤ 3*γ)
    (hy : 1 ≤ Y) (hm : 0 ≤ m) (hm' : m ≤ Y^μ) :
    m^3 * (⌊Y^β⌋₊:ℝ)^2 ≤ (Y^γ)^3 := by
  have hy' := zero_lt_one.trans_le hy
  have hf := Nat.floor_le (show 0 ≤ Y^β by positivity)
  refine le_trans (b := (Y^μ)^3 * (Y^β)^2) (by gcongr) ?_
  rw [← rpow_mul_natCast hy'.le,← rpow_mul_natCast hy'.le,← rpow_mul_natCast hy'.le,
    ← rpow_add hy']
  apply rpow_le_rpow_of_exponent_le hy
  push_cast
  linarith

private lemma error_bound {A B C Y γ β d : ℝ} {a b : Space}
    (hA : 0 < A) (hB : 0 < B) (hy : 0 < Y) (hl : ∀ i, Y^d ≤ b i - a i)
    (he : (1800000*A*C^2*B) * Y^(2+γ+β*0.000003) ≤ Y^(3*d)) :
    A*(C*Y)^2*Y^γ * (B * (⌊Y^β⌋₊:ℝ)^(0.000003:ℝ)) ≤
      0.000005 * ((∏ i, (b i-a i))/9) := by
  have hf := Nat.floor_le (show 0 ≤ Y^β by positivity)
  refine le_trans (b:= A*(C*Y)^2*Y^γ * (B * (Y^β)^(0.000003:ℝ))) (by gcongr) ?_
  have hh := he.trans (box_volume_lower hy a b hl)
  rw [rpow_add hy,rpow_add hy,rpow_mul hy.le β, rpow_two] at hh
  linarith only [hh]

theorem short_box_sieve {t C α β μ γ d : ℝ} (ht : t^3 = 3*t+1) (hC : 0 < C)
    (hα : 0 < α) (hab : α < β) (hγ : 0 < γ) (hγ' : γ < d)
    (hidx : 3*μ + 2*β ≤ 3*γ) (herr : 2 + γ + β*0.000003 < 3*d) :
    ∀ᶠ Y : ℝ in atTop, ∀ M : ℕ, 0 < M → (M:ℝ) ≤ Y^μ →
      ∀ (pos : Fin 3 → Prop) (a b : Space), (∀ i, Y^d ≤ b i - a i) →
      (∀ i, b i - a i ≤ C*Y) → ∀ (r : Residue.Ring M) (P : Finset Triple),
      (∀ x ∈ P, emb t x ∈ box pos a b ∧ Residue.res M x = r ∧ good x ∧ Y^β < nval x) →
      (P.card:ℝ) * phiK M * (0.999999 * dedekindZeta_residue K * (α * log Y)) ≤
        1.000005 * ((∏ i, (b i-a i))/9) := by
  obtain ⟨A,hA,hw⟩ := window_real ht
  obtain ⟨B,hB,hb⟩ := window_sieve
  have htend := tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (hα.trans hab))
  filter_upwards [htend.eventually hb,cost_power hγ' A,
    cost_power herr (1800000*A*C^2*B),lower_log hα hab,eventually_ge_atTop (1:ℝ)]
    with Y hY htranslate he hl h₁
  intro M hm hm' pos a b hu hv r P hP
  simp only [Function.comp_apply] at hY
  have hpos := zero_lt_one.trans_le h₁
  have hA₀ := zero_lt_one.trans_le hA
  have hvol : 0 ≤ (∏ i, (b i-a i))/9 := div_nonneg
    (prod_nonneg (fun i _ => (rpow_nonneg hpos.le d).trans (hu i))) (by norm_num)
  have hw' := hw M ⌊Y^β⌋₊ (C*Y) (Y^γ) pos a b hm (one_le_rpow h₁ hγ.le)
    (index_bound hidx h₁ (by positivity) hm') (fun i => htranslate.trans (hu i)) hv
  have hc := hY M hm _ _ _ hvol (by positivity) hw' r P (by
    intro x hx
    obtain ⟨hs,hr,hg,hn⟩ := hP x hx
    exact ⟨(mem_points ht (box_bounded ..)).mpr hs,hr,hg,Nat.floor_lt (by positivity) |>.mpr hn⟩)
  have hk := dedekindZeta_residue_pos K
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 0.999999 * dedekindZeta_residue K)) (by positivity)) ?_
  refine hc.trans ?_
  have herr' := error_bound hA₀ hB hpos hu he
  linarith only [herr']

end Cubic81.Sieve

end
end

section

/-! The sharp short-box Selberg upper bound at fixed rational modulus. -/
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Cubic81.Sieve
open Cubic81.Field Supply Semi

private lemma preimage_box {Y : ℝ} (hy : 0 < Y) (pos : Fin 3 → Prop) (a b : Space) :
    (fun s : Space => Y⁻¹ • s) ⁻¹' (Semi.box pos a b) =
      Semi.box pos (fun i => Y*a i) (fun i => Y*b i) := by
  ext x
  rw [Set.mem_preimage,mem_box,mem_box]
  apply forall_congr'
  intro i
  simp only [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div]
  split
  · rw [le_div_iff₀ hy,div_lt_iff₀ hy,mul_comm (a i),mul_comm (b i)]
  rw [lt_div_iff₀ hy,div_le_iff₀ hy,mul_comm (a i),mul_comm (b i)]

private lemma scaled_volume {Y : ℝ} (pos : Fin 3 → Prop) (a b : Space) (h : ∀ i, a i ≤ b i) :
    (∏ i, (Y*b i-Y*a i))/9 = vol (Semi.box pos a b) * Y^3 := by
  rw [vol,volume_real_box]
  simp only [← mul_sub,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    max_eq_left (sub_nonneg.mpr (h _))]
  ring

private lemma sharp_arith {a p k l v : ℝ} (hp : 0 < p) (hk : 0 < k) (hv : 0 ≤ v)
    (h : a*p*(0.999999*k*(1.499939*l)) ≤ 1.000005*v) :
    a*(3*l) ≤ 2.0001*v/(p*k) := by
  apply (le_div_iff₀ (by positivity : 0 < p*k)).mpr
  linarith only [h,hv]

theorem sharp_count {t C : ℝ} (ht : t^3 = 3*t+1) (hC : 0 < C) (D : ℕ) (hd : 0 < D) :
    ∀ᶠ Y : ℝ in atTop, ∀ (w : Residue.Ring D) (pos : Fin 3 → Prop) (a b : Space),
      (∀ i, Y^(-0.00001:ℝ) ≤ b i - a i ∧ b i - a i ≤ C) →
      (∀ x ∈ primes t (Semi.box pos a b) Y D w, Y^2 < nval x) →
      ((primes t (Semi.box pos a b) Y D w).card:ℝ) * log (Y^3) ≤
        2.0001 * vol (Semi.box pos a b) * Y^3 / ((phiK D:ℝ) * dedekindZeta_residue K) := by
  have h := short_box_sieve (α:=1.499939) (β:=1.49994) (γ:=0.999962) (d:=0.99999)
    (μ:=0.000001) ht hC (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.000001)).eventually
    (eventually_ge_atTop (D:ℝ)),eventually_ge_atTop (1:ℝ)] with Y hY hD h₁
  intro w pos a b hs hn
  have hy := zero_lt_one.trans_le h₁
  have hle (i) : a i ≤ b i := sub_nonneg.mp ((by positivity : 0 ≤ Y^(-0.00001:ℝ)).trans (hs i).1)
  have hl (i) : Y^(0.99999:ℝ) ≤ Y*b i-Y*a i := by
    rw [← mul_sub,show (0.99999:ℝ) = 1 + (-0.00001:ℝ) by norm_num,rpow_add hy,rpow_one]
    exact mul_le_mul_of_nonneg_left (hs i).1 hy.le
  have hu (i) : Y*b i-Y*a i ≤ C*Y := by
    rw [← mul_sub,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hs i).2 hy.le
  have hh := hY D hd hD pos (fun i => Y*a i) (fun i => Y*b i) hl hu w
    (primes t (Semi.box pos a b) Y D w) (by
      intro x hx
      have hnx := hn x hx
      rw [primes,preimage_box hy,mem_filter,mem_points ht (box_bounded ..)] at hx
      refine ⟨hx.1,hx.2.2,hx.2.1,lt_of_le_of_lt ?_ hnx⟩
      rw [← rpow_two]
      exact rpow_le_rpow_of_exponent_le h₁ (by norm_num))
  rw [scaled_volume pos a b hle] at hh
  rw [log_pow,Nat.cast_ofNat,mul_assoc (2.0001:ℝ)]
  refine sharp_arith (by exact_mod_cast phi_pos hd) (dedekindZeta_residue_pos K) ?_ hh
  unfold vol
  positivity

end Cubic81.Sieve

end
end

section

/-!
Uniform upper sieve for a ball in the power basis and a variable
rational conductor. No unit condition on the progression is needed.
-/
open Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Cubic81.Sieve
open Cubic81.Field Supply Semi Orders

theorem phi_inverse_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ, 0 < m → (m:ℝ)^3 / phiK m ≤ A * (m:ℝ)^(0.01:ℝ) := by
  obtain ⟨A,hA,h⟩ := singular_power_bound (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ)<0.01/3)
  refine ⟨A,hA,?_⟩
  intro m hm
  have hp (p) (hh : p ∈ primesAbove m) := Covers.above_prime hm hh
  have hn (p) (hh : p ∈ primesAbove m) : (p.absNorm:ℝ) ≤ (m:ℝ)^3 := by
    have hd := Ideal.absNorm_dvd_absNorm_of_le (Covers.above_le hm hh)
    rw [modulus_absNorm] at hd
    exact_mod_cast Nat.le_of_dvd (by positivity : 0 < m^3) hd
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hu := h ((m:ℝ)^3) (one_le_pow₀ hm') (primesAbove m) hp hn
  rw [← rpow_natCast_mul (Nat.cast_nonneg m),
    show ((3:ℕ):ℝ)*(0.01/3) = 0.01 by norm_num] at hu
  have he : (phiK m:ℝ) / (m:ℝ)^3 = primeDensity (primesAbove m) := Covers.phi_product hm
  rw [← inv_div,he,Desieve.density_inv_cost hp]
  refine le_trans ?_ hu
  exact prod_le_prod₀ (fun p h => add_nonneg zero_le_one (selCost_pos (hp p h)).le)
    (fun p h => add_le_add le_rfl (cost_le_twice (hp p h)))

private lemma coarse_arith {A C k m p y a l L : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hm : 0 < m) (hp : 0 < p) (hy : 0 < y) (ha : 0 ≤ a)
    (hφ : m^3 / p ≤ A * m^(0.01:ℝ)) (hl : L ≤ 4*l)
    (h : a*p*(0.999999*k*(0.01*l)) ≤ 1.000005 * ((2*C*y)^3/9)) :
    a*L ≤ (500*A*C^3/k) * (y/m)^3 * m^(0.01:ℝ) := by
  have hx : a*L*p*k ≤ 500*C^3*y^3 := by
    have h₁ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ a*p*k)
    linarith only [h₁,h,show 0 ≤ C^3*y^3 by positivity]
  calc
    _ = a*L*p*k / (p*k) := by field_simp
    _ ≤ 500*C^3*y^3 / (p*k) := div_le_div_of_nonneg_right hx (by positivity)
    _ = (500*C^3/k) * (y/m)^3 * (m^3/p) := by field_simp
    _ ≤ (500*C^3/k) * (y/m)^3 * (A * m^(0.01:ℝ)) :=
      mul_le_mul_of_nonneg_left hφ (by positivity)
    _ = _ := by ring

theorem coarse_count :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ (T:ℝ)^(0.01:ℝ) →
      ∀ H : ℝ, (T:ℝ)^(0.3:ℝ) ≤ H → H ≤ T → ∀ (c : Triple) (r : Edge.Grid m) (P : Finset Triple),
      (∀ x ∈ P, ‖x-c‖ ≤ H ∧ (nval x).Prime ∧ (T:ℝ)^(0.1:ℝ) < nval x ∧ Edge.reduce m x = r) →
      (P.card:ℝ) * log T ≤ C * (H/m)^3 * (m:ℝ)^(0.01:ℝ) := by
  obtain ⟨A,hA,hφ⟩ := phi_inverse_bound
  obtain ⟨t,_,_,ht⟩ := exists_root
  let J := ‖(equiv ht).toContinuousLinearMap‖
  have hJ : 0 ≤ J := norm_nonneg _
  let C := J+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hk := dedekindZeta_residue_pos K
  have hs := short_box_sieve (α:=0.01) (β:=0.02) (γ:=0.2) (d:=1) (μ:=0.05)
    ht (show 0 < 2*C by positivity) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hs
  have htend := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.3)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨500*A*C^3/dedekindZeta_residue K,by positivity,?_⟩
  filter_upwards [htend.eventually (eventually_ge_atTop Y),eventually_ge_atTop 1] with T hT h₁
  intro m hm hm' H hH hH' c r P hP
  have ht₁ : 1 ≤ (T:ℝ) := by exact_mod_cast h₁
  have ht₀ := zero_lt_one.trans_le ht₁
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hη : (m:ℝ) ≤ H^(0.05:ℝ) := by
    refine hm'.trans (le_trans ?_ (Real.rpow_le_rpow (by positivity) hH (by norm_num)))
    rw [← rpow_mul ht₀.le]
    exact rpow_le_rpow_of_exponent_le ht₁ (by norm_num)
  have hl : log T ≤ 4 * log H := by
    have hj := log_le_log (by positivity) hH
    rw [log_rpow ht₀] at hj
    linarith [log_nonneg ht₁]
  let a : Space := fun i => emb t c i - C*H
  let b : Space := fun i => emb t c i + C*H
  have hlen (i) : b i - a i = (2*C)*H := by dsimp [a,b]; ring
  have hu (i) : H^(1:ℝ) ≤ b i - a i := by
    rw [rpow_one,hlen]
    exact le_mul_of_one_le_left hh.le (by dsimp [C]; linarith)
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hw := hY H (le_trans hT hH) m hm hη (fun _ => True) a b hu
    (fun i => (hlen i).le) (Residue.equiv m r) P (by
      intro x hx
      obtain ⟨hx,hp,hn,hr⟩ := hP x hx
      refine ⟨mem_box.mpr ?_,?_,hp,lt_of_le_of_lt ?_ hn⟩
      · intro i
        have hb : ‖emb t (x-c)‖ < C*H := (emb_le_norm ht _).trans_lt
          ((mul_le_mul_of_nonneg_left hx hJ).trans_lt
            (mul_lt_mul_of_pos_right (by dsimp [C]; linarith) hh))
        rw [emb_sub] at hb
        have hq := (norm_le_pi_norm (emb t x - emb t c) i).trans_lt hb
        rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt] at hq
        simp only [ite_true,a,b]
        constructor <;> linarith
      · rw [← hr]
        exact (Residue.project_reduce (dvd_refl m) x).symm
      exact (rpow_le_rpow hh.le hH' (by norm_num : (0:ℝ) ≤ 0.02)).trans
        (rpow_le_rpow_of_exponent_le ht₁ (by norm_num)))
  simp only [hlen,prod_const,card_univ,Fintype.card_fin] at hw
  exact coarse_arith hC hk (by positivity) (by exact_mod_cast phi_pos hm) hh (by positivity)
    (hφ m hm) hl hw

end Cubic81.Sieve

end
end
