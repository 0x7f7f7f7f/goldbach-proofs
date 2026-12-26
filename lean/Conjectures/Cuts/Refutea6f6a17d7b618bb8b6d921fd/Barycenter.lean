import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5b1.ARProofB
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.WebGeometry

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- HW.AR.BaryBasic -/
noncomputable section FromHWARBaryBasic

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT
open scoped BigOperators

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [Cat X]

def barCost (x : ι → X) (p : X) : ℝ :=
  𝔼 i, dist (x i) p ^ 2

private def argmin (F : X → ℝ) : X := by
  classical
  exact if h : ∃ p, IsMinOn F Set.univ p then h.choose else 0

def bar (x : ι → X) : X :=
  argmin (barCost x)

lemma bar_eq_of_test {x : ι → X} {y : κ → X}
    (h : ∀ f : X → ℝ, (𝔼 i, f (x i)) = 𝔼 i, f (y i)) :
    bar x = bar y :=
  congrArg argmin (funext fun p => h (fun z => dist z p ^ 2))

lemma barCost_nonneg (x : ι → X) (p : X) : 0 ≤ barCost x p :=
  Finset.expect_nonneg fun _ _ => sq_nonneg _

variable [Nonempty ι]

lemma barCost_quad (x : ι → X) : Quad Set.univ (barCost x) := by
  intro a _ b _ t
  have h := Finset.expect_le_expect (s := Finset.univ) (fun i _ => cn a b t (x i))
  rwa [Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const,
    ← Finset.mul_expect, ← Finset.mul_expect] at h

lemma bar_min (x : ι → X) : IsMinOn (barCost x) Set.univ (bar x) := by
  have hc : Continuous (fun p => barCost x p) := by
    simp only [barCost, Fintype.expect_eq_sum_div_card]
    fun_prop
  have hb : BddBelow (barCost x '' Set.univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact barCost_nonneg ..
  have h : ∃ p, IsMinOn (barCost x) Set.univ p := by
    obtain ⟨p, _, hp⟩ := (barCost_quad x).exists_min .univ isClosed_univ.isComplete
      ⟨0, trivial⟩ hb (fun _ => isClosed_univ.inter (isClosed_le hc continuous_const))
    exact ⟨p, hp⟩
  rw [bar, argmin, dite_eq_left h]
  exact h.choose_spec

lemma bar_eq {x : ι → X} {p : X} (h : barCost x p ≤ barCost x (bar x)) :
    bar x = p :=
  ((barCost_quad x).unique .univ trivial (bar_min x) trivial h).symm

@[simp] lemma bar_const (x : X) : bar (fun _ : ι => x) = x :=
  bar_eq ((show barCost (fun _ : ι => x) x ≤ 0 by simp [barCost]).trans (barCost_nonneg ..))

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARBaryBasic

/- HW.AR.BaryRelation -/
noncomputable section FromHWARBaryRelation

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open scoped BigOperators unitInterval

variable {ι X Y Z : Type*} [Fintype ι] [Nonempty ι] [Cat X] [Cat Y] [Cat Z]

private lemma progress (x : ι → X) (p : X) (t : I) :
    (𝔼 i, dist (bar x) (chord p (x i) t) ^ 2) ≤
      (1 - (t : ℝ)) * dist (bar x) p ^ 2 + (t : ℝ) ^ 2 * barCost x (bar x) := by
  refine (Finset.expect_le_expect (fun i _ => cn p (x i) t (bar x))).trans ?_
  rw [Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const,
    ← Finset.mul_expect, ← Finset.mul_expect]
  simp only [dist_comm _ (x _)]
  have h : 0 ≤ (1 - (t : ℝ)) * t := mul_nonneg (sub_nonneg.mpr t.2.2) t.2.1
  have hm : barCost x (bar x) ≤ barCost x p := bar_min x (Set.mem_univ p)
  unfold barCost at *
  linarith only [mul_le_mul_of_nonneg_left hm h]

private lemma hit {S : Type*} [MetricSpace S] {R : Set S} {b : S}
    (hc : IsClosed R) (hn : R.Nonempty) (cost : S → ℝ)
    (hd : ∀ p, dist b p ^ 2 ≤ cost p)
    (C : ℝ)
    (step : ∀ p ∈ R, ∀ t : I, ∃ q ∈ R,
      cost q ≤ (1 - (t : ℝ)) * cost p + (t : ℝ) ^ 2 * C) :
    b ∈ R := by
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht, ht'⟩ := exists_between
    (show 0 < min 1 (ε ^ 2 / (|C| + 1)) by positivity)
  have htε := (lt_div_iff₀ (by positivity : 0 < |C| + 1)).mp (lt_min_iff.mp ht').2
  have hb : BddBelow (cost '' R) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact (sq_nonneg _).trans (hd p)
  obtain ⟨_, ⟨p, hp, rfl⟩, hap⟩ := exists_lt_of_csInf_lt (hn.image cost)
    (lt_add_of_pos_right _ (sq_pos_of_pos ht))
  obtain ⟨q, hq, h⟩ := step p hp ⟨t, ht.le, (lt_min_iff.mp ht').1.le⟩
  change cost q ≤ (1 - t) * cost p + t ^ 2 * C at h
  have hi := csInf_le hb (Set.mem_image_of_mem cost hq)
  refine ⟨p, hp, lt_of_pow_lt_pow_left₀ 2 hε.le ((hd p).trans_lt ?_)⟩
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [mul_lt_mul_of_pos_left htε ht, hap, h, hi,
    mul_le_mul_of_nonneg_left (le_abs_self C) (sq_nonneg t)]

lemma bar_rel₃ (R : X → Y → Z → Prop)
    (hc : IsClosed {p : X × Y × Z | R p.1 p.2.1 p.2.2})
    (hg : ∀ ⦃x y z⦄, R x y z → ∀ ⦃x' y' z'⦄, R x' y' z' →
      ∀ t, R (chord x x' t) (chord y y' t) (chord z z' t))
    {x : ι → X} {y : ι → Y} {z : ι → Z}
    (h : ∀ i, R (x i) (y i) (z i)) :
    R (bar x) (bar y) (bar z) := by
  let cost (p : X × Y × Z) :=
    dist (bar x) p.1 ^ 2 + dist (bar y) p.2.1 ^ 2 + dist (bar z) p.2.2 ^ 2
  let C := barCost x (bar x) + barCost y (bar y) + barCost z (bar z)
  refine hit (b := (bar x, bar y, bar z)) hc ?_ cost ?_ C ?_
  · inhabit ι
    exact ⟨(_, _, _), h default⟩
  · rintro ⟨p, q, r⟩
    simp only [Prod.dist_eq, cost]
    have hx := sq_nonneg (dist (bar x) p)
    have hy := sq_nonneg (dist (bar y) q)
    have hz := sq_nonneg (dist (bar z) r)
    rcases max_choice (dist (bar x) p) (max (dist (bar y) q) (dist (bar z) r)) with he | he
    · rw [he]; linarith
    rw [he]
    rcases max_choice (dist (bar y) q) (dist (bar z) r) with e | e <;> rw [e] <;> linarith
  · rintro ⟨p, q, r⟩ hr t
    let f i := (chord p (x i) t, chord q (y i) t, chord r (z i) t)
    have key : (𝔼 i, cost (f i)) ≤ (1 - (t : ℝ)) * cost (p, q, r) + (t : ℝ) ^ 2 * C := by
      simp only [cost, f, C, Finset.expect_add_distrib]
      linarith only [progress x p t, progress y q t, progress z r t]
    obtain ⟨i, _, hi⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty key
    exact ⟨f i, hg hr (h i) t, hi⟩

lemma bar_rel (R : X → Y → Prop) (hc : IsClosed {p : X × Y | R p.1 p.2})
    (hg : ∀ ⦃x y⦄, R x y → ∀ ⦃x' y'⦄, R x' y' → ∀ t, R (chord x x' t) (chord y y' t))
    {x : ι → X} {y : ι → Y} (h : ∀ i, R (x i) (y i)) :
    R (bar x) (bar y) :=
  bar_rel₃ (fun a b (_ : X) => R a b)
    (hc.preimage (continuous_fst.prodMk continuous_snd.fst))
    (fun _ _ _ hp _ _ _ hq => hg hp hq)
    (z := x) h

lemma bar_mem {S : Set X} (hc : IsClosed S) (hg : Geoconvex S)
    {x : ι → X} (h : ∀ i, x i ∈ S) : bar x ∈ S :=
  bar_rel (fun a (_ : X) => a ∈ S)
    (hc.preimage continuous_fst)
    (fun _ _ hp _ _ hq => hg hp hq)
    (y := x) h

lemma map_bar {f : X → Y} (hc : Continuous f)
    (hg : ∀ x y t, f (chord x y t) = chord (f x) (f y) t)
    (x : ι → X) :
    f (bar x) = bar (fun i => f (x i)) := by
  refine bar_rel (fun a b => f a = b)
    (isClosed_eq (hc.comp continuous_fst) continuous_snd) ?_ (fun _ => rfl)
  rintro a _ rfl b _ rfl t
  exact hg a b t

lemma isometry_map_bar {f : X → Y} (hf : Isometry f)
    (x : ι → X) :
    f (bar x) = bar (fun i => f (x i)) :=
  AR.map_bar hf.continuous hf.map_chord x

lemma map_bar₂ {f : X → Y → Z} (hc : Continuous (fun p : X × Y => f p.1 p.2))
    (hg : ∀ x x' y y' t,
      f (chord x x' t) (chord y y' t) = chord (f x y) (f x' y') t)
    (x : ι → X) (y : ι → Y) :
    f (bar x) (bar y) = bar (fun i => f (x i) (y i)) := by
  refine bar_rel₃ (fun a b c => f a b = c)
    (isClosed_eq (continuous_op f hc continuous_fst continuous_snd.fst) continuous_snd.snd)
    ?_ (fun _ => rfl)
  rintro a b _ rfl a' b' _ rfl t
  exact hg ..

end Conjectures.Bsd.SeedC03.HeckeWeil.AR
alias Isometry.map_bar := Conjectures.Bsd.SeedC03.HeckeWeil.AR.isometry_map_bar

end
end
end FromHWARBaryRelation

/- HW.AR.Bary -/
noncomputable section FromHWARBary

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open scoped BigOperators unitInterval

namespace RealCat

scoped instance : Cat ℝ where
  comparison := by
    constructor
    intro a b t
    refine ⟨(1 - (t : ℝ)) * a + t * b, fun z => ?_⟩
    simp only [Real.dist_eq, sq_abs]
    exact le_of_eq (by ring)
  complete := inferInstance

end RealCat

open scoped RealCat

lemma real_chord (a b : ℝ) (t : I) :
    chord a b t = (1 - (t : ℝ)) * a + t * b := by
  symm
  apply eq_chord
  · rw [dist_comm, Real.dist_eq, Real.dist_eq,
      show a - ((1 - (t : ℝ)) * a + t * b) = t * (a - b) by ring, abs_mul, abs_of_nonneg t.2.1]
  · rw [Real.dist_eq, Real.dist_eq,
      show (1 - (t : ℝ)) * a + t * b - b = (1 - (t : ℝ)) * (a - b) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr t.2.2)]

variable {ι X : Type*} [Fintype ι] [Nonempty ι] [Cat X]

lemma real_bar (x : ι → ℝ) : bar x = 𝔼 i, x i := by
  have cost (p : ℝ) : barCost x p =
      (𝔼 i, (x i) ^ 2) + p ^ 2 - (𝔼 i, x i) * (2 * p) := by
    calc
      _ = 𝔼 i, ((x i) ^ 2 + p ^ 2 - x i * (2 * p)) :=
        Finset.expect_congr rfl fun i _ => by rw [Real.dist_eq, sq_abs]; ring
      _ = _ := by
        rw [Finset.expect_sub_distrib, Finset.expect_add_distrib,
          Fintype.expect_const, ← Finset.expect_mul]
  apply bar_eq
  rw [cost, cost]
  linarith [sq_nonneg (bar x - 𝔼 i, x i)]

lemma bar_jensen {f : X → WithTop ℝ} (hc : LowerSemicontinuous f)
    (hg : GeoConvex f) {x : ι → X} {b : ι → ℝ}
    (h : ∀ i, f (x i) ≤ b i) :
    f (bar x) ≤ ↑(𝔼 i, b i : ℝ) := by
  rw [← real_bar]
  refine bar_rel (fun x (b : ℝ) => f x ≤ b) ?_ ?_ h
  · exact hc.isClosed_epigraph.preimage (continuous_fst.prodMk
      (WithTop.continuous_coe.comp continuous_snd))
  · intro _ _ hx _ _ hy t
    rw [real_chord]; exact hg.bound hx hy t

lemma bar_dist (x y : ι → X) : dist (bar x) (bar y) ≤ 𝔼 i, dist (x i) (y i) := by
  rw [← real_bar]
  refine bar_rel₃ (fun x y b => dist x y ≤ b)
    (isClosed_le (continuous_fst.dist continuous_snd.fst) continuous_snd.snd)
    ?_ (fun _ => le_rfl)
  intro _ _ _ hx _ _ _ hy t
  rw [real_chord]
  exact (dist_chord_le ..).trans (add_le_add
    (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left hy t.2.1))

lemma bar_chord (x y : X) (u : ι → I) (t : I)
    (ht : (t : ℝ) = 𝔼 i, (u i : ℝ)) :
    bar (fun i => chord x y (u i)) = chord x y t := by
  apply eq_chord
  · have h := bar_dist (fun i => chord x y (u i)) (fun _ => x)
    simp only [bar_const, dist_chord_left, ← Finset.expect_mul, ← ht] at h
    exact h
  · have h := bar_dist (fun i => chord x y (u i)) (fun _ => y)
    simp only [bar_const, dist_chord_right, ← Finset.expect_mul, Finset.expect_sub_distrib,
      Fintype.expect_const, ← ht] at h
    exact h

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARBary

/- HW.G.ArrayBar -/
noncomputable section FromHWGArrayBar

section

noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Screen

open AR Web
open scoped BigOperators

section
variable {X : Type*} [Cone X] {S : Set X} {ι : Type*} [Fintype ι] [Nonempty ι]

open scoped RealCat in
lemma pair_bar (hs : MaxFlat S) {x : ι → X} {z : X}
    (hx : ∀ i, x i ∈ S) (hz : z ∈ S) :
    pair (bar x) z = 𝔼 i, pair (x i) z := by
  rw [← real_bar]
  apply (bar_rel (fun a b => a ∈ S ∧ pair a z = b) _ _ (fun i => ⟨hx i, rfl⟩)).2
  · exact (hs.closed.preimage continuous_fst).inter
      (isClosed_eq (continuous_pair.comp (continuous_fst.prodMk continuous_const)) continuous_snd)
  · rintro a _ ⟨ha, rfl⟩ b _ ⟨hb, rfl⟩ t
    refine ⟨hs.flat.geoconvex ha hb t, ?_⟩
    rw [chord_eq_cadd, hs.flat.linear (hs.flat.dil_mem ha _) (hs.flat.dil_mem hb _) hz,
      pair_dil_left (sub_nonneg.mpr t.2.2), pair_dil_left t.2.1, real_chord]

lemma pair_bars (hs : MaxFlat S) {x y : ι → X}
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) :
    pair (bar x) (bar y) = 𝔼 i, 𝔼 j, pair (x i) (y j) := by
  rw [pair_bar hs hx (bar_mem hs.closed hs.flat.geoconvex hy)]
  refine Finset.expect_congr rfl fun i _ => ?_
  rw [pair_comm, pair_bar hs hy (hx i)]
  simp only [pair_comm]

lemma dist_sq_bar [DecidableEq ι] (hs : MaxFlat S) {x y : ι → X}
    (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S)
    (d : ℝ) (orth : ∀ i j, pair (x i) (x j) + pair (y i) (y j)
      - pair (x i) (y j) - pair (y i) (x j) = if i = j then d else 0) :
    dist (bar x) (bar y) ^ 2 = d / Fintype.card ι := by
  calc
    _ = pair (bar x) (bar x) + pair (bar y) (bar y)
        - pair (bar x) (bar y) - pair (bar y) (bar x) := by
      rw [pair_comm (bar y) (bar x)]
      unfold pair
      simp only [dist_self]
      ring
    _ = _ := by
      rw [pair_bars hs hx hx, pair_bars hs hy hy, pair_bars hs hx hy, pair_bars hs hy hx]
      simp only [← Finset.expect_add_distrib, ← Finset.expect_sub_distrib, orth]
      have hh (i : ι) : (𝔼 j, if i = j then d else 0) = d / Fintype.card ι := by
        rw [Fintype.expect_eq_sum_div_card]; simp
      simp [hh]

lemma dil_bar (s : ℝ) (x : ι → X) :
    dil s (bar x) = bar (fun i => dil s (x i)) :=
  map_bar (continuous_const.dil continuous_id) (dil_chord s) x

end

variable {F : Frame} {A B : F} {W : Web F}

lemma bar_ten [CompleteCat W] {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → W A) (y : ι → W B) :
    bar (fun i => (Web.ten _ (x i) (y i))) = (Web.ten _ (bar x) (bar y)) :=
  (map_bar₂ (f := fun (a : W A) (b : W B) => (Web.ten _ a b))
    (@continuous_ten F A B W) (@ten_chord F A B W _) x y).symm

variable [Lat W] [TrivialCenter W]

lemma pair_ten (x : W A) (y : W B) (x' : W A) (y' : W B) :
    pair ((Web.ten _ x y)) ((Web.ten _ x' y')) =
      pair x x' + pair y y' + len x * len y' + len y * len x' :=
  pair_ten_left_dev (center_dev _) (center_dev _) x' y'

lemma ten_flat [Conic W] {S : Set (W A)} {T : Set (W B)}
    (hs : ConeFlat S) (ht : ConeFlat T) :
    ConeFlat (Set.image2 (fun (x : W A) (y : W B) => Web.ten W x y) S T) where
  zero_mem := ⟨_, hs.zero_mem, _, ht.zero_mem, by simp⟩
  dil_mem := by
    rintro _ ⟨x, hx, y, hy, rfl⟩ t
    exact ⟨_, hs.dil_mem hx t, _, ht.dil_mem hy t, ten_dil ..⟩
  cadd_mem := by
    rintro _ _ ⟨_, h, _, g, rfl⟩ ⟨_, j, _, k, rfl⟩
    exact ⟨_, hs.cadd_mem h j, _, ht.cadd_mem g k, ten_cadd ..⟩
  linear := by
    rintro _ _ _ ⟨_, a, _, d, rfl⟩ ⟨_, b, _, e, rfl⟩ ⟨_, c, _, f, rfl⟩
    simp only [← ten_cadd, pair_ten, len_cadd, hs.linear a b c, ht.linear d e f]
    ring

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Screen

end
end
end FromHWGArrayBar
