import Conjectures.Bsd.PortErStripZeroFree.L005

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Places/Defs.lean
section
noncomputable section
namespace GaussianFoundations
end GaussianFoundations
section
open GaussianFoundations
open Lin.Sub Sheaf MeasureTheory Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι]

namespace GaussianFoundations.Places
end GaussianFoundations.Places
section
open GaussianFoundations GaussianFoundations.Places

def GaussianFoundations.Places.sheafCorank (F : L.Sheaf ι) : ℝ := Nat.card ι - rk (sat F)

def GaussianFoundations.Places.words (I : ℕ → L.Sheaf Unit) : ℕ → ℕ → L.Sheaf Unit
  | _, 0 => ⊤
  | 0, _ + 1 => ⊥
  | m + 1, k + 1 => words I m (k + 1) ⊔ words I m k * I m

def GaussianFoundations.Places.wordOrder {m : ℕ} (k : ℕ) (e : Fin m → ℝ≥0∞) : ℝ≥0∞ := (Finset.univ.powersetCard k).inf fun t => ∑ i ∈ t, e i

def GaussianFoundations.Places.Separate (I : ℕ → L.Sheaf Unit) (m : ℕ) : Prop :=
  ∃ S : ℕ → Set Site, (∀ i < m, Lies (S i) (I i)) ∧ ∀ j < m, ∀ i < j, Disjoint (S i) (S j)

class GaussianFoundations.Places.Orders (L : Lin) [World L] [Sheaves L] where
  Place : Type
  [topology : TopologicalSpace Place]
  [measure : MeasureSpace Place]
  [opensMeasurable : OpensMeasurableSpace Place]
  [openPos : (volume : Measure Place).IsOpenPosMeasure]
  semifinite {s : Set Place} : MeasurableSet s → volume s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ volume t ≠ 0 ∧ volume t ≠ ∞
  exists_continuous {f : Place → ℝ≥0∞} : Measurable f → ∃ g, Continuous g ∧ ∀ᵐ v, f v = g v
  law {ι : Type} [Finite ι] (F : L.Sheaf ι) (v : Place) : Measure ℝ≥0∞
  law_univ {ι : Type} [Finite ι] (F : L.Sheaf ι) (v) : law F v univ = Nat.card ι

export Orders (law law_univ semifinite)
@[simp] alias fgx15_1 := law_univ

abbrev GaussianFoundations.Lin.Place (L : Lin) [World L] [Sheaves L] [Orders L] : Type := Orders.Place L

section
variable [Orders L]

instance : TopologicalSpace L.Place := Orders.topology
instance : MeasureSpace L.Place := Orders.measure
instance : OpensMeasurableSpace L.Place := Orders.opensMeasurable
instance : (volume : Measure L.Place).IsOpenPosMeasure := Orders.openPos
instance (F : L.Sheaf ι) (v : L.Place) : IsFiniteMeasure (law F v) := ⟨by simp⟩
instance (I : L.Sheaf Unit) (v : L.Place) : IsProbabilityMeasure (law I v) := ⟨by simp⟩

def GaussianFoundations.Places.tail (F : L.Sheaf ι) (v : L.Place) (a : ℝ) : ℝ := (law F v).real (Ioi (ENNReal.ofReal a))

def GaussianFoundations.Places.quantile (F : L.Sheaf ι) (t : ℝ) (v : L.Place) : ℝ := sInf {a | 0 ≤ a ∧ tail F v a ≤ t}

def GaussianFoundations.Places.lenTo (F : L.Sheaf ι) (v : L.Place) (a : ℝ) : ℝ := ∫ b in Ioc 0 a, (Nat.card ι - tail F v b)

def GaussianFoundations.Places.lenMod (J : L.Place → ℝ) (F : L.Sheaf ι) : ℝ := ∫ v, lenTo F v (J v)

def GaussianFoundations.Places.locLen (F : L.Sheaf ι) (v : L.Place) : ℝ := ∫ a in Ioi 0, (tail F v a - sheafCorank F)

def GaussianFoundations.Places.hid (F : L.Sheaf ι) : ℝ := height F - ∫ v, locLen F v

end

class GaussianFoundations.Places.Smith (L : Lin) [World L] [Sheaves L] extends Orders L where
  law_move {ι : Type} [Finite ι] (g) (F : L.Sheaf ι) (v : L.Place) : law (move g F) v = law F v
  continuous_law {ι : Type} [Finite ι] (F : L.Sheaf ι) {g : ℝ≥0∞ → ℝ} : Continuous g → Continuous fun v : L.Place => ∫ e, g e ∂law F v
  measurable_tail {ι : Type} [Finite ι] (F : L.Sheaf ι) : Measurable fun p : L.Place × ℝ => tail F p.1 p.2
  corank_le_tail {ι : Type} [Finite ι] (F : L.Sheaf ι) (v a) : sheafCorank F ≤ tail F v a
  tail_sheaf {ι : Type} [Finite ι] (X : L.Sub ι) (v a) : tail (sheaf X) v a = sheafCorank (sheaf X)
  tail_anti {ι : Type} [Finite ι] {F G : L.Sheaf ι} (h : F ≤ G) (v a) : tail G v a ≤ tail F v a
  tail_prod {ι κ : Type} [Finite ι] [Finite κ] (F : L.Sheaf ι) (G : L.Sheaf κ) (v a) : tail (F.prod G) v a = tail F v a + tail G v a
  tail_le_of_injective {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F : L.Sheaf ι} {G : L.Sheaf κ}
    (h : sheaf (sat F) ⊓ G.comap f = F) (v a) : tail F v a - sheafCorank F ≤ tail G v a - sheafCorank G
  tail_le_of_surjective {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F : L.Sheaf ι} {G : L.Sheaf κ} (h : F.map f ≤ G)
    (h' : sheaf (sat G) ≤ (sheaf (sat F)).map f ⊔ G) (v a) : tail G v a - sheafCorank G ≤ tail F v a - sheafCorank F
  tail_map_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y : L.Sub ι} (hX : Bdl X) (hY : Bdl Y) (v a) :
    tail ((sheaf X).map f) v a ≤ tail ((sheaf Y).map f) v a + exc Y X
  lenTo_map_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F G : L.Sheaf ι} (h : F ≤ G) (v a) :
    lenTo (G.map f) v a - lenTo (F.map f) v a ≤ lenTo G v a - lenTo F v a
  ae_integrableOn_tail {ι : Type} [Finite ι] (F : L.Sheaf ι) : ∀ᵐ v : L.Place, IntegrableOn (fun a => tail F v a - sheafCorank F) (Ioi 0)
  integrable_locLen {ι : Type} [Finite ι] (F : L.Sheaf ι) : Integrable (locLen F)
  hiddenLength_anti {ι : Type} [Finite ι] {F G : L.Sheaf ι} : F ≤ G → sat G ≤ sat F → hid G ≤ hid F
  locLen_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F G : L.Sheaf ι} : F ≤ G → sat G ≤ sat F → ∀ᵐ v : L.Place,
    locLen F v - locLen G v = (locLen (F ⊓ ker f) v - locLen (G ⊓ ker f) v) + (locLen (F.map f) v - locLen (G.map f) v)

export Smith (law_move continuous_law measurable_tail corank_le_tail tail_sheaf tail_anti tail_prod tail_le_of_injective
  tail_le_of_surjective tail_map_le lenTo_map_le ae_integrableOn_tail integrable_locLen hiddenLength_anti locLen_exact)
@[simp] alias fgx15_2 := law_move

structure GaussianFoundations.Places.Fibre (L : Lin) [World L] [Sheaves L] where
  lin : Lin
  [tensor : Tensor lin]
  val : Spec L lin
  image : Lax (Core.lin L) lin
  val_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : val (perm g X) = perm g (val X)
  image_move {ι : Type} [Finite ι] (g) (F : L.Sheaf ι) : image (move g F) = perm g (image F)
  image_sheaf {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → image (sheaf X) = val X
  image_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : L.Sheaf ι) : image (F.map f) = (image F).map f
  image_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} : Sheaf.Apart F G → image (Sheaves.product F G) = (image F).tens (image G)

end
open Places

class GaussianFoundations.Places (L : Lin) [World L] [Sheaves L] extends Smith L where
  law_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} (h : Sheaf.Apart F G) (v : L.Place) :
    law (Sheaves.product F G) v = law F v ∗ law G v
  tail_left_sup_right {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} (h : Sheaf.Apart F G) (v a) :
    tail (F.left κ ⊔ G.right ι) v a = tail F v a * tail G v a
  tail_sup_inf {ι : Type} [Finite ι] {S} {I : L.Sheaf Unit} {F G : L.Sheaf ι} (hI : Lies S I) (hF : Lies Sᶜ F) (hG : Lies Sᶜ G)
    (h : F ≤ G) (v a) : tail (F ⊔ G ⊓ I.pow ι) v a = tail G v a + (tail F v a - tail G v a) * tail I v a
  tail_sorted {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) {v a s} (hs : ∀ i < m, tail (I i) v a = s) (k) :
    tail (sorted I m k) v a = 1 - binTail (1 - s) m k
  law_words {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) (k) (v : L.Place) :
    law (words I m k) v = (Measure.pi fun i : Fin m => law (I i) v).map (wordOrder k)
  hiddenLength_sup_pow {ι : Type} [Finite ι] {I : L.Sheaf Unit} {F : L.Sheaf ι} : Sheaf.Apart I F → hid (F ⊔ I.pow ι) = sheafCorank I * hid F + sheafCorank F * hid I
  hiddenLength_sorted_le {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) {r d} (hr : ∀ i < m, rk (sat (I i)) = r) (hd : ∀ i < m, hid (I i) = d) (k) :
    hid (sorted I m k) ≤ m * (1 - binTail r (m - 1) k) * d
  hiddenLength_words {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) (k) : hid (words I m k) = hid (sorted I m k)
  order : L.Div → L.Place → ℝ
  order_nonneg (V v) : 0 ≤ order V v
  measurable_order (V) : Measurable (order V)
  integrable_order (V) : Integrable (order V)
  integral_order {V : L.Div} : 0 ≤ V → ∫ v, order V v = ddeg V
  order_add {V V' : L.Div} : 0 ≤ V → 0 ≤ V' → ∀ᵐ v : L.Place, order (V + V') v = order V v + order V' v
  order_inf {V V' : L.Div} : 0 ≤ V → 0 ≤ V' → ∀ᵐ v : L.Place, order (V ⊓ V') v = min (order V v) (order V' v)
  order_smul {V : L.Div} {c : ℝ} : 0 ≤ V → 0 ≤ c → ∀ᵐ v : L.Place, order (c • V) v = c * order V v
  law_ideal {V : L.Div} : 0 ≤ V → ∀ᵐ v : L.Place, law (ideal V) v = .dirac (ENNReal.ofReal (order V v))
  lenMod_order {ι : Type} [Finite ι] {V : L.Div} (h : 0 ≤ V) (F : L.Sheaf ι) : lenMod (order V) F = len F ((ideal V).pow ι)
  fibre : L.Place → Fibre L
  continuous_rk_image {ι : Type} [Finite ι] (F : L.Sheaf ι) : Continuous fun v : L.Place => letI := (fibre v).tensor; rk ((fibre v).image F)
  ae_rk_image {ι : Type} [Finite ι] (F : L.Sheaf ι) : ∀ᵐ v : L.Place, letI := (fibre v).tensor; rk ((fibre v).image F) = Nat.card ι - tail F v 0
  tail_inf_comap {ι : Type} [Finite ι] (f : Mat ι Unit) {Y : L.Sub ι} {I : L.Sheaf Unit} : Bdl Y → Sheaf.Apart I (sheaf Y) → ∀ᵐ v : L.Place,
    tail (sheaf Y ⊓ I.comap f) v 0 = Nat.card ι - rk Y + ((law ((sheaf Y).map f) v).prod (law I v)).real {e | e.1 < e.2}

namespace GaussianFoundations.Places
end GaussianFoundations.Places
section
open GaussianFoundations GaussianFoundations.Places
variable [Places L] {κ : Type} [Finite κ] (v : L.Place)

def GaussianFoundations.Places.Fib : Lin := (fibre v).lin

instance : Tensor (Fib v) := (fibre v).tensor

def GaussianFoundations.Places.val : Spec L (Fib v) := (fibre v).val

def GaussianFoundations.Places.image : Lax (Core.lin L) (Fib v) := (fibre v).image

def GaussianFoundations.Places.share (F : L.Sheaf ι) (v : L.Place) : ℝ := Nat.card ι - rk (image v F)

theorem GaussianFoundations.Places.val_perm (g) (X : L.Sub ι) : val v (perm g X) = perm g (val v X) := (fibre v).val_perm g X
theorem GaussianFoundations.Places.image_move (g) (F : L.Sheaf ι) : image v (move g F) = perm g (image v F) := (fibre v).image_move g F
@[simp] theorem GaussianFoundations.Places.image_sheaf {X : L.Sub ι} (h : Bdl X) : image v (sheaf X) = val v X := (fibre v).image_sheaf h
@[simp] theorem GaussianFoundations.Places.image_map (f : Mat ι κ) (F : L.Sheaf ι) : image v (F.map f) = (image v F).map f := (fibre v).image_map f F
theorem GaussianFoundations.Places.image_product {F : L.Sheaf ι} {G : L.Sheaf κ} (h : Sheaf.Apart F G) : image v (Sheaves.product F G) = (image v F).tens (image v G) :=
  (fibre v).image_product h

theorem GaussianFoundations.Places.continuous_share (F : L.Sheaf ι) : Continuous (share F) := continuous_const.sub (continuous_rk_image F)

theorem GaussianFoundations.Places.ae_tail_zero (F : L.Sheaf ι) : ∀ᵐ v : L.Place, tail F v 0 = share F v :=
  (ae_rk_image F).mono fun v (h : rk (image v F) = _) => by rw [share, h]; ring

end
end
end
end

-- Places/Tail.lean
section
noncomputable section
namespace GaussianFoundations.Places
end GaussianFoundations.Places
section
open GaussianFoundations GaussianFoundations.Places
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {F G : L.Sheaf ι} {X : L.Sub ι} {a b t : ℝ}

@[simp] theorem GaussianFoundations.Places.sheafCorank_nonneg (F : L.Sheaf ι) : 0 ≤ sheafCorank F := sub_nonneg.2 (rk_le_card _)
theorem GaussianFoundations.Places.cork_le_natCard (F : L.Sheaf ι) : sheafCorank F ≤ Nat.card ι := by simp [sheafCorank]
theorem GaussianFoundations.Places.sheafCorank_unit (I : L.Sheaf Unit) : sheafCorank I = 1 - rk (sat I) := by simp [sheafCorank]
@[simp] theorem GaussianFoundations.Places.sheafCorank_top : sheafCorank (⊤ : L.Sheaf ι) = 0 := by simp [sheafCorank]
@[simp] theorem GaussianFoundations.Places.cork_bot_eq_card : sheafCorank (⊥ : L.Sheaf ι) = Nat.card ι := by simp [sheafCorank]
theorem GaussianFoundations.Places.sheafCorank_sheaf (h : Bdl X) : sheafCorank (sheaf X) = Nat.card ι - rk X := by simp [sheafCorank, h]
theorem GaussianFoundations.Places.sheafCorank_anti (h : F ≤ G) : sheafCorank G ≤ sheafCorank F := sub_le_sub_left (rk_mono (sat.mono h)) _
@[simp] theorem GaussianFoundations.Places.cork_prod_eq_add (F : L.Sheaf ι) (G : L.Sheaf κ) : sheafCorank (F.prod G) = sheafCorank F + sheafCorank G := by
  simp [sheafCorank, Nat.card_sum]; ring
@[simp] theorem GaussianFoundations.Places.cork_reindex_eq (e : ι ≃ κ) (F : L.Sheaf ι) : sheafCorank (F.reindex e) = sheafCorank F := by simp [sheafCorank, Nat.card_congr e]

theorem GaussianFoundations.Places.exists_lt_real_Ioi {ν : Measure ℝ≥0∞} [IsFiniteMeasure ν] (h : t < ν.real (Ioi (.ofReal a))) :
    ∃ b > a, t < ν.real (Ioi (.ofReal b)) := by
  have m : Monotone fun n : ℕ => Ioi (ENNReal.ofReal (a + 1 / (n + 1))) := fun i j h => Ioi_subset_Ioi (by gcongr)
  have l : Tendsto (fun n : ℕ => ENNReal.ofReal (a + 1 / (n + 1))) atTop (𝓝 (.ofReal a)) :=
    ENNReal.tendsto_ofReal (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add a)
  have e : ⋃ n : ℕ, Ioi (ENNReal.ofReal (a + 1 / (n + 1))) = Ioi (.ofReal a) :=
    (iUnion_subset fun n => Ioi_subset_Ioi (by gcongr; exact le_add_of_nonneg_right (by positivity))).antisymm
      fun x hx => mem_iUnion.2 (l.eventually_lt_const hx).exists
  have := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp (tendsto_measure_iUnion_atTop (μ := ν) m)
  rw [e] at this
  obtain ⟨n, hn⟩ := (this.eventually_const_lt h).exists
  exact ⟨_, lt_add_of_pos_right a (by positivity), hn⟩

theorem GaussianFoundations.Places.antitone_real_Ioi (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] : Antitone fun a => ν.real (Ioi (.ofReal a)) :=
  fun _ _ h => measureReal_mono (Ioi_subset_Ioi (by gcongr))

theorem GaussianFoundations.Places.continuousWithinAt_real_Ioi (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] (a) :
    ContinuousWithinAt (fun a => ν.real (Ioi (.ofReal a))) (Ici a) a := by
  refine tendsto_order.2 ⟨fun t h => ?_, fun t h => eventually_nhdsWithin_of_forall fun b hb => (antitone_real_Ioi ν hb).trans_lt h⟩
  obtain ⟨b, hb, h⟩ := exists_lt_real_Ioi h
  filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds hb)] with c hc using h.trans_le (antitone_real_Ioi ν hc)

theorem GaussianFoundations.Places.ext_of_real_Ioi {μ ν : Measure ℝ≥0∞} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (u : μ univ = ν univ)
    (h : ∀ a ≥ 0, μ.real (Ioi (.ofReal a)) = ν.real (Ioi (.ofReal a))) : μ = ν := by
  refine Measure.ext_of_Iic μ ν fun a => ?_
  obtain rfl | ha := eq_or_ne a ∞
  · simpa using u
  have := h a.toReal (by simp)
  rw [measureReal_eq_measureReal_iff, ENNReal.ofReal_toReal ha] at this
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (by simp), measure_compl measurableSet_Ioi (by simp), u, this]

section
variable [Orders L] {v : L.Place}

@[simp] theorem GaussianFoundations.Places.law_real_univ (F : L.Sheaf ι) (v) : (law F v).real univ = Nat.card ι := by simp [Measure.real]
@[simp] theorem GaussianFoundations.Places.tail_nonneg (F : L.Sheaf ι) (v a) : 0 ≤ tail F v a := measureReal_nonneg
@[simp] theorem GaussianFoundations.Places.tail_le_card (F : L.Sheaf ι) (v a) : tail F v a ≤ Nat.card ι := law_real_univ F v ▸ measureReal_mono (subset_univ _)
@[simp] theorem GaussianFoundations.Places.tail_le_one (I : L.Sheaf Unit) (v a) : tail I v a ≤ 1 := measureReal_le_one
theorem GaussianFoundations.Places.antitone_tail (F : L.Sheaf ι) (v) : Antitone (tail F v) := antitone_real_Ioi _
theorem GaussianFoundations.Places.tail_of_nonpos (h : a ≤ 0) : tail F v a = tail F v 0 := by simp [tail, ENNReal.ofReal_of_nonpos h]
theorem GaussianFoundations.Places.exists_lt_tail (h : t < tail F v a) : ∃ b > a, t < tail F v b := exists_lt_real_Ioi h
theorem GaussianFoundations.Places.continuousWithinAt_tail (F : L.Sheaf ι) (v a) : ContinuousWithinAt (tail F v) (Ici a) a := continuousWithinAt_real_Ioi _ a

theorem GaussianFoundations.Places.law_eq_of_tail {G : L.Sheaf κ} {w} (c : Nat.card ι = Nat.card κ) (h : ∀ a ≥ 0, tail F v a = tail G w a) : law F v = law G w :=
  ext_of_real_Ioi (by simp [c]) h

theorem GaussianFoundations.Places.integrableOn_tail (F : L.Sheaf ι) (v a b) : IntegrableOn (tail F v) (Ioc a b) :=
  ((antitone_tail F v).intervalIntegrable (a := a) (b := b)).1

@[simp] theorem GaussianFoundations.Places.quantile_nonneg (F : L.Sheaf ι) (t v) : 0 ≤ quantile F t v := Real.sInf_nonneg fun _ h => h.1

theorem GaussianFoundations.Places.quantile_le (h0 : 0 ≤ a) (h : tail F v a ≤ t) : quantile F t v ≤ a := csInf_le ⟨0, fun _ h => h.1⟩ ⟨h0, h⟩

theorem GaussianFoundations.Places.lt_tail_of_lt_quantile (h0 : 0 ≤ a) (h : a < quantile F t v) : t < tail F v a := lt_of_not_ge fun l => (quantile_le h0 l).not_gt h

theorem GaussianFoundations.Places.lt_quantile_iff (e : ∃ b, tail F v b ≤ t) (h0 : 0 ≤ a) : a < quantile F t v ↔ t < tail F v a := by
  refine ⟨lt_tail_of_lt_quantile h0, fun h => ?_⟩
  obtain ⟨c, hc⟩ := e
  obtain ⟨b, hb, h⟩ := exists_lt_tail h
  exact hb.trans_le (le_csInf ⟨max c 0, le_max_right .., (antitone_tail F v (le_max_left ..)).trans hc⟩
    fun c hc => ((antitone_tail F v).reflect_lt (hc.2.trans_lt h)).le)

end

variable [Smith L] {v : L.Place}

theorem Measurable.tail {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v)
    (ha : Measurable a) : Measurable fun x => Places.tail F (v x) (a x) := (measurable_tail F).comp (hv.prodMk ha)

@[simp] theorem GaussianFoundations.Places.tail_top (v a) : tail (⊤ : L.Sheaf ι) v a = 0 := by simpa using tail_sheaf (⊤ : L.Sub ι) v a
@[simp] theorem GaussianFoundations.Places.tail_bot (v a) : tail (⊥ : L.Sheaf ι) v a = Nat.card ι := by simpa using tail_sheaf (⊥ : L.Sub ι) v a
@[simp] theorem GaussianFoundations.Places.tail_move (g) (F : L.Sheaf ι) : tail (move g F) = tail F := by ext; simp [tail]
@[simp] theorem GaussianFoundations.Places.quantile_move (g) (F : L.Sheaf ι) : quantile (move g F) = quantile F := by ext; simp [quantile]

theorem GaussianFoundations.Places.tail_eq_of_bijective (f : Mat ι κ) {G : L.Sheaf κ} (h : sheaf (sat F) ⊓ G.comap f = F)
    (h' : sheaf (sat G) ≤ (sheaf (sat F)).map f ⊔ G) (v a) : tail G v a - sheafCorank G = tail F v a - sheafCorank F :=
  (tail_le_of_surjective f (map_le_iff.2 (h.ge.trans inf_le_right)) h' v a).antisymm (tail_le_of_injective f h v a)

theorem GaussianFoundations.Places.tail_map_of_neutral (f : Mat ι κ) {N : L.Sub ι} (hN : Neutral N) (h : F ≤ sheaf N) (k : sheaf N ⊓ ker f ≤ F) (v a) :
    tail (F.map f) v a - sheafCorank (F.map f) = tail F v a - sheafCorank F := by
  have hs : sheaf (sat F) ≤ sheaf N := sheaf_mono hN.1 ((le_sheaf_iff hN.1).1 h)
  have e : sheaf N ⊓ (F.map f).comap f = F := by
    rw [Lin.Sub.comap_map, inf_comm, sup_inf_assoc_of_le _ h, inf_comm, sup_eq_left.2 k]
  refine tail_eq_of_bijective f (le_antisymm ((inf_le_inf_right _ hs).trans e.le) (le_inf (le_sheaf_sat F) (map_le_iff.1 le_rfl)))
    (le_sup_of_le_left ?_) v a
  have e' : sheaf (sat F) = sheaf N ⊓ (sheaf (sat (F.map f))).comap f := by
    conv_lhs => rw [← e, Hom.map_inf, Hom.map_comap, sat_sheaf hN.1, sheaf_inf hN.1 (Bdl.comap (isBundle_sat _)), sheaf_comap _ (isBundle_sat _)]
  rw [e', map_inf_comap, ← sheaf_map f hN]
  exact le_inf (sheaf_mono (Bdl.map hN.1) (by rw [Hom.map_map]; exact Lin.Sub.map_mono f ((le_sheaf_iff hN.1).1 h))) le_rfl

@[simp] theorem GaussianFoundations.Places.tail_reindex (e : ι ≃ κ) (F : L.Sheaf ι) : tail (F.reindex e) = tail F := by
  ext v a
  have := tail_map_of_neutral (F := F) (.pull e.symm) (N := ⊤) (by simp) (by simp) (fun x hx => by
    convert zero_mem F; ext i; simpa using congrFun (mem_bot.1 (mem_comap.1 hx.2)) (e i)) v a
  simpa [← reindex_eq_map] using this

@[simp] theorem GaussianFoundations.Places.law_reindex (e : ι ≃ κ) (F : L.Sheaf ι) (v : L.Place) : law (F.reindex e) v = law F v :=
  law_eq_of_tail (Nat.card_congr e.symm) (by simp)

@[simp] theorem GaussianFoundations.Places.locLen_nonneg (F : L.Sheaf ι) (v) : 0 ≤ locLen F v := integral_nonneg fun a => sub_nonneg.2 (corank_le_tail F v a)
@[simp] theorem GaussianFoundations.Places.locLen_sheaf (X : L.Sub ι) (v) : locLen (sheaf X) v = 0 := by simp [locLen, tail_sheaf]
@[simp] theorem GaussianFoundations.Places.locLen_reindex (e : ι ≃ κ) (F : L.Sheaf ι) : locLen (F.reindex e) = locLen F := by ext; simp [locLen]

theorem GaussianFoundations.Places.measurable_locLen (F : L.Sheaf ι) : Measurable (locLen F) :=
  ((measurable_tail F).sub_const (sheafCorank F)).stronglyMeasurable.integral_prod_right'.measurable

theorem GaussianFoundations.Places.integral_locLen (F : L.Sheaf ι) : ∫ v, locLen F v = height F - hid F := by simp [hid]
@[simp] theorem GaussianFoundations.Places.hiddenDegree_sheaf (h : Bdl X) : hid (sheaf X) = ht X := by simp [hid, h]
@[simp] theorem GaussianFoundations.Places.hiddenDegree_reindex (e : ι ≃ κ) (F : L.Sheaf ι) : hid (F.reindex e) = hid F := by simp [hid]
theorem GaussianFoundations.Places.hiddenDegree_le_height (F : L.Sheaf ι) : hid F ≤ height F := sub_le_self _ (integral_nonneg (locLen_nonneg F))
theorem GaussianFoundations.Places.ht_sat_le_hiddenDegree (F : L.Sheaf ι) : ht (sat F) ≤ hid F := by simpa using hiddenLength_anti (le_sheaf_sat F) (by simp)
@[simp] theorem GaussianFoundations.Places.hiddenDegree_nonneg (F : L.Sheaf ι) : 0 ≤ hid F := (Degrees.ht_nonneg (isBundle_sat F)).trans (ht_sat_le_hiddenDegree F)
@[simp] theorem GaussianFoundations.Places.hiddenLength_top : hid (⊤ : L.Sheaf ι) = 0 := le_antisymm ((hiddenDegree_le_height _).trans_eq height_top) (hiddenDegree_nonneg _)
@[simp] theorem GaussianFoundations.Places.hiddenDegree_bot : hid (⊥ : L.Sheaf ι) = 0 := le_antisymm ((hiddenDegree_le_height _).trans_eq height_bot) (hiddenDegree_nonneg _)

theorem GaussianFoundations.Places.lintegral_tail (F : L.Sheaf ι) : ∫⁻ v, ∫⁻ a in Ioi 0, .ofReal (tail F v a - sheafCorank F) = .ofReal (height F - hid F) := by
  rw [← integral_locLen, ofReal_integral_eq_lintegral_ofReal (integrable_locLen F) (.of_forall (locLen_nonneg F))]
  refine lintegral_congr_ae ((ae_integrableOn_tail F).mono fun v h => ?_)
  exact (ofReal_integral_eq_lintegral_ofReal h (.of_forall fun a => sub_nonneg.2 (corank_le_tail F v a))).symm

theorem GaussianFoundations.Places.ae_mul_tail_le (F : L.Sheaf ι) : ∀ᵐ v : L.Place, ∀ a ≥ 0, a * (tail F v a - sheafCorank F) ≤ locLen F v := by
  filter_upwards [ae_integrableOn_tail F] with v h a ha
  calc _ = ∫ _ in Ioc 0 a, (tail F v a - sheafCorank F) := by simp [ha.le]
    _ ≤ ∫ b in Ioc 0 a, (tail F v b - sheafCorank F) := setIntegral_mono_on (by simp) (h.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
        fun b hb => sub_le_sub_right (antitone_tail F v hb.2) _
    _ ≤ _ := setIntegral_mono_set h (.of_forall fun a => sub_nonneg.2 (corank_le_tail F v a)) (.of_forall Ioc_subset_Ioi_self)

theorem GaussianFoundations.Places.ae_tendsto_tail (F : L.Sheaf ι) : ∀ᵐ v : L.Place, Tendsto (tail F v) atTop (𝓝 (sheafCorank F)) := by
  filter_upwards [ae_mul_tail_le F] with v h
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero' (.of_forall fun a => sub_nonneg.2 (corank_le_tail F v a)) ?_
    (tendsto_id.const_div_atTop (locLen F v)))
  filter_upwards [eventually_gt_atTop 0] with a ha using (le_div_iff₀' ha).2 (h a ha.le)

theorem GaussianFoundations.Places.ae_lt_quantile_iff (F : L.Sheaf ι) : ∀ᵐ v : L.Place, ∀ t > sheafCorank F, ∀ a ≥ 0, a < quantile F t v ↔ t < tail F v a := by
  filter_upwards [ae_tendsto_tail F] with v h t ht a ha using lt_quantile_iff (h.eventually_le_const ht).exists ha

theorem GaussianFoundations.Places.ae_antitoneOn_quantile (F : L.Sheaf ι) : ∀ᵐ v : L.Place, AntitoneOn (quantile F · v) (Ioi (sheafCorank F)) := by
  filter_upwards [ae_lt_quantile_iff F] with v h s hs t _ l
  exact quantile_le (by simp) ((not_lt.1 fun k => lt_irrefl _ ((h s hs _ (quantile_nonneg F s v)).2 k)).trans l)

theorem Measurable.quantile {α : Type*} [MeasurableSpace α] {v : α → L.Place} {t : α → ℝ} (ht : Measurable t)
    (hv : Measurable v) : Measurable fun x => quantile F (t x) (v x) := by
  refine measurable_of_Ioi fun a => ?_
  obtain ha | ha := lt_or_ge a 0
  · convert MeasurableSet.univ; exact eq_univ_of_forall fun x => ha.trans_le (quantile_nonneg ..)
  convert_to MeasurableSet ((⋃ n : ℕ, {x | Places.tail F (v x) n ≤ t x}) ∩ {x | t x < Places.tail F (v x) a})
  · ext x
    simp only [mem_preimage, mem_Ioi, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun h => ⟨?_, lt_tail_of_lt_quantile ha h⟩, fun ⟨⟨n, hn⟩, h⟩ => (lt_quantile_iff ⟨n, hn⟩ ha).2 h⟩
    obtain e | ⟨b, -, hb⟩ := {a | 0 ≤ a ∧ Places.tail F (v x) a ≤ t x}.eq_empty_or_nonempty
    · rw [Places.quantile, e, Real.sInf_empty] at h; linarith
    · exact ⟨⌈b⌉₊, (antitone_tail F _ (Nat.le_ceil b)).trans hb⟩
  · exact (MeasurableSet.iUnion fun n => measurableSet_le (Measurable.tail (F := F) hv measurable_const) ht).inter (measurableSet_lt ht (Measurable.tail (F := F) hv measurable_const))

theorem GaussianFoundations.Places.measurable_quantile (F : L.Sheaf ι) (t) : Measurable (quantile F t) := Measurable.quantile (F := F) (measurable_const (a := t)) measurable_id

theorem GaussianFoundations.Places.ae_quantile_le (F : L.Sheaf ι) : ∀ᵐ v : L.Place, ∀ t > sheafCorank F, quantile F t v ≤ locLen F v / (t - sheafCorank F) := by
  filter_upwards [ae_mul_tail_le F] with v h t ht
  have p := sub_pos.2 ht
  refine le_of_forall_lt_imp_le_of_dense fun a ha => (le_div_iff₀ p).2 ?_
  obtain h0 | h0 := le_total a 0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 p.le).trans (by simp)
  · exact le_trans (by gcongr; exact (lt_tail_of_lt_quantile h0 ha).le) (h a h0)

theorem GaussianFoundations.Places.integrable_quantile (h : sheafCorank F < t) : Integrable (quantile F t) :=
  ((integrable_locLen F).div_const (t - sheafCorank F)).mono' (measurable_quantile F t).aestronglyMeasurable
    ((ae_quantile_le F).mono fun v k => by simpa [abs_of_nonneg] using k t h)

theorem GaussianFoundations.Places.integral_quantile_le (h : sheafCorank F < t) : ∫ v, quantile F t v ≤ (height F - hid F) / (t - sheafCorank F) := by
  rw [← integral_locLen, ← integral_div]
  exact integral_mono_ae (integrable_quantile h) ((integrable_locLen F).div_const _) ((ae_quantile_le F).mono fun v k => k t h)

end
end
end

-- Places/Length.lean
section
noncomputable section
namespace GaussianFoundations.Places
end GaussianFoundations.Places
section
open GaussianFoundations GaussianFoundations.Places
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {F G : L.Sheaf ι} {X Y : L.Sub ι} {a b : ℝ}

theorem GaussianFoundations.Places.lintegral_min_eq (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] (a : ℝ) :
    ∫⁻ e, min e (.ofReal a) ∂ν = .ofReal (∫ b in Ioc 0 a, ν.real (Ioi (.ofReal b))) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((antitone_real_Ioi ν).intervalIntegrable (a := 0) (b := a)).1 (.of_forall fun _ => by simp)]
  have m : MeasurableSet {p : ℝ × ℝ≥0∞ | ENNReal.ofReal p.1 < p.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  convert (Measure.prod_apply_symm (μ := volume.restrict (Ioc 0 a)) (ν := ν) m).symm.trans (Measure.prod_apply m) with e b
  · rw [← restrict_Ioo_eq_restrict_Ioc, Measure.restrict_apply' measurableSet_Ioo]
    obtain rfl | he := eq_or_ne e ∞
    · simp
    rw [show _ ∩ Ioo 0 a = Ioo 0 (min e.toReal a) by
      ext x; by_cases h : 0 < x <;> simp [h]; simp [ENNReal.ofReal_lt_iff_lt_toReal h.le he]]
    simp [he]
  · exact ofReal_measureReal

section
variable [Orders L] {v : L.Place}

theorem GaussianFoundations.Places.integrableOn_sub_tail (F : L.Sheaf ι) (c v a b) : IntegrableOn (fun x => c - tail F v x) (Ioc a b) :=
  (integrableOn_const (by simp)).sub (integrableOn_tail F v a b)

@[simp] theorem GaussianFoundations.Places.lenTo_nonneg (F : L.Sheaf ι) (v a) : 0 ≤ lenTo F v a := integral_nonneg fun _ => by simp
theorem GaussianFoundations.Places.lenTo_of_nonpos (h : a ≤ 0) : lenTo F v a = 0 := by simp [lenTo, h]
@[simp] theorem GaussianFoundations.Places.lenTo_zero (F : L.Sheaf ι) (v) : lenTo F v 0 = 0 := lenTo_of_nonpos le_rfl

theorem GaussianFoundations.Places.lenTo_eq (F : L.Sheaf ι) (v) (h : 0 ≤ a) : lenTo F v a = Nat.card ι * a - ∫ b in Ioc 0 a, tail F v b := by
  rw [lenTo, integral_sub (integrable_const _) (integrableOn_tail F v 0 a)]; simp [h, mul_comm]

theorem GaussianFoundations.Places.lintegral_min_law (F : L.Sheaf ι) (v) (h : 0 ≤ a) : ∫⁻ e, min e (.ofReal a) ∂law F v = .ofReal (Nat.card ι * a - lenTo F v a) := by
  rw [lintegral_min_eq, lenTo_eq F v h, sub_sub_cancel]; rfl

theorem GaussianFoundations.Places.lenTo_sub (F : L.Sheaf ι) (v) (h0 : 0 ≤ a) (h : a ≤ b) : lenTo F v b - lenTo F v a = ∫ x in Ioc a b, (Nat.card ι - tail F v x) := by
  rw [lenTo, ← Ioc_union_Ioc_eq_Ioc h0 h, setIntegral_union (by simp) measurableSet_Ioc (integrableOn_sub_tail ..) (integrableOn_sub_tail ..),
    lenTo, add_sub_cancel_left]

theorem GaussianFoundations.Places.le_lenTo_sub (F : L.Sheaf ι) (v) (h0 : 0 ≤ a) (h : a ≤ b) : (b - a) * (Nat.card ι - tail F v a) ≤ lenTo F v b - lenTo F v a := by
  rw [lenTo_sub F v h0 h]
  refine le_trans (by simp [h]) (setIntegral_mono_on (integrableOn_const (by simp)) (integrableOn_sub_tail ..) measurableSet_Ioc
    fun x hx => sub_le_sub_left (antitone_tail F v hx.1.le) _)

theorem GaussianFoundations.Places.lenTo_sub_le (F : L.Sheaf ι) (v) (h0 : 0 ≤ a) (h : a ≤ b) : lenTo F v b - lenTo F v a ≤ (b - a) * (Nat.card ι - tail F v b) := by
  rw [lenTo_sub F v h0 h]
  refine le_trans (setIntegral_mono_on (integrableOn_sub_tail ..) (integrableOn_const (by simp)) measurableSet_Ioc
    fun x hx => sub_le_sub_left (antitone_tail F v hx.2) _) (by simp [h])

theorem GaussianFoundations.Places.le_lenTo (F : L.Sheaf ι) (v) (h : 0 ≤ a) : a * (Nat.card ι - tail F v 0) ≤ lenTo F v a := by simpa using le_lenTo_sub F v le_rfl h
theorem GaussianFoundations.Places.lenTo_le (F : L.Sheaf ι) (v) (h : 0 ≤ a) : lenTo F v a ≤ a * (Nat.card ι - tail F v a) := by simpa using lenTo_sub_le F v le_rfl h

theorem GaussianFoundations.Places.lenTo_max_zero (F : L.Sheaf ι) (v a) : lenTo F v (max a 0) = lenTo F v a := by
  obtain h | h := le_total a 0 <;> simp [h, lenTo_of_nonpos]

theorem GaussianFoundations.Places.monotone_lenTo (F : L.Sheaf ι) (v) : Monotone (lenTo F v) := fun a b h => by
  rw [← lenTo_max_zero F v a, ← lenTo_max_zero F v b, ← sub_nonneg]
  have l := max_le_max_right 0 h
  exact (mul_nonneg (sub_nonneg.2 l) (by simp)).trans (le_lenTo_sub F v (le_max_right ..) l)

theorem GaussianFoundations.Places.hasDerivWithinAt_lenTo (F : L.Sheaf ι) (v) (h : 0 ≤ a) : HasDerivWithinAt (lenTo F v) (Nat.card ι - tail F v a) (Ici a) a := by
  have m : Monotone fun x => Nat.card ι - tail F v x := fun _ _ h => sub_le_sub_left (antitone_tail F v h) _
  refine (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici a) (t := Ioi a) (a := 0) m.intervalIntegrable
    m.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousWithinAt_const.sub ((continuousWithinAt_tail F v a).mono Ioi_subset_Ici_self))).congr_of_mem (fun x hx => ?_) self_mem_Ici
  exact (intervalIntegral.integral_of_le (h.trans hx)).symm

theorem GaussianFoundations.Places.lenMod_congr {J K : L.Place → ℝ} (h : J =ᵐ[volume] K) (F : L.Sheaf ι) : lenMod J F = lenMod K F :=
  integral_congr_ae (h.mono fun v h => by simp only [h])

@[simp] theorem GaussianFoundations.Places.lenMod_nonneg (J) (F : L.Sheaf ι) : 0 ≤ lenMod J F := integral_nonneg fun _ => by simp
@[simp] theorem GaussianFoundations.Places.lenMod_zero (F : L.Sheaf ι) : lenMod 0 F = 0 := by simp [lenMod]

end

variable [Smith L] {v : L.Place} {J K : L.Place → ℝ}

theorem Measurable.lenTo {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v)
    (ha : Measurable a) : Measurable fun x => lenTo F (v x) (a x) := by
  simp only [Places.lenTo, ← integral_indicator measurableSet_Ioc]
  refine (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable ?_)).measurable
  exact Measurable.indicator (s := {p : α × ℝ | 0 < p.2 ∧ p.2 ≤ a p.1}) (f := fun p => Nat.card ι - Places.tail F (v p.1) p.2) (measurable_const.sub (Measurable.tail (F := F) (hv.comp measurable_fst) measurable_snd))
    ((measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter (measurableSet_le measurable_snd (ha.comp measurable_fst)))

theorem GaussianFoundations.Places.lenTo_sub_le_rk (F : L.Sheaf ι) (v) (h : a ≤ b) : lenTo F v b - lenTo F v a ≤ rk (sat F) * (b - a) := by
  rw [← lenTo_max_zero F v a, ← lenTo_max_zero F v b, mul_comm]
  refine (lenTo_sub_le F v (le_max_right ..) (max_le_max_right 0 h)).trans (mul_le_mul (by grind) ?_ (by simp) (sub_nonneg.2 h))
  exact sub_le_comm.1 (corank_le_tail ..)

theorem GaussianFoundations.Places.abs_lenTo_sub_le (F : L.Sheaf ι) (v a b) : |lenTo F v a - lenTo F v b| ≤ rk (sat F) * |a - b| := by
  wlog h : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this _ _ (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (monotone_lenTo F v h))]; exact lenTo_sub_le_rk F v h

theorem GaussianFoundations.Places.continuous_lenTo (F : L.Sheaf ι) (v) : Continuous (lenTo F v) :=
  (LipschitzWith.of_dist_le' (abs_lenTo_sub_le F v)).continuous

theorem GaussianFoundations.Places.lenTo_le_rk (F : L.Sheaf ι) (v) (h : 0 ≤ a) : lenTo F v a ≤ rk (sat F) * a := by simpa using lenTo_sub_le_rk F v h
theorem GaussianFoundations.Places.lenTo_sheaf (hX : Bdl X) (v) (h : 0 ≤ a) : lenTo (sheaf X) v a = rk X * a := by simp [lenTo, tail_sheaf, sheafCorank_sheaf hX, h, mul_comm]
theorem GaussianFoundations.Places.lenTo_top (v) (h : 0 ≤ a) : lenTo (⊤ : L.Sheaf ι) v a = Nat.card ι * a := by simp [lenTo, h, mul_comm]
@[simp] theorem GaussianFoundations.Places.lenTo_bot (v a) : lenTo (⊥ : L.Sheaf ι) v a = 0 := by simp [lenTo]
@[simp] theorem GaussianFoundations.Places.lenTo_move (g) (F : L.Sheaf ι) : lenTo (move g F) = lenTo F := by ext; simp [lenTo]
@[simp] theorem GaussianFoundations.Places.lenTo_reindex (e : ι ≃ κ) (F : L.Sheaf ι) : lenTo (F.reindex e) = lenTo F := by ext; simp [lenTo, Nat.card_congr e]

theorem GaussianFoundations.Places.lenTo_mono (h : F ≤ G) (v) (l : a ≤ b) : lenTo F v a ≤ lenTo G v b :=
  (integral_mono (integrableOn_sub_tail ..) (integrableOn_sub_tail ..) fun x => sub_le_sub_left (tail_anti h v x) _).trans (monotone_lenTo G v l)

@[simp] theorem GaussianFoundations.Places.lenTo_prod (F : L.Sheaf ι) (G : L.Sheaf κ) (v a) : lenTo (F.prod G) v a = lenTo F v a + lenTo G v a := by
  rw [lenTo, lenTo, lenTo, ← integral_add (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
  congr; ext; simp [tail_prod, Nat.card_sum]; ring

theorem GaussianFoundations.Places.lenTo_sup_sub_le (h : F ≤ G) (H : L.Sheaf ι) (v a) : lenTo (G ⊔ H) v a - lenTo (F ⊔ H) v a ≤ lenTo G v a - lenTo F v a := by
  simpa [← Lin.Sub.sup_eq_map] using lenTo_map_le (.fst + .snd) (F := F.prod H) (G := G.prod H) (inf_le_inf_right _ (Lin.Sub.comap_mono _ h)) v a

theorem GaussianFoundations.Places.lenTo_sup_add_inf (F G : L.Sheaf ι) (v a) : lenTo (F ⊔ G) v a + lenTo (F ⊓ G) v a ≤ lenTo F v a + lenTo G v a := by
  have := lenTo_sup_sub_le (inf_le_left : F ⊓ G ≤ F) G v a
  rw [sup_eq_right.2 (inf_le_right (a := F))] at this; linarith

theorem GaussianFoundations.Places.lenTo_map_sheaf_le (f : Mat ι κ) (hX : Bdl X) (hY : Bdl Y) (v) (h : 0 ≤ a) :
    lenTo ((sheaf X).map f) v a ≤ lenTo ((sheaf Y).map f) v a + exc X Y * a := by
  rw [← sub_le_iff_le_add', lenTo, lenTo, ← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
  refine (integral_mono (g := fun _ => exc X Y) ((integrableOn_sub_tail ..).sub (integrableOn_sub_tail ..)) (integrableOn_const (by simp))
    fun x => ?_).trans (by simp [h, mul_comm])
  dsimp; linarith [tail_map_le f hY hX v x]

theorem GaussianFoundations.Places.ae_rk_mul_le (F : L.Sheaf ι) : ∀ᵐ v : L.Place, ∀ a, rk (sat F) * a ≤ lenTo F v a + locLen F v := by
  filter_upwards [ae_integrableOn_tail F] with v h a
  obtain ha | ha := le_total a 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by simp) ha).trans (add_nonneg (by simp) (by simp))
  have : ∫ b in Ioc 0 a, (tail F v b - sheafCorank F) ≤ locLen F v := setIntegral_mono_set h (.of_forall fun a => sub_nonneg.2 (corank_le_tail F v a))
    (.of_forall fun x m => (Ioc_subset_Ioi_self : Ioc 0 a ⊆ Ioi 0) m)
  rw [integral_sub (integrableOn_tail ..) (integrable_const _)] at this
  simp [ha, sheafCorank] at this
  rw [lenTo_eq F v ha]; linarith

theorem GaussianFoundations.Places.integrable_lenTo (F : L.Sheaf ι) (h : Integrable J) : Integrable fun v => lenTo F v (J v) :=
  (h.abs.const_mul (rk (sat F))).mono' ((measurable_fst.lenTo (F := F) measurable_snd).comp_aemeasurable
    (aemeasurable_id.prodMk h.aemeasurable)).aestronglyMeasurable (.of_forall fun v => by simpa using abs_lenTo_sub_le F v (J v) 0)

@[simp] theorem GaussianFoundations.Places.lenMod_bot (J) : lenMod J (⊥ : L.Sheaf ι) = 0 := by simp [lenMod]
@[simp] theorem GaussianFoundations.Places.lenMod_move (J g) (F : L.Sheaf ι) : lenMod J (move g F) = lenMod J F := by simp [lenMod]
@[simp] theorem GaussianFoundations.Places.lenMod_reindex (J) (e : ι ≃ κ) (F : L.Sheaf ι) : lenMod J (F.reindex e) = lenMod J F := by simp [lenMod]

theorem GaussianFoundations.Places.lenMod_sheaf (h0 : 0 ≤ᵐ[volume] J) (h : Bdl X) : lenMod J (sheaf X) = rk X * ∫ v, J v := by
  rw [← integral_const_mul]; exact integral_congr_ae (h0.mono fun v => lenTo_sheaf h v)

theorem GaussianFoundations.Places.lenMod_top (h0 : 0 ≤ᵐ[volume] J) : lenMod J (⊤ : L.Sheaf ι) = Nat.card ι * ∫ v, J v := by
  simpa using lenMod_sheaf h0 (X := (⊤ : L.Sub ι)) (by simp)

variable (hJ : Integrable J)
include hJ

theorem GaussianFoundations.Places.lenMod_mono (h : F ≤ G) : lenMod J F ≤ lenMod J G :=
  integral_mono (integrable_lenTo F hJ) (integrable_lenTo G hJ) fun v => lenTo_mono h v le_rfl

theorem GaussianFoundations.Places.lenMod_mono_left (h : K ≤ᵐ[volume] J) (F : L.Sheaf ι) : lenMod K F ≤ lenMod J F :=
  integral_mono_of_nonneg (.of_forall fun _ => by simp) (integrable_lenTo F hJ) (h.mono fun v h => monotone_lenTo F v h)

theorem GaussianFoundations.Places.lenMod_le_rk (h0 : 0 ≤ᵐ[volume] J) (F : L.Sheaf ι) : lenMod J F ≤ rk (sat F) * ∫ v, J v :=
  (lenMod_mono hJ (le_sheaf_sat F)).trans_eq (lenMod_sheaf h0 (isBundle_sat F))

theorem GaussianFoundations.Places.abs_lenMod_sub_le (hK : Integrable K) (F : L.Sheaf ι) : |lenMod J F - lenMod K F| ≤ rk (sat F) * ∫ v, |J v - K v| := by
  rw [lenMod, lenMod, ← integral_sub (integrable_lenTo F hJ) (integrable_lenTo F hK), ← integral_const_mul]
  exact norm_integral_le_of_norm_le (G := ℝ) ((hJ.sub hK).abs.const_mul _) (.of_forall fun v => abs_lenTo_sub_le F v _ _)

theorem GaussianFoundations.Places.lenMod_prod (F : L.Sheaf ι) (G : L.Sheaf κ) : lenMod J (F.prod G) = lenMod J F + lenMod J G := by
  simpa [lenMod] using integral_add (integrable_lenTo F hJ) (integrable_lenTo G hJ)

theorem GaussianFoundations.Places.lenMod_sub (F G : L.Sheaf ι) : lenMod J G - lenMod J F = ∫ v, (lenTo G v (J v) - lenTo F v (J v)) :=
  (integral_sub (integrable_lenTo G hJ) (integrable_lenTo F hJ)).symm

theorem GaussianFoundations.Places.lenMod_map_sub_le (f : Mat ι κ) (h : F ≤ G) : lenMod J (G.map f) - lenMod J (F.map f) ≤ lenMod J G - lenMod J F := by
  simp only [lenMod_sub hJ]
  exact integral_mono ((integrable_lenTo _ hJ).sub (integrable_lenTo _ hJ)) ((integrable_lenTo _ hJ).sub (integrable_lenTo _ hJ))
    fun v => lenTo_map_le f h v _

theorem GaussianFoundations.Places.lenMod_map_le (f : Mat ι κ) (F : L.Sheaf ι) : lenMod J (F.map f) ≤ lenMod J F := by simpa using lenMod_map_sub_le hJ f (bot_le (a := F))

theorem GaussianFoundations.Places.lenMod_sup_sub_le (h : F ≤ G) (H : L.Sheaf ι) : lenMod J (G ⊔ H) - lenMod J (F ⊔ H) ≤ lenMod J G - lenMod J F := by
  simpa [← Lin.Sub.sup_eq_map, lenMod_prod hJ] using
    lenMod_map_sub_le hJ (.fst + .snd) (F := F.prod H) (G := G.prod H) (inf_le_inf_right _ (Lin.Sub.comap_mono _ h))

theorem GaussianFoundations.Places.lenMod_sup_add_inf (F G : L.Sheaf ι) : lenMod J (F ⊔ G) + lenMod J (F ⊓ G) ≤ lenMod J F + lenMod J G := by
  have := lenMod_sup_sub_le hJ (inf_le_left : F ⊓ G ≤ F) G
  rw [sup_eq_right.2 (inf_le_right (a := F))] at this; linarith

theorem GaussianFoundations.Places.lenMod_sup_le (F G : L.Sheaf ι) : lenMod J (F ⊔ G) ≤ lenMod J F + lenMod J G := by
  linarith [lenMod_sup_add_inf hJ F G, lenMod_nonneg J (F ⊓ G)]

theorem GaussianFoundations.Places.lenMod_map_sheaf_le (h0 : 0 ≤ᵐ[volume] J) (f : Mat ι κ) (hX : Bdl X) (hY : Bdl Y) :
    lenMod J ((sheaf X).map f) ≤ lenMod J ((sheaf Y).map f) + exc X Y * ∫ v, J v := by
  rw [← integral_const_mul, lenMod, lenMod, ← integral_add (integrable_lenTo _ hJ) (hJ.const_mul _)]
  exact integral_mono_ae (integrable_lenTo _ hJ) ((integrable_lenTo _ hJ).add (hJ.const_mul _)) (h0.mono fun v => lenTo_map_sheaf_le f hX hY v)

theorem GaussianFoundations.Places.add_le_height (F : L.Sheaf ι) : hid F + rk (sat F) * (∫ v, J v) - lenMod J F ≤ height F := by
  have := integral_mono_ae (hJ.const_mul (rk (sat F))) ((integrable_lenTo F hJ).add (integrable_locLen F))
    ((ae_rk_mul_le F).mono fun v h => h (J v))
  rw [integral_add' (integrable_lenTo F hJ) (integrable_locLen F), integral_const_mul, integral_locLen] at this
  rw [lenMod]; linarith

theorem GaussianFoundations.Places.ht_add_le_height (F : L.Sheaf ι) : ht (sat F) + rk (sat F) * (∫ v, J v) - lenMod J F ≤ height F := by
  linarith [add_le_height hJ F, ht_sat_le_hiddenDegree F]

end
end
end

-- Places/WordSheaves.lean
section
noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf Finset
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {I I' : ℕ → L.Sheaf Unit} {m n k : ℕ} {S : Set Site} {F : L.Sheaf ι}

@[simp] theorem words_zero (I : ℕ → L.Sheaf Unit) (m) : words I m 0 = ⊤ := by cases m <;> rfl
@[simp] theorem words_nil (I : ℕ → L.Sheaf Unit) (k) : words I 0 (k + 1) = ⊥ := rfl
theorem words_succ (I : ℕ → L.Sheaf Unit) (m k) : words I (m + 1) (k + 1) = words I m (k + 1) ⊔ words I m k * I m := rfl

theorem words_rel (R : L.Sheaf Unit → L.Sheaf Unit → Prop) (top : R ⊤ ⊤) (bot : R ⊥ ⊥) (sup : ∀ {a b c d}, R a c → R b d → R (a ⊔ b) (c ⊔ d))
    (mul : ∀ {a b c d}, R a c → R b d → R (a * b) (c * d)) (h : ∀ i < m, R (I i) (I' i)) (k) : R (words I m k) (words I' m k) := by
  induction m generalizing k with
  | zero => cases k <;> simpa
  | succ m ih =>
    have ih := ih fun i l => h i (by omega)
    cases k
    exacts [top, sup (ih _) (mul (ih _) (h m (by omega)))]

theorem words_congr (h : ∀ i < m, I i = I' i) (k) : words I m k = words I' m k := words_rel Eq rfl rfl (congrArg₂ _) (congrArg₂ _) h k

@[simp] theorem move_words (g) (I : ℕ → L.Sheaf Unit) (m k) : move g (words I m k) = words (fun i => move g (I i)) m k :=
  words_rel (move g · = ·) (by simp) (by simp) (by simp +contextual) (by simp +contextual) (fun _ _ => rfl) k

theorem lies_words (h : ∀ i < m, Lies S (I i)) (k) : Lies S (words I m k) :=
  words_rel (I' := I) (fun a _ => Lies S a) (by simp) (by simp) (Lies S).sup Lies.mul h k

theorem apart_words (h : ∀ i < m, Sheaf.Apart (I i) F) (k) : Sheaf.Apart (words I m k) F :=
  words_rel (I' := I) (fun a _ => Sheaf.Apart a F) (by simp) (by simp) .sup_left .mul_left h k

theorem apart_sorted (h : ∀ i < m, Sheaf.Apart (I i) F) (k) : Sheaf.Apart (sorted I m k) F :=
  sorted_induction (Sheaf.Apart · F) (by simp) (by simp) .sup_left .inf_left h k

theorem words_eq_bot (I : ℕ → L.Sheaf Unit) (h : m < k) : words I m k = ⊥ := by
  induction m generalizing k with
  | zero => cases k <;> simp_all
  | succ m ih => obtain _ | k := k; omega; rw [words_succ, ih (by omega), ih (by omega)]; simp

theorem words_le_sorted (I : ℕ → L.Sheaf Unit) (m k) : words I m k ≤ sorted I m k := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih => cases k; simp; exact sup_le_sup (ih _) ((mul_le_inf ..).trans (inf_le_inf_right _ (ih _)))

theorem Separate.mono (h : Separate I m) (l : n ≤ m) : Separate I n :=
  h.imp fun _ h => ⟨fun i hi => h.1 i (by omega), fun j hj => h.2 j (by omega)⟩

theorem Separate.init (h : Separate I (m + 1)) : Separate I m := h.mono m.le_succ

theorem separate_iff : Separate I m ↔ ∀ j < m, ∀ i < j, Sheaf.Apart (I i) (I j) := by
  refine ⟨fun ⟨S, h, d⟩ j hj i hi => Lies.apart (h i (by omega)) (h j hj) (d j hj i hi), fun h => ?_⟩
  induction m with
  | zero => exact ⟨fun _ => ∅, by simp⟩
  | succ m ih =>
    obtain ⟨S, l, d⟩ := ih fun j hj => h j (by omega)
    choose! T hT hT' using h m (by omega)
    have k (n) (hn : n ≤ m) : Lies (⋂ i < n, (T i)ᶜ) (I m) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Set.biInter_lt_succ]; exact Lies.inter (ih (by omega)) (hT' n hn)
    refine ⟨fun i => if i < m then S i ∩ T i else ⋂ i < m, (T i)ᶜ, fun i hi => ?_, fun j hj i hi => ?_⟩ <;> dsimp only
    · split_ifs with c
      · exact Lies.inter (l i c) (hT i c)
      · obtain rfl : i = m := by omega
        exact k i le_rfl
    · rw [ite_eq_left (show i < m by omega)]
      split_ifs with c
      · exact (d j c i hi).mono Set.inter_subset_left Set.inter_subset_left
      · exact disjoint_compl_right.mono Set.inter_subset_right (Set.iInter₂_subset i (by omega))

theorem Separate.last (h : Separate I (m + 1)) : ∀ i < m, Sheaf.Apart (I i) (I m) := separate_iff.1 h m m.lt_succ_self

theorem exists_separate (I : L.Sheaf Unit) (F : L.Sheaf ι) (m) :
    ∃ g : ℕ → Equiv.Perm Site, Separate (fun i => move (g i) I) m ∧ ∀ i < m, Sheaf.Apart (move (g i) I) F := by
  induction m with
  | zero => exact ⟨1, by simp [separate_iff]⟩
  | succ m ih =>
    obtain ⟨g, s, a⟩ := ih
    obtain ⟨S, c, l⟩ := exists_lies_family fun i => move (g i) I
    obtain ⟨S', c', l'⟩ := exists_lies F
    obtain ⟨T, d, k⟩ := exists_lies I
    obtain ⟨h, -, e⟩ := Lies.exists_move (F := (⊤ : L.Sheaf Unit)) (S := ∅) (by simp) (c.union c') (by simp) d
    refine ⟨fun i => if i < m then g i else h, separate_iff.2 fun j hj i hi => ?_, fun i _ => ?_⟩ <;> dsimp only
    · rw [ite_eq_left (show i < m by omega)]
      split_ifs with c
      exacts [separate_iff.1 s j c i hi, Lies.apart (Lies.inl (l i)) (Lies.image k h) e]
    · split_ifs with c
      exacts [a i c, (Lies.apart (Lies.inr l') (Lies.image k h) e).symm]

theorem sat_sorted (I : ℕ → L.Sheaf ι) (m k) : sat (sorted I m k) = sorted (fun i => sat (I i)) m k :=
  map_sorted (fun F : L.Sheaf ι => sat F) (by simp) (by simp) (by simp) (by simp) I m k

theorem sat_words (h : Separate I m) (k) : sat (words I m k) = sat (sorted I m k) := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih => cases k <;> simp [words_succ, sorted_succ, sat_mul (apart_words h.last _), ih h.init]

theorem words_eq_sup (h : Separate I m) (k) : words I m k = ((range m).powersetCard k).sup fun t => ∏ i ∈ t, I i := by
  induction m generalizing k with
  | zero => cases k; simp [one_def]; rfl
  | succ m ih =>
    obtain _ | k := k
    · simp [one_def]
    rw [words_succ, ih h.init, ih h.init, range_add_one, powersetCard_succ_insert (by simp), sup_union, sup_image, Sheaf.mul_def, finsetSup_smul]
    · congr 1; refine sup_congr rfl fun t ht => ?_
      rw [Function.comp_apply, prod_insert fun h => by simpa using (mem_powersetCard.1 ht).1 h, mul_comm, Sheaf.mul_def]
    · exact fun t ht => .prod_left fun i hi => h.last i (mem_range.1 ((mem_powersetCard.1 ht).1 hi))

theorem prod_le_words (h : Separate I m) {t : Finset ℕ} (ht : t ⊆ range m) (hk : k ≤ #t) : ∏ i ∈ t, I i ≤ words I m k := by
  obtain ⟨s, l, e⟩ := exists_subset_card_eq hk
  rw [words_eq_sup h]
  exact le_sup_of_le (mem_powersetCard.2 ⟨l.trans ht, e⟩) (prod_anti l)

theorem words_antitone (h : Separate I m) : Antitone (words I m) := fun j k l => by
  rw [words_eq_sup h]
  exact Finset.sup_le fun t ht => prod_le_words h (mem_powersetCard.1 ht).1 (l.trans (mem_powersetCard.1 ht).2.ge)

variable {e : Fin m → ℝ≥0∞} {a : ℝ≥0∞}

theorem le_wordOrder_iff : a ≤ wordOrder k e ↔ ∀ t : Finset (Fin m), #t = k → a ≤ ∑ i ∈ t, e i := by simp [wordOrder]

theorem wordOrder_le {t : Finset (Fin m)} (h : k ≤ #t) : wordOrder k e ≤ ∑ i ∈ t, e i := by
  obtain ⟨s, l, c⟩ := exists_subset_card_eq h
  exact (le_wordOrder_iff.1 le_rfl s c).trans (sum_le_sum_of_subset l)

@[simp] theorem wordOrder_zero (e : Fin m → ℝ≥0∞) : wordOrder 0 e = 0 := by simp [wordOrder]
theorem wordOrder_eq_top (h : m < k) : wordOrder k e = ∞ := by rw [wordOrder, powersetCard_eq_empty.2 (by simpa), inf_empty]

theorem wordOrder_succ (k) (e : Fin (m + 1) → ℝ≥0∞) :
    wordOrder (k + 1) e = min (wordOrder (k + 1) (Fin.init e)) (wordOrder k (Fin.init e) + e (.last m)) := by
  rw [wordOrder, Fin.univ_castSuccEmb, cons_eq_insert, powersetCard_succ_insert (by simp), inf_union, inf_image, powersetCard_map,
    powersetCard_map, inf_map, inf_map, wordOrder, wordOrder,
    apply_inf_eq_inf_comp_of_linearOrder (· + e (.last m)) (fun _ _ h => add_le_add_left h _) (by simp)]
  congr 1 <;> refine inf_congr rfl fun t _ => ?_
  · exact sum_map ..
  · show ∑ i ∈ insert _ (t.map _), e i = _
    rw [sum_insert (by simp), sum_map, add_comm]; rfl

theorem continuous_wordOrder (k) : Continuous (wordOrder (m := m) k) := Continuous.finset_inf_apply fun _ _ => by fun_prop
theorem measurable_wordOrder (k) : Measurable (wordOrder (m := m) k) := (continuous_wordOrder k).measurable

end GaussianFoundations.Places
end
end

-- Places/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} {I I' : L.Sheaf Unit} {X : L.Sub ι}
  {Y : L.Sub κ} {Q : L.Sub Unit}

@[simp] theorem sheafCorank_move (g) (F : L.Sheaf ι) : sheafCorank (move g F) = sheafCorank F := by simp [sheafCorank]
@[simp] theorem cork_pow_eq_card_mul (I : L.Sheaf Unit) : sheafCorank (I.pow ι) = Nat.card ι * sheafCorank I := by simp [sheafCorank]; ring

theorem sheafCorank_sup_pow (h : Sheaf.Apart I F) : sheafCorank (F ⊔ I.pow ι) = sheafCorank F * sheafCorank I := by
  simp [sheafCorank, rk_sup_pow h.symm.indep]; ring

theorem cork_sup_add_cork_inf (F G : L.Sheaf ι) : sheafCorank (F ⊔ G) + sheafCorank (F ⊓ G) = sheafCorank F + sheafCorank G := by
  simp only [sheafCorank, Hom.map_sup, Hom.map_inf]; linarith [rk_sup_add_inf (sat F) (sat G)]

section
variable [Smith L]

@[simp] theorem locLen_move (g) (F : L.Sheaf ι) : locLen (move g F) = locLen F := by ext; simp [locLen]
@[simp] theorem hiddenDegree_move (g) (F : L.Sheaf ι) : hid (move g F) = hid F := by simp [hid]

theorem law_sheaf (h : Bdl X) (v : L.Place) :
    law (sheaf X) v = (rk X).toNNReal • .dirac 0 + (Nat.card ι - rk X).toNNReal • .dirac ∞ := by
  refine ext_of_real_Ioi ((measureReal_eq_measureReal_iff).1 ?_) fun a _ => (tail_sheaf X v a).trans ?_ <;>
    simp [measureReal_add_apply, rk_le_card X, sheafCorank_sheaf h] <;> simp [Measure.real]

theorem ae_law_finite (F : L.Sheaf ι) : ∀ᵐ v : L.Place,
    law F v {∞}ᶜ = .ofReal (rk (sat F)) ∧ ∫⁻ e in {∞}ᶜ, e ∂law F v = .ofReal (locLen F v) := by
  filter_upwards [ae_tendsto_tail F, ae_integrableOn_tail F] with v t i
  have c : (law F v).real {∞} = sheafCorank F := by
    have := (ENNReal.tendsto_toReal (measure_ne_top (law F v) _)).comp (tendsto_measure_iInter_atTop (s := fun a : ℝ => Ioi (ENNReal.ofReal a))
      (fun _ => nullMeasurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi (by gcongr)) ⟨0, by simp⟩)
    rw [← tendsto_nhds_unique this t, Measure.real]; congr; ext e
    exact ⟨by simp +contextual, fun h => by_contra fun n : e ≠ ∞ => by simpa [n] using mem_iInter.1 h e.toReal⟩
  refine ⟨by rw [← ofReal_measureReal, measureReal_compl (by simp), c]; simp [sheafCorank], ?_⟩
  have l := lintegral_eq_lintegral_meas_lt ((law F v).restrict {∞}ᶜ) (f := ENNReal.toReal) (.of_forall (by simp)) (by fun_prop)
  rw [locLen, ofReal_integral_eq_lintegral_ofReal i (.of_forall fun a => sub_nonneg.2 (corank_le_tail F v a))]
  refine ((setLIntegral_congr_fun (s := {∞}ᶜ) (by simp) fun e h => (ENNReal.ofReal_toReal h).symm).trans l).trans
    (setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_)
  rw [← c, tail, ← measureReal_sdiff (by simp) (by simp), ofReal_measureReal, Measure.restrict_apply' (by simp)]
  congr 1; ext e; exact and_congr_left fun h => (ENNReal.ofReal_lt_iff_lt_toReal ha.le h).symm

theorem hiddenDegree_sup_add_inf {G : L.Sheaf ι} (h : ∀ v a, tail (F ⊔ G) v a + tail (F ⊓ G) v a = tail F v a + tail G v a) :
    hid (F ⊔ G) + hid (F ⊓ G) = hid F + hid G := by
  have : ∫ v, (locLen (F ⊔ G) v + locLen (F ⊓ G) v) = ∫ v, (locLen F v + locLen G v) := integral_congr_ae <| by
    filter_upwards [ae_integrableOn_tail (F ⊔ G), ae_integrableOn_tail (F ⊓ G), ae_integrableOn_tail F, ae_integrableOn_tail G] with v a b c d
    simp only [locLen, ← integral_add a b, ← integral_add c d]
    congr; ext x; linarith [h v x, cork_sup_add_cork_inf F G]
  simp only [integral_add, integrable_locLen, integral_locLen] at this
  linarith [height_sup_add_inf F G]

theorem product_of_law (h : Sheaf.Apart F G) (l : ∀ v : L.Place, law (Sheaves.product F G) v = law F v ∗ law G v) :
    hid (Sheaves.product F G) = rk (sat G) * hid F + rk (sat F) * hid G := by
  have : ∫ v, locLen (Sheaves.product F G) v = ∫ v, (locLen F v * rk (sat G) + rk (sat F) * locLen G v) := integral_congr_ae <| by
    filter_upwards [ae_law_finite (Sheaves.product F G), ae_law_finite F, ae_law_finite G] with v a b c
    have m : MeasurableSet ({∞}ᶜ : Set ℝ≥0∞) := by simp
    have e (x y : ℝ≥0∞) : indicator {∞}ᶜ (fun e => e) (x + y) = indicator {∞}ᶜ (fun x => indicator {∞}ᶜ (x + ·) y) x := by
      by_cases x = ∞ <;> by_cases y = ∞ <;> simp [*]
    have e' (x : ℝ≥0∞) : ∫⁻ y, indicator {∞}ᶜ (fun x => indicator {∞}ᶜ (x + ·) y) x ∂law G v =
        indicator {∞}ᶜ (fun x => x * .ofReal (rk (sat G)) + .ofReal (locLen G v)) x := by
      by_cases hx : x = ∞ <;> simp [hx]
      rw [lintegral_add_left measurable_const]; simp [c]
    rw [← ENNReal.ofReal_eq_ofReal_iff (by simp) (by have := locLen_nonneg F v; have := locLen_nonneg G v; simp [add_nonneg, mul_nonneg]), ← a.2, l,
      ← lintegral_indicator m, Measure.lintegral_conv (measurable_id'.indicator m)]
    simp only [e, e']
    rw [lintegral_indicator m, lintegral_add_right _ measurable_const, lintegral_mul_const _ measurable_id']
    simp [b, ENNReal.ofReal_add, mul_nonneg, ENNReal.ofReal_mul, mul_comm]
  rw [integral_add ((integrable_locLen F).mul_const _) ((integrable_locLen G).const_mul _), integral_mul_const, integral_const_mul] at this
  simp only [integral_locLen, height_product h] at this
  linarith

end

variable [Places L]

theorem law_smul (h : Sheaf.Apart I F) (v : L.Place) : law (I • F) v = law I v ∗ law F v := by rw [smul_def, law_reindex, law_product h]
theorem law_mul (h : Sheaf.Apart I I') (v : L.Place) : law (I * I') v = law I v ∗ law I' v := law_smul h v

theorem tail_sup_pow (h : Sheaf.Apart I F) (v a) : tail (F ⊔ I.pow ι) v a = tail F v a * tail I v a := by
  obtain ⟨S, h, k⟩ := h
  simpa using tail_sup_inf h k (Class.top _) le_top v a

theorem tail_inf_pow (h : Sheaf.Apart I F) (v a) : tail (F ⊓ I.pow ι) v a = tail F v a + (Nat.card ι - tail F v a) * tail I v a := by
  obtain ⟨S, h, k⟩ := h
  simpa using tail_sup_inf h (Class.bot _) k bot_le v a

@[simp] theorem tail_pow (I : L.Sheaf Unit) (v a) : tail (I.pow ι) v a = Nat.card ι * tail I v a := by
  simpa using tail_sup_pow (F := (⊥ : L.Sheaf ι)) (I := I) (by simp) v a

theorem tail_sup (h : Sheaf.Apart I I') (v a) : tail (I ⊔ I') v a = tail I v a * tail I' v a := by
  simpa [pow_unit] using tail_sup_pow h.symm v a

theorem tail_inf (h : Sheaf.Apart I I') (v a) : tail (I ⊓ I') v a = 1 - (1 - tail I v a) * (1 - tail I' v a) := by
  have := tail_inf_pow h.symm v a
  simp [pow_unit] at this; linarith

theorem hiddenDegree_product (h : Sheaf.Apart F G) : hid (Sheaves.product F G) = rk (sat G) * hid F + rk (sat F) * hid G := product_of_law h (law_product h)
theorem hiddenDegree_smul (h : Sheaf.Apart I F) : hid (I • F) = rk (sat F) * hid I + rk (sat I) * hid F := by rw [smul_def, hiddenDegree_reindex, hiddenDegree_product h]
theorem hiddenDegree_mul (h : Sheaf.Apart I I') : hid (I * I') = rk (sat I') * hid I + rk (sat I) * hid I' := hiddenDegree_smul h
@[simp] theorem hiddenDegree_pow (I : L.Sheaf Unit) : hid (I.pow ι) = Nat.card ι * hid I := by simpa using hiddenDegree_smul (I := I) (F := (⊤ : L.Sheaf ι)) (by simp)

theorem hiddenDegree_inf_pow (h : Sheaf.Apart I F) : hid (F ⊓ I.pow ι) = rk (sat F) * hid I + rk (sat I) * hid F := by
  have := hiddenDegree_sup_add_inf (F := F) (G := I.pow ι) fun v a => by rw [tail_sup_pow h, tail_inf_pow h, tail_pow]; ring
  simp [hiddenLength_sup_pow h, sheafCorank] at this; linarith

theorem hiddenPart_sup (h : Sheaf.Apart I I') : hid (I ⊔ I') = sheafCorank I' * hid I + sheafCorank I * hid I' := by simpa [pow_unit] using hiddenLength_sup_pow h.symm

theorem hiddenDegree_inf (h : Sheaf.Apart I I') : hid (I ⊓ I') = rk (sat I') * hid I + rk (sat I) * hid I' := by
  simpa [pow_unit, add_comm] using hiddenDegree_inf_pow h.symm

theorem tail_sheaf_product (hX : Bdl X) (h : Sheaf.Apart (sheaf X) G) (v a) :
    Nat.card (ι × κ) - tail (Sheaves.product (sheaf X) G) v a = rk X * (Nat.card κ - tail G v a) := by
  rw [tail, law_product h, law_sheaf hX, Measure.add_conv, ENNReal.smul_def, ENNReal.smul_def, Measure.conv_smul_left, Measure.conv_smul_left,
    Measure.dirac_zero_conv, Measure.dirac_conv, ← ENNReal.smul_def, ← ENNReal.smul_def, measureReal_add_apply]
  simp [rk_le_card X]; simp [tail, Measure.real]; ring

theorem tail_sheaf_smul (hQ : Bdl Q) (h : Sheaf.Apart (sheaf Q) F) (v a) : Nat.card ι - tail (sheaf Q • F) v a = rk Q * (Nat.card ι - tail F v a) := by
  simpa [smul_def] using tail_sheaf_product hQ h v a

theorem lenTo_sheaf_product (hX : Bdl X) (h : Sheaf.Apart (sheaf X) G) (v a) : lenTo (Sheaves.product (sheaf X) G) v a = rk X * lenTo G v a := by
  simp only [lenTo, tail_sheaf_product hX h, integral_const_mul]

theorem lenMod_sheaf_product (hX : Bdl X) (h : Sheaf.Apart (sheaf X) G) (J) : lenMod J (Sheaves.product (sheaf X) G) = rk X * lenMod J G := by
  simp only [lenMod, lenTo_sheaf_product hX h, integral_const_mul]

theorem lenMod_product_sheaf (hY : Bdl Y) (h : Sheaf.Apart F (sheaf Y)) (J) : lenMod J (Sheaves.product F (sheaf Y)) = rk Y * lenMod J F := by
  rw [product_comm, lenMod_reindex, lenMod_sheaf_product hY h.symm]

theorem lenMod_sheaf_smul (hQ : Bdl Q) (h : Sheaf.Apart (sheaf Q) F) (J) : lenMod J (sheaf Q • F) = rk Q * lenMod J F := by
  rw [smul_def, lenMod_reindex, lenMod_sheaf_product hQ h]

@[simp] theorem lenMod_left (J) (F : L.Sheaf ι) : lenMod J (F.left κ) = Nat.card κ * lenMod J F := by
  simpa using lenMod_product_sheaf (F := F) (Y := (⊤ : L.Sub κ)) (by simp) (by simp) J

@[simp] theorem lenMod_right (J) (F : L.Sheaf ι) : lenMod J (F.right κ) = Nat.card κ * lenMod J F := by
  simpa using lenMod_sheaf_product (G := F) (X := (⊤ : L.Sub κ)) (by simp) (by simp) J

end GaussianFoundations.Places
end
end

-- Places/Values.lean
section
noncomputable section
namespace GaussianFoundations.Places
end GaussianFoundations.Places
section
open GaussianFoundations GaussianFoundations.Places
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {F G : L.Sheaf ι} {X X' : L.Sub ι} {Y : L.Sub κ}
  {Q : L.Sub Unit} {S : Set Site} (v : L.Place) (f : Mat ι κ) {V : L.Div}

theorem GaussianFoundations.Places.on_val (h : On S X) : On S (val v X) := h.imp fun _ h => ⟨h.1, h.2.1, fun g hg => by rw [← val_perm, h.2.2 g hg]⟩
theorem GaussianFoundations.Places.on_image (h : Lies S F) : On S (image v F) := h.imp fun _ h => ⟨h.1, h.2.1, fun g hg => by rw [← image_move, h.2.2 g hg]⟩
theorem GaussianFoundations.Places.indep_val (h : Indep X Y) : Indep (val v X) (val v Y) := h.imp fun _ h => ⟨on_val v h.1, on_val v h.2⟩
theorem GaussianFoundations.Places.indep_image {G : L.Sheaf κ} (h : Sheaf.Apart F G) : Indep (image v F) (image v G) := h.imp fun _ h => ⟨on_image v h.1, on_image v h.2⟩
theorem GaussianFoundations.Places.dist_val_perm (g) (X X' : L.Sub ι) : dist (val v (perm g X)) (val v (perm g X')) = dist (val v X) (val v X') := by simp [val_perm]

@[simp] theorem GaussianFoundations.Places.image_sup (F G : L.Sheaf ι) : image v (F ⊔ G) = image v F ⊔ image v G := by simp [Lin.Sub.sup_eq_map]
theorem GaussianFoundations.Places.image_le_val (F : L.Sheaf ι) : image v F ≤ val v (sat F) := by simpa using (image v).mono (le_sheaf_sat F)

theorem GaussianFoundations.Places.image_smul {I : L.Sheaf Unit} (h : Sheaf.Apart I F) : image v (I • F) = image v F ⊓ (image v I).pow ι := by
  rw [smul_def, Lax.map_reindex, image_product v h]; apply GaussianFoundations.Lin.Sub.ext; intro; simp [and_comm]

theorem GaussianFoundations.Places.image_mul {I I' : L.Sheaf Unit} (h : Sheaf.Apart I I') : image v (I * I') = image v I ⊓ image v I' := by
  rw [mul_def, image_smul v h, pow_unit, inf_comm]

theorem GaussianFoundations.Places.image_words {I : ℕ → L.Sheaf Unit} {m} (h : Separate I m) (k) : image v (words I m k) = sorted (fun i => image v (I i)) m k := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih => cases k <;> simp [words_succ, sorted_succ, image_mul v (apart_words h.last _), ih h.init]

theorem GaussianFoundations.Places.val_tens (h : Indep X Y) : val v (X.tens Y) = (val v X).tens (val v Y) :=
  eq_of_le_of_rk_le (by simpa [tens] using (val v).inf_le (X.left κ) (Y.right ι)) (by simp [rk_tens h, rk_tens (indep_val v h)])

theorem GaussianFoundations.Places.val_inf_pow (h : Indep X Q) : val v (X ⊓ Q.pow ι) = val v X ⊓ (val v Q).pow ι :=
  eq_of_le_of_rk_le (by simpa using (val v).inf_le X (Q.pow ι)) (by simp [rk_inf_pow h, rk_inf_pow (indep_val v h)])

theorem GaussianFoundations.Places.val_sup_iff : val v (X ⊔ X') = val v X ⊔ val v X' ↔ val v (X ⊓ X') = val v X ⊓ val v X' := by
  have := rk_sup_add_inf (val v X) (val v X')
  have := rk_sup_add_inf X X'
  refine ⟨fun h => eq_of_le_of_rk_le ((val v).inf_le ..) ?_, fun h => (eq_of_le_of_rk_le ((val v).sup_le ..) ?_).symm⟩ <;>
    simp only [← h, Spec.rk_eq] at * <;> linarith

theorem GaussianFoundations.Places.val_sup_pow (h : Indep X Q) : val v (X ⊔ Q.pow ι) = val v X ⊔ (val v Q).pow ι := by
  rw [(val_sup_iff v).2 (by simpa using val_inf_pow v h), Lax.map_pow]

theorem GaussianFoundations.Places.val_left_sup_right (h : Indep X Y) : val v (X.left κ ⊔ Y.right ι) = (val v X).left κ ⊔ (val v Y).right ι := by
  rw [(val_sup_iff v).2 (by simpa [tens] using val_tens v h)]; simp

theorem GaussianFoundations.Places.val_map (h : Neutral X) : val v (X.map f) = (val v X).map f := by
  rw [← image_sheaf v (Bdl.map h.1), sheaf_map f h, image_map, image_sheaf v h.1]

theorem GaussianFoundations.Places.val_sup (h : Neutral X) (h' : Neutral X') : val v (X ⊔ X') = val v X ⊔ val v X' := by
  simp [Lin.Sub.sup_eq_map, val_map v _ (Neutral.prod h h')]

theorem GaussianFoundations.Places.val_inf (h : Neutral X) (h' : Neutral X') : val v (X ⊓ X') = val v X ⊓ val v X' := (val_sup_iff v).1 (val_sup v h h')

theorem GaussianFoundations.Places.val_comap (h : Neutral Y) : val v (Y.comap f) = (val v Y).comap f := by
  refine eq_of_le_of_rk_le ((val v).comap_le ..) ?_
  rw [Spec.rk_eq, rk_comap, rk_comap, ← (val v).map_top, ← val_map v f Neutral.top, exc, exc, ← val_sup v (Neutral.map Neutral.top) h]; simp

theorem GaussianFoundations.Places.share_nonneg (F : L.Sheaf ι) (v) : 0 ≤ share F v := sub_nonneg.2 (rk_le_card _)
theorem GaussianFoundations.Places.share_le_card (F : L.Sheaf ι) (v) : share F v ≤ Nat.card ι := by simp [share]
theorem GaussianFoundations.Places.share_anti (h : F ≤ G) (v) : share G v ≤ share F v := sub_le_sub_left (rk_mono ((image v).mono h)) _
@[simp] theorem GaussianFoundations.Places.share_move (g) (F : L.Sheaf ι) : share (move g F) = share F := by ext; simp [share, image_move]
theorem GaussianFoundations.Places.cork_le_share_apply (F : L.Sheaf ι) (v) : sheafCorank F ≤ share F v := sub_le_sub_left (by simpa using rk_mono (image_le_val v F)) _
theorem GaussianFoundations.Places.share_map (h : Bdl X) : share ((sheaf X).map f) v = Nat.card κ - rk ((val v X).map f) := by simp [share, h]

theorem GaussianFoundations.Places.share_sup (h : Bdl X) (h' : Bdl X') : share (sheaf X ⊔ sheaf X') v = Nat.card ι - (rk X + rk X' + dist (val v X) (val v X')) / 2 := by
  simp [share, h, h', dist_eq_two_mul_excess, exc]; ring

theorem GaussianFoundations.Places.lowerSemicontinuous_tail (F : L.Sheaf ι) (a) : LowerSemicontinuous (tail F · a) := by
  intro v t h
  obtain ⟨b, hb, h⟩ := exists_lt_tail (F := F) (v := v) (t := t) (a := max a 0) (by simpa [tail] using h)
  obtain ⟨g, g0, g1, k⟩ := exists_continuous_zero_one_of_isClosed (isClosed_Iic (a := ENNReal.ofReal a)) (isClosed_Ici (a := .ofReal b))
    (Iic_disjoint_Ici.2 (ENNReal.ofReal_lt_ofReal_iff'.2 (max_lt_iff.1 hb)).not_ge)
  have i (w : L.Place) : Integrable g (law F w) := g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have l : tail F v b ≤ ∫ e, g e ∂law F v := by
    rw [tail, ← integral_indicator_one measurableSet_Ioi]
    exact integral_mono ((integrable_const _).indicator measurableSet_Ioi) (i v)
      (indicator_le' (fun e he => (g1 (mem_Ici.2 he.le)).ge) fun e _ => (k e).1)
  filter_upwards [((continuous_law F g.continuous).tendsto v).eventually_const_lt (h.trans_le l)] with w hw
  refine hw.trans_le ?_
  rw [tail, ← integral_indicator_one measurableSet_Ioi]
  exact integral_mono (i w) ((integrable_const _).indicator measurableSet_Ioi)
    (le_indicator (fun e _ => (k e).2) fun e he => (g0 (mem_Iic.2 (not_lt.1 he))).le)

theorem GaussianFoundations.Places.tail_le_share (F : L.Sheaf ι) (v a) : tail F v a ≤ share F v := by
  have o := ((lowerSemicontinuous_tail F 0).add (continuous_share F).neg.lowerSemicontinuous).isOpen_preimage 0
  have e := o.eq_empty_of_measure_zero (μ := volume) (measure_eq_zero_iff_ae_notMem.2 ((ae_tail_zero F).mono fun v h => by simp [h]))
  exact le_trans (show _ ≤ tail F v 0 from measureReal_mono (Ioi_subset_Ioi (by simp))) (by simpa using eq_empty_iff_forall_notMem.1 e v)

theorem GaussianFoundations.Places.continuous_of_continuous_on_subbundles {u : L.Sub ι → L.Place → ℝ} (l : ∀ X X' v, |u X v - u X' v| ≤ dist X X') (h : ∀ X, Bdl X → Continuous (u X)) (X) :
    Continuous (u X) := continuous_of_uniform_approx_of_continuous fun s hs => by
  obtain ⟨ε, p, k⟩ := Metric.mem_uniformity_dist.1 hs
  obtain ⟨X', b, d⟩ := Degrees.dense.exists_dist_lt X p
  exact ⟨u X', h X' b, fun v => k ((l X X' v).trans_lt d)⟩

theorem GaussianFoundations.Places.continuous_rk_val_map (X : L.Sub ι) : Continuous fun v : L.Place => rk ((val v X).map f) :=
  continuous_of_continuous_on_subbundles (u := fun X v => rk ((val v X).map f))
    (fun X X' v => (abs_rk_sub_le ..).trans ((dist_map_le ..).trans ((val v).dist_le ..)))
    (fun X h => ((continuous_const (y := (Nat.card κ : ℝ))).sub (continuous_share ((sheaf X).map f))).congr fun v => by simp [share_map v f h]) X

theorem GaussianFoundations.Places.continuous_exc_val_val (X X' : L.Sub ι) : Continuous fun v : L.Place => exc (val v X) (val v X') :=
  ((continuous_rk_val_map (.fst + .snd) (X.prod X')).sub (continuous_const (y := rk X'))).congr fun v => by simp [exc, Lin.Sub.sup_eq_map]

theorem GaussianFoundations.Places.continuous_dist_val (X X' : L.Sub ι) : Continuous fun v : L.Place => dist (val v X) (val v X') :=
  (continuous_exc_val_val X X').add (continuous_exc_val_val X' X)

def GaussianFoundations.Places.tailOf (X : L.Sub ι) (v : L.Place) (a : ℝ) : ℝ := ⨅ B : {B : L.Sub ι // Bdl B}, tail ((sheaf B.1).map f) v a + exc B.1 X

instance : Nonempty {B : L.Sub ι // Bdl B} := ⟨⟨⊤, Bdl.top⟩⟩

theorem GaussianFoundations.Places.tailOf_le_tail (h : Bdl X') (X v a) : tailOf f X v a ≤ tail ((sheaf X').map f) v a + exc X' X :=
  ciInf_le_of_le ⟨0, forall_mem_range.2 fun _ => add_nonneg (by simp) (by simp)⟩ ⟨X', h⟩ le_rfl

theorem GaussianFoundations.Places.tailOf_eq (h : Bdl X) : tailOf f X = tail ((sheaf X).map f) := by
  ext v a; exact le_antisymm (by simpa using tailOf_le_tail f h X v a) (le_ciInf fun B => tail_map_le f h B.2 v a)

theorem GaussianFoundations.Places.tailOf_le (X X' : L.Sub ι) (v a) : tailOf f X v a ≤ tailOf f X' v a + exc X' X :=
  sub_le_iff_le_add.1 (le_ciInf fun B => by linarith [tailOf_le_tail f B.2 X v a, excess_triangle₄ B.1 X' X])

theorem GaussianFoundations.Places.abs_tailOf_sub_le (X X' : L.Sub ι) (v a) : |tailOf f X v a - tailOf f X' v a| ≤ dist X X' := by
  rw [abs_le, dist_eq_excess_add_excess]; constructor <;> linarith [tailOf_le f X X' v a, tailOf_le f X' X v a, exc_nonneg X X', exc_nonneg X' X]

theorem GaussianFoundations.Places.continuous_tailOf (v a) : Continuous fun X : L.Sub ι => tailOf f X v a :=
  (LipschitzWith.mk_one fun X X' => abs_tailOf_sub_le f X X' v a).continuous

omit [Sheaves L] [Places L] in
theorem GaussianFoundations.Places.exists_subbundle_seq_tendsto (X : L.Sub ι) : ∃ B : ℕ → L.Sub ι, (∀ n, Bdl (B n)) ∧ Tendsto B atTop (𝓝 X) :=
  mem_closure_iff_seq_limit.1 (Degrees.dense X)

theorem Measurable.tailOf {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v)
    (ha : Measurable a) : Measurable fun x => tailOf f X (v x) (a x) := by
  obtain ⟨B, b, t⟩ := exists_subbundle_seq_tendsto X
  exact measurable_of_tendsto_metrizable (f := fun n x => Places.tailOf f (B n) (v x) (a x)) (fun n => by simp only [tailOf_eq f (b n)]; exact Measurable.tail hv ha)
    (tendsto_pi_nhds.2 fun x => ((continuous_tailOf f _ _).tendsto X).comp t)

theorem GaussianFoundations.Places.antitone_tailOf (X : L.Sub ι) (v) : Antitone (tailOf f X v) := fun a b h =>
  Degrees.dense.induction (P := fun X => tailOf f X v b ≤ tailOf f X v a) (fun X b => by rw [tailOf_eq f b]; exact antitone_tail _ v h)
    (isClosed_le (continuous_tailOf f v b) (continuous_tailOf f v a)) X

theorem GaussianFoundations.Places.le_tailOf (X : L.Sub ι) (v a) : Nat.card κ - rk (X.map f) ≤ tailOf f X v a :=
  Degrees.dense.induction (P := fun X => Nat.card κ - rk (X.map f) ≤ tailOf f X v a)
    (fun X (b : Bdl X) => by simpa [tailOf_eq f b, sheafCorank, b] using corank_le_tail ((sheaf X).map f) v a) (isClosed_le (continuous_const.sub (continuous_rk.comp (Lin.Sub.continuous_map f))) (continuous_tailOf f v a)) X

theorem GaussianFoundations.Places.tailOf_le_val (X : L.Sub ι) (v a) : tailOf f X v a ≤ Nat.card κ - rk ((val v X).map f) :=
  Degrees.dense.induction (P := fun X => tailOf f X v a ≤ Nat.card κ - rk ((val v X).map f))
    (fun X b => by rw [tailOf_eq f b, ← share_map v f b]; exact tail_le_share ..) (isClosed_le (continuous_tailOf f v a) (continuous_const.sub (continuous_rk.comp ((Lin.Sub.continuous_map f).comp (val v).continuous)))) X

theorem GaussianFoundations.Places.tailOf_nonneg (X : L.Sub ι) (v a) : 0 ≤ tailOf f X v a := (sub_nonneg.2 (rk_le_card _)).trans (le_tailOf f X v a)
theorem GaussianFoundations.Places.tailOf_le_card (X : L.Sub ι) (v a) : tailOf f X v a ≤ Nat.card κ := (tailOf_le_val f X v a).trans (by simp)

theorem GaussianFoundations.Places.ae_tailOf_zero (X : L.Sub ι) : ∀ᵐ v : L.Place, tailOf f X v 0 = Nat.card κ - rk ((val v X).map f) := by
  obtain ⟨B, b, t⟩ := exists_subbundle_seq_tendsto X
  filter_upwards [ae_all_iff.2 fun n => ae_tail_zero ((sheaf (B n)).map f)] with v h
  exact (isClosed_eq (f := (tailOf f · v 0)) (g := fun X => Nat.card κ - rk ((val v X).map f)) (continuous_tailOf f v 0) (continuous_const.sub (continuous_rk.comp ((Lin.Sub.continuous_map f).comp (val v).continuous)))).mem_of_tendsto t
    (.of_forall fun n => by simp [tailOf_eq f (b n), h, share_map v f (b n)])

theorem GaussianFoundations.Places.continuousWithinAt_tailOf (X : L.Sub ι) (v a) : ContinuousWithinAt (tailOf f X v) (Ici a) a :=
  continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt self_mem_Ici fun s hs => by
    obtain ⟨ε, p, k⟩ := Metric.mem_uniformity_dist.1 hs
    obtain ⟨X', b, d⟩ := Degrees.dense.exists_dist_lt X p
    exact ⟨_, univ_mem, tailOf f X' v, tailOf_eq f b ▸ continuousWithinAt_tail _ v a, fun a _ => k ((abs_tailOf_sub_le f X X' v a).trans_lt d)⟩

omit [Sheaves L] [Places L] in
theorem GaussianFoundations.Places.smul_div_nonneg {t : ℝ} (p : 0 ≤ t) (h : 0 ≤ V) : 0 ≤ t • V := fun i => mul_nonneg p (h i)

theorem GaussianFoundations.Places.lenAt_eq_lenMod (h : 0 ≤ V) (b : Bdl X) : lenAt V f X = lenMod (order V) ((sheaf X).map f) := by
  rw [lenMod_order h, lenAt_eq_len h f b]

theorem GaussianFoundations.Places.abs_lenAt_sub_le (X X' : L.Sub ι) (h : 0 ≤ V) : |lenAt V f X - lenAt V f X'| ≤ ddeg V * dist X X' := by
  have (X X' : L.Sub ι) : lenAt V f X ≤ lenAt V f X' + dist X X' * ddeg V := by
    refine Degrees.dense.induction (fun X (b : Bdl X) => ?_) (isClosed_le (continuous_lenAt f V) (continuous_const.add ((continuous_id.dist continuous_const).mul continuous_const))) X
    refine Degrees.dense.induction (fun X' (b' : Bdl X') => ?_) (isClosed_le continuous_const ((continuous_lenAt f V).add ((continuous_const.dist continuous_id).mul continuous_const))) X'
    rw [lenAt_eq_lenMod f h b, lenAt_eq_lenMod f h b', ← integral_order h]
    refine (lenMod_map_sheaf_le (integrable_order V) (.of_forall (order_nonneg V)) f b b').trans ?_
    gcongr; exacts [integral_nonneg (order_nonneg V), excess_le_dist₂ ..]
  rw [abs_le]; constructor <;> linarith [this X X', dist_comm X X' ▸ this X' X]

theorem GaussianFoundations.Places.mul_distAt_eq (h : 0 ≤ V) (b : Bdl X) (b' : Bdl X') :
    ddeg V * distAt V X X' = 2 * lenMod (order V) (sheaf X ⊔ sheaf X') - ddeg V * (rk X + rk X') := by
  rw [mul_distAt _ _ h, lenAt_eq_lenMod _ h (Bdl.prod b b'), sheaf_prod b b', Lin.Sub.sup_eq_map]

theorem GaussianFoundations.Places.integrable_mul_rk {J : L.Place → ℝ} (h : Integrable J) (X : L.Sub ι) : Integrable fun v => J v * rk ((val v X).map f) :=
  h.mul_bdd (c := Nat.card κ) (continuous_rk_val_map f X).aestronglyMeasurable (.of_forall fun v => by simpa [abs_of_nonneg] using rk_le_card _)

theorem GaussianFoundations.Places.continuous_integral_rk {J : L.Place → ℝ} (h : Integrable J) : Continuous fun X : L.Sub ι => ∫ v, J v * rk ((val v X).map f) :=
  continuous_of_dominated (fun X => (integrable_mul_rk f h X).1) (fun X => .of_forall fun v => by
    rw [norm_mul]; gcongr; simpa [abs_of_nonneg] using rk_le_card _) (h.norm.mul_const (Nat.card κ)) (.of_forall fun v => continuous_const.mul (continuous_rk.comp ((Lin.Sub.continuous_map f).comp (val v).continuous)))

theorem GaussianFoundations.Places.integral_rk_le_lenAt (h : 0 ≤ V) (X : L.Sub ι) : ∫ v, order V v * rk ((val v X).map f) ≤ lenAt V f X := by
  refine Degrees.dense.induction (fun X (b : Bdl X) => ?_) (isClosed_le (continuous_integral_rk f (integrable_order V)) (continuous_lenAt f V)) X
  rw [lenAt_eq_lenMod f h b]
  refine integral_mono_ae (integrable_mul_rk f (integrable_order V) X) (integrable_lenTo _ (integrable_order V)) ?_
  filter_upwards [ae_tail_zero ((sheaf X).map f)] with v e
  simpa [e, share_map v f b] using le_lenTo ((sheaf X).map f) v (order_nonneg V v)

theorem GaussianFoundations.Places.tendsto_lenMod_div {J : L.Place → ℝ} (h : Integrable J) (h0 : 0 ≤ᵐ[volume] J) (F : L.Sheaf ι) :
    Tendsto (fun t : ℝ => lenMod (fun v => t * J v) F / t) (𝓝[>] 0) (𝓝 (∫ v, J v * rk (image v F))) := by
  simp only [lenMod, ← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun t => ((integrable_lenTo F (h.const_mul t)).div_const t).1)
    (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => h0.mono fun v (l : 0 ≤ J v) => ?_) (h.const_mul (rk (sat F))) ?_
  · rw [Real.norm_of_nonneg (div_nonneg (by simp) p.le), div_le_iff₀ p]; linarith [lenTo_le_rk F v (mul_nonneg p.le l)]
  filter_upwards [h0, ae_tail_zero F] with v (l : 0 ≤ J v) e
  have d := (hasDerivWithinAt_lenTo F v le_rfl).comp_of_eq 0 (hasDerivAt_mul_const (J v)).hasDerivWithinAt (s := Ioi 0)
    (fun t p => mul_nonneg p.le l) (by simp)
  simpa [slope_fun_def_field, e, share, mul_comm] using (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 d

theorem GaussianFoundations.Places.tendsto_lenAt_div (h : 0 ≤ V) (X : L.Sub ι) :
    Tendsto (fun t : ℝ => lenAt (t • V) f X / t) (𝓝[>] 0) (𝓝 (∫ v, order V v * rk ((val v X).map f))) := by
  obtain ⟨B, b, l⟩ := exists_subbundle_seq_tendsto X
  refine TendstoUniformlyOnFilter.tendsto_of_eventually_tendsto (F := fun n (t : ℝ) => lenAt (t • V) f (B n) / t) ?_ (.of_forall fun n => ?_)
    (((continuous_integral_rk f (integrable_order V)).tendsto X).comp l)
  · refine Metric.tendstoUniformlyOnFilter_iff.2 fun ε p => ?_
    filter_upwards [(((tendsto_iff_dist_tendsto_zero.1 l).const_mul (ddeg V)).eventually_lt_const (by simpa using p)).prod_mk
      self_mem_nhdsWithin] with ⟨n, t⟩ ⟨k, (q : 0 < t)⟩
    refine lt_of_le_of_lt ?_ k
    rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos q, div_le_iff₀' q]
    simpa [mul_assoc] using abs_lenAt_sub_le f (B n) X (smul_div_nonneg q.le h)
  · have := tendsto_lenMod_div (integrable_order V) (.of_forall (order_nonneg V)) ((sheaf (B n)).map f)
    simp only [image_map, image_sheaf _ (b n)] at this
    refine this.congr' (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => ?_)
    simp only [lenAt_eq_lenMod f (smul_div_nonneg p.le h) (b n), lenMod_congr (order_smul h p.le)]

theorem GaussianFoundations.Places.integral_dist_val (h : 0 ≤ V) (X X' : L.Sub ι) : ∫ v, order V v * dist (val v X) (val v X') =
    2 * (∫ v, order V v * rk ((val v (X.prod X')).map (.fst + .snd))) - ddeg V * (rk X + rk X') := by
  rw [← integral_order h, ← integral_const_mul, ← integral_mul_const,
    ← integral_sub ((integrable_mul_rk _ (integrable_order V) _).const_mul _) ((integrable_order V).mul_const _)]
  congr; ext v; simp [dist_eq_two_mul_excess, exc, Lin.Sub.sup_eq_map]; ring

theorem GaussianFoundations.Places.integral_dist_le (h : 0 ≤ V) (X X' : L.Sub ι) : ∫ v, order V v * dist (val v X) (val v X') ≤ ddeg V * distAt V X X' := by
  rw [integral_dist_val h, mul_distAt _ _ h]; gcongr; exact integral_rk_le_lenAt _ h _

theorem GaussianFoundations.Places.tendsto_distAt (h : 0 ≤ V) (X X' : L.Sub ι) :
    Tendsto (fun t : ℝ => ddeg V * distAt (t • V) X X') (𝓝[>] 0) (𝓝 (∫ v, order V v * dist (val v X) (val v X'))) := by
  rw [integral_dist_val h]
  refine (((tendsto_lenAt_div _ h _).const_mul 2).sub_const _).congr' (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => ?_)
  have := mul_distAt X X' (smul_div_nonneg p.le h)
  simp only [map_smul, smul_eq_mul] at this
  field_simp; linarith

end
end
end

-- Places/QuotientProducts.lean
section
noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ]

section
variable [Smith L] {F G F' G' : L.Sheaf ι}

def Pure (F G : L.Sheaf ι) : Prop := ∀ v a, tail (F ⊔ G) v a + tail (F ⊓ G) v a = tail F v a + tail G v a

theorem tail_add_eq_iff (v) : (∀ a, tail F v a + tail G v a = tail F' v a + tail G' v a) ↔
    ∀ a, lenTo F v a + lenTo G v a = lenTo F' v a + lenTo G' v a := by
  refine ⟨fun h a => ?_, fun h a => ?_⟩
  · simp only [lenTo, ← integral_add (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
    congr; ext b; linarith [h b]
  have d (F : L.Sheaf ι) := hasDerivWithinAt_lenTo F v (le_max_right a 0)
  have := (uniqueDiffWithinAt_Ici _).eq_deriv _ ((d F).add (d G)) (((d F').add (d G')).congr (fun a _ => h a) (h _))
  simp [tail] at this ⊢; linarith

theorem pure_iff : Pure F G ↔ ∀ v a, lenTo F v a + lenTo G v a ≤ lenTo (F ⊔ G) v a + lenTo (F ⊓ G) v a :=
  forall_congr' fun v => (tail_add_eq_iff v).trans (forall_congr' fun a => (lenTo_sup_add_inf F G v a).ge_iff_eq.symm)

theorem Pure.symm (h : Pure F G) : Pure G F := fun v a => by rw [sup_comm, inf_comm, h, add_comm]

theorem Pure.mono (h : Pure F G) (l : G' ≤ G) (e : F ⊓ G ≤ G') : Pure F G' := pure_iff.2 fun v a => by
  have := lenTo_sup_sub_le l F v a
  rw [sup_comm G, sup_comm G'] at this
  rw [show F ⊓ G' = F ⊓ G by order]; linarith [pure_iff.1 h v a]

theorem Pure.tail_sup (h : Pure F G) (l : G' ≤ G) (e : F ⊓ G ≤ G') (v a) : tail (F ⊔ G') v a = tail (F ⊔ G) v a + tail G' v a - tail G v a := by
  have := h.mono l e v a
  rw [show F ⊓ G' = F ⊓ G by order] at this; linarith [h v a]

theorem exists_isOpen_ae {s : Set L.Place} (m : MeasurableSet s) : ∃ U, IsOpen U ∧ ∀ᵐ v, v ∈ s ↔ v ∈ U := by
  obtain ⟨g, c, e⟩ := Orders.exists_continuous ((measurable_one (α := ℝ≥0∞)).indicator m)
  exact ⟨{v | g v ≠ 0}, isOpen_ne.preimage c, e.mono fun v h => by simp [← h]⟩

theorem ae_forall_of_isClosed {α : Sort*} {s : Set L.Place} {P : α → L.Place → Prop} (m : MeasurableSet s) (c : ∀ i, IsClosed {v | P i v})
    (h : ∀ i, ∀ᵐ v, v ∈ s → P i v) : ∀ᵐ v, v ∈ s → ∀ i, P i v := by
  obtain ⟨U, o, e⟩ := exists_isOpen_ae m
  filter_upwards [e] with v k hv i
  refine closure_minimal ?_ (c i) ((Measure.dense_of_ae (e.and (h i))).open_subset_closure_inter o (k.1 hv))
  exact fun _ h => h.2.2 (h.2.1.2 h.1)

theorem measure_inter_iUnion_null {α : Sort*} {s : Set L.Place} {U : α → Set L.Place} (m : MeasurableSet s) (o : ∀ i, IsOpen (U i))
    (h : ∀ i, volume (s ∩ U i) = 0) : volume (s ∩ ⋃ i, U i) = 0 := by
  simp only [measure_eq_zero_iff_ae_notMem, mem_inter_iff, not_and, mem_iUnion, not_exists] at h ⊢
  exact ae_forall_of_isClosed m (fun i => (o i).isClosed_compl) h

end

variable [Places L] {F : L.Sheaf ι} {G : L.Sheaf κ} {X : L.Sub ι} {Y : L.Sub κ}

@[simp] theorem tail_left (F : L.Sheaf ι) (v a) : tail (F.left κ) v a = Nat.card κ * tail F v a := by
  simpa [mul_comm] using tail_left_sup_right (F := F) (G := (⊥ : L.Sheaf κ)) (by simp) v a

@[simp] theorem tail_right (G : L.Sheaf κ) (v a) : tail (G.right ι) v a = Nat.card ι * tail G v a := by
  simpa using tail_left_sup_right (G := G) (F := (⊥ : L.Sheaf ι)) (by simp) v a

theorem pure_sheaf_left (b : Bdl X) (h : Sheaf.Apart (sheaf X) G) : Pure ((sheaf X).left κ) (G.right ι) := fun v a => by
  have := tail_sheaf_product b h v a
  simp [sheaf_product h, tens, tail_left_sup_right h, tail_sheaf, sheafCorank_sheaf b] at this ⊢; linarith

theorem pure_sheaf_right (b : Bdl Y) (h : Sheaf.Apart F (sheaf Y)) : Pure ((sheaf Y).right ι) (F.left κ) := .symm fun v a => by
  have := tail_sheaf_product b h.symm v a
  rw [product_comm, tail_reindex] at this
  simp [product_sheaf h, tens, tail_left_sup_right h, tail_sheaf, sheafCorank_sheaf b] at this ⊢; linarith

theorem tail_product_sup (h : Sheaf.Apart F G) (hX : Sheaf.Apart (sheaf X) G) (hY : Sheaf.Apart F (sheaf Y)) (bX : Bdl X) (bY : Bdl Y)
    (lX : sheaf X ≤ F) (lY : sheaf Y ≤ G) (v a) :
    tail (Sheaves.product F G ⊔ (sheaf X).left κ ⊔ (sheaf Y).right ι) v a = tail (Sheaves.product F G) v a - rk X * tail G v a - rk Y * tail F v a := by
  rw [sup_comm, (pure_sheaf_right bY hY).tail_sup (sup_le (product_le_left ..) (left_mono lX))
      (le_sup_of_le_left ((inf_comm ..).le.trans ((product_sheaf hY).ge.trans (product_mono_right h lY)))),
    sup_comm (Sheaves.product F G), (pure_sheaf_left bX hX).tail_sup (product_le_right ..) ((sheaf_product hX).ge.trans (product_mono_left h lX)),
    sup_comm, tail_left_sup_right hY, tail_left_sup_right hX]
  simp [tail_sheaf, sheafCorank_sheaf, bX, bY]; ring

end GaussianFoundations.Places
end
end

-- Places/Fibre/Defs.lean
section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf Filter

structure Thin (L : Lin) [World L] [Sheaves L] where
  r {ι : Type} [Finite ι] : L.Sheaf ι → ℝ
  Index : Type
  filter : Filter Index
  neBot : filter.NeBot
  lo : Index → L.Sheaf Unit
  hi : Index → L.Sheaf Unit
  lt (n) : lo n < hi n
  sat_le (n) : sat (hi n) ≤ sat (lo n)
  uniform {ι : Type} [Finite ι] (F : L.Sheaf ι) {ε : ℝ} : 0 < ε → ∀ᶠ n in filter, ∀ g (X Y : L.Sheaf Unit),
    lo n ≤ Y → Y ≤ X → X ≤ hi n → Sheaf.Apart X (move g F) → Sheaf.Apart Y (move g F) →
      |len (X • move g F) (Y.pow ι) - r F * len X Y| ≤ ε * len (hi n) (lo n)

end GaussianFoundations.Places
end

-- Places/Fibre/Values.lean
section
noncomputable section
namespace GaussianFoundations.Places.Thin
open Lin.Sub Sheaf Filter Topology Equiv
variable {L K : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

theorem map_comap_eq (f : Mat ι κ) (g : Mat ι μ) (A : K.Sub μ) :
    (A.comap g).map f = (((⊤ : K.Sub ι).prod A).map (.pair (f.comp .fst) (g.comp .fst - .snd))).comap .inl := by
  apply GaussianFoundations.Lin.Sub.ext; intro y
  refine ⟨fun ⟨x, h, e⟩ => ⟨Sum.elim x (g.app x), by simpa using h, by simp [← e]⟩, fun ⟨z, h, e⟩ => ⟨fun i => z (.inl i), ?_⟩⟩
  simp_all [Sum.elim_eq_iff, sub_eq_zero]

variable [World L] [Sheaves L] [Ranked K]

structure Values (L : Lin) [World L] [Sheaves L] (K : Lin) [Ranked K] where
  image : Lax (Core.lin L) K
  image_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (F : L.Sheaf ι) : image (F.map f) = (image F).map f
  image_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} : Sheaf.Apart F G → image (Sheaves.product F G) = (image F).tens (image G)
  rk_move {ι : Type} [Finite ι] (g) (F : L.Sheaf ι) : rk (image (move g F)) = rk (image F)
  rk_sheaf {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → rk (image (sheaf X)) = rk X
  rk_tens {ι ι' κ κ' : Type} [Finite ι] [Finite ι'] [Finite κ] [Finite κ'] {F : L.Sheaf (ι ⊕ ι')} {G : L.Sheaf (κ ⊕ κ')} : Sheaf.Apart F G →
    rk (((image F).comap .inl).tens ((image G).comap .inl)) = rk ((image F).comap .inl) * rk ((image G).comap .inl)

namespace Values
variable (V : Values L K) {P : Class (Core.lin L)} {X : K.Sub ι}

theorem exists_val [Complete K] : ∃ v : Spec L K, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → v X = V.image (sheaf X) := by
  have (ι : Type) [Finite ι] : ∃ v : L.Sub ι → K.Sub ι, Continuous v ∧ ∀ X, Bdl X → v X = V.image (sheaf X) := by
    have l {X Y : L.Sub ι} (x : Bdl X) (y : Bdl Y) : exc (V.image (sheaf X)) (V.image (sheaf Y)) ≤ exc X Y := by
      have s := Bdl.sup x y
      rw [exc, exc, ← V.rk_sheaf y, ← V.rk_sheaf s]; gcongr
      apply rk_mono; exact sup_le (V.image.mono (sheaf_mono s le_sup_left)) (V.image.mono (sheaf_mono s le_sup_right))
    have u : UniformContinuous fun X : {X : L.Sub ι | Bdl X} => V.image (sheaf X.1) :=
      (LipschitzWith.mk_one fun X Y => add_le_add (l X.2 Y.2) (l Y.2 X.2)).uniformContinuous
    exact ⟨_, (Degrees.dense.uniformContinuous_extend u).continuous, fun X h => Degrees.dense.extend_of_ind u ⟨X, h⟩⟩
  choose v c e using this
  refine ⟨⟨⟨v _, by simp [e], by simp [e], fun {ι κ _ _ f X Y} l => ?_⟩, fun {ι _} X => ?_⟩, e _ _⟩
  · rw [← inf_eq_left.2 l]
    have := c ι; have := c κ
    refine (Degrees.dense.prod Degrees.dense).induction (P := fun p => v ι (p.1 ⊓ comap f p.2) ≤ (v κ p.2).comap f) (fun p ⟨x, y⟩ => ?_)
      (isClosed_le (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_comap; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_comap; fun_prop))) (X, Y)
    rw [e _ _ y, e _ _ (Bdl.inf x (Bdl.comap y))]
    exact V.image.le_comap (sheaf_comap f y ▸ sheaf_mono (Bdl.comap y) inf_le_right)
  · have := c ι
    exact Degrees.dense.induction (P := fun X => rk (v ι X) = rk X) (fun X h => by rw [e _ _ h, V.rk_sheaf h])
      (isClosed_eq (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop)) (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop))) X

theorem exists_form (f : Mat ι κ) (f' : Mat ι μ) {F : L.Sheaf μ} (h : P F) : ∃ G : L.Sheaf (κ ⊕ μ), P G ∧
    ∀ g, (V.image (move g G)).comap .inl = ((V.image (move g F)).comap f').map f :=
  ⟨((⊤ : L.Sheaf ι).prod F).map (.pair (f.comp .fst) (f'.comp .fst - .snd)), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), fun g => by
    rw [map_comap_eq, Hom.map_map, V.image_map]; simp only [Lax.map_prod, Lax.map_top]⟩

variable (P) in
def matching (g : Perm Site) : Matching K K :=
  let Rel {ι : Type} [Finite ι] (X X' : K.Sub ι) := ∃ (κ : Type) (_ : Finite κ) (F : L.Sheaf (ι ⊕ κ)),
    P F ∧ (V.image F).comap .inl = X ∧ (V.image (move g F)).comap .inl = X'
  have rel {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (f : Mat ι κ) (f' : Mat ι μ) {F} (h : P F) :
      Rel (((V.image F).comap f').map f) (((V.image (move g F)).comap f').map f) :=
    let ⟨G, p, e⟩ := V.exists_form f f' h; ⟨_, ‹_›, G, p, by simpa using e 1, e g⟩
  { Rel
    top := fun {ι _} => by simpa using rel (1 : Mat ι ι) (1 : Mat ι ι) P.top
    inf := by
      rintro ι _ _ _ _ _ ⟨_, _, F, p, rfl, rfl⟩ ⟨_, _, G, q, rfl, rfl⟩
      convert rel (1 : Mat ι ι) (.pair .inl .inl) (P.prod p q) using 1 <;> rw [Lin.Sub.map_one] <;> (apply GaussianFoundations.Lin.Sub.ext; intro) <;> simp
    map := by rintro _ _ _ _ f _ _ ⟨_, _, F, p, rfl, rfl⟩; exact rel f _ p
    comap := by rintro ι _ _ _ f _ _ ⟨_, _, F, p, rfl, rfl⟩; simpa [Lin.Sub.comap_comap] using rel (1 : Mat ι ι) (Mat.inl.comp f) p
    rk_eq := by
      rintro _ _ _ _ ⟨_, _, F, -, rfl, rfl⟩
      have := V.rk_move g (F.map .snd)
      simp only [Hom.map_map, V.image_map] at this
      linarith [rk_map_snd_add (V.image F), rk_map_snd_add (V.image (move g F)), V.rk_move g F] }

variable (P) in
def made : Class K := (V.matching P 1).dom.closure

theorem made_image {F : L.Sheaf ι} (h : P F) : V.made P (V.image F) :=
  let ⟨G, p, e⟩ := V.exists_form (1 : Mat ι ι) 1 h; Class.le_closure _ ⟨_, _, ‹_›, G, p, by simpa using e 1, rfl⟩

theorem made_induction {V : Values L K} {p : K.Sub ι → Prop} (h : V.made P X) (c : IsClosed {X | p X})
    (e : ∀ (κ : Type) [Finite κ] (F : L.Sheaf (ι ⊕ κ)), P F → p ((V.image F).comap .inl)) : p X :=
  Class.closure_induction h c fun _ ⟨_, _, _, F, m, q, _⟩ => q ▸ e _ F m

def Generate : Prop := ∀ {ι : Type} [Finite ι] (X : K.Sub ι), V.made ⊤ X

theorem exists_generate [Complete K] : ∃ (K' : Lin) (_ : Ranked K') (_ : Complete K') (V' : Values L K'), V'.Generate ∧
    ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), rk (V'.image F) = rk (V.image F) := by
  let C := V.made ⊤
  obtain ⟨φ, e⟩ : ∃ φ : ∀ {ι : Type} [Finite ι], L.Sheaf ι → C.lin.Sub ι, ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), C.incl (φ F) = V.image F :=
    ⟨fun F => C.toLin (V.image F) (V.made_image (P := ⊤) trivial), fun _ => rfl⟩
  let V' : Values L C.lin :=
    { image := ⟨φ, C.incl_eq_iff.1 (by simp [e]), C.incl_eq_iff.1 (by simp [e]), fun l => C.incl_le_iff.1 (by simpa [e] using V.image.le_comap l)⟩
      image_map f F := C.incl_eq_iff.1 (by simp [e, V.image_map])
      image_product h := C.incl_eq_iff.1 (by simp [e, V.image_product h, tens])
      rk_move g F := by simp only [← C.rk_incl, e, V.rk_move]
      rk_sheaf h := by simp only [← C.rk_incl, e, V.rk_sheaf h]
      rk_tens h := by simpa only [← C.rk_incl, tens, Hom.map_inf, Lax.map_left, Lax.map_right, Hom.map_comap, e] using V.rk_tens h }
  refine ⟨_, _, C.complete_lin (Class.closed_closure _), V', fun X => ?_, fun F => by rw [← e, C.rk_incl]⟩
  refine Class.closure_iff.2 fun ε p => ?_
  obtain ⟨_, ⟨_, _, _, F, -, rfl, -⟩, d⟩ := Class.closure_iff.1 (C.incl_mem X) ε p
  exact ⟨_, ⟨_, _, ‹_›, F, trivial, rfl, rfl⟩, by rwa [← e, ← Hom.map_comap, C.dist_incl] at d⟩

variable {V}

theorem exists_support (h : V.made ⊤ X) : ∃ S : Set Site, S.Countable ∧ V.made (Lies S) X := by
  obtain ⟨Y, m, t⟩ := Class.closure_iff_seq.1 h
  have (n : ℕ) : ∀ᶠ S in Site.large, (V.matching (Lies S) 1).dom (Y n) :=
    let ⟨_, _, _, F, _, e⟩ := m n; (eventually_lies F).mono fun S l => ⟨_, _, ‹_›, F, l, e⟩
  exact Site.exists_large ((eventually_countable_forall.2 this).mono fun S m => Class.closure_iff_seq.2 ⟨Y, m, t⟩)

theorem emb_ext (h : V.made P X) (φ ψ : Emb K K) (e : ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), P F → φ (V.image F) = ψ (V.image F)) : φ X = ψ X :=
  made_induction (p := fun Y => φ Y = ψ Y) h (isClosed_eq φ.continuous ψ.continuous) fun _ _ F p => by simp [e F p]

variable [Complete K]

theorem Generate.exists_emb (h : V.Generate) (g : Perm Site) :
    ∃ φ : Emb K K, ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), φ (V.image F) = V.image (move g F) := by
  obtain ⟨φ, e⟩ := (V.matching ⊤ g).exists_pEmb (P := (V.matching ⊤ 1).dom) fun _ _ _ ⟨_, _, _, F, p, e, _⟩ => ⟨_, _, ‹_›, F, p, e, rfl⟩
  refine ⟨φ.closure.compEmb (.id K) fun _ _ X => h X, fun {ι} _ F => ?_⟩
  obtain ⟨G, p, q⟩ := V.exists_form (P := ⊤) (1 : Mat ι ι) 1 (F := F) trivial
  have q' : (V.image G).comap .inl = V.image F := by simpa using q 1
  exact (φ.closure_apply ⟨_, _, ‹_›, G, p, q', rfl⟩).trans (e ⟨_, ‹_›, G, p, q', by simpa using q g⟩)

private theorem made_tens {S T : Set Site} {Y : K.Sub κ} (d : Disjoint S T)
    (x : V.made (Lies S) X) (y : V.made (Lies T) Y) : rk (X.tens Y) = rk X * rk Y := by
  refine made_induction (p := fun X => rk (X.tens Y) = rk X * rk Y) x
    (isClosed_eq (continuous_rk.comp (Lin.Sub.continuous_tens continuous_id continuous_const))
      (continuous_rk.mul continuous_const)) ?_
  intro μ _ F l
  let A : K.Sub ι := (V.image F).comap .inl
  refine made_induction (p := fun Y => rk (A.tens Y) = rk A * rk Y) y
    (isClosed_eq (continuous_rk.comp (Lin.Sub.continuous_tens continuous_const continuous_id))
      (continuous_const.mul continuous_rk)) ?_
  intro ν _ G l'
  exact V.rk_tens (Lies.apart l l' d)

set_option maxHeartbeats 1000000 in
theorem Generate.exists_fibre (h : V.Generate) :
    ∃ Φ : Fibre L, ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), letI := Φ.tensor; rk (Φ.image F) = rk (V.image F) := by
  choose φ e using Generate.exists_emb @h
  obtain ⟨v, b⟩ := V.exists_val
  let _ : Sited K :=
    { perm := φ
      perm_one X := emb_ext (h X) _ (.id K) (by simp [e])
      perm_mul g k X := emb_ext (h X) _ ((φ g).comp (φ k)) (by simp [e, move_mul])
      exists_fixed X := (exists_support (h X)).imp fun S m => ⟨m.1, fun g f => emb_ext m.2 _ (.id K) fun F l => by simp [e, Lies.fixed l f]⟩ }
  let _ : Tensor K := .ofRepresentatives (fun S X => V.made (Lies S) X) (fun X => exists_support (h X))
    (fun {_ _ S X} g m => made_induction (p := fun X => V.made (Lies (g '' S)) (φ g X)) m ((Class.closed_closure _ _).preimage (φ g).continuous) fun _ _ F l => by
      rw [Hom.map_comap]; exact Class.comap _ (e g F ▸ V.made_image (Lies.image l g)))
    fun _ _ d x y => made_tens d x y

  refine ⟨⟨K, v, V.image, fun g => ?_, fun g F => (e g F).symm, fun x => (b x).symm, V.image_map, V.image_product⟩, fun _ => rfl⟩
  refine Degrees.dense.induction (P := fun X => v (perm g X) = φ g (v X)) (fun X x => ?_) (isClosed_eq (v.continuous.comp (perm g).continuous) ((φ g).continuous.comp v.continuous))
  rw [b x, b (Invariant.bdl_perm g x), ← move_sheaf]; exact (e ..).symm

variable (V) in
theorem exists_fibre : ∃ Φ : Fibre L, ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι), letI := Φ.tensor; rk (Φ.image F) = rk (V.image F) :=
  let ⟨_, _, _, _, h, e⟩ := V.exists_generate
  let ⟨Φ, e'⟩ := Generate.exists_fibre @h
  ⟨Φ, fun F => (e' F).trans (e F)⟩

end Values
end GaussianFoundations.Places.Thin
end
end

-- Graphs/Excess.lean
section
noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {X X' Y Y' : L.Sub ι} {J J' : L.Place → ℝ} {a b : ℝ}

def excessAtDepth (X Y : L.Sub ι) (v : L.Place) (a : ℝ) : ℝ := Nat.card ι - tailOf (.fst + .snd) (X.prod Y) v a - rk Y

def excessUpToDepth (X Y : L.Sub ι) (v : L.Place) (a : ℝ) : ℝ := ∫ b in Ioc 0 a, excessAtDepth X Y v b

def excMod (J : L.Place → ℝ) (X Y : L.Sub ι) : ℝ := ∫ v, excessUpToDepth X Y v (J v)

theorem excAt_eq (h : Bdl X) (h' : Bdl Y) (v a) : excessAtDepth X Y v a = Nat.card ι - tail (sheaf X ⊔ sheaf Y) v a - rk Y := by
  rw [excessAtDepth, tailOf_eq _ (Bdl.prod h h'), sheaf_prod h h', ← Lin.Sub.sup_eq_map]

theorem excessAt_le_excess (X Y : L.Sub ι) (v a) : excessAtDepth X Y v a ≤ exc X Y := by
  have := le_tailOf (.fst + .snd) (X.prod Y) v a
  rw [← Lin.Sub.sup_eq_map] at this; unfold excessAtDepth exc; linarith

theorem excess_val_le_excessAt (X Y : L.Sub ι) (v a) : exc (val v X) (val v Y) ≤ excessAtDepth X Y v a := by
  have := tailOf_le_val (.fst + .snd) (X.prod Y) v a
  rw [Lax.map_prod, ← Lin.Sub.sup_eq_map] at this; simp only [excessAtDepth, exc, Spec.rk_eq]; linarith

theorem ae_excAt_zero (X Y : L.Sub ι) : ∀ᵐ v, excessAtDepth X Y v 0 = exc (val v X) (val v Y) :=
  (ae_tailOf_zero (.fst + .snd) (X.prod Y)).mono fun v h => by simp [excessAtDepth, h, exc, ← Lin.Sub.sup_eq_map]

@[simp] theorem excAt_nonneg (X Y : L.Sub ι) (v a) : 0 ≤ excessAtDepth X Y v a := (exc_nonneg ..).trans (excess_val_le_excessAt ..)

theorem monotone_excAt (X Y : L.Sub ι) (v) : Monotone (excessAtDepth X Y v) := fun a b l => by
  unfold excessAtDepth; linarith [antitone_tailOf (.fst + .snd) (X.prod Y) v l]

theorem continuousWithinAt_excessAtDepth (X Y : L.Sub ι) (v a) : ContinuousWithinAt (excessAtDepth X Y v) (Ici a) a :=
  ((continuousWithinAt_tailOf ..).const_sub _).sub_const _

theorem excessAtDepth_of_nonpos (X Y : L.Sub ι) (v) (h : a ≤ 0) : excessAtDepth X Y v a = excessAtDepth X Y v 0 := by simp only [excessAtDepth, tailOf, tail_of_nonpos h]

theorem excessAtDepth_le (X Y X' Y' : L.Sub ι) (v a) : excessAtDepth X Y v a ≤ excessAtDepth X' Y' v a + (exc X X' + exc Y' Y) := by
  have := tailOf_le (.fst + .snd) (X'.prod Y') (X.prod Y) v a
  rw [excess_prod₂] at this; unfold excessAtDepth; linarith [excess_swap₂ Y Y']

theorem lipschitz_excessAtDepth (v a) : LipschitzWith 2 fun p : L.Sub ι × L.Sub ι => excessAtDepth p.1 p.2 v a := .of_le_add_mul _ fun p q => by
  rw [Prod.dist_eq]; push_cast
  linarith [excessAtDepth_le p.1 p.2 q.1 q.2 v a, excess_le_dist₂ p.1 q.1, excess_le_dist₂ q.2 p.2, dist_comm q.2 p.2,
    le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem continuous_excAt {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (h : Continuous X) (h' : Continuous Y) (v a) :
    Continuous fun t => excessAtDepth (X t) (Y t) v a := (lipschitz_excessAtDepth v a).continuous.comp₂ h h'

theorem excessAtDepth_swap (X Y : L.Sub ι) (v a) : excessAtDepth Y X v a = excessAtDepth X Y v a + rk Y - rk X := by
  refine (Degrees.dense.prod Degrees.dense).induction (P := fun p : L.Sub ι × L.Sub ι => excessAtDepth p.2 p.1 v a = excessAtDepth p.1 p.2 v a + rk p.2 - rk p.1)
    (fun p h => ?_) (isClosed_eq (by (have cR := @continuous_excAt.{0}; have rR := @continuous_rk.{0}; fun_prop)) (by (have cR := @continuous_excAt.{0}; have rR := @continuous_rk.{0}; fun_prop))) (X, Y)
  rw [excAt_eq h.1 h.2, excAt_eq h.2 h.1, sup_comm]; ring

theorem measurable_excessAtDepth {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Measurable fun x => excessAtDepth X Y (v x) (a x) := by unfold excessAtDepth; (have mR := @Measurable.tailOf; fun_prop)

theorem integrableOn_excessAtDepth (X Y : L.Sub ι) (v a b) : IntegrableOn (excessAtDepth X Y v) (Ioc a b) := (monotone_excAt X Y v).intervalIntegrable.1

theorem measurable_excessUpToDepth {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Measurable fun x => excessUpToDepth X Y (v x) (a x) := by
  simp only [excessUpToDepth, ← integral_indicator measurableSet_Ioc]
  exact (Measurable.stronglyMeasurable (f := {p : α × ℝ | 0 < p.2 ∧ p.2 ≤ a p.1}.indicator fun p => excessAtDepth X Y (v p.1) p.2)
    (.indicator (by (have mR := @measurable_excessAtDepth; fun_prop)) (by measurability))).integral_prod_right'.measurable

@[simp] theorem excessUpToDepth_nonneg (X Y : L.Sub ι) (v a) : 0 ≤ excessUpToDepth X Y v a := integral_nonneg fun _ => excAt_nonneg ..
theorem excessUpToDepth_of_nonpos (X Y : L.Sub ι) (v) (h : a ≤ 0) : excessUpToDepth X Y v a = 0 := by simp [excessUpToDepth, h]
@[simp] theorem excessUpToDepth_zero (X Y : L.Sub ι) (v) : excessUpToDepth X Y v 0 = 0 := by simp [excessUpToDepth]

theorem monotone_excessUpToDepth (X Y : L.Sub ι) (v) : Monotone (excessUpToDepth X Y v) := fun _ _ l =>
  setIntegral_mono_set (integrableOn_excessAtDepth ..) (.of_forall fun _ => excAt_nonneg ..) (.of_forall fun _ m => Ioc_subset_Ioc_right l m)

theorem excessUpToDepth_le_mul (X Y : L.Sub ι) (v) (h : 0 ≤ a) : excessUpToDepth X Y v a ≤ a * excessAtDepth X Y v a :=
  (setIntegral_mono_on (integrableOn_excessAtDepth ..) (integrable_const _) measurableSet_Ioc fun _ m => monotone_excAt X Y v m.2).trans (by simp [h])

theorem excessUpToDepth_le (X Y X' Y' : L.Sub ι) (v) (h : 0 ≤ a) : excessUpToDepth X Y v a ≤ excessUpToDepth X' Y' v a + (exc X X' + exc Y' Y) * a := by
  refine (integral_mono (integrableOn_excessAtDepth ..) (Integrable.add (integrableOn_excessAtDepth ..) (integrable_const _)) (excessAtDepth_le X Y X' Y' v)).trans ?_
  rw [integral_add' (integrableOn_excessAtDepth ..) (integrable_const _)]; simp [excessUpToDepth, h, mul_comm]

theorem continuous_excessUpToDepth {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} {a : T → ℝ} (h : Continuous X) (h' : Continuous Y)
    (ha : Continuous a) (v) : Continuous fun t => excessUpToDepth (X t) (Y t) v (a t) := by
  have e (X Y : L.Sub ι) a : excessUpToDepth X Y v a = ∫ b in 0..max a 0, excessAtDepth X Y v b := by
    obtain l | l := le_total a 0 <;> simp [excessUpToDepth, l, intervalIntegral.integral_of_le]
  have : Continuous fun p : (L.Sub ι × L.Sub ι) × ℝ => ∫ b in 0..p.2, excessAtDepth p.1.1 p.1.2 v b := continuous_iff_continuousAt.2 fun ⟨p, b⟩ =>
    intervalIntegral.continuousAt_parametric_primitive_of_dominated (F := fun p : L.Sub ι × L.Sub ι => excessAtDepth p.1 p.2 v) (fun _ => Nat.card ι)
      (-|b| - 1) (|b| + 1) (fun _ => (monotone_excAt ..).measurable.aestronglyMeasurable)
      (.of_forall fun p => .of_forall fun a => (Real.norm_of_nonneg (by simp)).trans_le ((excessAt_le_excess ..).trans ((excess_le_rk₂ ..).trans (rk_le_card _))))
      intervalIntegrable_const (.of_forall fun _ => Continuous.continuousAt (by (have cR := @continuous_excAt.{0}; fun_prop))) (by grind) (by grind) (by simp)
  simp only [e]; exact this.comp₂ (h.prodMk h') (ha.max continuous_const)

theorem hasDerivWithinAt_excessUpToDepth (X Y : L.Sub ι) (v) (h : 0 ≤ a) : HasDerivWithinAt (excessUpToDepth X Y v) (excessAtDepth X Y v a) (Ici a) a :=
  (intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (t := Ioi a) (monotone_excAt X Y v).intervalIntegrable
    (monotone_excAt X Y v).measurable.stronglyMeasurable.stronglyMeasurableAtFilter
    ((continuousWithinAt_excessAtDepth X Y v a).mono Ioi_subset_Ici_self)).congr_of_mem
    (fun _ m => (intervalIntegral.integral_of_le (h.trans m)).symm) (le_refl a)

theorem excessUpToDepth_mul (X Y : L.Sub ι) (v) (h : 0 < b) (a) : excessUpToDepth X Y v (b * a) = b * ∫ x in Ioc 0 a, excessAtDepth X Y v (b * x) := by
  obtain l | l := le_total a 0
  · simp [excessUpToDepth, l, mul_nonpos_of_nonneg_of_nonpos h.le l]
  · rw [excessUpToDepth, ← intervalIntegral.integral_of_le l, ← intervalIntegral.integral_of_le (by positivity)]; simp

theorem excTo_eq (h : Bdl X) (h' : Bdl Y) (v) (ha : 0 ≤ a) : excessUpToDepth X Y v a = lenTo (sheaf X ⊔ sheaf Y) v a - rk Y * a := by
  simp only [excessUpToDepth, excAt_eq h h']
  rw [integral_sub (integrableOn_sub_tail ..) (integrable_const _)]; simp [lenTo, ha, mul_comm]

theorem integrable_excessUpToDepth (X Y : L.Sub ι) (h : Integrable J) : Integrable fun v => excessUpToDepth X Y v (J v) := by
  refine (h.abs.mul_const (exc X Y)).mono' ?_ (.of_forall fun v => ?_)
  · exact ((measurable_excessUpToDepth measurable_fst measurable_snd).comp_aemeasurable (aemeasurable_id.prodMk h.aemeasurable)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by simp)]
    exact (monotone_excessUpToDepth X Y v (le_abs_self _)).trans ((excessUpToDepth_le_mul X Y v (by simp)).trans (by gcongr; apply excessAt_le_excess))

@[simp] theorem excMod_nonneg (J) (X Y : L.Sub ι) : 0 ≤ excMod J X Y := integral_nonneg fun _ => excessUpToDepth_nonneg ..

theorem excMod_congr (h : J =ᵐ[volume] J') (X Y : L.Sub ι) : excMod J X Y = excMod J' X Y := integral_congr_ae (h.mono fun _ e => by simp only [e])

theorem excMod_mono_left (h : Integrable J') (l : J ≤ᵐ[volume] J') (X Y : L.Sub ι) : excMod J X Y ≤ excMod J' X Y :=
  integral_mono_of_nonneg (.of_forall fun _ => excessUpToDepth_nonneg ..) (integrable_excessUpToDepth X Y h) (l.mono fun v l => monotone_excessUpToDepth X Y v l)

variable (hJ : Integrable J) (h0 : 0 ≤ᵐ[volume] J)
include hJ h0

theorem excMod_eq (h : Bdl X) (h' : Bdl Y) : excMod J X Y = lenMod J (sheaf X ⊔ sheaf Y) - rk Y * ∫ v, J v := by
  rw [← integral_const_mul, lenMod, ← integral_sub (integrable_lenTo _ hJ) (hJ.const_mul _)]
  exact integral_congr_ae (h0.mono fun v => excTo_eq h h' v)

theorem excMod_le (X Y X' Y' : L.Sub ι) : excMod J X Y ≤ excMod J X' Y' + (exc X X' + exc Y' Y) * ∫ v, J v := by
  rw [← integral_const_mul, excMod, excMod, ← integral_add (integrable_excessUpToDepth _ _ hJ) (hJ.const_mul _)]
  exact integral_mono_ae (integrable_excessUpToDepth _ _ hJ) ((integrable_excessUpToDepth _ _ hJ).add (hJ.const_mul _)) (h0.mono fun v => excessUpToDepth_le X Y X' Y' v)

theorem excMod_mono (l : X ≤ X') (l' : Y' ≤ Y) : excMod J X Y ≤ excMod J X' Y' := by
  simpa [excess_eq_zero₂.2 l, excess_eq_zero₂.2 l'] using excMod_le hJ h0 X Y X' Y'

theorem excMod_le_exc_mul_integral (X Y : L.Sub ι) : excMod J X Y ≤ exc X Y * ∫ v, J v := by
  rw [mul_comm, ← integral_mul_const]
  exact integral_mono_ae (integrable_excessUpToDepth _ _ hJ) (hJ.mul_const _) (h0.mono fun v h =>
    (excessUpToDepth_le_mul X Y v h).trans (mul_le_mul_of_nonneg_left (excessAt_le_excess ..) h))

theorem continuous_excMod {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (h : Continuous X) (h' : Continuous Y) :
    Continuous fun t => excMod J (X t) (Y t) := by
  refine (LipschitzWith.of_le_add_mul' (f := fun p : L.Sub ι × L.Sub ι => excMod J p.1 p.2) (2 * ∫ v, J v) fun p q => ?_).continuous.comp₂ h h'
  have : exc p.1 q.1 + exc q.2 p.2 ≤ 2 * dist p q := by
    rw [Prod.dist_eq]
    linarith [excess_le_dist₂ p.1 q.1, excess_le_dist₂ q.2 p.2, dist_comm q.2 p.2, le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]
  nlinarith [excMod_le hJ h0 p.1 p.2 q.1 q.2, integral_nonneg_of_ae h0]

end GaussianFoundations.Graphs
end
end

-- Graphs/Boxes/Profile.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology MeasureTheory Set Function Metric
variable {Z : Flow} {φ ψ χ : Z → ℝ}

structure IsProfile (φ : Z → ℝ) : Prop where
  nonneg (σ) : 0 ≤ φ σ
  integrable : Integrable φ
  compact : HasCompactSupport φ

namespace Flow
variable (Z)

def shift (u : Z) (φ : Z → ℝ) : Z → ℝ := fun σ => φ (σ * u⁻¹)

def pullback (u : Z) (φ : Z → ℝ) : Z → ℝ := fun σ => Z.exp u * φ (u * σ)

def adj (φ : Z → ℝ) : Z → ℝ := fun σ => (Z.exp σ)⁻¹ * φ σ⁻¹

def dist₁ (φ ψ : Z → ℝ) : ℝ := ∫ σ, |φ σ - ψ σ|

variable {Z}

@[simp] theorem shift_one : Z.shift 1 φ = φ := by ext; simp [shift]
@[simp] theorem shift_zero (u : Z) : Z.shift u 0 = 0 := rfl
theorem shift_shift (u z : Z) : Z.shift u (Z.shift z φ) = Z.shift (z * u) φ := by ext; simp [shift, mul_assoc]
theorem shift_add (u : Z) : Z.shift u (φ + ψ) = Z.shift u φ + Z.shift u ψ := rfl
theorem shift_smul (u : Z) (h : ℝ) : Z.shift u (h • φ) = h • Z.shift u φ := rfl
@[simp] theorem integral_shift (u : Z) : ∫ σ, Z.shift u φ σ = ∫ σ, φ σ := integral_mul_right_eq_self ..
@[simp] theorem integral_pullback (u : Z) : ∫ σ, Z.pullback u φ σ = Z.exp u * ∫ σ, φ σ := by
  simp [pullback, integral_const_mul, integral_mul_left_eq_self]

theorem dist₁_nonneg : 0 ≤ Z.dist₁ φ ψ := integral_nonneg fun _ => abs_nonneg _
@[simp] theorem dist₁_self : Z.dist₁ φ φ = 0 := by simp [dist₁]
theorem dist₁_comm (φ ψ : Z → ℝ) : Z.dist₁ φ ψ = Z.dist₁ ψ φ := by simp [dist₁, abs_sub_comm]
@[simp] theorem dist₁_shift (u : Z) : Z.dist₁ (Z.shift u φ) (Z.shift u ψ) = Z.dist₁ φ ψ := integral_shift (φ := fun σ => |φ σ - ψ σ|) u
theorem dist₁_smul (h : ℝ) : Z.dist₁ (h • φ) (h • ψ) = |h| * Z.dist₁ φ ψ := by simp [dist₁, ← mul_sub, integral_const_mul]

theorem dist₁_triangle (hφ : Integrable φ) (hψ : Integrable ψ) (hχ : Integrable χ) : Z.dist₁ φ χ ≤ Z.dist₁ φ ψ + Z.dist₁ ψ χ :=
  (integral_mono (hφ.sub hχ).abs ((hφ.sub hψ).abs.add (hψ.sub hχ).abs) fun _ => abs_sub_le ..).trans_eq
    (integral_add (hφ.sub hψ).abs (hψ.sub hχ).abs)

theorem abs_integral_sub_le (hφ : Integrable φ) (hψ : Integrable ψ) : |(∫ σ, φ σ) - ∫ σ, ψ σ| ≤ Z.dist₁ φ ψ :=
  integral_sub hφ hψ ▸ abs_integral_le_integral_abs

theorem dist₁_eq (hφ : Integrable φ) (hψ : Integrable ψ) : Z.dist₁ φ ψ = (∫ σ, (φ ⊔ ψ) σ) - ∫ σ, (φ ⊓ ψ) σ := by
  rw [← integral_sub (hφ.sup hψ) (hφ.inf hψ)]; simp [dist₁, max_sub_min_eq_abs']

theorem dist₁_sum_le {α : Type*} (s : Finset α) {f g : α → Z → ℝ} (hf : ∀ i, Integrable (f i)) (hg : ∀ i, Integrable (g i)) :
    Z.dist₁ (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ ∑ i ∈ s, Z.dist₁ (f i) (g i) := by
  have i : ∀ i ∈ s, Integrable fun σ => |f i σ - g i σ| := fun i _ => ((hf i).sub (hg i)).abs
  simp only [dist₁, ← integral_finsetSum s i, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_finsetSum s i) (.of_forall fun _ => Finset.abs_sum_le_sum_abs ..)

end Flow

namespace IsProfile

theorem integral_nonneg (h : IsProfile φ) : 0 ≤ ∫ σ, φ σ := MeasureTheory.integral_nonneg h.nonneg
theorem of_continuous (c : Continuous φ) (k : HasCompactSupport φ) (h : ∀ σ, 0 ≤ φ σ) : IsProfile φ := ⟨h, c.integrable_of_hasCompactSupport k, k⟩
theorem zero : IsProfile (0 : Z → ℝ) := ⟨fun _ => le_rfl, integrable_zero .., .zero⟩
theorem add (h : IsProfile φ) (h' : IsProfile ψ) : IsProfile (φ + ψ) := ⟨fun σ => add_nonneg (h.1 σ) (h'.1 σ), h.2.add h'.2, h.3.add h'.3⟩
theorem sub (h : IsProfile φ) (h' : IsProfile ψ) (l : ψ ≤ φ) : IsProfile (φ - ψ) := ⟨fun σ => sub_nonneg.2 (l σ), h.2.sub h'.2, h.3.sub h'.3⟩
theorem sup (h : IsProfile φ) (h' : IsProfile ψ) : IsProfile (φ ⊔ ψ) := ⟨fun σ => le_max_of_le_left (h.1 σ), h.2.sup h'.2, h.3.sup h'.3⟩
theorem inf (h : IsProfile φ) (h' : IsProfile ψ) : IsProfile (φ ⊓ ψ) := ⟨fun σ => le_min (h.1 σ) (h'.1 σ), h.2.inf h'.2, h.3.inf h'.3⟩
theorem smul (h : IsProfile φ) {c : ℝ} (hc : 0 ≤ c) : IsProfile (c • φ) := ⟨fun σ => mul_nonneg hc (h.1 σ), h.2.smul c, h.3.mul_left⟩

theorem sum {α : Type*} {s : Finset α} {f : α → Z → ℝ} (h : ∀ i ∈ s, IsProfile (f i)) : IsProfile (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsProfile (fun _ _ => add) zero h

theorem shift (h : IsProfile φ) (u : Z) : IsProfile (Z.shift u φ) := ⟨fun _ => h.1 _, h.2.comp_mul_right _, h.3.comp_homeomorph (.mulRight u⁻¹)⟩

theorem pullback (h : IsProfile φ) (u : Z) : IsProfile (Z.pullback u φ) :=
  smul (φ := fun σ => φ (u * σ)) ⟨fun _ => h.1 _, h.2.comp_mul_left _, h.3.comp_homeomorph (.mulLeft u)⟩ (Z.exp_pos u).le

theorem indicator (h : IsProfile φ) {S : Set Z} (hS : MeasurableSet S) : IsProfile (S.indicator φ) :=
  ⟨indicator_nonneg fun σ _ => h.1 σ, h.2.indicator hS, h.3.mono (by simp)⟩

theorem const {S : Set Z} (hS : MeasurableSet S) (b : Bornology.IsBounded S) {c : ℝ} (hc : 0 ≤ c) : IsProfile (S.indicator fun _ => c) :=
  ⟨indicator_nonneg fun _ _ => hc, (integrableOn_const b.measure_lt_top.ne).integrable_indicator hS,
    .intro b.isCompact_closure fun _ h => indicator_of_notMem (notMem_of_notMem_closure h) _⟩

theorem integrable_mul (h : IsProfile φ) {f : Z → ℝ} (c : Continuous f) : Integrable fun σ => f σ * φ σ :=
  (h.2.integrableOn.continuousOn_mul c.continuousOn h.3).integrable_of_forall_notMem_eq_zero fun σ n => by
    simp [image_eq_zero_of_notMem_tsupport n]

theorem adj (h : IsProfile φ) : IsProfile (Z.adj φ) :=
  have i : IsProfile fun σ => φ σ⁻¹ := ⟨fun _ => h.1 _, h.2.comp_inv, h.3.comp_homeomorph (.inv Z)⟩
  ⟨fun σ => mul_nonneg (inv_pos.2 (Z.exp_pos σ)).le (h.1 _), i.integrable_mul (Z.continuous_exp.inv₀ fun σ => (Z.exp_pos σ).ne'), i.3.mul_left⟩

theorem exists_continuous (h : IsProfile ψ) {U : Set Z} (o : IsOpen U) (s : support ψ ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, IsProfile g ∧ Continuous g ∧ tsupport g ⊆ U ∧ Z.dist₁ ψ g < ε := by
  obtain ⟨ρ, e, hρ⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 inferInstance Uᶜ o.isClosed_compl
  have e σ : σ ∈ U ↔ ρ σ ≠ 0 := by simpa using not_congr (Set.ext_iff.1 e σ)
  let cut (n : ℕ) (f : Z → ℝ) σ := max (min (f σ) (n * ρ σ - 1)) 0
  have m n : AEStronglyMeasurable (cut n ψ) := (h.2.1.inf (Continuous.aestronglyMeasurable (by fun_prop))).sup aestronglyMeasurable_const
  have l n σ : cut n ψ σ ≤ ψ σ := max_le (min_le_left ..) (h.1 σ)
  have t : Tendsto (fun n => Z.dist₁ ψ (cut n ψ)) atTop (𝓝 (∫ _ : Z, 0)) :=
    tendsto_integral_of_dominated_convergence ψ (fun n => (h.2.1.sub (m n)).norm) h.2
      (fun n => .of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (sub_nonneg.2 (l n σ))]; exact sub_le_self _ (le_max_right ..))
      (.of_forall fun σ => tendsto_nhds_of_eventually_eq <| by
        by_cases z : ψ σ = 0
        · simp [cut, z]
        filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const ((hρ σ).1.lt_of_ne' ((e σ).1 (s z)))).eventually_ge_atTop (ψ σ + 1)] with n hn
        simp [cut, min_eq_left (le_sub_iff_add_le.2 hn), h.1 σ])
  obtain ⟨n, hn⟩ := (t.eventually_lt_const (u := ε / 2) (by simpa)).exists
  obtain ⟨g, k, d, c, i⟩ := h.2.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  have c' : Continuous (cut n g) := by fun_prop
  have p : IsProfile (cut n g) := of_continuous c' (k.mono fun σ => mt fun z => by simp [cut, z]) fun _ => le_max_right ..
  have i' : Integrable (cut n ψ) := h.2.mono' (m n) (.of_forall fun σ => (abs_of_nonneg (le_max_right ..)).trans_le (l n σ))
  refine ⟨_, p, c', (closure_minimal (t := {σ | 1 ≤ n * ρ σ}) (fun σ z => ?_) (isClosed_le (by fun_prop) (by fun_prop))).trans
    fun σ z => (e σ).2 fun z' => by norm_num [z'] at z, (Flow.dist₁_triangle h.2 i' p.2).trans_lt ?_⟩
  · exact le_of_not_gt (b := (n : ℝ) * ρ σ) (a := 1) fun l => z (max_eq_right (min_le_of_right_le (by linarith)))
  · have : Z.dist₁ (cut n ψ) (cut n g) ≤ ε / 2 := le_trans (integral_mono (i'.sub p.2).abs (h.2.sub i).norm fun σ =>
      (abs_max_sub_max_le_abs ..).trans ((abs_min_sub_min_le_max ..).trans (by simp))) d
    linarith

end IsProfile
end GaussianFoundations
end
end

-- Graphs/Boxes/AdditiveContent.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set Function Metric
variable {Z : Flow} {A A' B : Set Z}

structure Piece (A : Set Z) : Prop where
  measurable : MeasurableSet A
  bounded : Bornology.IsBounded A

namespace Piece
theorem of_compact (h : IsCompact A) : Piece A := ⟨h.measurableSet, h.isBounded⟩
theorem empty : Piece (∅ : Set Z) := of_compact isCompact_empty
theorem ball (z : Z) (r : ℝ) : Piece (ball z r) := ⟨measurableSet_ball, isBounded_ball⟩
theorem inter (h : Piece A) (m : MeasurableSet B) : Piece (A ∩ B) := ⟨h.1.inter m, h.2.subset inter_subset_left⟩
theorem union (h : Piece A) (h' : Piece B) : Piece (A ∪ B) := ⟨h.1.union h'.1, h.2.union h'.2⟩
theorem left (h : Piece A) (u : Z) : Piece ((u * ·) ⁻¹' A) := ⟨h.1.preimage (by fun_prop), (isometry_mul_left u).antilipschitzWith.isBounded_preimage h.2⟩
theorem right (h : Piece A) (u : Z) : Piece ((· * u) ⁻¹' A) := ⟨h.1.preimage (by fun_prop), (isometry_mul_right u).antilipschitzWith.isBounded_preimage h.2⟩
theorem finite (h : Piece A) : volume A ≠ ⊤ := h.2.measure_lt_top.ne

theorem induction {K : Set Z} (k : IsCompact K) {P : Set Z → Prop} (empty : P ∅)
    (union : ∀ A B, Piece A → Piece B → Disjoint A B → P A → P B → P (A ∪ B))
    {r : ℝ} (hr : 0 < r) (small : ∀ x ∈ K, ∀ A, Piece A → A ⊆ Metric.ball x r → P A) : P K := by
  classical
  obtain ⟨s, m, c⟩ := k.elim_nhds_subcover (Metric.ball · r) fun z _ => ball_mem_nhds z hr
  suffices ∀ A, Piece A → A ⊆ ⋃ x ∈ s, Metric.ball x r → P A from this K (of_compact k) c
  clear c
  induction s using Finset.induction with
  | empty => simp +contextual [empty]
  | insert x s _ ih =>
    intro A h c
    have a := h.inter (ball x r).1
    have b := h.inter (ball x r).1.compl
    exact inter_union_compl A _ ▸ union _ _ a b (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (small x (m x (by simp)) _ a inter_subset_right)
      (ih (fun y h => m y (by simp [h])) _ b fun y h => (Finset.set_biUnion_insert x s _ ▸ c h.1).resolve_left h.2)

end Piece

structure Content (m : Set Z → ℝ) : Prop where
  nonneg {A : Set Z} : Piece A → 0 ≤ m A
  le : ∃ C, ∀ A, Piece A → m A ≤ C * volume.real A
  add {A B : Set Z} : Piece A → Piece B → Disjoint A B → m (A ∪ B) = m A + m B

namespace Content
variable {m m' : Set Z → ℝ}

theorem empty (h : Content m) : m ∅ = 0 := by simpa using h.add .empty .empty

theorem mul (h : Content m) {c : ℝ} (hc : 0 ≤ c) : Content fun A => c * m A :=
  ⟨fun a => mul_nonneg hc (h.1 a), h.2.elim fun C l => ⟨c * C, fun A a => by grw [l A a, mul_assoc]⟩, fun a b d => by rw [h.3 a b d, mul_add]⟩

theorem exists_measure (h : Content m) (a : Piece A) : ∃ μ : Measure Z, IsFiniteMeasure μ ∧ ∀ s, MeasurableSet s → μ s = .ofReal (m (A ∩ s)) := by
  obtain ⟨C, l⟩ := h.le
  have := isFiniteMeasure_restrict.2 a.finite
  let v := VectorMeasure.of_additive_of_le_measure (μ := C.toNNReal • volume.restrict A)
    (fun s => open Classical in if MeasurableSet s then m (A ∩ s) else 0)
    (fun s => by
      split_ifs with k
      · grw [Real.enorm_eq_ofReal (h.1 (a.inter k)), l _ (a.inter k), ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal (a.inter k).finite]
        simp [k, inter_comm, ENNReal.ofReal]
      · simp)
    (fun s t k k' d => by
      simp [k, k', inter_union_distrib_left, h.add (a.inter k) (a.inter k') (d.mono inter_subset_right inter_subset_right)])
    fun s k => by simp [k]
  have e s (k : MeasurableSet s) : v s = m (A ∩ s) := if_pos k
  refine ⟨.ofMeasurable (fun s _ => .ofReal (m (A ∩ s))) (by simp [h.empty]) fun f k d => ?_,
    ⟨by simp [Measure.ofMeasurable_apply]⟩, fun s k => Measure.ofMeasurable_apply s k⟩
  have := v.m_iUnion k d
  simp only [e _ (k _), e _ (.iUnion k)] at this
  rw [← this.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => h.1 (a.inter (k i))) this.summable]

theorem lintegral (h : Content m) (a : Piece A) (b : Piece B) {T : Z → Z → Z} (c : Continuous (uncurry T)) (p : ∀ x, MeasurePreserving (T · x)) :
    ∫⁻ u, .ofReal (m (A ∩ T u ⁻¹' B)) = .ofReal (m A * volume.real B) := by
  obtain ⟨μ, _, e⟩ := h.exists_measure a
  have k := b.1.preimage c.measurable
  have := (Measure.prod_apply (μ := volume) (ν := μ) k).symm.trans (Measure.prod_apply_symm k)
  have v x : volume ((fun u => (u, x)) ⁻¹' (uncurry T ⁻¹' B)) = volume B := (p x).measure_preimage b.1.nullMeasurableSet
  simp only [v, lintegral_const, e _ .univ, e _ (measurable_prodMk_left k), inter_univ] at this
  rw [ENNReal.ofReal_mul (h.1 a), ofReal_measureReal b.finite, mul_comm]; exact this

theorem compare_left (h : Content m) (h' : Content m') (a : Piece A) (a' : Piece A')
    (l : ∀ x ∈ A, ∀ u, u * x ∈ A' → ∀ X, Piece X → m ((u * ·) ⁻¹' X) ≤ m' X) : m A * volume.real A' ≤ m' A' * volume.real A := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (h'.1 a') measureReal_nonneg),
    ← h.lintegral a a' (T := fun u x => u * x) (by fun_prop) (measurePreserving_mul_right _),
    ← h'.lintegral a' a (T := fun u x => u⁻¹ * x) (by fun_prop) fun x => (measurePreserving_mul_right _ x).comp (Measure.measurePreserving_inv _)]
  refine lintegral_mono fun u => ?_
  obtain e | ⟨x, k, k'⟩ := (A ∩ (u * ·) ⁻¹' A').eq_empty_or_nonempty
  · simp [e, h.empty]
  · exact ENNReal.ofReal_le_ofReal (by simpa [preimage_preimage, inter_comm] using l x k u k' _ (a'.inter (a.left u⁻¹).1))

theorem compare_right (h : Content m) (h' : Content m') (a : Piece A) (a' : Piece A')
    (l : ∀ x ∈ A, ∀ u, x * u ∈ A' → ∀ X, Piece X → m ((· * u) ⁻¹' X) ≤ m' X) : m A * volume.real A' ≤ m' A' * volume.real A := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (h'.1 a') measureReal_nonneg),
    ← h.lintegral a a' (T := fun u x => x * u) (by fun_prop) (measurePreserving_mul_left _),
    ← h'.lintegral a' a (T := fun u x => x * u⁻¹) (by fun_prop) fun x => (measurePreserving_mul_left _ x).comp (Measure.measurePreserving_inv _)]
  refine lintegral_mono fun u => ?_
  obtain e | ⟨x, k, k'⟩ := (A ∩ (· * u) ⁻¹' A').eq_empty_or_nonempty
  · simp [e, h.empty]
  · exact ENNReal.ofReal_le_ofReal (by simpa [preimage_preimage, inter_comm] using l x k u k' _ (a'.inter (a.right u⁻¹).1))

end Content

theorem eq_zero_of_density {D : Set Z → Set Z → ℝ}
    (left : ∀ A A' B, Piece A → Piece A' → Piece B → Disjoint A A' → D (A ∪ A') B = D A B + D A' B)
    (right : ∀ A B B', Piece A → Piece B → Piece B' → Disjoint B B' → D A (B ∪ B') = D A B + D A B')
    (small : ∀ ε > 0, ∀ p : Z × Z, ∃ r > 0, ∀ A B, Piece A → Piece B → A ⊆ ball p.1 r → B ⊆ ball p.2 r → |D A B| ≤ ε * (volume.real A * volume.real B))
    (a : IsCompact A) (b : IsCompact B) : D A B = 0 := by
  suffices ∀ ε > 0, |D A B| ≤ ε * (volume.real A * volume.real B) from
    abs_nonpos_iff.1 (ge_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall this))
  intro ε hε
  choose r hr H using small ε hε
  obtain ⟨δ, hδ, c⟩ := lebesgue_number_lemma_of_metric (a.prod b) (fun p => isOpen_ball (x := p) (ε := r p)) fun p _ => mem_iUnion.2 ⟨p, mem_ball_self (hr p)⟩
  refine Piece.induction a (P := fun A => |D A B| ≤ ε * (volume.real A * volume.real B))
    (by simpa using left _ _ _ .empty .empty (.of_compact b)) (fun A A' a a' d l l' => ?_) hδ fun x hx A a s => ?_
  · grw [left _ _ _ a a' (.of_compact b) d, measureReal_union d a'.1 a.finite a'.finite, abs_add_le]; linarith
  refine Piece.induction b (P := fun B => |D A B| ≤ ε * (volume.real A * volume.real B))
    (by simpa using right _ _ _ a .empty .empty) (fun B B' b b' d l l' => ?_) hδ fun y hy B b t => ?_
  · grw [right _ _ _ a b b' d, measureReal_union d b'.1 b.finite b'.finite, abs_add_le]; linarith
  obtain ⟨⟨x', y'⟩, k⟩ := c (x, y) ⟨hx, hy⟩
  rw [← ball_prod_same, ← ball_prod_same, prod_subset_prod_iff' (by simpa)] at k
  exact H (x', y') _ _ a b (s.trans k.1) (t.trans k.2)

end GaussianFoundations.Boxes
end
end

-- Places/Kakutani/Defs.lean
section
namespace GaussianFoundations.Places
open MeasureTheory
open scoped ENNReal

class Cone (D : Type) extends AddCommMonoid D, Lattice D where
  le_iff_exists_add {J K : D} : J ≤ K ↔ ∃ E, K = J + E
  translate_inf (J K E : D) : J + K ⊓ E = (J + K) ⊓ (J + E)
  le_of_add_le_add {J K E : D} : J + K ≤ J + E → K ≤ E
  size : D → ℝ
  size_add (J K : D) : size (J + K) = size J + size K
  size_strictMono : StrictMono size
  complete {J : ℕ → D} : Antitone J → ∃ K, (∀ n, K ≤ J n) ∧ Filter.Tendsto (fun n => size (J n)) .atTop (nhds (size K))

structure Spectrum (D : Type) [Cone D] where
  Ω : Type
  [topology : TopologicalSpace Ω]
  [measure : MeasureSpace Ω]
  [opensMeasurable : OpensMeasurableSpace Ω]
  [openPos : (volume : Measure Ω).IsOpenPosMeasure]
  semifinite {s : Set Ω} : MeasurableSet s → volume s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ volume t ≠ 0 ∧ volume t ≠ ∞
  ord : D → Ω → ℝ≥0∞
  continuous_ord (J) : Continuous (ord J)
  ord_add (J K v) : ord (J + K) v = ord J v + ord K v
  ord_inf (J K v) : ord (J ⊓ K) v = min (ord J v) (ord K v)
  ord_sup (J K v) : ord (J ⊔ K) v = max (ord J v) (ord K v)
  lintegral_ord (J) : ∫⁻ v, ord J v = ENNReal.ofReal (Cone.size J)
  exists_restrict (J) {s : Set Ω} : MeasurableSet s → ∃ K, ∀ᵐ v, ord K v = s.indicator (ord J) v
  exists_ord_ne {s : Set Ω} : IsOpen s → s.Nonempty → ∃ J, ∃ v ∈ s, ord J v ≠ 0
  exists_continuous {f : Ω → ℝ≥0∞} : Measurable f → ∃ g, Continuous g ∧ ∀ᵐ v, f v = g v

instance fgx310_1 : FoundationFieldType (@Spectrum.topology) := @Spectrum.topology
instance fgx310_2 : FoundationFieldType (@Spectrum.measure) := @Spectrum.measure
instance fgx310_3 : FoundationFieldType (@Spectrum.opensMeasurable) := @Spectrum.opensMeasurable
instance fgx310_4 : FoundationFieldType (@Spectrum.openPos) := @Spectrum.openPos

end GaussianFoundations.Places
end

