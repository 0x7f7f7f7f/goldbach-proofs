import Conjectures.Bsd.PortNeutralUnitary.A28

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- ClosedInf.lean
section
section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter Topology Set

lemma of_isClosed_inf_of_isGLB {L : Type*} [SemilatticeInf L] [TopologicalSpace L]
    [InfConvergenceClass L] {P : L → Prop} (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊓ y))
    {s : Set L} (hs : s.Nonempty) (hp : ∀ x ∈ s, P x)
    {a : L} (ha : IsGLB s a) : P a := by
  let t := {x | P x ∧ a ≤ x}
  have hst : s ⊆ t := fun x hx => ⟨hp x hx, ha.1 hx⟩
  have ht : IsGLB t a := ⟨fun _ hx => hx.2, fun _ h => ha.2 (fun _ hx => h (hst hx))⟩
  have : Nonempty t := (hs.mono hst).to_subtype
  have : IsCodirectedOrder t :=
    ⟨fun x y => ⟨⟨x.val ⊓ y.val, hi x.2.1 y.2.1, le_inf x.2.2 y.2.2⟩, inf_le_left, inf_le_right⟩⟩
  exact hc.mem_of_tendsto (InfConvergenceClass.tendsto_coe_atBot_isGLB _ _ ht)
    (Eventually.of_forall fun x => x.2.1)

lemma of_isClosed_sup_of_isLUB {L : Type*} [SemilatticeSup L] [TopologicalSpace L]
    [SupConvergenceClass L] {P : L → Prop} (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊔ y))
    {s : Set L} (hs : s.Nonempty) (hp : ∀ x ∈ s, P x)
    {a : L} (ha : IsLUB s a) : P a :=
  of_isClosed_inf_of_isGLB (L := Lᵒᵈ) hc hi hs hp ha
variable {L : Type*} [ConditionallyCompleteLattice L] [TopologicalSpace L]
variable {ι : Sort*} [Nonempty ι] {f : ι → L} {P : L → Prop}

lemma closed_ciInf [InfConvergenceClass L] (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊓ y))
    (hb : BddBelow (range f)) (hp : ∀ i, P (f i)) :
    P (⨅ i, f i) :=
  of_isClosed_inf_of_isGLB hc hi (range_nonempty f) (forall_mem_range.mpr hp) (isGLB_ciInf hb)

lemma closed_ciSup [SupConvergenceClass L] (hc : IsClosed {x | P x})
    (hi : ∀ ⦃x y⦄, P x → P y → P (x ⊔ y))
    (hb : BddAbove (range f)) (hp : ∀ i, P (f i)) :
    P (⨆ i, f i) :=
  of_isClosed_sup_of_isLUB hc hi (range_nonempty f) (forall_mem_range.mpr hp) (isLUB_ciSup hb)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end

-- C03.Clear.Basic.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Neutral
open Conjectures.Bsd.SeedC03.Coh.Clear
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} {A B : W.C.Ob} {X Y : W.G.Cut} {f : W.G.Arr}
namespace Neutral

lemma clear_bot (a : W.Neutral A) : W.Clear A ⊥ :=
  ⟨a.bundle.reg_bot, a, a.bundle.deg_bot⟩

lemma clear_full (a : W.Neutral A) : W.Clear A (W.η.ob A).full :=
  ⟨a.bundle.reg_full, a, (W.deg_full A).trans a.eq⟩

lemma le_deg_inf (a : W.Neutral A) (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) :=
  (W.supermod h k).trans (add_le_of_nonpos_right (a.le (h.sup k)))

lemma le_deg_sup (a : W.Neutral A) (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊔ Y) :=
  (W.supermod h k).trans (add_le_of_nonpos_left (a.le (h.inf k)))

lemma le_deg_map (a : W.Neutral A) (h : W.Reg A X) (i : W.Integral A B f) :
    W.deg A X ≤ W.deg B (f.map X) := by
  have H := W.map_supermod (W.lift_on A B f) h i.right.reg_bot
  rw [i.right.deg_bot, add_zero, bot_sup_eq, i.eta_lift] at H
  exact H.trans (add_le_of_nonpos_left (a.le (h.inf (i.reg_comap i.right.reg_bot))))

lemma le_deg_comap (a : W.Neutral A) (b : W.Neutral B) (h : W.Reg B Y)
    (i : W.Integral A B f) :
    W.deg B Y ≤ W.deg A (f.comap Y) := by
  have H := W.map_supermod (W.lift_on A B f) a.bundle.reg_full h
  rw [a.clear_full.eq, zero_add, i.eta_lift, inf_eq_right.mpr (i.reg_comap h).le] at H
  exact H.trans (add_le_of_nonpos_right (b.le (h.sup (i.reg_map a.bundle.reg_full))))
end Neutral

lemma isClosed_clear (W : Coh) [W.Metric] (A : W.C.Ob) : IsClosed {X | W.Clear A X} := by
  by_cases a : W.Neutral A
  · refine Eq.mp (congrArg IsClosed ?_) ((Metric.closed a.bundle).preimage
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))))
    ext X
    change (W.Reg A X ∧ 0 ≤ W.deg A X) ↔ W.Clear A X
    exact ⟨fun ⟨h, k⟩ => h.clear_of_nonneg a k, fun h => ⟨h.reg, h.eq.ge⟩⟩
  · exact (show {X | W.Clear A X} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr (fun _ h => a (Clear.neutral h))) ▸ isClosed_empty
namespace Clear

lemma inf (h : W.Clear A X) (k : W.Clear A Y) : W.Clear A (X ⊓ Y) :=
  (h.reg.inf k.reg).clear_of_nonneg h.neutral <| by
    simpa only [h.eq, k.eq, zero_add] using h.neutral.le_deg_inf h.reg k.reg

lemma sup (h : W.Clear A X) (k : W.Clear A Y) : W.Clear A (X ⊔ Y) :=
  (h.reg.sup k.reg).clear_of_nonneg h.neutral <| by
    simpa only [h.eq, k.eq, zero_add] using h.neutral.le_deg_sup h.reg k.reg

lemma map (h : W.Clear A X) (i : W.Integral A B f) (b : W.Neutral B) :
    W.Clear B (f.map X) :=
  (i.reg_map h.reg).clear_of_nonneg b (h.eq.ge.trans (h.neutral.le_deg_map h.reg i))

lemma comap (h : W.Clear B Y) (i : W.Integral A B f) (a : W.Neutral A) :
    W.Clear A (f.comap Y) :=
  (i.reg_comap h.reg).clear_of_nonneg a (h.eq.ge.trans (a.le_deg_comap h.neutral h.reg i))
variable [W.Metric] {ι : Sort*} [Nonempty ι] {u : ι → W.G.Cut}

lemma iInf (h : ∀ i, W.Clear A (u i)) : W.Clear A (⨅ i, u i) :=
  closed_ciInf (W.isClosed_clear A) (fun _ _ => Clear.inf) (OrderBot.bddBelow _) h

lemma iSup (h : ∀ i, W.Clear A (u i)) : W.Clear A (⨆ i, u i) :=
  closed_ciSup (W.isClosed_clear A) (fun _ _ => Clear.sup)
    ⟨_, Set.forall_mem_range.mpr (fun i => (h i).le)⟩ h
end Clear

lemma Integral.clear_ker (i : W.Integral A B f) (a : W.Neutral A) (b : W.Neutral B) :
    W.Clear A f.ker :=
  b.clear_bot.comap i a

lemma Integral.clear_im (i : W.Integral A B f) (a : W.Neutral A) (b : W.Neutral B) :
    W.Clear B f.im := by
  rw [← Arr.map_full i.on.src]
  exact a.clear_full.map i b

lemma Clear.sat_sup (h : W.Clear A X) (k : W.Clear A Y) :
    W.sat A (X ⊔ Y) = W.sat A X ⊔ W.sat A Y := by
  apply W.sat_eq_of_le (sup_le h.reg.sat_le k.reg.sat_le) (h.reg.eta_sup_sat k.reg)
  have v := W.charge.val (W.sat A X) (W.sat A Y)
  rw [← h.reg.sat_inf k.reg, W.charge_sat, W.charge_sat, W.charge_sat,
      (h.inf k).eq, h.eq, k.eq, zero_add, zero_add] at v
  rw [(h.sup k).eq, v]

lemma Clear.sat_map (h : W.Clear A X) {g : W.C.Arr} (hg : (Sheet.Arr.On g A B)) (b : W.Neutral B) :
    W.sat B ((W.η.arr g).map X) = g.map (W.sat A X) := by
  apply W.sat_eq_of_le (by exact le_trans (Arr.map_le_full g (W.sat A X)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (Arr.on_iff.mp hg).right) (le_refl B.full))) (h.reg.eta_map_sat hg.src)
  have i := W.integral_eta h.bundle b.bundle hg
  have k := i.clear_ker h.neutral b
  rw [(h.map i b).eq, W.charge.map_eq_gap (hg.src.symm ▸ h.reg.sat_le),
      Charge.gap, ← b.bundle.sat_ker hg, ← h.reg.sat_inf k.reg,
      W.charge_sat, W.charge_sat, h.eq, (h.inf k).eq, sub_self]

lemma Neutral.saturated_im (a : W.Neutral A) (b : W.Neutral B)
    {g : W.C.Arr} (hg : (Sheet.Arr.On g A B)) : W.Saturated B g.im := by
  have i := W.integral_eta a.bundle b.bundle hg
  have h := (a.clear_full.map i b).reg.saturated
  rwa [a.clear_full.sat_map hg b, W.sat_full, Arr.map_full hg.src] at h
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Slope.Neutral.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh)

abbrev N : Sheet := W.C.narrow W.Neutral

abbrev NIncl : W.N.Map W.C := W.C.narrowIncl W.Neutral

def νη : W.N.Map W.G := W.η.comp W.NIncl

instance : W.νη.Total := inferInstanceAs (W.η.comp W.NIncl).Total

instance : W.νη.PP := inferInstanceAs (W.η.comp W.NIncl).PP

theorem νη_ob (A : W.N.Ob) : W.νη.ob A = W.η.ob A.widen := rfl

theorem νη_arr (f : W.N.Arr) : W.νη.arr f = W.η.arr f.widen := rfl

theorem νη_cut (U : W.N.Cut) : W.νη.cut U = W.η.cut U.widen := rfl

instance : W.N.Length := W.νη.pullLength

instance : W.νη.LengthPreserving := W.νη.pullLength_lengthPreserving

@[simp] theorem r_widen (A : W.N.Ob) : W.r A.widen = A.rk :=
  W.νη.rk_ob (W.νη.dom_all A)

theorem neutral_widen (A : W.N.Ob) : W.Neutral A.widen := A.widen_property

theorem bundle_widen (A : W.N.Ob) : W.Bundle A.widen := A.widen_property.bundle

instance : W.N.Ranked := Ranked.ofPos fun A h => by
  rw [← W.r_widen A]
  exact (W.bundle_widen A).r_pos' fun e => h (Cut.widen_inj.mp e)

instance : W.νη.Reflects := W.νη.reflects_of_length

theorem saturated_widen {A : W.N.Ob} {U} (hu : U ≤ A.full) :
    W.Saturated A.widen U.widen :=
  ⟨hu, W.bundle_widen (A.quot U)⟩

theorem sat_νη {A : W.N.Ob} {U} (hu : U ≤ A.full) :
    W.sat A.widen (W.νη.cut U) = U.widen :=
  (W.saturated_widen hu).sat_eq rfl

theorem charge_widen {A : W.N.Ob} {U} (hu : U ≤ A.full) :
    W.charge U.widen = 0 :=
  ((W.neutral_widen A).sub_iff hu).mp (W.neutral_widen (A.sub U))

theorem clear_νη {A : W.N.Ob} {U} (hu : U ≤ A.full) :
    W.Clear A.widen (W.νη.cut U) :=
  ⟨⟨⟨W.bundle_widen A, W.νη.cut_le_fullT hu⟩, U.widen, hu, rfl⟩, W.neutral_widen A,
    ((W.saturated_widen hu).deg_eq rfl).trans (W.charge_widen hu)⟩
variable {W} {A : W.C.Ob} {X : W.G.Cut}

theorem Clear.narrow_sat (h : W.Clear A X) : (W.sat A X).Narrow W.Neutral :=
  (Cut.narrow_iff h.neutral h.reg.sat_le).mpr h.neutral_pre
open Classical in
def nCut (W : Coh) (A : W.C.Ob) (X : W.G.Cut) : W.N.Cut :=
  if h : (W.sat A X).Narrow W.Neutral then (W.sat A X).narrow h else ⊥

theorem Clear.widen_nCut (h : W.Clear A X) : (W.nCut A X).widen = W.sat A X := by
  rw [nCut, dite_eq_left h.narrow_sat, Cut.widen_narrow]

theorem Clear.νη_nCut (h : W.Clear A X) : W.νη.cut (W.nCut A X) = X := by
  rw [νη_cut, h.widen_nCut, h.reg.eta_sat]

theorem Clear.nCut_le (h : W.Clear A X) :
    W.nCut A X ≤ (A.narrow h.neutral).full := by
  rw [← Cut.widen_le_widen, h.widen_nCut]
  exact h.reg.sat_le
variable (W)

theorem nCut_νη {A : W.N.Ob} {U} (hu : U ≤ A.full) :
    W.nCut A.widen (W.νη.cut U) = U := by
  rw [← Cut.widen_inj, (W.clear_νη hu).widen_nCut, W.sat_νη hu]

theorem clear_iff_νη (A : W.N.Ob) (X) :
    W.Clear A.widen X ↔ ∃ U ≤ A.full, W.νη.cut U = X :=
  ⟨fun h => ⟨_, h.nCut_le, h.νη_nCut⟩, by rintro ⟨U,hu,rfl⟩; exact W.clear_νη hu⟩

instance [W.Metric] : W.N.Complete := by
  refine Complete.ofFiber fun A => ?_
  let f : Set.Iic A.full → W.G.Cut := fun U => W.νη.cut U
  have hf : Isometry f := Isometry.of_dist_eq fun U V =>
    W.νη.dist_cut (W.νη.dom_all A) U.property V.property
  have ran : Set.range f = {X | W.Clear A.widen X} := by
    ext X
    simp only [Set.mem_range, Set.mem_ofPred_eq, clear_iff_νη, f,
      Subtype.exists, Set.mem_Iic, exists_prop]
  rw [← completeSpace_coe_iff_isComplete, completeSpace_iff_isComplete_range hf.isUniformInducing,
    ran]
  exact Cut.isComplete ⟨_, fun _ h => h.le⟩ (W.isClosed_clear A.widen)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Slope.NeutralTensor.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh)

instance [W.Strict] : WideTag W.Neutral where
  tag h r := h.of_iso (Tag.enter_on _ r) (Tag.enter_iso _ r)
variable [W.Metric] [W.TensorCompat]

instance : WideTensor W.Neutral where
  one := W.neutral_one
  mul := Neutral.mul

noncomputable instance : W.νη.Sym :=
  inferInstanceAs (W.η.comp W.NIncl).Sym
variable [W.Strict]

instance : W.νη.Strict :=
  inferInstanceAs (W.η.comp W.NIncl).Strict

instance : W.N.ProductLength where
  len_one := by
    rw [← W.νη.len_cut (W.νη.dom_all 1) (by rw [Ob.full_one]), W.νη.cut_one]
    exact ProductLength.len_one
  len_mul {X Y} {U V} hu hv := by
    have p : U * V ≤ (X * Y).full := by rw [Ob.full_mul]; exact mul_le_mul' hu hv
    rw [← W.νη.len_cut (W.νη.dom_all _) hu,
      ← W.νη.len_cut (W.νη.dom_all _) hv,
      ← W.νη.len_cut (W.νη.dom_all _) p, W.νη.cut_mul]
    exact ProductLength.len_mul (W.νη.cut_le_fullT hu) (W.νη.cut_le_fullT hv)

instance : W.N.Biexact := ProductLength.biexact
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Lit.Here.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
variable (W : Coh) [W.Here]
@[simp] alias place_weightPort := Conjectures.Bsd.SeedC03.Coh.place_weight
namespace Map
variable {W} {V : Coh} [V.Here]
end Map
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- Hub.Spect.Defs.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Tensor] [C.Rectangle] {n : ℕ}

def spectCut (T P : C.Ob) (D : C.Cut) (K : Fin n → C.Cut)
    (X : C.Ob) (M : C.Cut) (Z : Fin n → C.Cut) : C.Cut :=
  Finset.univ.fold (· ⊓ ·) (D * X.full ⊓ T.full * M)
    fun j => T.cross (P*X) (K j) (Z j)

structure SpectBound [C.Length] (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut)
    (r : ℝ) : Prop where
  d_le : D ≤ (T * P).full
  k_le (j) : K j ≤ T.full
  k'_le (j) : K' j ≤ T.full
  bound (X : C.Ob) (M : C.Cut) (Z : Fin n → C.Cut)
      (hM : M ≤ (P * X).full) (hZ : ∀ j, Z j ≤ (P * X).full) :
    |len (spectCut T P D K X M Z) - len (spectCut T P D K' X M Z)| ≤ r * X.rk
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Hub.Sat.Defs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Filter

abbrev Pin := Conjectures.Bsd.RadcomC06Faithful.Pin
section Near
variable (W : Coh) [W.Strict]

abbrev Fix (F : Strong W W) : Pin W → Prop := Conjectures.Bsd.RadcomC06Faithful.Fix W F
def near : Filter (Strong W W) where
  sets := {s | ∃ P : Set (Pin W), Small.{0} P ∧ ∀ F, (∀ p ∈ P, W.Fix F p) → F ∈ s}
  univ_sets := ⟨∅, inferInstance, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro X Y ⟨P,h,H⟩ hXY
    exact ⟨P,h,fun F hF => hXY (H F hF)⟩
  inter_sets := by
    rintro X Y ⟨P,h,H⟩ ⟨Q,k,K⟩
    refine ⟨P ∪ Q,inferInstance,fun F hF => ⟨H F ?_, K F ?_⟩⟩
    · exact fun p hp => hF p (Or.inl hp)
    · exact fun p hp => hF p (Or.inr hp)

lemma near_forall {ι : Type*} [Small.{0} ι] {P : Strong W W → ι → Prop}
    (h : ∀ i, ∀ᶠ F in W.near, P F i) :
    ∀ᶠ F in W.near, ∀ i, P F i := by
  change ∀ i, ∃ s : Set (Pin W), Small.{0} s ∧ ∀ F, (∀ p ∈ s, W.Fix F p) → P F i at h
  choose s hs h using h
  exact ⟨⋃ i, s i, inferInstance, fun F hF i =>
    h i F (fun p hp => hF p (Set.mem_iUnion.mpr ⟨i,hp⟩))⟩

lemma near_pin (p : Pin W) : ∀ᶠ F in W.near, W.Fix F p :=
  ⟨{p}, inferInstance, fun _ h => h p rfl⟩

lemma near_g_ob (x : W.G.Ob) : ∀ᶠ F in W.near, F.g.ob x = x :=
  W.near_pin (.g_ob x)

lemma near_g_arr (x : W.G.Arr) : ∀ᶠ F in W.near, F.g.arr x = x :=
  W.near_pin (.g_arr x)

lemma near_g_cut (x : W.G.Cut) : ∀ᶠ F in W.near, F.g.cut x = x :=
  W.near_pin (.g_cut x)

lemma near_c_ob (x : W.C.Ob) : ∀ᶠ F in W.near, F.c.ob x = x :=
  W.near_pin (.c_ob x)

lemma near_c_arr (x : W.C.Arr) : ∀ᶠ F in W.near, F.c.arr x = x :=
  W.near_pin (.c_arr x)

lemma near_c_cut (x : W.C.Cut) : ∀ᶠ F in W.near, F.c.cut x = x :=
  W.near_pin (.c_cut x)
end Near
open Cardinal hiding mk

structure Weight (V : Coh) (k : Cardinal.{1}) : Prop where
  bundle : ∃ s : Set V.C.Ob, #s ≤ k ∧ (∀ A ∈ s, V.Bundle A) ∧
    ∀ A, V.Bundle A → ∃ B ∈ s, ∃ f : V.C.Arr, ((Sheet.Arr.On f A B)) ∧ f.Iso
  cut (A) : V.Bundle A → #(Set.Iic (V.η.ob A).full) ≤ k

structure SaturationCard (k : Cardinal.{1}) : Prop where
  infinite : ℵ₀ ≤ k
  big (I : Type) : Cardinal.lift.{1} #I ≤ k
  pow (I : Type) : k ^ (Cardinal.lift.{1} #I) ≤ k
variable {W V : Coh}

def Strong.SpectAt [W.Strict] [V.Strict] (F : Strong W V) (T P : W.G.Ob) : Prop :=
  ∀ ⦃n⦄ ⦃D⦄ ⦃K K' : Fin n → W.G.Cut⦄ ⦃r⦄, SpectBound T P D K K' r →
    SpectBound (F.g.ob T) (F.g.ob P) (F.g.cut D) (F.g.cut ∘ K) (F.g.cut ∘ K') r

def Strong.Spect [W.Strict] [V.Strict] (F : Strong W V) : Prop :=
  ∀ ⦃T P⦄, W.Bundle T → W.Bundle P → F.SpectAt (W.η.ob T) (W.η.ob P)
variable [W.Core] [V.Core]

structure Return (F : Strong W V) (D : Coh) [D.Core] [D.Dense] [D.Trimmed] where
  up : Strong W D
  via : Strong D V
  [trim : via.Trim]
  out : via.CompEq up F
  back : Strong D W
  spect : back.Spect
  roundtrip : Strong W W
  roundtrip_eq : back.CompEq up roundtrip
instance instReturntrimPort {F : Strong W V} {D : Coh} [D.Core] [D.Dense] [D.Trimmed] (z : Return F D) : z.via.Trim := z.trim

def Returns (F : Strong W V) : Prop :=
  ∀ ⦃P : Strong W W → Prop⦄, (∀ᶠ g in W.near, P g) →
    ∃ (D : Coh) (_ : D.Core) (_ : D.Dense) (_ : D.Trimmed) (r : Return F D),
      P r.roundtrip

structure MonsterAt (W : Coh) [W.Core] (k : Cardinal.{1}) : Prop extends SaturationCard k where
  weight : W.Weight k
  returns {V : Coh} [V.Core] (F : Strong W V) : F.Spect → V.Weight k → Returns F

class Monster (W : Coh) [W.Core] : Prop where
  some : ∃ k, W.MonsterAt k

theorem fromDeskSpect {W V : Coh} [W.Strict] [V.Strict] (F : Strong W V)
    (h : Conjectures.Bsd.RadcomC06Faithful.StrongSpect F) : F.Spect := by
  intro T P ht hp n D K K' r b
  have a := h ht hp (n := n) (D := D) (K := K) (K' := K') (r := r)
    ⟨b.d_le, b.k_le, b.k'_le, b.bound⟩
  exact ⟨a.d_le, a.k_le, a.k'_le, a.bound⟩

theorem toDeskSpect {W V : Coh} [W.Strict] [V.Strict] (F : Strong W V)
    (h : F.Spect) : Conjectures.Bsd.RadcomC06Faithful.StrongSpect F := by
  intro T P ht hp n D K K' r b
  have a := h ht hp (n := n) (D := D) (K := K) (K' := K') (r := r)
    ⟨b.d_le, b.k_le, b.k'_le, b.bound⟩
  exact ⟨a.d_le, a.k_le, a.k'_le, a.bound⟩

theorem monsterOnNeutral (W : Coh) [W.Core] [m : Conjectures.Bsd.RadcomC06Faithful.Monster W] :
    W.Monster := by
  obtain ⟨k, a⟩ := m.some
  refine ⟨k, ⟨⟨a.infinite, a.big, a.pow⟩, ⟨a.weight.bundle, a.weight.cut⟩, ?_⟩⟩
  intro V _ F s w P ev
  obtain ⟨D, c, d, t, r, p⟩ :=
    a.returns F (toDeskSpect F s) ⟨w.bundle, w.cut⟩ (P := P) ev
  letI : r.via.Trim := r.trim
  exact ⟨D, c, d, t, ⟨r.up, r.via, r.out, r.back, fromDeskSpect r.back r.spect,
    r.roundtrip, r.roundtrip_eq⟩, p⟩

class SatTheory : Prop where
  exists_sat (W : Coh) [W.Core] [W.Dense] [W.Trimmed] :
    ∃ (V : Coh) (_ : V.Core) (_ : V.Dense) (_ : V.Trimmed) (_ : V.Monster),
      Nonempty (Strong W V)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C06.Split.Theory.lean
section
section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

class SplittingTheory : Prop where
  splitting (W : Coh) [W.Here] [W.Dense] [W.Trimmed] [W.Scaled] [W.Monster] : Splitting W.N
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end

-- C06.Split.Retention.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet

def cyl {C : Sheet} [C.Tensor] [C.Rectangle] (B P Q : C.Ob) (x : C.Cut) : C.Cut :=
  (Q.swap P * B.id).map (Q.full * x)
variable {W : Coh}

def cellLaw (P : W.C.Ob) (x y : W.G.Cut) : SLaw := ((W.D P).interval x y).slope

abbrev gen (P : W.C.Ob) : W.G.Ob := W.η.ob P

abbrev gcyl (B P Q : W.C.Ob) : W.G.Cut → W.G.Cut := cyl (gen B) (gen P) (gen Q)

def rect (B P Q : W.C.Ob) (x y : W.G.Cut) : W.G.Cut :=
  gcyl B P Q x ⊓ (gen P).full * y

structure Retention (B : W.C.Ob) where
  Keep : W.C.Ob → W.G.Cut → Prop
namespace Retention
variable {B : W.C.Ob} (R : Retention B)

structure Good : Prop where
  anchor : W.Bundle B
  slope : W.slope B = 1
  bundle {P x} : R.Keep P x → W.Bundle P
  reg {P x} : R.Keep P x → W.Reg (P*B) x
  old {P x} : W.Reg P x → R.Keep P (x * (gen B).full)
  inf {P x y} : R.Keep P x → R.Keep P y → R.Keep P (x ⊓ y)
  sup {P x y} : R.Keep P x → R.Keep P y → R.Keep P (x ⊔ y)
  left {P Q x} : W.Bundle P → R.Keep Q x → R.Keep (P*Q) ((gen P).full * x)
  map {P Q g x} : W.Integral P Q g → R.Keep P x → R.Keep Q ((g * (gen B).id).map x)
  closed {P} : W.Bundle P →
    IsClosed {z : W.G.Cut × ℝ | R.Keep P z.1 ∧ z.2 ≤ W.deg (P*B) z.1}
  opt {P x y} : R.Keep P x → R.Keep P y → x ≤ y → ∀ t,
    ∃ z : Set.Icc x y, R.Keep P z ∧ ((W.D (P*B)).interval x y).Opt t z
  grid {P Q x x' y y'} :
    R.Keep P x → R.Keep P x' → x ≤ x' → R.Keep Q y → R.Keep Q y' → y ≤ y' →
    cellLaw (P*Q*B) (rect B P Q x y' ⊔ rect B P Q x' y) (rect B P Q x' y') =
      cellLaw (P*B) x x' * cellLaw (Q*B) y y'

structure Back (P : W.C.Ob) (f : W.G.Cut → W.G.Cut) : Prop where
  reg {x} : R.Keep P x → W.Reg P (f x)
  deg {x} : R.Keep P x → W.deg P (f x) = W.deg (P*B) x
  length {x} : R.Keep P x → len (f x) = len x
  sup {x y} : R.Keep P x → R.Keep P y → f (x ⊔ y) = f x ⊔ f y
  inf {x y} : R.Keep P x → R.Keep P y → f (x ⊓ y) = f x ⊓ f y

def Returns : Prop :=
  ∀ ⦃P Q⦄, W.Bundle P → W.Bundle Q →
    ∀ {I : Type} (old : I → W.G.Cut), (∀ i, W.Reg (P*Q) (old i)) →
      ∃ f g, R.Back P f ∧ R.Back (P*Q) g ∧
        (∀ i, g (old i * (gen B).full) = old i) ∧
        (∀ x, R.Keep P x → g (gcyl B P Q x) = f x * (gen Q).full) ∧
        (P = Q → ∀ x, R.Keep P x → g ((gen P).full * x) = (gen P).full * f x)
end Retention

def ReturnsRetained (W : Coh) : Prop :=
  ∀ {B : W.C.Ob} (R : Retention B), R.Good → R.Returns
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C06.Split.Cylinder.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Sheet.Ob Sheet.Cut Sheet.Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {P P' B B' Q : C.Ob} {x y : C.Cut}

theorem cyl_le_full (B P Q : C.Ob) (x : C.Cut) :
    cyl B P Q x ≤ (P * Q * B).full := by
  unfold cyl
  exact le_trans (map_le_full (Q.swap P * B.id) (Q.full * x)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (P * Q * B).full) (Eq.trans (tgt_mul (Q.swap P) B.id) (Eq.trans (Eq.trans (congrArg (fun x => x * B.id.tgt) (tgt_swap Q P)) (congrArg (fun x => P * Q * x) (tgt_id B))) (mul_assoc P Q B)))) (congrArg (fun x => (P * (Q * B)).full ≤ x.full) (mul_assoc P Q B))) (le_refl (P * (Q * B)).full))

theorem cyl_eq (hx : x ≤ (P * B).full) (Q : C.Ob) :
    cyl B P Q x = (P.id * B.swap Q).map (x * Q.full) := by
  rw [cyl, ← map_swap_mul hx le_rfl, ← map_comp, swap_mul_left]
  (focus (rewrite [← comp_assoc, ← comp_mul_id, swap_swap, ← id_mul, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul P.id (B.swap Q)) (Eq.trans (congrArg (fun x => x * (B.swap Q).tgt) (tgt_id P)) (congrArg (fun x => P * x) (tgt_swap B Q)))) (Eq.symm (mul_assoc P Q B)); exact Eq.trans (tgt_swap P Q) (Eq.symm (src_swap Q P)); try with_reducible rfl))

@[simp] theorem cyl_bot (B P Q : C.Ob) : cyl B P Q ⊥ = ⊥ := by simp [cyl]

theorem cyl_prod (hx : x ≤ P.full) (hy : y ≤ B.full) (Q : C.Ob) :
    cyl B P Q (x * y) = x * Q.full * y := by
  (focus (rewrite [cyl, ← mul_assoc, map_mul_id, map_swap_mul]; rotate_left; exact le_refl Q.full; exact hx; exact Eq.mpr (congrArg (fun x_1 => Q.full * x ≤ x_1.full) (src_swap Q P)) (mul_le_full (le_refl Q.full) hx); exact hy; try with_reducible rfl))

@[simp] theorem cyl_full (B P Q : C.Ob) :
    cyl B P Q (P * B).full = (P * Q * B).full := by
  rw [full_mul, cyl_prod le_rfl le_rfl, ← full_mul, ← full_mul]

theorem cyl_one (hx : x ≤ (P * B).full) : cyl B P 1 x = x := by
  (focus (rewrite [cyl, full_one, one_mul, swap_one_left, ← id_mul, map_id, inf_of_le_left]; rotate_left; exact hx; try with_reducible rfl))

theorem cyl_mono (h : x ≤ y) : cyl B P Q x ≤ cyl B P Q y :=
  map_mono _ (mul_le_mul' le_rfl h)

theorem cyl_sup (B P Q : C.Ob) (x y : C.Cut) :
    cyl B P Q (x ⊔ y) = cyl B P Q x ⊔ cyl B P Q y := by
  unfold cyl
  rw [mul_sup_cut, map_sup]

theorem cyl_inf [C.FlatRects] (hx : x ≤ (P * B).full) (hy : y ≤ (P * B).full) (Q : C.Ob) :
    cyl B P Q (x ⊓ y) = cyl B P Q x ⊓ cyl B P Q y := by
  unfold cyl
  (focus (rewrite [mul_inf_cut le_rfl hx hy, Arr.Mono.map_inf]; rotate_left; exact Iso.mono (Iso.mul (iso_swap Q P) (iso_id B)); try with_reducible rfl))

theorem cyl_mul_right (hx : x ≤ (P * B).full) (hy : y ≤ B'.full) (Q : C.Ob) :
    cyl (B * B') P Q (x * y) = cyl B P Q x * y := by
  unfold cyl
  (focus (rewrite [id_mul, ← mul_assoc, ← mul_assoc, map_mul_id]; rotate_left; exact Eq.mpr (congrArg (fun x_1 => Q.full * x ≤ x_1.full) (Eq.trans (src_mul (Q.swap P) B.id) (Eq.trans (Eq.trans (congrArg (fun x => x * B.id.src) (src_swap Q P)) (congrArg (fun x => Q * P * x) (src_id B))) (mul_assoc Q P B)))) (mul_le_full (le_refl Q.full) hx); exact hy; try with_reducible rfl))

private theorem rotate {X Y Z : C.Ob} {U V : C.Cut} (h : U*V ≤ ((X*Y)*Z).full) :
    U*V ≤ (X*(Y*Z)).full := by rw [← mul_assoc]; exact h

theorem cyl_mul_left (hx : x ≤ P.full) (hy : y ≤ (P' * B).full) (Q : C.Ob) :
    cyl B (P * P') Q (x * y) = x * cyl B P' Q y := by
  (focus (rewrite [cyl_eq, cyl_eq, id_mul, mul_assoc, mul_assoc, map_id_mul]; rotate_left; exact hx; exact Eq.mpr (congrArg (fun x => y * Q.full ≤ x.full) (Eq.trans (src_mul P'.id (B.swap Q)) (Eq.trans (congrArg (fun x => x * (B.swap Q).src) (src_id P')) (congrArg (fun x => P' * x) (src_swap B Q))))) (wt_mul_rotation (mul_le_full hy (le_refl Q.full))); exact hy; exact Eq.mpr (congrArg (fun x_1 => x * y ≤ x_1.full) (mul_assoc P P' B)) (mul_le_full hx hy); try with_reducible rfl))

theorem cyl_cyl (hx : x ≤ (P * B).full) (Q R : C.Ob) :
    cyl B (P * Q) R (cyl B P Q x) = cyl B P (Q * R) x := by
  (focus (rewrite [cyl_eq, cyl_eq, ← map_mul_id (Y := R), ← map_comp]; rotate_left; exact Eq.mpr (congrArg (fun x_1 => x * Q.full ≤ x_1.full) (Eq.trans (src_mul P.id (B.swap Q)) (Eq.trans (congrArg (fun x => x * (B.swap Q).src) (src_id P)) (congrArg (fun x => P * x) (src_swap B Q))))) (wt_mul_rotation (mul_le_full hx (le_refl Q.full))); exact le_refl R.full; exact hx; exact cyl_le_full B P Q x; try with_reducible rfl))
  (focus (rewrite [cyl_eq, full_mul, swap_mul_right, id_mul_comp, id_mul]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul (B.swap Q) R.id) (Eq.trans (Eq.trans (congrArg (fun x => x * R.id.tgt) (tgt_swap B Q)) (congrArg (fun x => Q * B * x) (tgt_id R))) (mul_assoc Q B R))) (Eq.symm (Eq.trans (src_mul Q.id (B.swap R)) (Eq.trans (congrArg (fun x => x * (B.swap R).src) (src_id Q)) (congrArg (fun x => Q * x) (src_swap B R))))); exact hx; try with_reducible rfl))
  simp only [mul_assoc]

theorem cyl_cyl' (hx : x ≤ (P * B).full) (Q R : C.Ob) :
    cyl (R * B) P Q (cyl B P R x) = cyl B P (Q * R) x := by
  unfold cyl
  (focus (rewrite [← map_id_mul (X := Q), ← map_comp, full_mul, swap_mul_left, comp_mul_id, id_mul]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul Q.id (R.swap P)) (Eq.trans (congrArg (fun x => x * (R.swap P).tgt) (tgt_id Q)) (congrArg (fun x => Q * x) (tgt_swap R P)))) (Eq.symm (Eq.trans (src_mul (Q.swap P) R.id) (Eq.trans (Eq.trans (congrArg (fun x => x * R.id.src) (src_swap Q P)) (congrArg (fun x => Q * P * x) (src_id R))) (mul_assoc Q P R)))); exact le_refl Q.full; exact Eq.mpr (congrArg (fun x_1 => R.full * x ≤ x_1.full) (Eq.trans (src_mul (R.swap P) B.id) (Eq.trans (Eq.trans (congrArg (fun x => x * B.id.src) (src_swap R P)) (congrArg (fun x => R * P * x) (src_id B))) (mul_assoc R P B)))) (mul_le_full (le_refl R.full) hx); try with_reducible rfl))
  simp only [mul_assoc]

theorem map_swap_cyl (hx : x ≤ (P * B).full) (Q : C.Ob) :
    (P.swap Q * B.id).map (cyl B P Q x) = Q.full * x := by
  (focus (rewrite [cyl, ← map_comp, ← comp_mul_id, swap_swap, ← id_mul, map_id, inf_of_le_left]; rotate_left; exact Eq.mpr (congrArg (fun x_1 => Q.full * x ≤ x_1.full) (mul_assoc Q P B)) (mul_le_full (le_refl Q.full) hx); exact Eq.trans (tgt_swap Q P) (Eq.symm (src_swap P Q)); try with_reducible rfl))

theorem map_cyl {f g : C.Arr} (hf : (Sheet.Arr.On f P P')) (hg : (Sheet.Arr.On g B B'))
    (hx : x ≤ (P * B).full) (Q : C.Ob) :
    (f * Q.id * g).map (cyl B P Q x) = cyl B' P' Q ((f * g).map x) := by
  unfold cyl
  (focus (rewrite [← map_id_mul (X := Q), ← mul_assoc Q.id, ← map_comp, ← map_comp,
    ← comp_mul_comp, ← comp_mul_comp, swap_nat_on (show (Sheet.Arr.On Q.id Q Q) by exact on_iff.mpr ⟨src_id Q, tgt_id Q⟩) hf,
    comp_id, id_comp]; rotate_left; exact (on_iff.mp hg).right; exact (on_iff.mp hg).left; exact Eq.trans (Eq.trans (tgt_mul Q.id f) (Eq.trans (congrArg (fun x => x * f.tgt) (tgt_id Q)) (congrArg (fun x => Q * x) (on_iff.mp hf).right))) (Eq.symm (src_swap Q P')); exact Eq.trans (on_iff.mp hg).right (Eq.symm (src_id B')); exact Eq.trans (tgt_swap Q P) (Eq.symm (Eq.trans (src_mul f Q.id) (Eq.trans (congrArg (fun x => x * Q.id.src) (on_iff.mp hf).left) (congrArg (fun x => P * x) (src_id Q))))); exact Eq.trans (tgt_id B) (Eq.symm (on_iff.mp hg).left); exact le_refl Q.full; exact le_trans hx (Eq.mpr (congrArg (fun x => (P * B).full ≤ x.full) (Eq.trans (src_mul f g) (Eq.trans (congrArg (fun x => x * g.src) (on_iff.mp hf).left) (congrArg (fun x => P * x) (on_iff.mp hg).left)))) (le_refl (P * B).full)); try with_reducible rfl))

theorem map_spec_cyl_eq {Q' : C.Ob} {k : C.Arr} (hk : (Sheet.Arr.On k Q Q'))
    (hx : x ≤ (P * B).full) :
    (P.id * k * B.id).map (cyl B P Q x) =
      (Q'.swap P * B.id).map (k.im * x) := by
  (focus (rewrite [cyl, ← map_comp, ← comp_mul_id, ← swap_nat_on hk (show (Sheet.Arr.On P.id P P) by exact on_iff.mpr ⟨src_id P, tgt_id P⟩),
    comp_mul_id, map_comp, mul_assoc k, ← id_mul, map_mul_id]; rotate_left; exact Eq.mpr (congrArg (fun x => Q.full ≤ x.full) (on_iff.mp hk).left) (le_refl Q.full); exact hx; exact Eq.trans (Eq.trans (tgt_mul k P.id) (Eq.trans (congrArg (fun x => x * P.id.tgt) (on_iff.mp hk).right) (congrArg (fun x => Q' * x) (tgt_id P)))) (Eq.symm (src_swap Q' P)); exact Eq.trans (tgt_swap Q P) (Eq.symm (Eq.trans (src_mul P.id k) (Eq.trans (congrArg (fun x => x * k.src) (src_id P)) (congrArg (fun x => P * x) (on_iff.mp hk).left)))); try with_reducible rfl))
  rw [← hk.src]
  rfl

theorem map_spec_cyl {Q' : C.Ob} {k : C.Arr} (hk : (Sheet.Arr.On k Q Q'))
    (hx : x ≤ (P * B).full) :
    (P.id * k * B.id).map (cyl B P Q x) ≤ cyl B P Q' x := by
  rw [map_spec_cyl_eq hk hx, cyl]
  exact map_mono _ (mul_le_mul' (by exact le_trans (im_le_full k) (Eq.mpr (congrArg (fun x => x.full ≤ Q'.full) (on_iff.mp hk).right) (le_refl Q'.full))) le_rfl)

theorem map_epi_spec_cyl {Q' : C.Ob} {k : C.Arr} (hk : (Sheet.Arr.On k Q Q')) (he : k.Epi)
    (hx : x ≤ (P * B).full) :
    (P.id * k * B.id).map (cyl B P Q x) = cyl B P Q' x := by
  rw [map_spec_cyl_eq hk hx, he.im, hk.tgt]; rfl
variable [C.Length]

omit [C.Tensor] [C.Rectangle] in
theorem dist_map_mono {f : C.Arr} (hf : f.Mono) (hx : x ≤ f.src.full) (hy : y ≤ f.src.full) :
    dist (f.map x) (f.map y) = dist x y := by
  (focus (rewrite [Cut.dist_eq, Cut.dist_eq, d1_eq_sub, d1_eq_sub, ← map_sup, ← hf.map_inf,
    hf.len_map, hf.len_map]; rotate_left; exact le_trans inf_le_left hx; exact sup_le hx hy; try with_reducible rfl))
variable [C.ProductLength]

theorem len_cyl (hx : x ≤ (P * B).full) (Q : C.Ob) :
    len (cyl B P Q x) = len x * Q.rk := by
  (focus (rewrite [cyl, Arr.Mono.len_map, Cut.len_mul le_rfl hx]; rotate_left; exact Iso.mono (Iso.mul (iso_swap Q P) (iso_id B)); exact Eq.mpr (congrArg (fun x_1 => Q.full * x ≤ x_1.full) (Eq.trans (src_mul (Q.swap P) B.id) (Eq.trans (Eq.trans (congrArg (fun x => x * B.id.src) (src_swap Q P)) (congrArg (fun x => Q * P * x) (src_id B))) (mul_assoc Q P B)))) (mul_le_full (le_refl Q.full) hx); try with_reducible rfl))
  exact mul_comm _ _

theorem dist_cyl (hx : x ≤ (P * B).full) (hy : y ≤ (P * B).full) (Q : C.Ob) :
    dist (cyl B P Q x) (cyl B P Q y) = dist x y * Q.rk := by
  (focus (rewrite [cyl, cyl, dist_map_mono, Cut.dist_mul_left le_rfl hx hy]; rotate_left; exact Iso.mono (Iso.mul (iso_swap Q P) (iso_id B)); exact Eq.mpr (congrArg (fun x_1 => Q.full * x ≤ x_1.full) (Eq.trans (src_mul (Q.swap P) B.id) (Eq.trans (Eq.trans (congrArg (fun x => x * B.id.src) (src_swap Q P)) (congrArg (fun x => Q * P * x) (src_id B))) (mul_assoc Q P B)))) (mul_le_full (le_refl Q.full) hx); exact Eq.mpr (congrArg (fun x => Q.full * y ≤ x.full) (Eq.trans (src_mul (Q.swap P) B.id) (Eq.trans (Eq.trans (congrArg (fun x => x * B.id.src) (src_swap Q P)) (congrArg (fun x => Q * P * x) (src_id B))) (mul_assoc Q P B)))) (mul_le_full (le_refl Q.full) hy); try with_reducible rfl))
  exact mul_comm _ _
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- C06.Split.Descent.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Filter Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Sheet.Cut Sheet.Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology
variable {W : Coh}

theorem gen_mul [W.Strict] (P A : W.C.Ob) : gen (P*A) = gen P * gen A := by
  have hs := (W.η.splits.split_on P A).src.symm
  change _ = (W.η.split P A).src at hs
  rw [Map.StrictMul.split_id P A (Map.Total.all _) (Map.Total.all _), Ob.src_id] at hs
  exact hs

structure Spectator (B : W.C.Ob) : Prop where
  neutral : W.Neutral B
  rank : W.r B = 1

def cost (P A : W.C.Ob) (x : W.G.Cut) (B : W.C.Ob) (y : W.G.Cut) : ℝ :=
  dist (x * (gen B).full) (gcyl B P A y)

structure ExactDesc (W : Coh) : Prop where
  descend {P B : W.C.Ob} {y : W.G.Cut} :
    W.Neutral P → Spectator B → W.Clear (P*B) y →
    y * (gen B).full = gcyl B P B y →
      ∃ z, W.Clear P z ∧ y = z * (gen B).full

structure QuantDesc (W : Coh) : Prop where
  descend {P A : W.C.Ob} {x : W.G.Cut} :
    W.Neutral P → W.Neutral A → W.Clear (P*A) x →
    ∃ z, W.Clear P z ∧ dist x (z * (gen A).full) * W.r A ≤ cost P A x A x

structure DescLimits (W : Coh) : Prop where
  mul {P A} : W.Neutral P → W.Neutral A → W.Neutral (P*A)
  clear_bot {P} : W.Neutral P → W.Clear P ⊥
  clear_inf_sup {P x y} : W.Neutral P → W.Clear P x → W.Clear P y →
    W.Clear P (x ⊓ y) ∧ W.Clear P (x ⊔ y)
  right {P Q x} : W.Neutral P → W.Neutral Q → W.Clear P x →
    W.Clear (P*Q) (x * (gen Q).full)
  cyl {P B y} : W.Neutral P → W.Neutral B → W.Clear (P*B) y →
    W.Clear (P*B*B) (gcyl B P B y)
  scale {r : ℝ} : 0 < r → ∃ S, W.Neutral S ∧ W.r S = r
  limit {P A x} : W.Neutral P → W.Neutral A → W.Clear (P*A) x →
    ∀ (B : ℕ → W.C.Ob) (y : ℕ → W.G.Cut),
    (∀ n, Spectator (B n)) → (∀ n, W.Clear (P*B n) (y n)) →
    ∃ B' y', Spectator B' ∧ W.Clear (P*B') y' ∧
      ∃ f : Filter ℕ, f.NeBot ∧ f ≤ atTop ∧
        Tendsto (fun n => len (y n)) f (𝓝 (len y')) ∧
        Tendsto (fun n => cost P A x (B n) (y n)) f (𝓝 (cost P A x B' y'))

end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
variable {W : Coh}
theorem PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Clear.split_le_mul [W.Strict] {P A : W.C.Ob} {x} (hx : W.Clear (P*A) x) :
    x ≤ (gen P * gen A).full := gen_mul P A ▸ hx.le
end
end
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Filter Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.DescProof
open Sheet Sheet.Cut Sheet.Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology
variable {W : Coh} {P A B : W.C.Ob} {x y : W.G.Cut}

private def options (P A : W.C.Ob) (x : W.G.Cut) : Set (ℝ × ℝ) :=
  {z | ∃ B y, Spectator B ∧ W.Clear (P*B) y ∧ z = (cost P A x B y, len y)}

private theorem compact (lim : DescLimits W) (hP : W.Neutral P) (hA : W.Neutral A)
    (hx : W.Clear (P*A) x) : IsCompact (options P A x) := by
  refine isCompact_iff_isSeqCompact.mpr ?_
  intro z hz
  choose b y hb hy e using hz
  obtain ⟨b', y', hb', hy', f, hf, ht, hl, hc⟩ := lim.limit hP hA hx b y hb hy
  refine ⟨_, ⟨b', y', hb', hy', rfl⟩, MapClusterPt.tendsto_subseq ?_⟩
  rw [funext e]
  exact (hc.prodMk_nhds hl).mapClusterPt.mono ht

private structure Best (P A : W.C.Ob) (x : W.G.Cut) (B : W.C.Ob) (y : W.G.Cut) : Prop where
  spec : Spectator B
  clear : W.Clear (P*B) y
  min {B' y'} : Spectator B' → W.Clear (P*B') y' → cost P A x B y ≤ cost P A x B' y'
  minor {B' y'} : Spectator B' → W.Clear (P*B') y' →
    cost P A x B' y' ≤ cost P A x B y → len y ≤ len y'

private theorem best (lim : DescLimits W) (hP : W.Neutral P) (hA : W.Neutral A)
    (hx : W.Clear (P*A) x) : ∃ B y, Best P A x B y := by
  obtain ⟨S, hS, eS⟩ := lim.scale (show (0 : ℝ) < 1 from one_pos)
  have h := compact lim hP hA hx
  obtain ⟨z, hz, hzmin⟩ := h.exists_isMinOn
    ⟨_, S, ⊥, ⟨hS, eS⟩, lim.clear_bot (lim.mul hP hS), rfl⟩ continuous_fst.continuousOn
  obtain ⟨_, ⟨⟨B, y, hB, hy, rfl⟩, hle⟩, hmin⟩ :=
    (h.inter_right (isClosed_le continuous_fst (continuous_const (y := z.1)))).exists_isMinOn
      ⟨z, hz, le_refl z.1⟩ continuous_snd.continuousOn
  change cost _ _ _ _ _ ≤ z.1 at hle
  exact ⟨B, y, hB, hy,
    fun hs hc => hle.trans (hzmin ⟨_, _, hs, hc, rfl⟩),
    fun hs hc hcst => hmin ⟨⟨_, _, hs, hc, rfl⟩, hcst.trans hle⟩⟩
variable [W.Strict]

private theorem cost_right (hx : W.Clear (P*A) x) (hy : W.Clear (P*B) y) (D : W.C.Ob) :
    cost P A x (B*D) (y * (gen D).full) = cost P A x B y * W.r D := by
  unfold cost gcyl
  rw [gen_mul, cyl_mul_right hy.split_le_mul le_rfl, full_mul, ← mul_assoc,
    dist_mul_right (mul_le_full hx.split_le_mul le_rfl) (cyl_le_full ..) le_rfl]
  rfl

private theorem cost_left (hx : W.Clear (P*A) x) (hy : W.Clear (P*B) y) (D : W.C.Ob) :
    cost P A x (D*B) (gcyl B P D y) = cost P A x B y * W.r D := by
  unfold cost gcyl
  rw [gen_mul, cyl_cyl' hy.split_le_mul, ← cyl_cyl hy.split_le_mul]
  rw [full_mul, ← mul_assoc, ← cyl_prod hx.split_le_mul le_rfl,
    dist_cyl (mul_le_full hx.split_le_mul le_rfl) (cyl_le_full ..)]
  rfl

private theorem cost_submod (A : W.C.Ob) (x : W.G.Cut) {z}
    (hy : W.Clear (P*B) y) (hz : W.Clear (P*B) z) :
    cost P A x B (y ⊓ z) + cost P A x B (y ⊔ z) ≤ cost P A x B y + cost P A x B z := by
  let : W.G.FlatRects := ProductLength.flatRects
  unfold cost gcyl
  rw [cyl_inf hy.split_le_mul hz.split_le_mul, cyl_sup]
  simp only [Cut.dist_eq]
  simpa using d1_sort (x * (gen B).full) (x * (gen B).full) (gcyl B P A y) (gcyl B P A z)

private theorem rank_mul (S T : W.C.Ob) : W.r (S*T) = W.r S * W.r T := by
  change (gen _).rk = (gen S).rk * (gen T).rk
  rw [gen_mul, Ob.rk_mul]

private theorem tie (lim : DescLimits W) (hP : W.Neutral P) (hx : W.Clear (P*A) x)
    (h : Best P A x B y) :
    y * (gen B).full = gcyl B P B y := by
  have hB := h.spec.neutral
  have sBB : Spectator (B*B) :=
    ⟨lim.mul hB hB, by rw [rank_mul, h.spec.rank, one_mul]⟩
  have hl : W.Clear (P*(B*B)) (y * (gen B).full) := by
    rw [← mul_assoc]; exact lim.right (lim.mul hP hB) hB h.clear
  have hr : W.Clear (P*(B*B)) (gcyl B P B y) := by
    rw [← mul_assoc]; exact lim.cyl hP hB h.clear
  obtain ⟨hi, hs⟩ := lim.clear_inf_sup (lim.mul hP sBB.neutral) hl hr
  have sub := cost_submod A x hl hr
  rw [cost_right hx h.clear, cost_left hx h.clear, h.spec.rank, mul_one] at sub
  have le := h.minor sBB hi (by linarith only [sub, h.min sBB hs])
  have el : len (y * (gen B).full) = len y :=
    (Cut.len_mul h.clear.le le_rfl).trans (show len y * W.r B = _ by rw [h.spec.rank, mul_one])
  have er : len (gcyl B P B y) = len y :=
    (len_cyl h.clear.split_le_mul _).trans (show len y * W.r B = _ by rw [h.spec.rank, mul_one])
  exact (eq_of_len inf_le_left (el.le.trans le)).symm.trans
    (eq_of_len inf_le_right (er.le.trans le))

theorem quantDesc (lim : DescLimits W) (hex : ExactDesc W) : QuantDesc W where
  descend {P A x} hP hA hx := by
    obtain ⟨B, y, h⟩ := best lim hP hA hx
    obtain ⟨z, hz, e⟩ := hex.descend hP h.spec h.clear (tie lim hP hx h)
    have c : cost P A x B y = dist x (z * (gen A).full) := by
      rw [cost, e, gcyl, cyl_prod hz.le le_rfl,
        dist_mul_right hx.split_le_mul (mul_le_full hz.le le_rfl) le_rfl]
      change _ * W.r B = _
      rw [h.spec.rank, mul_one]
    refine ⟨z, hz, ?_⟩
    rcases (show 0 ≤ W.r A from rk_nonneg _).eq_or_lt with hr|hr
    · rw [← hr, mul_zero]; exact dist_nonneg
    obtain ⟨S, hS, eS⟩ := lim.scale (inv_pos.mpr hr)
    have hs : Spectator (A*S) :=
      ⟨lim.mul hA hS, by rw [rank_mul, eS, mul_inv_cancel₀ hr.ne']⟩
    have test : W.Clear (P * (A*S)) (x * (gen S).full) := by
      rw [← mul_assoc]; exact lim.right (lim.mul hP hA) hS hx
    have le := h.min hs test
    rw [cost_right hx hx, eS, c, ← div_eq_mul_inv] at le
    exact (le_div_iff₀ hr).mp le

theorem exactDesc (ret : ReturnsRetained W)
    (h : ∀ (P B : W.C.Ob) (y : W.G.Cut), W.Neutral P → Spectator B → W.Clear (P*B) y →
      y * (gen B).full = gcyl B P B y →
      ∃ R : Retention B, R.Good ∧ R.Keep P y) : ExactDesc W where
  descend {P B y} hP hB hy e := by
    obtain ⟨R, hr, hk⟩ := h P B y hP hB hy e
    obtain ⟨f, g, back, -, old, cyl, -⟩ := ret R hr hP.bundle hB.neutral.bundle
      (fun _ : Unit => y) (fun _ => hy.reg)
    have he : g (gcyl B P B y) = y := e ▸ old ()
    exact ⟨f y, ⟨back.reg hk, hP, (back.deg hk).trans hy.eq⟩, he.symm.trans (cyl _ hk)⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split.DescProof
end

-- C06.Split.IntegralDefs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label
open Sheet
variable {W : Coh} {X Y : W.G.Ob} {α : Type*} [MeasurableSpace α]

structure IntegralOn (L : Label X.End α) (A : W.C.Ob) : Prop where
  proj (s) : W.Integral A A (L.proj s)
namespace IntegralOn
variable {L : Label X.End α} {M : Label Y.End α} {A : W.C.Ob}

lemma bundle (h : L.IntegralOn A) : W.Bundle A := (h.proj ∅).left

lemma obj (h : L.IntegralOn A) : X = W.η.ob A :=
  (L.src_proj ∅).symm.trans (h.proj ∅).on.src

lemma of_same (h : L.IntegralOn A) (e : M.Same L) : M.IntegralOn A where
  proj s := by rw [show M.proj s = L.proj s from e.proj_eq s]; exact h.proj s
end IntegralOn
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Label
end
end
end

-- C06.Split.Energy.lean
section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Filter MeasureTheory TopologicalSpace
open scoped Topology
noncomputable section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

private def test (X : Type*) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    (n : ℕ) : C(X, ℝ) := denseSeq C(X, ℝ) n

private def coeff (X : Type*) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    (n : ℕ) : ℝ := (1 / 2) ^ n / (1 + ‖test X n‖ ^ 2)

private def eval (n : ℕ) (p : ProbabilityMeasure X) : ℝ :=
  ∫ x, test X n x ∂p

private def term (n : ℕ) (p : ProbabilityMeasure X) : ℝ :=
  coeff X n * eval n p ^ 2

def energy (p : ProbabilityMeasure X) : ℝ := ∑' n, term n p

omit [MetrizableSpace X] [BorelSpace X] in
private theorem norm_int_le (p : ProbabilityMeasure X) (f : C(X, ℝ)) :
    ‖∫ x, f x ∂p‖ ≤ ‖f‖ := by
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
    (μ := (p : Measure X)) (Eventually.of_forall f.norm_coe_le_norm)

omit [MetrizableSpace X] in
private theorem cmInt (f : C(X, ℝ)) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem coeff_pos (n : ℕ) : 0 < coeff X n := by unfold coeff; positivity

omit [BorelSpace X] in
private theorem term_nonneg (n : ℕ) (p : ProbabilityMeasure X) : 0 ≤ term n p :=
  mul_nonneg (coeff_pos n).le (sq_nonneg _)

omit [BorelSpace X] in
private theorem term_bound (n : ℕ) (p : ProbabilityMeasure X) :
    term n p ≤ (1 / 2) ^ n := by
  have h : ‖eval n p‖ ≤ ‖test X n‖ := norm_int_le _ _
  unfold term coeff
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sq_abs]
  exact le_add_of_nonneg_of_le (by norm_num) (pow_le_pow_left₀ (abs_nonneg _) h 2)

omit [BorelSpace X] in
private theorem term_summable (p : ProbabilityMeasure X) : Summable (term · p) :=
  Summable.of_nonneg_of_le (fun n => term_nonneg n p) (fun n => term_bound n p)
    summable_geometric_two

omit [BorelSpace X] in
theorem energy_nonneg (p : ProbabilityMeasure X) : 0 ≤ energy p :=
  tsum_nonneg fun n => term_nonneg n p

omit [BorelSpace X] in
theorem energy_le_two (p : ProbabilityMeasure X) : energy p ≤ 2 :=
  ((term_summable p).tsum_le_tsum (fun n => term_bound n p) summable_geometric_two).trans
    tsum_geometric_two.le

theorem continuous_energy : Continuous (energy (X := X)) := by
  refine continuous_tsum (fun n => ?_) summable_geometric_two (fun n p => ?_)
  · exact (continuous_const (y := coeff X n)).mul ((ProbabilityMeasure.continuous_integral_continuousMap (test X n)).pow 2)
  · rw [Real.norm_of_nonneg (term_nonneg _ _)]
    exact term_bound _ _

omit [MetrizableSpace X] in
private theorem continuous_test (p : ProbabilityMeasure X) :
    Continuous (fun f : C(X, ℝ) => ∫ x, f x ∂p) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul ?_)
  intro f g
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← integral_sub (cmInt _ _) (cmInt _ _)]
  exact norm_int_le p (f - g)

private theorem eq_of_test (p q : ProbabilityMeasure X) (h : ∀ n, eval n p = eval n q) :
    p = q := by
  have eq := (denseRange_denseSeq C(X, ℝ)).equalizer (continuous_test p) (continuous_test q)
    (funext h)
  have hlim : Tendsto (fun _ : Unit => p) (pure ()) (𝓝 q) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    exact (congrArg (@nhds ℝ _) (congrFun eq f.toContinuousMap)) ▸ tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds hlim
variable [Nonempty X]

private def term' (μ : FiniteMeasure X) (n : ℕ) : ℝ :=
  μ.mass * term n μ.normalize

omit [BorelSpace X] in
private theorem term'_hasSum (μ : FiniteMeasure X) :
    HasSum (term' μ) (μ.mass * energy μ.normalize) :=
  (term_summable μ.normalize).hasSum.mul_left _

omit [BorelSpace X] in
private theorem mass_eval (μ : FiniteMeasure X) (n : ℕ) :
    (μ.mass : ℝ) * eval n μ.normalize = ∫ x, test X n x ∂μ := by
  conv_rhs => rw [μ.self_eq_mass_smul_normalize]
  rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
  rfl

private theorem variance {a b x y z c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h : (a+b) * z = a * x + b * y) :
    (a+b) * (c*z^2) ≤ a*(c*x^2) + b*(c*y^2) ∧
    (a*(c*x^2) + b*(c*y^2) ≤ (a+b) * (c*z^2) → 0 < a → x = z) := by
  have e : a*(c*x^2) + b*(c*y^2) - (a+b) * (c*z^2) =
      c * (a * (x-z)^2 + b * (y-z)^2) := by
    linear_combination -2*c*z*h
  constructor
  · rw [← sub_nonneg, e]
    positivity
  intro hle ha'
  rw [← sub_nonpos, e] at hle
  by_contra hne
  exact (not_lt_of_ge hle) (by have := sq_pos_of_ne_zero (sub_ne_zero.mpr hne); positivity)

private theorem term_add (μ ν : FiniteMeasure X) (n : ℕ) :
    term' (μ+ν) n ≤ term' μ n + term' ν n ∧
    (term' μ n + term' ν n ≤ term' (μ+ν) n → 0 < (μ.mass : ℝ) →
      eval n μ.normalize = eval n (μ+ν).normalize) := by
  have he : ((μ+ν).mass : ℝ) = μ.mass + (ν.mass : ℝ) := by
    change (((μ+ν : FiniteMeasure X) : Measure X)).real _ = _
    rw [FiniteMeasure.toMeasure_add, measureReal_add_apply]; rfl
  unfold term'
  rw [he]
  apply variance (by positivity) (by positivity) (coeff_pos n)
  rw [← he, mass_eval, mass_eval, mass_eval, FiniteMeasure.toMeasure_add,
    integral_add_measure (cmInt _ _) (cmInt _ _)]

theorem energy_add_le (μ ν : FiniteMeasure X) :
    (μ+ν).mass * energy (μ+ν).normalize ≤
      μ.mass * energy μ.normalize + ν.mass * energy ν.normalize :=
  hasSum_le (fun n => (term_add μ ν n).1) (term'_hasSum _)
    ((term'_hasSum μ).add (term'_hasSum ν))

theorem normalize_eq_of_le_energy_add (μ ν : FiniteMeasure X)
    (h : μ.mass * energy μ.normalize + ν.mass * energy ν.normalize ≤
      (μ+ν).mass * energy (μ+ν).normalize)
    (hμ : 0 < (μ.mass : ℝ)) :
    μ.normalize = (μ+ν).normalize := by
  refine eq_of_test _ _ (fun n => (term_add μ ν n).2 ?_ hμ)
  by_contra! hlt
  exact not_lt_of_ge h (hasSum_lt (fun n => (term_add μ ν n).1) hlt (term'_hasSum _)
    ((term'_hasSum μ).add (term'_hasSum ν)))
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end

-- C06.Split.Contest.lean
section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology
noncomputable section
section

def Narrow (σ : SLaw) (δ : ℝ) : Prop :=
  ∃ t, σ.Lower t ∧ σ.Upper (t + δ)

structure Contest (G S : Type*) [MeasurableSpace G] where
  Valid : S → Prop
  left : S → SLaw
  right : S → SLaw
  law : S → FiniteMeasure G
  part : S → Set G → SLaw
end
variable {S : Type*}

private theorem small_res {f : ℝ → Set ℝ} {l : Filter ℝ} (σ : SLaw) (C : ℝ)
    (lim : Tendsto (σ.μ ∘ f) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, C * (σ.restrict (f t)).mass < ε := by
  have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_mul C
  rw [ENNReal.toReal_zero, mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with t ht
  change C * (σ.μ.restrict _).real univ < ε
  rw [measureReal_restrict_apply_univ]
  exact ht

private theorem lim_low (σ : SLaw) : Tendsto (σ.μ ∘ Iio) atBot (𝓝 0) := by
  have h : (⋂ t : ℝ, Iio t) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => lt_irrefl x (mem_iInter.mp hx x)
  rw [← measure_empty (μ := σ.μ), ← h]
  exact tendsto_measure_iInter_atBot (fun _ => measurableSet_Iio.nullMeasurableSet)
    (fun _ _ => Iio_subset_Iio) ⟨0, measure_ne_top _ _⟩

private theorem lim_high (σ : SLaw) : Tendsto (σ.μ ∘ Ici) atTop (𝓝 0) := by
  have h : (⋂ t : ℝ, Ici t) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => not_lt_of_ge (mem_iInter.mp hx (x+1))
      (lt_add_one x)
  rw [← measure_empty (μ := σ.μ), ← h]
  exact tendsto_measure_iInter_atTop (fun _ => measurableSet_Ici.nullMeasurableSet)
    (fun _ _ => Ici_subset_Ici.mpr) ⟨0, measure_ne_top _ _⟩

private theorem narrow_one
    (σ : S → SLaw) (P : S → Prop) (f : S → ℝ) (C : ℝ)
    (bd : ∀ x, P x → f x ≤ C * (σ x).mass)
    (cut : ∀ x, P x → ∀ t, ∃ y z, P y ∧ P z ∧ f x ≤ f y + f z ∧
      σ y = (σ x).restrict (Ici t) ∧ σ z = (σ x).restrict (Iio t))
    {x : S} (hx : P x) (hf : 0 < f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, P y ∧ 0 < f y ∧ Narrow (σ y) δ := by
  by_contra! bad
  obtain ⟨t, ht⟩ := (small_res (σ x) C (lim_low _) hf).exists
  obtain ⟨y, z, hy, hz, hyz, ey, ez⟩ := cut x hx t
  have hfy : 0 < f y := by
    rw [← ez] at ht
    linarith only [bd z hz, hyz, ht]
  let l (n : ℕ) := t + n * δ
  have step (n : ℕ) : l (n+1) = l n + δ := by dsimp [l]; push_cast; ring
  have seq (n : ℕ) : ∃ a, P a ∧ f y ≤ f a ∧ σ a = (σ x).restrict (Ici (l n)) := by
    induction n with
    | zero => exact ⟨y, hy, le_rfl, by simpa [l]⟩
    | succ n ih =>
      obtain ⟨a, ha, hfa, ea⟩ := ih
      obtain ⟨b, c, hb, hc, hbc, eb, ec⟩ := cut a ha (l (n+1))
      refine ⟨b, hb, hfa.trans (hbc.trans (add_le_of_nonpos_right ?_)), ?_⟩
      · by_contra! hfc
        apply bad c hc hfc
        rw [ec, ea, step]
        exact ⟨l n, ae_restrict_of_ae (ae_restrict_mem measurableSet_Ici),
          (ae_restrict_mem measurableSet_Iio).mono fun _ ht => le_of_lt ht⟩
      · rw [eb, ea]
        apply SLaw.ext
        exact (Measure.restrict_restrict measurableSet_Ici).trans
          (congrArg _ (inter_eq_self_of_subset_left (Ici_subset_Ici.mpr (by rw [step]; simp [hδ.le]))))
  have hl : Tendsto l atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  obtain ⟨n, hn⟩ := (hl.eventually (small_res (σ x) C (lim_high _) hfy)).exists
  obtain ⟨a, ha, hfa, ea⟩ := seq n
  exact not_lt_of_ge (hfa.trans (bd a ha)) (ea ▸ hn)
namespace Contest
variable {G : Type*} [MeasurableSpace G] (c : Contest G S)
section

def total (x : S) : SLaw := c.left x * c.right x

def mass (x : S) : ℝ := (c.law x).mass

def prob [Nonempty G] (x : S) : ProbabilityMeasure G := (c.law x).normalize

structure Fork (x y z : S) : Prop where
  valid_left : c.Valid y
  valid_right : c.Valid z
  law_add : c.law x = c.law y + c.law z
  part_add {E : Set G} : MeasurableSet E → c.part x E = c.part y E + c.part z E

structure Regular : Prop where
  mass {x} : c.Valid x → c.mass x = (c.left x).mass * (c.right x).mass
  part_mass {x} {E : Set G} : c.Valid x → MeasurableSet E →
    (c.part x E).mass = c.law x E
  part_compl {x} {E : Set G} : c.Valid x → MeasurableSet E →
    c.part x E + c.part x Eᶜ = c.total x
  cut_left {x} : c.Valid x → ∀ t, ∃ y z, c.Fork x y z ∧
    c.left y = (c.left x).restrict (Ici t) ∧ c.left z = (c.left x).restrict (Iio t) ∧
    c.right y = c.right x ∧ c.right z = c.right x
  cut_right {x} : c.Valid x → ∀ t, ∃ y z, c.Fork x y z ∧
    c.right y = (c.right x).restrict (Ici t) ∧ c.right z = (c.right x).restrict (Iio t) ∧
    c.left y = c.left x ∧ c.left z = c.left x
end

theorem mass_nonneg (x : S) : 0 ≤ c.mass x := NNReal.coe_nonneg _
variable {c} {x y z : S}

theorem mass_add (h : c.law x = c.law y + c.law z) :
    c.mass x = c.mass y + c.mass z := by
  unfold mass
  rw [h]
  exact measureReal_add_apply

theorem Regular.total_add (hc : c.Regular) (hx : c.Valid x) (h : c.Fork x y z) :
    c.total x = c.total y + c.total z := by
  rw [← hc.part_compl hx .univ, ← hc.part_compl h.valid_left .univ,
    ← hc.part_compl h.valid_right .univ, h.part_add .univ, h.part_add MeasurableSet.univ.compl, add_add_add_comm]

theorem Regular.total_mass (hc : c.Regular) (hx : c.Valid x) :
    (c.total x).mass = c.mass x := by
  have add (σ τ : SLaw) : (σ + τ).mass = σ.mass + τ.mass := measureReal_add_apply
  rw [← hc.part_compl hx .univ, add, compl_univ, hc.part_mass hx .empty, hc.part_mass hx .univ]
  change (c.law x : Measure G).real _ + (c.law x : Measure G).real ∅ = _
  rw [measureReal_empty, add_zero]
  rfl

private theorem Regular.narrow (hc : c.Regular)
    (P : S → Prop) (f : S → ℝ) (C : ℝ)
    (bd : ∀ x, c.Valid x → P x → f x ≤ C * c.mass x)
    (cut : ∀ x y z, c.Valid x → P x → c.Fork x y z → P y ∧ P z ∧ f x ≤ f y + f z)
    (hx : c.Valid x) (hp : P x) (hf : 0 < f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, c.Valid y ∧ P y ∧ 0 < f y ∧ Narrow (c.left y) δ ∧ Narrow (c.right y) δ := by
  obtain ⟨w, ⟨hw, hpw, -⟩, hfw, hnw⟩ := narrow_one c.left
    (fun y => c.Valid y ∧ P y ∧ c.right y = c.right x) f (C * (c.right x).mass)
    (fun y ⟨hy, hpy, he⟩ => by rw [mul_right_comm, ← he, mul_assoc, ← hc.mass hy]; exact bd y hy hpy)
    (fun _ ⟨hv, hp, he⟩ t => by
      obtain ⟨y, z, h, ly, lz, ry, rz⟩ := hc.cut_left hv t
      obtain ⟨hy, hz, hadd⟩ := cut _ _ _ hv hp h
      exact ⟨y, z, ⟨h.valid_left, hy, ry.trans he⟩, ⟨h.valid_right, hz, rz.trans he⟩, hadd, ly, lz⟩)
    ⟨hx, hp, rfl⟩ hf hδ
  obtain ⟨u, ⟨hu, hpu, e⟩, hfu, hnu⟩ := narrow_one c.right
    (fun y => c.Valid y ∧ P y ∧ c.left y = c.left w) f (C * (c.left w).mass)
    (fun y ⟨hy, hpy, he⟩ => by rw [← he, mul_assoc, ← hc.mass hy]; exact bd y hy hpy)
    (fun _ ⟨hv, hp, he⟩ t => by
      obtain ⟨y, z, h, ly, lz, ry, rz⟩ := hc.cut_right hv t
      obtain ⟨hy, hz, hadd⟩ := cut _ _ _ hv hp h
      exact ⟨y, z, ⟨h.valid_left, hy, ry.trans he⟩, ⟨h.valid_right, hz, rz.trans he⟩, hadd, ly, lz⟩)
    ⟨hw, hpw, rfl⟩ hfw hδ
  exact ⟨u, hu, hpu, hfu, e ▸ hnw, hnu⟩
variable {p : ProbabilityMeasure G}

def Matches (c : Contest G S) (p : ProbabilityMeasure G) (x : S) : Prop :=
  c.law x = (c.law x).mass • p.toFiniteMeasure

theorem Matches.smul (hx : c.Matches p x) (k : ℝ≥0) (h : c.law y = k • c.law x) :
    c.Matches p y := by
  have hm : (c.law y).mass = k * (c.law x).mass := by rw [h, FiniteMeasure.mass, smul_apply]; rfl
  rw [Matches, hm, mul_smul, ← hx, h]

theorem Matches.apply (hx : c.Matches p x) (E : Set G) :
    c.law x E = (c.law x).mass * p E := by
  conv_lhs => rw [hx]
  exact FiniteMeasure.smul_apply _ _ _
variable [Nonempty G]

theorem matches_prob (c : Contest G S) (x : S) : c.Matches (c.prob x) x :=
  (c.law x).self_eq_mass_smul_normalize

theorem Matches.prob (hx : c.Matches p x) (h : 0 < c.mass x) : c.prob x = p := by
  refine ProbabilityMeasure.eq_of_forall_apply_eq _ _ fun E hE => ?_
  have hpos : 0 < (c.law x).mass := NNReal.coe_pos.mp h
  exact mul_left_cancel₀ hpos.ne' (((c.matches_prob x).apply E).symm.trans (hx.apply E))

theorem matches_of_eq (h : 0 < c.mass x → c.prob x = p) : c.Matches p x := by
  rcases (c.mass_nonneg x).eq_or_lt with eq|lt
  · unfold Matches
    conv_lhs => rw [c.matches_prob x]
    rw [NNReal.coe_eq_zero.mp eq.symm, zero_smul, zero_smul]
  · exact h lt ▸ c.matches_prob x
variable [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G]

def MaxLaw (c : Contest G S) (p : ProbabilityMeasure G) : Prop :=
  ∀ x, c.Valid x → c.mass x * energy (c.prob x) ≤ c.mass x * energy p
variable [BorelSpace G]

theorem MaxLaw.matches_left (hp : c.MaxLaw p) (hx : c.Matches p x)
    (hy : c.Valid y) (hz : c.Valid z) (h : c.law x = c.law y + c.law z) :
    c.Matches p y := by
  refine matches_of_eq fun hpos => ?_
  have hxpos : 0 < c.mass x := (mass_add h).symm ▸ add_pos_of_pos_of_nonneg hpos (c.mass_nonneg z)
  rw [← hx.prob hxpos, prob, prob, h]
  refine normalize_eq_of_le_energy_add _ _ ?_ hpos
  rw [← h]
  change c.mass y * energy (c.prob y) + c.mass z * energy (c.prob z) ≤
    c.mass x * energy (c.prob x)
  rw [hx.prob hxpos, mass_add h, add_mul]
  exact add_le_add (hp _ hy) (hp _ hz)

theorem MaxLaw.matches_add (hp : c.MaxLaw p) (hx : c.Matches p x)
    (hy : c.Valid y) (hz : c.Valid z) (h : c.law x = c.law y + c.law z) :
    c.Matches p y ∧ c.Matches p z :=
  ⟨hp.matches_left hx hy hz h, hp.matches_left hx hz hy (h.trans (add_comm _ _))⟩

private def scores (c : Contest G S) : Set ℝ :=
  (fun x => energy (c.prob x)) '' {x | c.Valid x ∧ 0 < c.mass x}

private theorem Regular.narrow_score (hc : c.Regular)
    (hne : (c.scores).Nonempty) (t : ℝ) (ht : t < sSup c.scores)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ x, c.Valid x ∧ 0 < c.mass x ∧ t < energy (c.prob x) ∧
      Narrow (c.left x) δ ∧ Narrow (c.right x) δ := by
  obtain ⟨_, ⟨x, ⟨hx, hxpos⟩, rfl⟩, hxlt⟩ := exists_lt_of_lt_csSup hne ht
  obtain ⟨w, hw, -, hfw, hn⟩ := hc.narrow (fun _ => True)
    (fun y => c.mass y * (energy (c.prob y) - t)) (2 - t)
    (fun y _ _ => (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (energy_le_two (c.prob y)) t)
      (c.mass_nonneg y)).trans_eq (mul_comm _ _))
    (fun x y z _ _ h => ⟨trivial, trivial, by
      rw [mul_sub, mul_sub, mul_sub, sub_add_sub_comm, ← add_mul, ← mass_add h.law_add]
      unfold Contest.mass prob
      rw [h.law_add]
      exact sub_le_sub_right (energy_add_le _ _) _⟩)
    hx trivial (mul_pos hxpos (sub_pos.mpr hxlt)) hδ
  have hwlt := pos_of_mul_pos_right hfw (c.mass_nonneg w)
  exact ⟨w, hw, pos_of_mul_pos_left hfw hwlt.le, sub_pos.mp hwlt, hn⟩

theorem Regular.exists_max (hc : c.Regular) (hne : ∃ x, c.Valid x ∧ 0 < c.mass x)
    (hcomp : ∀ (δ : ℕ → ℝ), (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      ∀ (w : ℕ → S), (∀ n, c.Valid (w n)) → (∀ n, 0 < c.mass (w n)) →
      (∀ n, Narrow (c.left (w n)) (δ n)) → (∀ n, Narrow (c.right (w n)) (δ n)) →
      ∃ x, c.Valid x ∧ c.left x = 1 ∧ c.right x = 1 ∧
        ∃ f : Filter ℕ, f.NeBot ∧ f ≤ atTop ∧
          Tendsto (fun n => c.prob (w n)) f (𝓝 (c.prob x))) :
    ∃ x, c.Valid x ∧ c.left x = 1 ∧ c.right x = 1 ∧ c.MaxLaw (c.prob x) := by
  obtain ⟨δ, -, hδ, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let S := sSup c.scores
  choose w hw hm hen hl hr using fun n =>
    hc.narrow_score (Nonempty.image _ hne) (S - δ n)
      (sub_lt_self _ (hδ n)) (δ n) (hδ n)
  obtain ⟨x, hx, el, er, f, hf, htop, t⟩ := hcomp δ hδ lim w hw hm hl hr
  have ge : S ≤ energy (c.prob x) := by
    have l := (lim.mono_left htop).const_sub S
    rw [sub_zero] at l
    exact le_of_tendsto_of_tendsto' l ((continuous_energy.tendsto _).comp t)
      (fun n => (hen n).le)
  have bd : BddAbove c.scores := ⟨2, by rintro _ ⟨_, -, rfl⟩; exact energy_le_two _⟩
  refine ⟨x, hx, el, er, fun y hy => ?_⟩
  rcases (c.mass_nonneg y).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left ((le_csSup bd ⟨y, ⟨hy, h⟩, rfl⟩).trans ge) h.le

private theorem thin_eq (σ τ : SLaw) (hm : σ.mass = τ.mass)
    (h : ∀ K U ε, 0 < ε → Metric.thickening ε K ⊆ U → σ.μ.real K ≤ τ.μ.real U) :
    σ = τ := by
  refine SLaw.ext (Measure.eq_of_le_of_measure_univ_eq ?_
    ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hm))
  refine Measure.le_iff.mpr fun A hA => ?_
  by_contra! lt
  obtain ⟨U, hu, ho, lt'⟩ := A.exists_isOpen_lt_of_lt _ lt
  obtain ⟨K, hk, hc, lt''⟩ := Measure.InnerRegular.innerRegular hA _ lt'
  obtain ⟨ε, hε, he⟩ := hc.exists_thickening_subset_open ho (hk.trans hu)
  exact not_lt_of_ge (h _ _ _ hε he)
    ((ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr lt'')

private theorem mul_support {ε : ℝ} {σ τ : SLaw} (hσ : Narrow σ (ε/3))
    (hτ : Narrow τ (ε/3)) :
    ∃ t, ∀ᵐ x ∂(σ*τ).μ, x ∈ Icc t (t + 2*(ε/3)) := by
  obtain ⟨l, hl, hu⟩ := hσ
  obtain ⟨r, hr, hv⟩ := hτ
  unfold SLaw.Lower SLaw.Upper at *
  refine ⟨l+r, (ae_map_iff (by fun_prop) measurableSet_Icc).mpr
    ((Measure.ae_prod_iff_ae_ae (measurable_add measurableSet_Icc)).mpr ?_)⟩
  filter_upwards [hl, hu] with x h₁ h₂
  filter_upwards [hr, hv] with y h₃ h₄
  exact ⟨add_le_add h₁ h₃, (add_le_add h₂ h₄).trans_eq (by ring)⟩

private theorem thin_small {σ τ : SLaw} {k : ℝ≥0} {K U : Set ℝ} {ε t : ℝ}
    (hm : σ.mass = (k • τ).mass) (hs : σ.μ ≤ τ.μ)
    (hτ : ∀ᵐ x ∂τ.μ, x ∈ Icc t (t + 2*(ε/3)))
    (hε : 0 < ε) (hu : Metric.thickening ε K ⊆ U) :
    σ.μ.real K ≤ (k • τ).μ.real U := by
  by_cases h : ∃ a ∈ K, a ∈ Icc t (t + 2*(ε/3))
  · obtain ⟨a, ha, ha₁, ha₂⟩ := h
    refine (measureReal_mono (subset_univ K)).trans (hm.trans ?_).le
    unfold SLaw.mass Measure.real
    rw [SLaw.μ_smul, Measure.smul_apply, Measure.smul_apply]
    have e : τ.μ univ = τ.μ U := measure_congr (hτ.mono fun x ⟨hx₁, hx₂⟩ => by
      refine iff_of_true (mem_univ x) (hu (Metric.mem_thickening_iff.mpr ⟨a, ha, ?_⟩))
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith only [ha₁, ha₂, hx₁, hx₂, hε])
    rw [e]
  · have e : K =ᵐ[σ.μ] (∅ : Set ℝ) := ae_mono hs (hτ.mono fun x hx =>
      iff_of_false (fun ha => h ⟨x, ha, hx⟩) (notMem_empty x))
    rw [measureReal_congr e, measureReal_empty]
    exact measureReal_nonneg

theorem Regular.part_eq (hc : c.Regular) (hp : c.MaxLaw p)
    (hx : c.Valid x) (hm : c.Matches p x) {E : Set G} (hE : MeasurableSet E) :
    c.part x E = (p E) • c.total x := by
  have mass {y} (hy : c.Valid y) (h : c.Matches p y) :
      (c.part y E).mass = (p E • c.total y).mass := by
    rw [hc.part_mass hy hE, h.apply E, NNReal.coe_mul, mul_comm]
    change _ * c.mass y = _
    rw [← hc.total_mass hy]
    generalize p E = k
    simp [SLaw.mass, Measure.real]
  refine thin_eq _ _ (mass hx hm) fun K U ε hε hu => ?_
  by_contra! lt
  obtain ⟨y, hy, hmy, pos, hl, hr⟩ := hc.narrow (c.Matches p)
    (fun y => (c.part y E).μ.real K - (p E • c.total y).μ.real U) 1
    (fun y hy _ => by
      refine sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg ?_ measureReal_nonneg)
      refine (measureReal_mono (subset_univ K)).trans ?_
      change (c.part y E).mass ≤ _
      rw [hc.part_mass hy hE, one_mul]
      exact measureReal_mono (subset_univ E))
    (fun _ _ _ hx hm h => by
      obtain ⟨my, mz⟩ := hp.matches_add hm h.valid_left h.valid_right h.law_add
      refine ⟨my, mz, ?_⟩
      rw [h.part_add hE, hc.total_add hx h, smul_add, SLaw.μ_add, SLaw.μ_add,
        measureReal_add_apply, measureReal_add_apply, add_sub_add_comm])
    hx hm (sub_pos.mpr lt) (show 0 < ε/3 by positivity)
  obtain ⟨_, ht⟩ := mul_support hl hr
  refine not_lt_of_ge (thin_small (mass hy hmy) ?_ ht hε hu) (sub_pos.mp pos)
  rw [← hc.part_compl hy hE, SLaw.μ_add]
  exact fun _ => le_self_add
end Contest
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end

-- C06.Split.Duel.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet MeasureTheory TopologicalSpace
variable {W : Coh} {G : Type} [MeasurableSpace G]

structure Root (W : Coh) (G : Type) [MeasurableSpace G] where
  A : W.C.Ob
  Z : Label (gen A * gen A).End G

structure Shore (o : Root W G) where
  B : W.C.Ob
  U : Label (gen o.A * gen B).End G

structure Duel (o : Root W G) where
  l : Shore o
  r : Shore o
  V : Label (gen l.B * gen r.B).End G
variable {o : Root W G}

def Root.initial (o : Root W G) : Duel o :=
  ⟨⟨o.A, o.Z⟩, ⟨o.A, o.Z⟩, o.Z⟩

structure Shore.Inv (s : Shore o) (x : W.G.Cut) : Prop where
  reg : W.Reg s.B x
  stable : s.U.Stable ((gen o.A).full * x)
variable [Group G]

structure Root.Valid (o : Root W G) : Prop where
  neutral : W.Neutral o.A
  pos : 0 < W.r o.A
  integral : o.Z.IntegralOn (o.A * o.A)
  cocycle : o.Z.IsCocycle

structure Shore.Valid (s : Shore o) : Prop where
  root : o.Valid
  bundle : W.Bundle s.B
  integral : s.U.IntegralOn (o.A * s.B)
  triangle : o.Z.Triangle s.U s.U

structure Duel.Valid (d : Duel o) : Prop where
  left : d.l.Valid
  right : d.r.Valid
  integral : d.V.IntegralOn (d.l.B * d.r.B)
  triangle : d.l.U.Triangle d.V d.r.U

lemma Root.Valid.initial (h : o.Valid) : o.initial.Valid :=
  have m : o.initial.l.Valid := ⟨h, h.neutral.bundle, h.integral, h.cocycle⟩
  ⟨m, m, h.integral, h.cocycle⟩

def Root.game (o : Root W G) : Contest G (Duel o) where
  Valid := Duel.Valid
  left d := W.slope d.l.B
  right d := W.slope d.r.B
  law d := ⟨d.V.law, inferInstance⟩
  part d E := cellLaw (d.l.B * d.r.B) ⊥ (d.V.cut E)

structure Duel.Base [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G] (d : Duel o) : Prop
    extends d.Valid where
  slopeL : W.slope d.l.B = 1
  slopeR : W.slope d.r.B = 1
  max : o.game.MaxLaw (o.game.prob d)

def Root.Solved (o : Root W G) : Prop :=
  ∃ U : Label (gen o.A).End G, U.IntegralOn o.A ∧ o.Z.Splits U

def Shore.pad (s : Shore o) (P : W.C.Ob) : Shore o :=
  ⟨P * s.B, (s.U.insertFactor (gen P)).rehost _⟩

def Duel.padLeft (d : Duel o) (P : W.C.Ob) : Duel o :=
  ⟨d.l.pad P, d.r, (d.V.tensorLeft (gen P)).rehost _⟩

def Duel.padRight (d : Duel o) (Q : W.C.Ob) : Duel o :=
  ⟨d.l, d.r.pad Q, (d.V.insertFactor (gen Q)).rehost _⟩

def Duel.pad (d : Duel o) (P Q : W.C.Ob) : Duel o :=
  (d.padRight Q).padLeft P
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C06.Split.Stages.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet MeasureTheory TopologicalSpace Filter
open scoped Topology
variable {W : Coh} {G : Type} [MeasurableSpace G] [Group G] {o : Root W G}

def Shore.Kept (s : Shore o) : Prop :=
  ∃ R : Retention s.B, R.Good ∧ ∀ E, R.Keep o.A (s.U.cut E)

def CopyRetained (W : Coh) : Prop :=
  ∀ (P B : W.C.Ob) (y : W.G.Cut), W.Neutral P → Spectator B → W.Clear (P*B) y →
    y * (gen B).full = gcyl B P B y →
    ∃ R : Retention B, R.Good ∧ R.Keep P y

class KeepTheory : Prop where
  copy {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat] : CopyRetained W
  events {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} {d : Duel o} (h : d.Base) : d.l.Kept

class BackTheory : Prop where
  split {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat] (ret : ReturnsRetained W)
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} {s : Shore o} (hs : s.Valid) (hk : s.Kept) : o.Solved

structure Compactness (W : Coh) : Prop where
  desc : DescLimits W
  duel {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} (w : ℕ → Duel o) (hw : ∀ n, (w n).Valid)
    (hl : Tendsto (fun n => W.slope (w n).l.B) atTop (𝓝 1))
    (hr : Tendsto (fun n => W.slope (w n).r.B) atTop (𝓝 1)) :
    ∃ d : Duel o, d.Valid ∧ W.slope d.l.B = 1 ∧ W.slope d.r.B = 1 ∧
      ∃ f : Filter ℕ, f.NeBot ∧ f ≤ atTop ∧
        Tendsto (fun n => o.game.prob (w n)) f (𝓝 (o.game.prob d))

class CompactTheory : Prop where
  compact (W : Coh) [W.Here] [W.Dense] [W.Trimmed] [W.Scaled] [W.Monster] :
    Compactness W

class BaseTheory : Prop where
  base {W : Coh} [W.Here] [W.Dense] [W.Trimmed] [W.Scaled] [W.Monster]
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} (ho : o.Valid) : ∃ d : Duel o, d.Base

structure SplitGen (W : Coh) : Prop where
  descent : QuantDesc W
  split {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} : o.Valid → o.Solved

class GenTheory : Prop where
  splitGen (W : Coh) [W.Here] [W.Dense] [W.Trimmed] [W.Scaled] [W.Monster] :
    SplitGen W
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- C06.Split.Return.Signature.lean
section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split

class RetentionTheory : Prop where
  returnsRetained (W : Coh) [W.Here] [W.Dense] [W.Trimmed] [W.Monster] : ReturnsRetained W
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end

-- C06.Label.Basic.lean
section
section
noncomputable section
open Filter
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Filter MeasureTheory Set
open scoped ENNReal Topology
open scoped Classical
open scoped symmDiff
variable {R S : Type*} [Ring R] [MetricSpace R] [Ring S] [MetricSpace S]
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

lemma rr_pos {x : R} : 0 < rr x ↔ x ≠ 0 := dist_pos

lemma rr_one_pos [Nontrivial R] : 0 < rr (1 : R) := rr_pos.mpr one_ne_zero

lemma continuous_rr : Continuous (rr : R → ℝ) := continuous_id.dist continuous_const
section Ranked
variable [RankedRing R]

@[simp] lemma rr_neg (x : R) : rr (-x) = rr x := by
  rw [← zero_sub, rr_sub_eq_dist, dist_comm]; rfl

lemma rr_add_le (x y : R) : rr (x+y) ≤ rr x + rr y := by
  change dist (x+y) 0 ≤ _
  apply (dist_triangle _ y _).trans
  rw [← rr_sub_eq_dist, add_sub_cancel_right]
  exact le_rfl

lemma rr_sub_le (x y : R) : rr (x-y) ≤ rr x + rr y := by
  rw [sub_eq_add_neg]; simpa using rr_add_le x (-y)

lemma rr_le_one (x : R) : rr x ≤ rr (1 : R) := by
  simpa using rr_mul_le_left 1 x
namespace RankedRing

lemma dist_mul_right_le (x y z : R) : dist (x*z) (y*z) ≤ dist x y := by
  rw [← rr_sub_eq_dist, ← rr_sub_eq_dist x, ← sub_mul]
  apply rr_mul_le_left

lemma dist_mul_left_le (x y z : R) : dist (x*y) (x*z) ≤ dist y z := by
  rw [← rr_sub_eq_dist, ← rr_sub_eq_dist y, ← mul_sub]
  apply rr_mul_le_right

lemma lipschitz_add : LipschitzWith (1 + 1) (fun p : R × R ↦ p.1 + p.2) := by
  refine LipschitzWith.uncurry (f := (· + ·)) ?_ ?_
  · exact fun z ↦ .of_dist_le_mul fun x y ↦ by
      rw [← rr_sub_eq_dist, add_sub_add_right_eq_sub, rr_sub_eq_dist]; simp
  · exact fun z ↦ .of_dist_le_mul fun x y ↦ by
      rw [← rr_sub_eq_dist, add_sub_add_left_eq_sub, rr_sub_eq_dist]; simp

lemma lipschitz_mul : LipschitzWith (1 + 1) (fun p : R × R ↦ p.1 * p.2) :=
  LipschitzWith.uncurry (f := (· * ·))
    (fun z ↦ .of_dist_le_mul fun x y ↦ by simpa using dist_mul_right_le x y z)
    (fun z ↦ .of_dist_le_mul fun x y ↦ by simpa using dist_mul_left_le z x y)

scoped instance topologicalRing : IsTopologicalRing R where
  continuous_add := lipschitz_add.continuous
  continuous_mul := lipschitz_mul.continuous
  continuous_neg := by
    refine LipschitzWith.continuous (K := 1) (.of_dist_le_mul fun x y ↦ ?_)
    rw [← rr_sub_eq_dist, neg_sub_neg, rr_sub_eq_dist, dist_comm]; simp

instance subring (A : Subring R) : RankedRing A where
  rr_sub_eq_dist x y := rr_sub_eq_dist (x : R) y
  rr_mul_le_left x y := rr_mul_le_left (x : R) y
  rr_mul_le_right x y := rr_mul_le_right (x : R) y
  rr_add_of_orthogonal {x y} hx hy h h' :=
    rr_add_of_orthogonal (x := (x : R)) (y := (y : R))
      (congrArg Subtype.val hx) (congrArg Subtype.val hy)
      (congrArg Subtype.val h) (congrArg Subtype.val h')
end RankedRing

lemma rr_add_eq_rr_sub {x y : R}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y)
    (h : x * y = 0) (h' : y * x = 0) :
    rr (x + y) = rr (x - y) := by
  have h1 : (x - y) * (x - y) = x + y := by
    rw [sub_mul, mul_sub, mul_sub, hx, hy, h, h']; abel
  have h2 : (x + y) * (x - y) = x - y := by
    rw [add_mul, mul_sub, mul_sub, hx, hy, h, h']; abel
  exact le_antisymm (h1 ▸ rr_mul_le_left _ _) ((congrArg rr h2).symm.trans_le
    (rr_mul_le_left _ _))
end Ranked
namespace Label
variable (L : Label R α) {s t : Set α}

lemma event_sdiff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s \ t) = L.event s - L.event s * L.event t := by
  rw [sdiff_eq, L.event_inter hs ht.compl, L.event_compl ht, mul_sub, mul_one]

lemma event_union (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s ∪ t) = L.event s + L.event t - L.event s * L.event t := by
  rw [← compl_compl (s ∪ t), compl_union, L.event_compl (hs.compl.inter ht.compl),
    L.event_inter hs.compl ht.compl, L.event_compl hs, L.event_compl ht,
    sub_mul, one_mul, mul_sub, mul_one]
  abel

lemma event_ortho (h : Disjoint s t) : L.event s * L.event t = 0 := by
  by_cases hs : MeasurableSet s
  · by_cases ht : MeasurableSet t
    · rw [← L.event_inter hs ht, h.inter_eq, event_empty]
    · rw [L.event_nonmeas ht, mul_zero]
  · rw [L.event_nonmeas hs, zero_mul]

lemma event_union_disjoint (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    L.event (s ∪ t) = L.event s + L.event t := by
  rw [L.event_union hs ht, L.event_ortho h, sub_zero]

lemma event_mul_of_subset (h : s ⊆ t) (ht : MeasurableSet t) :
    L.event s * L.event t = L.event s := by
  by_cases hs : MeasurableSet s
  · rw [← L.event_inter hs ht, inter_eq_left.mpr h]
  · rw [L.event_nonmeas hs, zero_mul]

lemma event_mul_of_subset' (h : s ⊆ t) (ht : MeasurableSet t) :
    L.event t * L.event s = L.event s :=
  (L.event_commute t s).eq.trans (L.event_mul_of_subset h ht)

lemma event_symmDiff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event (s ∆ t) = L.event (s \ t) + L.event (t \ s) :=
  L.event_union_disjoint (hs.diff ht) (ht.diff hs) (by exact disjoint_left.2 fun _ h h' ↦ h.2 h'.1)

lemma event_sub_event (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event s - L.event t = L.event (s \ t) - L.event (t \ s) := by
  rw [L.event_sdiff hs ht, L.event_sdiff ht hs, (L.event_commute s t).eq]; abel

lemma dist_event [RankedRing R] (hs : MeasurableSet s) (ht : MeasurableSet t) :
    dist (L.event s) (L.event t) = L.law.real (s ∆ t) := by
  have hd : Disjoint (s \ t) (t \ s) := disjoint_left.2 fun _ h h' ↦ h.2 h'.1
  rw [← rr_sub_eq_dist, L.event_sub_event hs ht,
    L.law_real (hs.symmDiff ht), L.event_symmDiff hs ht,
    rr_add_eq_rr_sub (L.event_idem _) (L.event_idem _) (L.event_ortho hd) (L.event_ortho hd.symm)]

lemma event_eq_zero (hs : MeasurableSet s) : L.event s = 0 ↔ L.law s = 0 := by
  rw [L.law_apply hs, ENNReal.ofReal_eq_zero, (rr_nonneg _).ge_iff_eq', rr_eq_zero]

lemma event_mul_eq_left (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event s * L.event t = L.event s ↔ L.law (s \ t) = 0 := by
  rw [← L.event_eq_zero (hs.diff ht), L.event_sdiff hs ht, sub_eq_zero, eq_comm]

lemma event_eq_event (hs : MeasurableSet s) (ht : MeasurableSet t) :
    L.event s = L.event t ↔ s =ᵐ[L.law] t := by
  rw [ae_eq_set, ← L.event_mul_eq_left hs ht, ← L.event_mul_eq_left ht hs]
  exact ⟨fun h ↦ by rw [h]; simp, fun h ↦
    h.1.symm.trans ((L.event_commute s t).eq.trans h.2)⟩

lemma event_eq_one (hs : MeasurableSet s) :
    L.event s = 1 ↔ ∀ᵐ x ∂L.law, x ∈ s := by
  rw [← L.event_univ, L.event_eq_event hs .univ, ae_eq_univ]
  rfl

lemma map_congr {f g : α → β} (hf : Measurable f) (hg : Measurable g)
    (he : f =ᵐ[L.law] g) : L.map f = L.map g := by
  refine Label.ext fun s hs => ?_
  rw [L.event_map hf hs, L.event_map hg hs, L.event_eq_event (hf hs) (hg hs)]
  exact he.mono fun x h ↦ iff_of_eq (congrArg (fun y ↦ y ∈ s) h)

lemma map_eq_map [MeasurableSpace.CountablySeparated β]
    {f g : α → β} (hf : Measurable f) (hg : Measurable g) :
    L.map f = L.map g ↔ f =ᵐ[L.law] g := by
  refine ⟨fun h ↦ .of_forall_separating_preimage MeasurableSet fun s hs ↦ ?_,
    L.map_congr hf hg⟩
  rw [← L.event_eq_event (hf hs) (hg hs), ← L.event_map hf hs, ← L.event_map hg hs, h]

lemma map_injective {f : α → β} (hf : MeasurableEmbedding f) :
    Function.Injective (fun L : Label R α ↦ L.map f) := by
  intro L M h
  change L.map f = M.map f at h
  refine Label.ext fun s hs => ?_
  rw [← preimage_image_eq s hf.injective,
    ← L.event_map hf.measurable (hf.measurableSet_image' hs),
    ← M.event_map hf.measurable (hf.measurableSet_image' hs), h]

@[simp] lemma map_const (y : β) : L.map (fun _ ↦ y) = const R y := by
  refine Label.ext fun s hs => ?_
  rw [L.event_map measurable_const hs, event_const _ hs]
  by_cases y ∈ s <;> simp [preimage, *]

lemma const_map {f : α → β} (hf : Measurable f) (x : α) :
    (const R x).map f = const R (f x) := by
  refine Label.ext fun s hs => ?_
  rw [event_map _ hf hs, event_const _ hs, event_const _ (hf hs)]
  simp

lemma ae_map {f : α → β} (hf : Measurable f) : Tendsto f (ae L.law) (ae (L.map f).law) := by
  rw [L.law_map hf]
  exact fun s h ↦ ae_of_ae_map hf.aemeasurable (p := fun y ↦ y ∈ s) h

lemma ae_map_iff {f : α → β} (hf : Measurable f) {p : β → Prop}
    (hp : MeasurableSet {y | p y}) :
    (∀ᵐ y ∂(L.map f).law, p y) ↔ ∀ᵐ x ∂L.law, p (f x) := by
  rw [L.law_map hf, MeasureTheory.ae_map_iff hf.aemeasurable hp]

lemma commutes_const (x : β) : L.Commutes (const R x) :=
  mkCommutes fun s t _ ht ↦ by
    rw [event_const _ ht]
    split
    · exact .one_right _
    · exact .zero_right _
section Prob

lemma law_univ_pos [Nontrivial R] : 0 < L.law univ := by
  rw [law_univ]
  exact ENNReal.ofReal_pos.mpr rr_one_pos

lemma law_eq_zero [Subsingleton R] : L.law = 0 := by
  rw [← Measure.measure_univ_eq_zero, ← L.event_eq_zero .univ]
  exact Subsingleton.elim _ _

instance [Nontrivial R] : NeZero L.law :=
  ⟨mt Measure.measure_univ_eq_zero.mpr L.law_univ_pos.ne'⟩

lemma prob_apply (s) : L.prob s = L.law s / L.law univ := by
  rw [prob, Measure.smul_apply, smul_eq_mul, mul_comm, div_eq_mul_inv]

lemma prob_real (s) : L.prob.real s = L.law.real s / rr (1 : R) := by
  rw [Measure.real, prob_apply, ENNReal.toReal_div, ← Measure.real,
    ← Measure.real, law_real_univ]

instance [Nontrivial R] : IsProbabilityMeasure L.prob where
  measure_univ := by
    rw [prob, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel L.law_univ_pos.ne' (measure_ne_top _ _)

lemma prob_eq_zero [Subsingleton R] : L.prob = 0 := by
  rw [prob, law_eq_zero, smul_zero]

instance : IsZeroOrProbabilityMeasure L.prob := by
  rcases subsingleton_or_nontrivial R with _|_
  · rw [prob_eq_zero]
    infer_instance
  · infer_instance

lemma smul_prob : L.law univ • L.prob = L.law := by
  rcases subsingleton_or_nontrivial R with _|_
  · rw [prob_eq_zero, smul_zero, law_eq_zero]
  · rw [prob, smul_smul, ENNReal.mul_inv_cancel L.law_univ_pos.ne' (measure_ne_top _ _), one_smul]

lemma ae_prob : ae L.prob = ae L.law := by
  ext s
  rw [mem_ae_iff, mem_ae_iff, prob, Measure.smul_apply, smul_eq_mul, mul_eq_zero,
    ENNReal.inv_eq_zero, or_iff_right (measure_ne_top _ _)]

lemma prob_map {f : α → β} (hf : Measurable f) :
    (L.map f).prob = L.prob.map f := by
  rw [prob, prob, law_univ, law_univ, L.law_map hf, Measure.map_smul _ hf.aemeasurable]
end Prob
end Label
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end
end

-- Cat.Length.Arr.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Charge
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {C : Sheet} {f g : C.Arr}
namespace Charge
variable (q : C.Charge)
@[simp] alias arr_negPort := Conjectures.Bsd.SeedC03.Sheet.Charge.arr_neg
end Charge
namespace Arr
variable [C.Length]
@[simp] alias len_negPort := Conjectures.Bsd.SeedC03.Sheet.Arr.len_neg
end Arr
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
