import Mathlib

section
noncomputable section
namespace Osc61
open MeasureTheory

abbrev L (K : Type) := K × K
abbrev V (K : Type) (j : ℕ) := Fin j → L K

variable {K : Type} [Field K]

def mul (a b : K) (x y : L K) : L K :=
  (x.1*y.1 + b*x.2*y.2, x.1*y.2 + x.2*y.1 + a*x.2*y.2)
def bar (a : K) (x : L K) : L K := (x.1 + a*x.2, -x.2)
def nm (a b : K) (x : L K) := x.1^2 + a*x.1*x.2 - b*x.2^2
def tr (a : K) (x : L K) := 2*x.1 + a*x.2
def herm (a : K) {j : ℕ} (T : Matrix (Fin j) (Fin j) (L K)) :=
  ∀ i l, T i l = bar a (T l i)
def det (a b : K) {j : ℕ} (T : Matrix (Fin j) (Fin j) (L K)) :=
  ∑ σ : Equiv.Perm (Fin j), ((Equiv.Perm.sign σ).val : ℤ) •
    (List.ofFn (fun i => T i (σ i))).foldl (mul a b) (1,0)
def quad (a b : K) {j : ℕ} (T : Matrix (Fin j) (Fin j) (L K)) (x : V K j) :=
  (∑ i, ∑ l, mul a b (bar a (x i)) (mul a b (T i l) (x l))).1
def pair (a b : K) (x y : L K) := tr a (mul a b (bar a x) y)
def lat {X : Type} [AddCommGroup X] [TopologicalSpace X] (B : AddSubgroup X) :=
  IsCompact (B : Set X) ∧ IsOpen (B : Set X)
def stable {X : Type} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (m : Measure X) (f : X → ℂ) (r : ℂ) :=
  ∃ B : AddSubgroup X, lat B ∧ ∀ A : AddSubgroup X, lat A → B ≤ A →
    (∫ x in (A : Set X), f x ∂m) = r

def absK [MeasurableSpace K] (μ : Measure K) (U : Set K) (x : K) :=
  (μ ((fun y => x*y) '' U)).toReal / (μ U).toReal

def settled {X : Type} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (m : Measure X) (f : X → ℂ) (r : ℂ) :=
  ∃ B : AddSubgroup X, lat B ∧ ∀ A : Set X, IsCompact A → (B : Set X) ⊆ A →
    (∀ x ∈ A, ∀ y ∈ B, x + y ∈ A) → (∫ x in A, f x ∂m) = r

theorem settled.stable {X : Type} [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    {m : Measure X} {f : X → ℂ} {r : ℂ} (h : settled m f r) : stable m f r := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,fun A hA hle => h _ hA.1 hle (fun _ hx _ hy => A.add_mem hx (hle hy))⟩

open scoped Pointwise

theorem lat.sup {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    {A B : AddSubgroup X} (hA : lat A) (hB : lat B) : lat (A ⊔ B) := by
  unfold lat
  rw [show ((A ⊔ B : AddSubgroup X) : Set X) = (A : Set X) + (B : Set X) from Set.ext fun _ => AddSubgroup.mem_sup]
  exact ⟨hA.1.add hB.1, hA.2.add_right⟩

theorem stable.unique {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] {m : Measure X} {f : X → ℂ} {r s : ℂ}
    (hr : stable m f r) (hs : stable m f s) : r = s := by
  obtain ⟨A,hA,hr⟩ := hr
  obtain ⟨B,hB,hs⟩ := hs
  exact (hr _ (hA.sup hB) le_sup_left).symm.trans (hs _ (hA.sup hB) le_sup_right)

end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (m : Measure X) [m.IsAddHaarMeasure]

def vol (A : AddSubgroup X) : ℂ := (m.real (A : Set X) : ℂ)

theorem lat.pos {A : AddSubgroup X} (h : lat A) : 0 < m.real (A : Set X) :=
  ENNReal.toReal_pos (h.2.measure_pos m ⟨0,A.zero_mem⟩).ne' h.1.measure_lt_top.ne

theorem lat.nz {A : AddSubgroup X} (h : lat A) : vol m A ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (h.pos m).ne'

theorem lat.int_const {A : AddSubgroup X} (h : lat A) (c : ℂ) :
    (∫ _ in (A : Set X), c ∂m) = vol m A * c := by
  rw [setIntegral_const, Complex.real_smul]
  rfl

theorem int_translate (f : X → ℂ) {A : Set X} (ha : MeasurableSet A)
    (t : X) (ht : ∀ x : X, x + t ∈ A ↔ x ∈ A) :
    (∫ x in A, f (x+t) ∂m) = ∫ x in A, f x ∂m := by
  rw [← integral_indicator ha, ← integral_indicator ha, ← integral_add_right_eq_self (μ := m)
    (A.indicator f) t]
  congr 1
  funext x
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((ht x).mpr hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (ht x).mp hx)]

theorem lat.shift {A : AddSubgroup X} (ha : lat A) (f : X → ℂ) {t : X} (ht : t ∈ A) :
    (∫ x in (A : Set X), f (x+t) ∂m) = ∫ x in (A : Set X), f x ∂m :=
  int_translate m f ha.2.measurableSet t (fun x => A.add_mem_cancel_right ht)

theorem lat.kill {A : AddSubgroup X} (ha : lat A) (f : X → ℂ)
    (hf : ∀ x y, f (x+y) = f x * f y) {t : X} (ht : t ∈ A) (h : f t ≠ 1) :
    (∫ x in (A : Set X), f x ∂m) = 0 := by
  have e := ha.shift m f ht
  simp_rw [hf, integral_mul_const] at e
  exact (mul_eq_zero.mp (show (∫ x in (A : Set X), f x ∂m) * (f t - 1) = 0 by
    rw [mul_sub, e, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr h)

theorem swap_int {A C : Set X} (hA : IsCompact A) (hC : IsCompact C)
    (f : X → X → ℂ) (hf : Continuous (Function.uncurry f)) :
    (∫ x in A, ∫ y in C, f x y ∂m ∂m) = ∫ y in C, ∫ x in A, f x y ∂m ∂m := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (hA.prod hC)

theorem avg {A : Set X} (hA : IsCompact A) {C : AddSubgroup X} (hC : lat C)
    (h : ∀ x ∈ A, ∀ y ∈ C, x + y ∈ A) {f : X → ℂ} (hf : Continuous f) :
    (∫ x in A, ∫ y in (C : Set X), f (x+y) ∂m ∂m) =
      vol m C * ∫ x in A, f x ∂m := by
  rw [swap_int m hA hC.1 (fun x y => f (x+y)) (hf.comp continuous_add), ← hC.int_const m]
  apply setIntegral_congr_fun hC.2.measurableSet
  intro y hy
  apply int_translate m f hA.measurableSet
  intro x
  refine ⟨fun hx => ?_, fun hx => h _ hx _ hy⟩
  simpa using h _ hx _ (C.neg_mem hy)

theorem settled_of_window {f : X → ℂ} (hf : Continuous f)
    {B C : AddSubgroup X} (hB : lat B) (hC : lat C) (hCB : C ≤ B)
    (hwin : ∀ x ∉ B, (∫ y in (C : Set X), f (x+y) ∂m) = 0) :
    settled m f (∫ x in (B : Set X), f x ∂m) := by
  refine ⟨B,hB,?_⟩
  intro A hA hba hadd
  apply mul_left_cancel₀ (hC.nz m)
  rw [← avg m hA hC (fun x hx y hy => hadd x hx y (hCB hy)) hf,
    ← avg m hB.1 hC (fun _ hx _ hy => B.add_mem hx (hCB hy)) hf]
  let F := fun x => ∫ y in (C : Set X), f (x+y) ∂m
  have he : (B : Set X).indicator F = F := by
    funext x
    by_cases hx : x ∈ B
    · exact Set.indicator_of_mem hx F
    rw [Set.indicator_of_notMem hx]
    exact (hwin x hx).symm
  change (∫ x in A, F x ∂m) = ∫ x in (B : Set X), F x ∂m
  conv_lhs => rw [← he, setIntegral_indicator hB.2.measurableSet, Set.inter_eq_self_of_subset_right hba]

end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory Filter Topology
open scoped Pointwise ComplexConjugate

section
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem count_top (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : SecondCountableTopology K := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  let := isUniformAddGroup_of_addCommGroup (G := K)
  let : (Valued.v (R := K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  open scoped Valued in
  have : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  infer_instance

theorem small_K {A : Set K} (ha : A ∈ 𝓝 (0 : K)) : ∃ C : AddSubgroup K, lat C ∧ (C : Set K) ⊆ A := by
  obtain ⟨r,hr,hs⟩ := (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mp ha
  let C := (ValuativeRel.valuation K).ltAddSubgroup (Units.mk0 r hr)
  have ho : IsOpen (C : Set K) :=
    C.isOpen_of_mem_nhds ((IsValuativeTopology.hasBasis_nhds_zero' K).mem_of_mem hr)
  exact ⟨C,⟨(IsNonarchimedeanLocalField.isCompact_closedBall K r).of_isClosed_subset
    (C.isClosed_of_isOpen ho) (fun x h => (show ValuativeRel.valuation K x < r from h).le), ho⟩,hs⟩

theorem small_L {A : Set (L K)} (ha : A ∈ 𝓝 (0 : L K)) :
    ∃ C : AddSubgroup (L K), lat C ∧ (C : Set (L K)) ⊆ A := by
  rw [nhds_prod_eq] at ha
  obtain ⟨U,hU,V,hV,h⟩ := Filter.mem_prod_iff.mp ha
  obtain ⟨C,hC,hCU⟩ := small_K hU
  obtain ⟨D,hD,hDV⟩ := small_K hV
  exact ⟨C.prod D,⟨hC.1.prod hD.1,hC.2.prod hD.2⟩,fun _ hx => h ⟨hCU hx.1,hDV hx.2⟩⟩

theorem psi_facts (p : ℕ) [Fact p.Prime] [CharP K p]
    (ψ : K → ℂ) (hc : Continuous ψ) (h0 : ψ 0 = 1) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) :
    IsLocallyConstant ψ ∧ ∀ x : K, ‖ψ x‖ = 1 ∧ ψ (-x) = conj (ψ x) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have he (x : K) : ψ x ^ p = 1 := by
    have h (n : ℕ) : ψ x ^ n = ψ (n • x) := by
      induction n with
      | zero => simp [h0]
      | succ n ih => rw [pow_succ, ih, succ_nsmul, ha]
    rw [h, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul, h0]
  have hf : (Set.range ψ).Finite := by
    apply (Polynomial.nthRootsFinset p (1 : ℂ)).finite_toSet.subset
    rintro _ ⟨x,rfl⟩
    exact (Polynomial.mem_nthRootsFinset hp 1).mpr (he x)
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h := (hf.sdiff (t := {ψ x})).isClosed.isOpen_compl
    filter_upwards [(h.preimage hc).mem_nhds (x := x) (by simp)] with y hy
    exact by_contradiction fun hne => hy ⟨Set.mem_range_self _,hne⟩
  · intro x
    have hn : ‖ψ x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne').mp
      (by rw [← norm_pow, he, norm_one])
    refine ⟨hn, mul_left_cancel₀ (show ψ x ≠ 0 by exact norm_ne_zero_iff.mp (by rw [hn]; simp)) ?_⟩
    rw [← ha, add_neg_cancel, h0, Complex.mul_conj', hn]
    simp

end

variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (m : Measure X) [m.IsAddHaarMeasure]

theorem lat_of_volume {C A : AddSubgroup X} (hC : lat C) (hle : C ≤ A)
    (ha : vol m A ≠ 0) : lat A := by
  have hfin : m (A : Set X) ≠ ⊤ := by
    intro h
    exact ha (by simp [vol, Measure.real,h])
  have ho : IsOpen (A : Set X) :=
    A.isOpen_of_mem_nhds (mem_of_superset (hC.2.mem_nhds C.zero_mem) hle)
  obtain ⟨D,_,hD,h⟩ := ho.measurableSet.exists_isCompact_sdiff_lt hfin
    (hC.2.measure_pos m ⟨0,C.zero_mem⟩).ne'
  refine ⟨(hD.add hC.1).of_isClosed_subset (A.isClosed_of_isOpen ho) ?_,ho⟩
  intro x hx
  by_contra hn
  apply h.not_ge
  rw [← measure_preimage_add_right m (-x) (C : Set X)]
  apply measure_mono
  intro y hy
  change y + -x ∈ C at hy
  refine ⟨by simpa using A.add_mem (hle hy) hx, fun hd => ?_⟩
  exact hn ⟨y,hd,-(y + -x), C.neg_mem hy, by simp⟩

end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory Filter Topology

variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (m : Measure X) [m.IsAddHaarMeasure]

structure Kernel (X : Type) [AddCommGroup X] where
  k : X → X → ℂ
  symm : ∀ x y, k x y = k y x
  zero : ∀ x, k x 0 = 1
  add : ∀ x y z, k x (y+z) = k x y * k x z

variable (P : Kernel X)

def SelfD : Prop := ∀ f : X → ℂ, IsLocallyConstant f → HasCompactSupport f →
  (∫ x, ∫ y, f y * P.k x y ∂m ∂m) = f 0

def per (A : AddSubgroup X) : AddSubgroup X := by
  refine { carrier := {x | ∀ y ∈ A, P.k x y = 1}, add_mem' := ?_, zero_mem' := ?_, neg_mem' := ?_ }
  · intro x z hx hz y hy
    rw [P.symm, P.add, P.symm y x, P.symm y z, hx y hy, hz y hy, one_mul]
  · intro y _
    exact (P.symm _ _).trans (P.zero _)
  · intro x hx y hy
    have h := P.add y x (-x)
    rw [add_neg_cancel, P.zero, P.symm y x, hx y hy, one_mul, P.symm] at h
    exact h.symm

theorem lat.test {A : AddSubgroup X} (hA : lat A)
    {f : X → ℂ} (hf : IsLocallyConstant f) (hs : SelfD m P) :
    (∫ x, ∫ y in (A : Set X), f y * P.k x y ∂m ∂m) = f 0 := by
  have hl : IsLocallyConstant ((A : Set X).indicator f) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ A
    · filter_upwards [hA.2.mem_nhds hx, hf.eventually_eq x] with y hy he
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx,he]
    · filter_upwards [hA.1.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]
  have hc : HasCompactSupport ((A : Set X).indicator f) :=
    .of_support_subset_isCompact hA.1 (Set.support_indicator_subset ..)
  have he := hs _ hl hc
  rw [Set.indicator_of_mem A.zero_mem] at he
  rw [← he]
  congr 1
  funext x
  rw [← integral_indicator hA.2.measurableSet]
  congr 1
  funext y
  by_cases hy : y ∈ A
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
  rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy,zero_mul]

theorem lat.int_k {A : AddSubgroup X} (hA : lat A) (x : X) :
    (∫ y in (A : Set X), P.k x y ∂m) = (per P A : Set X).indicator (fun _ => vol m A) x := by
  by_cases hx : x ∈ per P A
  · rw [Set.indicator_of_mem hx, ← mul_one (vol m A), ← hA.int_const m]
    exact setIntegral_congr_fun hA.2.measurableSet hx
  rw [Set.indicator_of_notMem hx]
  change ¬∀ y ∈ A, P.k x y = 1 at hx
  push Not at hx
  obtain ⟨t,ht,h⟩ := hx
  exact hA.kill m _ (P.add x) ht h

theorem lat.dual {C A : AddSubgroup X} (hA : lat A) (hC : lat C) (hle : C ≤ per P A)
    (hs : SelfD m P) : lat (per P A) ∧ vol m (per P A) * vol m A = 1 := by
  have ho : IsOpen (per P A : Set X) :=
    (per P A).isOpen_of_mem_nhds (mem_of_superset (hC.2.mem_nhds C.zero_mem) hle)
  have h := hA.test m P (f := fun _ => 1) ((IsLocallyConstant.iff_eventually_eq _).mpr (fun _ => Filter.Eventually.of_forall fun _ => rfl)) hs
  simp only [one_mul, hA.int_k m P] at h
  rw [integral_indicator ho.measurableSet, setIntegral_const, Complex.real_smul] at h
  refine ⟨lat_of_volume m hC hle ?_,h⟩
  intro hz
  change vol m _ * vol m _ = 1 at h
  rw [hz, zero_mul] at h
  exact zero_ne_one h

end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory Filter Topology
open scoped ComplexConjugate

variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (m : Measure X) [m.IsAddHaarMeasure]

theorem gauss_norm (P : Kernel X) (hs : SelfD m P) {f : X → ℂ}
    (hf : IsLocallyConstant f) (h0 : f 0 = 1) (hn : ∀ x, ‖f x‖ = 1)
    (ha : ∀ x y, f (x+y) = f x * f y * P.k x y)
    {C : AddSubgroup X} (hC : lat C) (h : ∀ y ∈ C, f y = 1)
    (hB : lat (per P C)) (hle : C ≤ per P C) :
    ‖∫ x in (per P C : Set X), f x ∂m‖ = 1 := by
  let B := per P C
  let J := ∫ x in (B : Set X), f x ∂m
  have four (x : X) : (∫ y in (B : Set X), f y * P.k x y ∂m) =
      (B : Set X).indicator (fun x => conj (f x) * J) x := by
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      unfold J
      rw [← hB.shift m f hx, ← integral_const_mul]
      apply setIntegral_congr_fun hB.2.measurableSet
      intro y _
      change f y * P.k x y = conj (f x) * f (y+x)
      rw [add_comm y x, ha, ← mul_assoc, ← mul_assoc, Complex.conj_mul', hn]
      simp
    rw [Set.indicator_of_notMem hx]
    change ¬∀ y ∈ C, P.k x y = 1 at hx
    push Not at hx
    obtain ⟨t,ht,ht'⟩ := hx
    have step := hB.shift m (fun y => f y * P.k x y) (hle ht)
    have step' : (∫ y in (B : Set X), f (y+t) * P.k x (y+t) ∂m) =
        (∫ y in (B : Set X), f y * P.k x y ∂m) * P.k x t := by
      rw [← integral_mul_const]
      apply setIntegral_congr_fun hB.2.measurableSet
      intro y hy
      have he : P.k y t = 1 := hy _ ht
      dsimp only
      rw [ha,h t ht,he,mul_one,mul_one,P.add,mul_assoc]
    rw [step'] at step
    exact (mul_eq_zero.mp (show (∫ y in (B : Set X), f y * P.k x y ∂m) * (P.k x t - 1) = 0
      by rw [mul_sub,step,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr ht')
  have he := hB.test m P hf hs
  change (∫ x, ∫ y in (B : Set X), f y * P.k x y ∂m ∂m) = f 0 at he
  simp_rw [four] at he
  rw [integral_indicator hB.2.measurableSet, integral_mul_const, integral_conj,h0] at he
  change conj J * J = 1 at he
  have he' := congrArg norm he
  rw [norm_mul, RCLike.norm_conj, norm_one] at he'
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg J) (by decide : (2:ℕ) ≠ 0)).mp
    (by rw [sq]; exact he')

section
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

def pk (a b : K) (ψ : K → ℂ) (h0 : ψ 0 = 1) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (d : K) : Kernel (L K) where
  k x y := ψ (d * pair a b x y)
  symm x y := by congr 2; unfold pair tr mul bar; dsimp; ring
  zero x := by simp [pair,tr,mul,bar,h0]
  add x y z := by rw [← ha]; congr 1; unfold pair tr mul bar; dsimp; ring

def ph (a b : K) (ψ : K → ℂ) (d : K) (x : L K) := ψ (d * nm a b x)

theorem ph_add (a b : K) (ψ : K → ℂ) (h0 : ψ 0 = 1) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (d : K) (x y : L K) : ph a b ψ d (x+y) =
      ph a b ψ d x * ph a b ψ d y * (pk a b ψ h0 ha d).k x y := by
  unfold ph pk
  dsimp only
  rw [← ha, ← ha]
  congr 1
  unfold nm pair tr mul bar
  dsimp
  ring

theorem ph_local (a b : K) {ψ : K → ℂ} (hp : IsLocallyConstant ψ) (d : K) :
    IsLocallyConstant (ph a b ψ d) := by
  exact hp.comp_continuous (show Continuous (fun x => d * nm a b x) by unfold nm; fun_prop)

theorem ph_window (a b : K) (ψ : K → ℂ) (h0 : ψ 0 = 1)
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) (hp : IsLocallyConstant ψ)
    (ν : Measure (L K)) [ν.IsAddHaarMeasure] (hs : SelfD ν (pk a b ψ h0 ha 1))
    (d : K) (hd : d ≠ 0) :
    ∃ C : AddSubgroup (L K), lat C ∧ (∀ y ∈ C, ph a b ψ d y = 1) ∧
      lat (per (pk a b ψ h0 ha d) C) ∧ C ≤ per (pk a b ψ h0 ha d) C ∧
      ∀ x ∉ per (pk a b ψ h0 ha d) C, (∫ y in (C : Set (L K)), ph a b ψ d (x+y) ∂ν) = 0 := by
  let P := pk a b ψ h0 ha d
  let f := ph a b ψ d
  have hzero : f 0 = 1 := by simp [f,ph,nm,h0]
  obtain ⟨C,hC,hCf⟩ := small_L ((ph_local a b hp d).eventually_eq 0)
  have h (y) (hy : y ∈ C) : f y = 1 := (hCf hy).trans hzero
  have hle : C ≤ per P C := by
    intro x hx y hy
    have e : f (x+y) = f x * f y * P.k x y := ph_add a b ψ h0 ha d x y
    rw [h _ (C.add_mem hx hy),h _ hx,h _ hy,one_mul,one_mul] at e
    exact e.symm
  let ed := ContinuousAddEquiv.mulLeft (Units.mk0 d hd)
  let e : L K ≃ₜ+ L K :=
    { toAddEquiv := ed.toAddEquiv.prodCongr ed.toAddEquiv
      continuous_toFun := ed.continuous.prodMap ed.continuous
      continuous_invFun := ed.symm.continuous.prodMap ed.symm.continuous }
  let D := C.map e.toAddEquiv.toAddMonoidHom
  have hD : lat D := ⟨hC.1.image e.continuous,e.isOpenMap _ hC.2⟩
  have he : per P C = per (pk a b ψ h0 ha 1) D := by
    have he' (x y : L K) : (pk a b ψ h0 ha 1).k x (e y) = P.k x y := by
      change ψ (1 * pair a b x (d * y.1,d * y.2)) = ψ (d * pair a b x y)
      congr 1
      unfold pair tr mul bar
      dsimp
      ring
    apply SetLike.ext
    intro x
    constructor
    · rintro hx _ ⟨y,hy,rfl⟩
      exact (he' x y).trans (hx y hy)
    · intro hx y hy
      exact (he' x y).symm.trans (hx _ ⟨y,hy,rfl⟩)
  have hB : lat (per P C) := by
    rw [he] at hle ⊢
    exact (hD.dual ν _ hC hle hs).1
  refine ⟨C,hC,h,hB,hle,?_⟩
  intro x hx
  have eq : (∫ y in (C : Set (L K)), ph a b ψ d (x+y) ∂ν) =
      f x * ∫ y in (C : Set (L K)), P.k x y ∂ν := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun hC.2.measurableSet
    intro y hy
    change f (x+y) = f x * P.k x y
    exact (ph_add a b ψ h0 ha d x y).trans (by rw [show ph a b ψ d y = 1 from h y hy,mul_one])
  rw [eq,hC.int_k ν P,Set.indicator_of_notMem hx,mul_zero]

theorem gauss_main (a b : K) (ψ : K → ℂ) (h0 : ψ 0 = 1)
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) (hp : IsLocallyConstant ψ)
    (hn : ∀ x : K, ‖ψ x‖ = 1 ∧ ψ (-x) = conj (ψ x))
    (ν : Measure (L K)) [ν.IsAddHaarMeasure] (hs : SelfD ν (pk a b ψ h0 ha 1)) :
    ∃ g : K → ℂ, (∀ d, d ≠ 0 → settled ν (fun x => ψ (-(d * nm a b x))) (g d)) ∧
      ‖g 1‖ = 1 ∧ g (-1) = conj (g 1) := by
  have h (d : K) : ∃ r : ℂ, d ≠ 0 → settled ν (fun x => ψ (-(d * nm a b x))) r := by
    by_cases hd : d = 0
    · exact ⟨0,fun h => (h hd).elim⟩
    obtain ⟨C,hC,_,hB,hle,hw⟩ := ph_window a b ψ h0 ha hp ν hs (-d) (neg_ne_zero.mpr hd)
    have h := settled_of_window ν (ph_local a b hp (-d)).continuous hB hC hle hw
    rw [show ph a b ψ (-d) = (fun x => ψ (-(d * nm a b x))) by funext x; rw [ph, neg_mul]] at h
    exact ⟨_,fun _ => h⟩
  choose g hg using h
  obtain ⟨C,hC,hf,hB,hle,hw⟩ := ph_window a b ψ h0 ha hp ν hs 1 one_ne_zero
  have e := settled_of_window ν (ph_local a b hp 1).continuous hB hC hle hw
  have H := gauss_norm ν _ hs (ph_local a b hp 1) (by simp [ph,nm,h0]) (fun x => (hn _).1)
    (ph_add a b ψ h0 ha 1) hC hf hB hle
  have hneg : stable ν (ph a b ψ 1) (g (-1)) := by
    unfold ph
    simpa only [neg_mul,neg_neg] using (hg (-1) (neg_ne_zero.mpr one_ne_zero)).stable
  have hgconj : stable ν (ph a b ψ 1) (conj (g 1)) := by
    obtain ⟨B,hB,hg⟩ := (hg 1 one_ne_zero).stable
    refine ⟨B,hB,?_⟩
    intro A hA hl
    rw [← hg _ hA hl, ← integral_conj]
    congr 1
    funext x
    rw [(hn _).2,starRingEnd_apply,starRingEnd_apply,star_star]; rfl
  have he := hneg.unique hgconj
  refine ⟨g,hg,?_,he⟩
  rw [← RCLike.norm_conj (g 1), ← e.stable.unique hgconj]
  exact H

end
end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (m : Measure X) [m.IsAddHaarMeasure]
  {j : ℕ}

abbrev box (A : Fin j → AddSubgroup X) : AddSubgroup (Fin j → X) :=
  AddSubgroup.pi Set.univ A

theorem lat_box {A : Fin j → AddSubgroup X} (h : ∀ i, lat (A i)) : lat (box A) := by
  unfold lat box
  rw [AddSubgroup.coe_pi]
  exact ⟨isCompact_univ_pi (fun i => (h i).1),
    isOpen_set_pi Set.finite_univ (fun i _ => (h i).2)⟩

theorem box_integral (A : Fin j → AddSubgroup X) (f : Fin j → X → ℂ) :
    (∫ x in (box A : Set (Fin j → X)), ∏ i, f i (x i) ∂Measure.pi (fun _ => m)) =
      ∏ i, ∫ y in (A i : Set X), f i y ∂m := by
  unfold box
  rw [AddSubgroup.coe_pi,Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod f

theorem box_vol (A : AddSubgroup X) (h : lat A) (j : ℕ) :
    vol (Measure.pi (fun _ : Fin j => m)) (box (fun _ => A)) = vol m A ^ j := by
  have e := box_integral m (fun _ : Fin j => A) (fun _ _ => 1)
  simpa only [Finset.prod_const_one, setIntegral_const, Complex.real_smul,
    vol, mul_one, Finset.prod_const,Finset.card_univ,Fintype.card_fin] using e

def kp (P : Kernel X) (j : ℕ) : Kernel (Fin j → X) where
  k x y := ∏ i, P.k (x i) (y i)
  symm x y := Finset.prod_congr rfl (fun _ _ => P.symm _ _)
  zero x := by simp [P.zero]
  add x y z := by simp [P.add,Finset.prod_mul_distrib]

theorem per_box (P : Kernel X) (A : AddSubgroup X) (j : ℕ) :
    per (kp P j) (box (fun _ => A)) = box (fun _ => per P A) := by
  apply SetLike.ext
  intro x
  constructor
  · intro h i _ y hy
    let w : Fin j → X := fun l => if l = i then y else 0
    have hw : w ∈ box (fun _ => A) := by
      intro l _
      dsimp [w]
      split
      · exact hy
      · exact A.zero_mem
    have e : ∏ l, P.k (x l) (w l) = 1 := h w hw
    rw [Finset.prod_eq_single i (by intro l _ hn; simp [w,hn,P.zero]) (by simp)] at e
    simpa [w] using e
  · intro h y hy
    change ∏ i, P.k (x i) (y i) = 1
    exact Finset.prod_eq_one (fun i hi => h i (Set.mem_univ i) _ (hy i (Set.mem_univ i)))

theorem vol_unique (n : Measure X) [n.IsAddHaarMeasure]
    (A B : AddSubgroup X) (hm : vol m A * vol m B = 1) (hn : vol n A * vol n B = 1) :
    m = n := by
  let c := Measure.addHaarScalarFactor m n
  have h : m = c • n := Measure.isAddLeftInvariant_eq_smul m n
  have he (A : AddSubgroup X) : vol m A = (c : ℂ) * vol n A := by
    rw [h,vol,vol,measureReal_nnreal_smul_apply,Complex.ofReal_mul]
  have e : (c : ℂ)^2 = 1 := by
    rw [he,he,mul_mul_mul_comm,hn,mul_one] at hm
    rwa [sq]
  have ec : c^2 = 1 := by exact_mod_cast e
  have := (pow_eq_one_iff_of_nonneg (show 0 ≤ c from zero_le) (by decide : (2:ℕ) ≠ 0)).mp ec
  rw [h,this,one_smul]

theorem box_measure (P : Kernel X) (hs : SelfD m P)
    {A : AddSubgroup X} (hA : lat A) (hle : A ≤ per P A)
    (n : Measure (Fin j → X)) [n.IsAddHaarMeasure] (ht : SelfD n (kp P j)) :
    n = Measure.pi (fun _ : Fin j => m) := by
  have h := lat_box (fun _ : Fin j => hA)
  have hle' : box (fun _ : Fin j => A) ≤ per (kp P j) (box (fun _ => A)) := by
    rw [per_box]
    exact fun x hx i hi => hle (hx i hi)
  have hn := (h.dual n _ h hle' ht).2
  rw [per_box] at hn
  refine vol_unique n _ _ _ hn ?_
  obtain ⟨hB,hv⟩ := hA.dual m P hA hle hs
  rw [box_vol m _ hB, box_vol m _ hA, ← mul_pow, hv, one_pow]

end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] (m : Measure X) [m.IsAddHaarMeasure]

theorem stable_pull (e : X ≃ₜ+ X) (he : MeasurePreserving e m m)
    (f : X → ℂ) {r : ℂ} (h : stable m (fun x => f (e x)) r) : stable m f r := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C.map e.toAddEquiv.toAddMonoidHom,
    ⟨hC.1.image e.continuous,e.isOpenMap _ hC.2⟩,?_⟩
  intro A hA hle
  let B := A.comap e.toAddEquiv.toAddMonoidHom
  have hB : lat B := ⟨e.toHomeomorph.isCompact_preimage.mpr hA.1,hA.2.preimage e.continuous⟩
  have hle' : C ≤ B := fun x hx => hle ⟨x,hx,rfl⟩
  rw [← h B hB hle', ← integral_indicator hA.2.measurableSet, ← integral_indicator hB.2.measurableSet,
    ← he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  congr 1

theorem self_one (P : Kernel X) (n : Measure (Fin 1 → X)) [n.IsAddHaarMeasure]
    (hs : SelfD n (kp P 1)) : ∃ m : Measure X, m.IsAddHaarMeasure ∧ SelfD m P := by
  let e : (Fin 1 → X) ≃ₜ+ X :=
    { toFun := fun x => x 0
      invFun := fun x _ => x
      left_inv := fun x => funext fun i => congrArg x (Subsingleton.elim 0 i)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      continuous_toFun := continuous_apply _
      continuous_invFun := continuous_pi fun _ => continuous_id }
  refine ⟨n.map e, e.isAddHaarMeasure_map n, ?_⟩
  intro f hf hc
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [he.integral_map]
  simp_rw [he.integral_map]
  have h := hs (f ∘ e) (hf.comp_continuous e.continuous) (hc.comp_homeomorph e.toHomeomorph)
  simp only [kp,Fin.prod_univ_one, Function.comp_apply, map_zero] at h
  exact h

theorem stable_box {j : ℕ} (f : Fin j → X → ℂ) (hf : ∀ i, Continuous (f i))
    (r : Fin j → ℂ) (hr : ∀ i, stable m (f i) (r i))
    (C B : Fin j → AddSubgroup X) (hc : ∀ i, lat (C i)) (hb : ∀ i, lat (B i))
    (hle : ∀ i, C i ≤ B i)
    (hw : ∀ i, ∀ x ∉ B i, (∫ y in (C i : Set X), f i (x+y) ∂m) = 0) :
    stable (Measure.pi (fun _ : Fin j => m)) (fun x => ∏ i, f i (x i)) (∏ i, r i) := by
  have he (i : Fin j) : r i = (∫ x in (B i : Set X), f i x ∂m) :=
    (hr i).unique (settled_of_window m (hf i) (hb i) (hc i) (hle i) (hw i)).stable
  simp_rw [he]
  rw [← box_integral m B f]
  apply settled.stable
  refine settled_of_window _ (continuous_finsetProd _ fun i _ => (hf i).comp (continuous_apply i))
    (lat_box hb) (lat_box hc) (fun x hx i hi => hle i (hx i hi)) ?_
  intro x hx
  change ¬∀ i ∈ (Set.univ : Set (Fin j)), x i ∈ B i at hx
  push Not at hx
  obtain ⟨i, hi, hn⟩ := hx
  change (∫ y in (box C : Set (Fin j → X)), ∏ i, f i (x i + y i) ∂Measure.pi (fun _ => m)) = 0
  rw [box_integral m C (fun i y => f i (x i + y))]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hw i _ hn)

section
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

theorem stable_diag (a b : K) (ψ : K → ℂ) (h0 : ψ 0 = 1)
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) (hp : IsLocallyConstant ψ)
    (ν : Measure (L K)) [ν.IsAddHaarMeasure] (hs : SelfD ν (pk a b ψ h0 ha 1))
    (g : K → ℂ) (hg : ∀ d, d ≠ 0 → settled ν (fun x => ψ (-(d * nm a b x))) (g d))
    {j : ℕ} (t : Fin j → K) (ht : ∀ i, t i ≠ 0) (n : Measure (V K j)) [n.IsAddHaarMeasure]
    (hn : SelfD n (kp (pk a b ψ h0 ha 1) j)) :
    stable n (fun x => ∏ i, ψ (-(t i * nm a b (x i)))) (∏ i, g (t i)) := by
  obtain ⟨A,hA,_,_,hle,_⟩ := ph_window a b ψ h0 ha hp ν hs 1 one_ne_zero
  rw [box_measure ν _ hs hA hle n hn]
  have H (i : Fin j) := ph_window a b ψ h0 ha hp ν hs (-t i) (neg_ne_zero.mpr (ht i))
  choose C hC h0' hB hle' hw using H
  have hph (i : Fin j) : ph a b ψ (-t i) = fun x => ψ (-(t i * nm a b x)) := by
    funext x
    rw [ph,neg_mul]
  refine stable_box ν (fun i x => ψ (-(t i * nm a b x))) ?_ (fun i => g (t i))
    (fun i => (hg _ (ht i)).stable) C _ hC hB hle' ?_
  · intro i
    rw [← hph i]
    exact (ph_local a b hp _).continuous
  · intro i
    simpa only [ph,neg_mul] using hw i

end
end Osc61
end
end

section
noncomputable section
namespace Osc61.Diag
open Matrix
open scoped Matrix

variable {R I : Type} [CommRing R] [StarRing R] [Fintype I] [DecidableEq I]
abbrev Mat (I R : Type) := Matrix I I R

inductive Moves : Mat I R → Mat I R → Prop
| refl (A) : Moves A A
| step (A M) (h : M * M = 1) (hd : M.det = -1) : Moves A (Mᴴ * A * M)
| trans {A B C} : Moves A B → Moves B C → Moves A C

theorem Moves.det {A B : Mat I R} (h : Moves A B) : B.det = A.det := by
  induction h with
  | refl => rfl
  | step A M hm hd => simp [det_mul, det_conjTranspose, hd]
  | trans _ _ h1 h2 => exact h2.trans h1

theorem Moves.herm {A B : Mat I R} (h : Moves A B) (ha : Aᴴ = A) : Bᴴ = B := by
  induction h with
  | refl => exact ha
  | step A M hm hd => simp [conjTranspose_mul, ha, Matrix.mul_assoc]
  | trans _ _ h1 h2 => exact h2 (h1 ha)

def sh (i : I) (c : I → R) : Mat I R :=
  1 + of (fun u v => if u = i then c v else 0)

omit [StarRing R] in
lemma mul_sh (A : Mat I R) (i : I) (c : I → R) (u v : I) :
    (A * sh i c) u v = A u v + A u i * c v := by
  rw [sh, Matrix.mul_add, Matrix.mul_one]
  simp [Matrix.mul_apply, mul_ite]

lemma star_sh_mul (A : Mat I R) (i : I) (c : I → R) (u v : I) :
    ((sh i c)ᴴ * A) u v = A u v + star (c u) * A i v := by
  rw [sh, conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.one_mul]
  simp [Matrix.mul_apply, ite_mul, apply_ite star]

def stepAt (A : Mat I R) (i : I) (c : I → R) := (sh i c)ᴴ * A * sh i c

lemma stepAt_apply (A : Mat I R) (i : I) (c : I → R) (u v : I) :
    stepAt A i c u v =
      A u v + star (c u) * A i v + (A u i + star (c u) * A i i) * c v := by
  rw [stepAt, mul_sh, star_sh_mul, star_sh_mul]

lemma step_move (A : Mat I R) (i : I) (c : I → R) (hc : c i = -2) :
    Moves A (stepAt A i c) := by
  apply Moves.step
  · ext u v
    rw [mul_sh]
    by_cases hu : u = i
    · subst u
      simp [sh, hc]
      ring
    · simp [sh, hu]
  · have he : sh i c = (1 : Mat I R).updateRow i (∑ k, (sh i c i k) • (1 : Mat I R) k) := by
      ext u v
      by_cases hu : u = i
      · subst u
        simp [Finset.sum_apply, Matrix.one_apply]
      · simp [sh, hu]
    rw [he, det_updateRow_sum]
    simp [sh, hc]
    ring



def Outside (s : Finset I) (A : Mat I R) := ∀ i ∉ s, ∀ j, i ≠ j → A i j = 0

lemma keep_out {s : Finset I} {A : Mat I R} (h : Outside s A) (i : I) (hi : i ∈ s)
    (c : I → R) (hc : ∀ u ∉ s, c u = 0) : Outside s (stepAt A i c) := by
  intro u hu v huv
  have hne : u ≠ i := by rintro rfl; exact hu hi
  simp [stepAt_apply, hc u hu, h u hu i hne, h u hu v huv]

lemma pivot (htr : ∀ z : R, z ≠ 0 → ∃ w : R, z*w + star (z*w) ≠ 0)
    {s : Finset I} (hs : s.Nonempty) (A : Mat I R) (hout : Outside s A)
    (ha : Aᴴ = A) (hd : A.det ≠ 0) :
    ∃ B : Mat I R, Moves A B ∧ Outside s B ∧ ∃ i ∈ s, B i i ≠ 0 := by
  classical
  by_cases h : ∃ i ∈ s, A i i ≠ 0
  · exact ⟨A, .refl A, hout, h⟩
  push Not at h
  obtain ⟨i, hi⟩ := hs
  obtain ⟨j, hj⟩ : ∃ j, A i j ≠ 0 := by
    by_contra! hn
    exact hd (det_eq_zero_of_row_eq_zero i hn)
  have hij : j ≠ i := by rintro rfl; exact hj (h _ hi)
  have he : star (A j i) = A i j := congrFun (congrFun ha i) j
  have hn : A j i ≠ 0 := by intro hz; simp [hz] at he; exact hj he.symm
  have hjs : j ∈ s := by by_contra hc; exact hn (hout _ hc i hij)
  obtain ⟨w, hw⟩ := htr _ hn
  let c : I → R := fun u => if u = i then -2 else if u = j then w else 0
  refine ⟨stepAt A i c, step_move A i c (by simp [c]), keep_out hout i hi c ?_, j, hjs, ?_⟩
  · intro u hu
    have h1 : u ≠ i := by rintro rfl; exact hu hi
    have h2 : u ≠ j := by rintro rfl; exact hu hjs
    simp [c,h1,h2]
  · rw [stepAt_apply, h j hjs, h i hi, show c j = w by simp [c,hij]]
    simpa [star_mul, he, add_comm] using hw

lemma eliminate (hu : ∀ z : R, star z = z → z ≠ 0 → IsUnit z)
    {s : Finset I} (A : Mat I R) (hout : Outside s A)
    (ha : Aᴴ = A) (i : I) (hi : i ∈ s) (hne : A i i ≠ 0) :
    ∃ B : Mat I R, Moves A B ∧ Outside (s.erase i) B := by
  obtain ⟨v, hv⟩ := hu (A i i) (congrFun (congrFun ha i) i) hne
  let c : I → R := fun u => if u = i then -2 else -(↑v⁻¹ * A i u)
  refine ⟨stepAt A i c, step_move A i c (by simp [c]), ?_⟩
  have hkeep : Outside s (stepAt A i c) := by
    apply keep_out hout i hi
    intro u h
    have hne' : u ≠ i := by rintro rfl; exact h hi
    have h0 : star (A u i) = A i u := congrFun (congrFun ha i) u
    simp [c, hne', ← h0, hout u h i hne']
  intro u h j hne'
  by_cases he : u = i
  · subst u
    rw [stepAt_apply, show c i = -2 by simp [c], show c j = -(↑v⁻¹ * A i j) by simp [c,hne'.symm]]
    have he : A i i * (↑v⁻¹ * A i j) = A i j := by rw [← hv, ← mul_assoc, Units.mul_inv, one_mul]
    rw [star_neg, star_ofNat]
    linear_combination he
  · exact hkeep _ (fun hu' => h (Finset.mem_erase.mpr ⟨he, hu'⟩)) j hne'



lemma reduce (hu : ∀ z : R, star z = z → z ≠ 0 → IsUnit z)
    (htr : ∀ z : R, z ≠ 0 → ∃ w : R, z*w + star (z*w) ≠ 0)
    (s : Finset I) (A : Mat I R) (hout : Outside s A) (ha : Aᴴ = A) (hd : A.det ≠ 0) :
    ∃ B : Mat I R, Moves A B ∧ ∀ i j, i ≠ j → B i j = 0 := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨A, .refl A, fun i => hout i (by simp)⟩
    obtain ⟨B, hB, hb, i, hi, hne⟩ := pivot htr hs A hout ha hd
    obtain ⟨C, hC, hc⟩ := eliminate hu B hb (hB.herm ha) i hi hne
    have m := hB.trans hC
    obtain ⟨D, hD, h⟩ := ih _ (Finset.erase_ssubset hi) C hc (m.herm ha) (m.det.trans_ne hd)
    exact ⟨D, m.trans hD, h⟩

variable {K : Type} [Field K] {a b : K}

lemma fixed (h : a^2 + 4*b ≠ 0) (z : QuadraticAlgebra K b a) (hz : star z = z) :
    z = algebraMap K _ z.re := by
  have h1 : z.re + a*z.im = z.re := congrArg QuadraticAlgebra.re hz
  have h2 : -z.im = z.im := congrArg QuadraticAlgebra.im hz
  have hi : (a^2+4*b)*z.im = 0 := by linear_combination a * h1 - 2*b * h2
  exact QuadraticAlgebra.ext rfl ((mul_eq_zero.mp hi).resolve_left h)

lemma tr_nonzero (h : a^2 + 4*b ≠ 0) (z : QuadraticAlgebra K b a) (hz : z ≠ 0) :
    ∃ w, z*w + star (z*w) ≠ 0 := by
  by_contra! ht
  have h1 : z.re + (z.re + a*z.im) = 0 := by
    simpa using congrArg QuadraticAlgebra.re (ht 1)
  have h2 : b*z.im + (b*z.im + a*(z.re + a*z.im)) = 0 := by
    simpa [mul_comm, add_comm, add_left_comm, add_assoc] using congrArg QuadraticAlgebra.re (ht ⟨0,1⟩)
  have hi : (a^2+4*b)*z.im = 0 := by linear_combination 2 * h2 - a * h1
  have hr : (a^2+4*b)*z.re = 0 := by linear_combination (2*b+a^2) * h1 - a * h2
  exact hz (QuadraticAlgebra.ext ((mul_eq_zero.mp hr).resolve_left h)
    ((mul_eq_zero.mp hi).resolve_left h))

theorem diagonal (h : a^2 + 4*b ≠ 0) (A : Mat I (QuadraticAlgebra K b a)) (ha : Aᴴ = A)
    (d : K) (hd : A.det = algebraMap K _ d) (hne : d ≠ 0) :
    ∃ t : I → K, (∀ i, t i ≠ 0) ∧ (∏ i, t i) = d ∧
      Moves A (Matrix.diagonal (fun i => algebraMap K _ (t i))) := by
  have hu (z : QuadraticAlgebra K b a) (hz : star z = z) (hn : z ≠ 0) : IsUnit z := by
    have he := fixed h z hz
    have hnr : z.re ≠ 0 := by intro hr; rw [hr, map_zero] at he; exact hn he
    exact he.symm ▸ (isUnit_iff_ne_zero.mpr hnr).map (algebraMap K _)
  have h0 : A.det ≠ 0 := by
    rw [hd]
    exact (map_ne_zero_iff _ QuadraticAlgebra.algebraMap_injective).mpr hne
  obtain ⟨B, hm, hb⟩ := reduce hu (tr_nonzero h) Finset.univ A
    (fun i hi => False.elim (hi (Finset.mem_univ _))) ha h0
  let t (i : I) := (B i i).re
  have he : B = Matrix.diagonal (fun i => algebraMap K _ (t i)) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact fixed h (B i i) (congrFun (congrFun (hm.herm ha) i) i)
    rw [Matrix.diagonal_apply_ne _ hij, hb i j hij]
  have hp := hm.det.trans hd
  rw [he, det_diagonal, ← map_prod] at hp
  have hprod : (∏ i, t i) = d := QuadraticAlgebra.algebraMap_injective hp
  refine ⟨t, fun i hti => hne ?_, hprod, he ▸ hm⟩
  rw [← hprod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hti

end Osc61.Diag
end

section
noncomputable section
namespace Osc61
namespace Diag

open Matrix MeasureTheory
open scoped Matrix

variable {K : Type} [Field K] {j : ℕ}

def enc (a b : K) : L K ≃+ QuadraticAlgebra K b a where
  toFun x := ⟨x.1,x.2⟩
  invFun z := (z.re,z.im)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma enc_mul (a b : K) (x y : L K) : enc a b (Osc61.mul a b x y) = enc a b x * enc a b y := rfl
lemma enc_star (a b : K) (x : L K) : enc a b (bar a x) = star (enc a b x) := rfl

lemma enc_list (a b : K) (l : List (L K)) (u : L K) :
    enc a b (l.foldl (Osc61.mul a b) u) = enc a b u * (l.map (enc a b)).prod := by
  induction l generalizing u with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, enc_mul, List.map_cons, List.prod_cons, mul_assoc]

def mat (a b : K) (T : Mat (Fin j) (L K)) := T.map (enc a b)

lemma enc_det (a b : K) (T : Mat (Fin j) (L K)) :
    enc a b (Osc61.det a b T) = (mat a b T).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply, Osc61.det, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_zsmul, enc_list, show enc a b (1,0) = 1 from rfl, one_mul, List.map_ofFn,
    Fin.prod_ofFn, Units.smul_def]
  rfl

def vec (a b : K) (x : V K j) := fun i => enc a b (x i)

lemma enc_quad (a b : K) (T : Mat (Fin j) (L K)) (x : V K j) :
    quad a b T x = (star (vec a b x) ⬝ᵥ (mat a b T) *ᵥ vec a b x).re := by
  change (enc a b (∑ i, ∑ l, Osc61.mul a b (bar a (x i)) (Osc61.mul a b (T i l) (x l)))).re = _
  simp only [map_sum, enc_mul, enc_star, vec, mat, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Pi.star_apply, Finset.mul_sum]

lemma diag_quad (a b : K) (t : Fin j → K) (x : V K j) :
    (star (vec a b x) ⬝ᵥ Matrix.diagonal
      (fun i => algebraMap K (QuadraticAlgebra K b a) (t i)) *ᵥ vec a b x).re =
      ∑ i, t i * nm a b (x i) := by
  change QuadraticAlgebra.reₗ b a (star (vec a b x) ⬝ᵥ Matrix.diagonal
    (fun i => algebraMap K (QuadraticAlgebra K b a) (t i)) *ᵥ vec a b x) = _
  rw [dotProduct, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal, Pi.star_apply]
  change (star (enc a b (x i)) * (algebraMap K (QuadraticAlgebra K b a) (t i) *
    enc a b (x i))).re = _
  simp [enc, nm]
  ring

variable {a b : K}
def act (M : Mat (Fin j) (QuadraticAlgebra K b a)) (x : V K j) : V K j :=
  fun i => ∑ l, Osc61.mul a b ((enc a b).symm (M i l)) (x l)

lemma vec_act (M : Mat (Fin j) (QuadraticAlgebra K b a)) (x : V K j) :
    vec a b (act M x) = M *ᵥ vec a b x := by
  funext i
  simp [vec, act, Matrix.mulVec, dotProduct, enc_mul]

lemma act_inv (M : Mat (Fin j) (QuadraticAlgebra K b a)) (h : M * M = 1) :
    Function.Involutive (act M) := by
  intro x
  have hv : vec a b (act M (act M x)) = vec a b x := by
    rw [vec_act, vec_act, mulVec_mulVec, h, one_mulVec]
  exact funext fun i => (enc a b).injective (congrFun hv i)

variable [TopologicalSpace K] [IsTopologicalRing K]

lemma act_cont (M : Mat (Fin j) (QuadraticAlgebra K b a)) : Continuous (act M) := by
  apply continuous_pi
  intro i
  unfold act
  apply continuous_finsetSum
  intro l _
  unfold Osc61.mul
  fun_prop

def iso (M : Mat (Fin j) (QuadraticAlgebra K b a)) (h : M * M = 1) : V K j ≃ₜ+ V K j where
  toFun := act M
  invFun := act M
  left_inv := act_inv M h
  right_inv := act_inv M h
  map_add' x y := by
    have hv : vec a b (act M (x+y)) = vec a b (act M x + act M y) := by
      rw [vec_act, show vec a b (x+y) = vec a b x + vec a b y from rfl, mulVec_add]
      change _ = vec a b (act M x) + vec a b (act M y)
      rw [vec_act, vec_act]
    exact funext fun i => (enc a b).injective (congrFun hv i)
  continuous_toFun := act_cont M
  continuous_invFun := act_cont M



variable [LocallyCompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K]

lemma iso_mp (M : Mat (Fin j) (QuadraticAlgebra K b a)) (h : M * M = 1)
    (μ : Measure (V K j)) [μ.IsAddHaarMeasure] : MeasurePreserving (iso M h) μ μ := by
  have he : (iso M h).trans (iso M h) = ContinuousAddEquiv.refl (V K j) := by
    apply ContinuousAddEquiv.ext
    exact act_inv M h
  have hc : addEquivAddHaarChar (iso M h) = 1 := by
    apply (pow_left_inj₀ (by exact zero_le) (by exact zero_le) (show 2 ≠ 0 by decide)).mp
    rw [sq, one_pow, ← addEquivAddHaarChar_trans, he, addEquivAddHaarChar_refl]
  refine ⟨(iso M h).continuous.measurable, ?_⟩
  obtain ⟨S, hcomp, hS⟩ := exists_compact_mem_nhds (0 : V K j)
  have : μ.Regular := Measure.regular_of_isAddLeftInvariant hcomp
    ⟨_, mem_interior_iff_mem_nhds.mpr hS⟩ hcomp.measure_lt_top.ne
  simpa only [hc, one_smul] using addEquivAddHaarChar_smul_map μ (iso M h)

lemma Moves.change {A B : Mat (Fin j) (QuadraticAlgebra K b a)} (h : Moves A B)
    (μ : Measure (V K j)) [μ.IsAddHaarMeasure] :
    ∃ e : V K j ≃ₜ+ V K j, MeasurePreserving e μ μ ∧
      ∀ x, star (vec a b (e x)) ⬝ᵥ A *ᵥ vec a b (e x) =
        star (vec a b x) ⬝ᵥ B *ᵥ vec a b x := by
  induction h with
  | refl A => exact ⟨ContinuousAddEquiv.refl _, MeasurePreserving.id μ, fun _ => rfl⟩
  | step A M hm hd =>
    refine ⟨iso M hm, iso_mp M hm μ, fun x => ?_⟩
    change star (vec a b (act M x)) ⬝ᵥ A *ᵥ vec a b (act M x) = _
    rw [vec_act, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      Matrix.mul_assoc]
  | trans _ _ h1 h2 =>
    obtain ⟨e, he, he'⟩ := h1
    obtain ⟨f, hf, hf'⟩ := h2
    exact ⟨f.trans e, he.comp hf, fun x => (he' (f x)).trans (hf' x)⟩

end Diag

open MeasureTheory
open scoped Matrix

theorem diagonalize {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [LocallyCompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (a b : K) (h : a^2+4*b ≠ 0)
    {j : ℕ} (T : Matrix (Fin j) (Fin j) (L K)) (d : K)
    (hh : herm a T) (hd : det a b T = (d,0)) (hne : d ≠ 0)
    (μ : Measure (V K j)) [μ.IsAddHaarMeasure] :
    ∃ t : Fin j → K, (∀ i, t i ≠ 0) ∧ (∏ i, t i) = d ∧
      ∃ e : V K j ≃ₜ+ V K j, MeasurePreserving e μ μ ∧
        ∀ x, quad a b T (e x) = ∑ i, t i * nm a b (x i) := by
  have ha : (Diag.mat a b T)ᴴ = Diag.mat a b T := by
    apply Matrix.ext
    intro i l
    change star (Diag.enc a b (T l i)) = Diag.enc a b (T i l)
    rw [hh i l, Diag.enc_star]
  have hd' : (Diag.mat a b T).det = algebraMap K _ d := by
    rw [← Diag.enc_det, hd]
    rfl
  obtain ⟨t, ht, hp, hm⟩ := Diag.diagonal h _ ha d hd' hne
  obtain ⟨e, he, he'⟩ := hm.change μ
  refine ⟨t, ht, hp, e, he, fun x => ?_⟩
  rw [Diag.enc_quad, he', Diag.diag_quad]

end Osc61
end

section
noncomputable section
namespace Osc61
open MeasureTheory
open scoped Pointwise

private theorem enlarge {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    (P : X →+ X) (hP : Continuous P) (hP2 : ∀ y, P (P y) = P y)
    (A : AddSubgroup X) (hA : lat A) :
    ∃ B : AddSubgroup X, lat B ∧ A ≤ B ∧ ∀ x ∈ B, P x ∈ B := by
  refine ⟨A ⊔ A.map P, ?_, le_sup_left, ?_⟩
  · unfold lat
    rw [show ((A ⊔ A.map P : AddSubgroup X) : Set X) = (A : Set X) + (A.map P : Set X)
      from Set.ext fun _ => AddSubgroup.mem_sup]
    exact ⟨hA.1.add (hA.1.image hP), hA.2.add_right⟩
  · intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨w, hw, rfl⟩ := hv
    rw [map_add, hP2]
    exact (le_sup_right : A.map P ≤ A ⊔ A.map P)
      ⟨u+w, A.add_mem hu hw, map_add P u w⟩

theorem split_one {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (a b : K) (h : a^2 + 4*b ≠ 0) (ψ : K → ℂ) (hc : Continuous ψ) (h0 : ψ 0 = 1)
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) (m : Measure (L K)) [m.IsAddHaarMeasure]
    (g : ℂ) (hg : stable m (fun x => ψ (-(1 * nm a b x))) g) (hn : ‖g‖ = 1)
    (hs : ∃ x : K, x^2 = a*x+b) : g = 1 := by
  classical
  obtain ⟨r, hr⟩ := hs
  have hne : a-2*r ≠ 0 := by
    intro he
    apply h
    linear_combination (a-2*r)*he - 4*hr
  let u : L K → K := fun x => x.1 + r*x.2
  let v : L K → K := fun x => x.1 + (a-r)*x.2
  have hnm (x : L K) : nm a b x = u x * v x := by
    unfold nm u v
    linear_combination x.2^2 * hr
  let P : L K →+ L K := {
    toFun := fun x => (-r*((a-2*r)⁻¹ * v x), (a-2*r)⁻¹ * v x)
    map_zero' := by simp [v]
    map_add' := by intro x y; ext <;> simp [v] <;> ring }
  have hP : Continuous P := by
    change Continuous (fun x : L K => (-r*((a-2*r)⁻¹ * v x), (a-2*r)⁻¹ * v x))
    unfold v
    fun_prop
  have hv (x : L K) : v (P x) = v x := by
    change -r*((a-2*r)⁻¹ * v x) + (a-r)*((a-2*r)⁻¹ * v x) = v x
    calc
      _ = (a-2*r)*((a-2*r)⁻¹ * v x) := by ring
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hu (x : L K) : u (P x) = 0 := by
    change -r*((a-2*r)⁻¹ * v x) + r*((a-2*r)⁻¹ * v x) = 0
    ring
  have hP2 (x : L K) : P (P x) = P x := by
    change (-r*((a-2*r)⁻¹ * v (P x)), (a-2*r)⁻¹ * v (P x)) = _
    rw [hv]
    rfl
  obtain ⟨A,hA,hg⟩ := hg
  obtain ⟨B,hB,hle,hBP⟩ := enlarge P hP hP2 A hA
  let f (x : L K) := ψ (-(1 * nm a b x))
  have hf : Continuous f := by unfold f nm; fun_prop
  have he : (∫ x in (B : Set (L K)), ∫ y in (B : Set (L K)), f (x+P y) ∂m ∂m) =
      vol m B * g := by
    rw [swap_int m hB.1 hB.1 (fun x y => f (x+P y))
      (hf.comp (continuous_fst.add (hP.comp continuous_snd))), ← hB.int_const m]
    apply setIntegral_congr_fun hB.2.measurableSet
    intro y hy
    exact (hB.shift m f (hBP y hy)).trans (hg B hB hle)
  let χ (x y : L K) := ψ (-(u x * v y))
  have hvadd (x y : L K) : v (x+y) = v x + v y := by simp [v]; ring
  have hχ (x y z : L K) : χ x (y+z) = χ x y * χ x z := by
    unfold χ
    rw [hvadd, mul_add, neg_add, ha]
  have hfχ (x y : L K) : f (x+P y) = χ x (y+x) := by
    have hux : u (x+P y) = u x + u (P y) := by simp [u]; ring
    unfold f χ
    rw [one_mul, hnm, hux, hu, add_zero, hvadd, hv, hvadd, add_comm (v y)]
  let R (x : L K) : ℝ := if ∀ y ∈ B, χ x y = ψ 0 then m.real (B : Set (L K)) else 0
  have hinner (x : L K) (hx : x ∈ B) :
      (∫ y in (B : Set (L K)), f (x+P y) ∂m) = (R x : ℂ) := by
    simp_rw [hfχ]
    rw [hB.shift m (χ x) hx]
    unfold R
    rw [h0]
    split
    · rename_i ht
      calc
        _ = ∫ _ in (B : Set (L K)), (1:ℂ) ∂m := setIntegral_congr_fun hB.2.measurableSet ht
        _ = _ := by rw [hB.int_const m, mul_one]; rfl
    · rename_i ht
      push Not at ht
      obtain ⟨y,hy,hn⟩ := ht
      rw [hB.kill m _ (hχ x) hy hn, Complex.ofReal_zero]
  have hreal : vol m B * g = ((∫ x in (B : Set (L K)), R x ∂m : ℝ) : ℂ) := by
    rw [← he, ← integral_complex_ofReal]
    exact setIntegral_congr_fun hB.2.measurableSet hinner
  have hpos : 0 ≤ ∫ x in (B : Set (L K)), R x ∂m := by
    apply integral_nonneg
    intro x
    change 0 ≤ R x
    unfold R
    split
    · exact (hB.pos m).le
    · exact le_rfl
  have hnorm := congrArg norm hreal
  rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos,
    vol, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hB.pos m)] at hnorm
  apply mul_left_cancel₀ (hB.nz m)
  rw [hreal, ← hnorm, mul_one]
  rfl

end Osc61
end

section
noncomputable section
namespace Osc61
namespace Ext61
open scoped Topology Classical
open Set Filter ValuativeRel

section Group
variable {G : Type} [CommGroup G] [TopologicalSpace G] [ContinuousMul G]

def good (F : G → ℂ) (t : G) := F t ^ 2 = 1 ∧ ∀ x, F (t*x) = F t * F x

/-- The orbit of a locally constant function is finite when its quadratic
    scalar symmetries have compact representatives. -/
theorem lift_sign (F : G → ℂ) (hf : IsLocallyConstant F) (h1 : F 1 = 1)
    (S : Set G) (hs : IsCompact S)
    (hd : ∀ x : G, ∃ s ∈ S, ∃ z : G, x = z*s ∧ good F z)
    (t : G) (ht : good F t) (htn : F t ≠ 1) :
    ∃ (d : ℕ) (χ : G →* ℂ), 0 < d ∧ Continuous χ ∧
      (∀ x : G, χ x ^ d = 1) ∧ ∀ z, good F z → χ z = F z := by
  classical
  let H : Subgroup G :=
    { carrier := {u | ∀ y, F (u*y) = F y}
      one_mem' := by intro y; rw [one_mul]
      mul_mem' := by
        intro u v hu hv y
        rw [mul_assoc, hu, hv]
      inv_mem' := by
        intro u hu y
        exact (hu (u⁻¹*y)).symm.trans (by rw [mul_inv_cancel_left]) }
  let q := QuotientGroup.mk' H
  have eq (x y : G) : q x = q y ↔ ∀ s, F (x*s) = F (y*s) := by
    rw [show q = QuotientGroup.mk' H from rfl, QuotientGroup.mk'_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_iff_div_mem]
    change (∀ s, F (x/y*s) = F s) ↔ _
    constructor
    · intro he s
      simpa only [← mul_assoc, div_mul_cancel] using he (y*s)
    · intro he s
      simpa only [div_eq_mul_inv, mul_assoc, mul_inv_cancel_left] using he (y⁻¹*s)
  have hq : IsLocallyConstant q := by
    apply (IsLocallyConstant.iff_eventually_eq q).2
    intro x
    let U := {p : G × G | F (p.1 * p.2) = F (x * p.2)}
    have ho : IsOpen U := by
      have hA : IsLocallyConstant (fun p : G × G => F (p.1 * p.2)) :=
        hf.comp_continuous continuous_mul
      have hB : IsLocallyConstant (fun p : G × G => F (x * p.2)) :=
        hf.comp_continuous (continuous_const.mul continuous_snd)
      exact (hA.prodMk hB) {p | p.1 = p.2}
    have hp : ({x} : Set G) ×ˢ S ⊆ U := by
      rintro ⟨y,s⟩ ⟨hy, _⟩
      change y = x at hy
      subst y
      exact rfl
    obtain ⟨A,B,hA,_,hx,hB,hAB⟩ := generalized_tube_lemma isCompact_singleton hs ho hp
    filter_upwards [hA.mem_nhds (hx (mem_singleton x))] with y hy
    apply (eq y x).2
    intro w
    obtain ⟨s,hs',z,rfl,hz⟩ := hd w
    have hxy : F (y*s) = F (x*s) := hAB (show (y,s) ∈ A ×ˢ B from ⟨hy,hB hs'⟩)
    rw [mul_left_comm y, mul_left_comm x, hz.2, hz.2, hxy]
  have he1 (z : G) (hz : good F z) (h : F z = 1) : q z = 1 := by
    rw [← map_one q, eq]
    intro y
    rw [hz.2, h, one_mul, one_mul]
  have het (z : G) (hz : good F z) (h : F z ≠ 1) : q z = q t := by
    apply (eq z t).2
    intro y
    rw [hz.2, ht.2, (sq_eq_one_iff.mp hz.1).resolve_left h, (sq_eq_one_iff.mp ht.1).resolve_left htn]
  have : Finite (G ⧸ H) := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp hs
    let f : S → G ⧸ H := fun s => q s
    have hi : (Set.range f).Finite := (hq.comp_continuous continuous_subtype_val).range_finite
    refine Set.finite_univ_iff.mp ((hi.union (hi.image (fun y => q t * y))).subset ?_)
    intro y _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H y
    change q x ∈ _
    obtain ⟨s,hs',z,rfl,hz⟩ := hd x
    rw [map_mul]
    by_cases hz1 : F z = 1
    · rw [he1 z hz hz1, one_mul]
      exact Or.inl ⟨⟨s,hs'⟩,rfl⟩
    · rw [het z hz hz1]
      exact Or.inr ⟨q s, ⟨⟨s,hs'⟩,rfl⟩,rfl⟩
  have hqt : q t ≠ 1 := by
    intro h
    rw [← map_one q, eq] at h
    exact htn (by simpa only [mul_one, h1] using h 1)
  let n := Monoid.exponent (G ⧸ H)
  have : HasEnoughRootsOfUnity ℂ n :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩, rootsOfUnity.isCyclic ℂ n⟩
  obtain ⟨φ, hφ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ H) ℂ hqt
  let ρ := (Units.coeHom ℂ).comp φ
  have hρ : ρ (q t) ≠ 1 := fun h => hφ (Units.ext h)
  have hρt : ρ (q t) = -1 := by
    apply (sq_eq_one_iff.mp ?_).resolve_left hρ
    have hh : q (t*t) = 1 := by
      rw [← map_one q, eq]
      intro s
      rw [mul_assoc, ht.2, ht.2, ← mul_assoc, ← sq, ht.1, one_mul, one_mul]
    rw [sq, ← map_mul, ← map_mul, hh, map_one]
  refine ⟨Nat.card (G ⧸ H), ρ.comp q, Nat.card_pos, (hq.comp ρ).continuous, ?_, ?_⟩
  · intro x
    rw [MonoidHom.comp_apply, ← map_pow, pow_card_eq_one', map_one]
  · intro z hz
    rw [MonoidHom.comp_apply]
    by_cases h : F z = 1
    · rw [he1 z hz h, map_one, h]
    · rw [het z hz h, hρt, (sq_eq_one_iff.mp hz.1).resolve_left h]
end Group
variable {K : Type} [Field K]

theorem aniso (a b : K) (hdisc : a^2 + 4*b ≠ 0) (c : K)
    (hc : ¬∃ z : L K, nm a b z = c) (x : L K) (hx : x ≠ 0) : nm a b x ≠ 0 := by
  intro hn
  unfold nm at hn
  have hy : x.2 ≠ 0 := by
    intro he
    simp [he] at hn
    exact hx (Prod.ext hn he)
  let u := -x.1 / x.2
  have hu : u^2 = a*u+b := by
    unfold u
    field_simp
    linear_combination hn
  have hne : 2*u-a ≠ 0 := by
    intro he
    apply hdisc
    linear_combination (2*u-a)*he - 4*hu
  let t := (c-1)/(2*u-a)
  have htc : (2*u-a)*t = c-1 := mul_div_cancel₀ _ hne
  apply hc
  refine ⟨(1-(a-u)*t,t), ?_⟩
  change (1-(a-u)*t)^2 + a*(1-(a-u)*t)*t - b*t^2 = c
  linear_combination htc + t^2*hu

abbrev NN (K : Type) [Field K] := {x : L K // x ≠ 0}

theorem nprod (a b : K) (ha : ∀ x : L K, x ≠ 0 → nm a b x ≠ 0)
    (x y : NN K) : mul a b x.val y.val ≠ 0 := by
  intro h
  have he : nm a b (mul a b x.val y.val) = nm a b x.val * nm a b y.val := by
    simp only [mul, nm]
    ring
  rw [h] at he
  exact mul_ne_zero (ha x.val x.property) (ha y.val y.property) (he.symm.trans (by simp [nm]))

def igr (a b : K) (x : NN K) : NN K :=
  if h : nm a b x.val = 0 then x else
  ⟨((x.val.1 + a*x.val.2)/nm a b x.val, -x.val.2/nm a b x.val), by
    intro hz
    have h2 : x.val.2 = 0 := by
      have he := congrArg Prod.snd hz
      simpa [h] using he
    have h1 : x.val.1 = 0 := by
      have he := congrArg Prod.fst hz
      simpa [h, h2] using he
    exact x.property (Prod.ext h1 h2)⟩

abbrev gStr (a b : K) (ha : ∀ x : L K, x ≠ 0 → nm a b x ≠ 0) : CommGroup (NN K) where
  one := ⟨(1,0), by simp⟩
  mul x y := ⟨mul a b x.val y.val, nprod a b ha x y⟩
  inv := igr a b
  one_mul x := by
    apply Subtype.ext
    change mul a b (1,0) x.val = x.val
    simp [mul]
  mul_one x := by
    apply Subtype.ext
    change mul a b x.val (1,0) = x.val
    simp [mul]
  mul_comm x y := by
    apply Subtype.ext
    change mul a b x.val y.val = mul a b y.val x.val
    ext <;> simp only [mul] <;> ring
  mul_assoc x y z := by
    apply Subtype.ext
    change mul a b (mul a b x.val y.val) z.val = mul a b x.val (mul a b y.val z.val)
    ext <;> simp only [mul] <;> ring
  inv_mul_cancel x := by
    apply Subtype.ext
    change mul a b (igr a b x).val x.val = (1,0)
    have h := ha x.val x.property
    rw [igr, dite_eq_right h]
    apply Prod.ext <;> simp only [mul] <;> field_simp <;> simp [nm]; ring

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

def F (η : K → ℂ) (x : NN K) : ℂ :=
  if (valuation K).restrict x.val.2 ≤ (valuation K).restrict x.val.1
  then η x.val.1 else η x.val.2

theorem fst_ne (x : NN K)
    (h : (valuation K).restrict x.val.2 ≤ (valuation K).restrict x.val.1) : x.val.1 ≠ 0 := by
  intro he
  rw [he, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h
  exact x.property (Prod.ext he h)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem snd_ne (x : NN K)
    (h : ¬ (valuation K).restrict x.val.2 ≤ (valuation K).restrict x.val.1) : x.val.2 ≠ 0 := by
  intro he
  apply h
  rw [he, map_zero]
  exact zero_le

theorem F_lc (η : K → ℂ) (hη : ∀ x : K, x ≠ 0 → η x ^ 2 = 1)
    (hcont : ContinuousOn η {x | x ≠ 0}) : IsLocallyConstant (F η) := by
  have he (x : K) (hx : x ≠ 0) : ∀ᶠ y in 𝓝 x, η y = η x := by
    have hc := hcont.continuousAt (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hx)
    have hn : η x ≠ -η x := by
      rcases sq_eq_one_iff.mp (hη x hx) with h|h <;> rw [h] <;> norm_num
    filter_upwards [hc.eventually_ne hn, continuousAt_id.eventually_ne hx] with y hy hy'
    exact (eq_or_eq_neg_of_sq_eq_sq _ _ ((hη y hy').trans (hη x hx).symm)).resolve_right hy
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  let v := valuation K
  have hc1 : ContinuousAt (fun y : NN K => y.val.1) x := continuous_subtype_val.fst.continuousAt
  have hc2 : ContinuousAt (fun y : NN K => y.val.2) x := continuous_subtype_val.snd.continuousAt
  by_cases h : v.restrict x.val.2 ≤ v.restrict x.val.1
  · have hn : v.restrict x.val.1 ≠ 0 := by simp [fst_ne x h]
    filter_upwards [hc1.eventually (he x.val.1 (fst_ne x h)),
      hc1.eventually ((Valuation.isOpen_sphere (v := v) hn).eventually_mem rfl),
      hc2.eventually ((Valuation.isOpen_closedBall (v := v) hn).eventually_mem h)] with y hy h1 h2
    have h' : v.restrict y.val.2 ≤ v.restrict y.val.1 := le_trans h2 (Eq.symm h1).le
    exact (ite_eq_left h').trans (hy.trans (ite_eq_left h).symm)
  · have hn : v.restrict x.val.2 ≠ 0 := by simp [snd_ne x h]
    filter_upwards [hc2.eventually (he x.val.2 (snd_ne x h)),
      hc2.eventually ((Valuation.isOpen_sphere (v := v) hn).eventually_mem rfl),
      hc1.eventually ((Valuation.isOpen_ball (v := v) _).eventually_mem (lt_of_not_ge h))] with y hy h2 h1
    have h' : ¬ v.restrict y.val.2 ≤ v.restrict y.val.1 :=
      not_le.mpr (lt_of_lt_of_eq h1 (Eq.symm h2))
    exact (ite_eq_right h').trans (hy.trans (ite_eq_right h).symm)

def scalar (x : K) (hx : x ≠ 0) : NN K := ⟨(x,0), fun h => hx (congrArg Prod.fst h)⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem F_scalar (η : K → ℂ) (x : K) (hx : x ≠ 0) : F η (scalar x hx) = η x := by
  simp [F, scalar]

section
variable (a b : K) (ha : ∀ x : L K, x ≠ 0 → nm a b x ≠ 0)


theorem F_good (η : K → ℂ) (hη : ∀ x : K, x ≠ 0 → η x ^ 2 = 1)
    (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → η (x*y) = η x * η y)
    (x : K) (hx : x ≠ 0) :
    letI := gStr a b ha
    good (F η) (scalar x hx) := by
  let _g := gStr a b ha
  unfold good
  rw [F_scalar]
  refine ⟨hη x hx, fun y => ?_⟩
  have he : (scalar x hx * y).val = (x * y.val.1, x * y.val.2) := by
    change mul a b (x,0) y.val = _
    simp [mul]
  have hp : 0 < (valuation K).restrict x := by simp [zero_lt_iff, hx]
  unfold F
  rw [he]
  simp only [map_mul, mul_le_mul_iff_right₀ hp]
  split
  · rename_i h
    exact hmul _ _ hx (fst_ne y h)
  · rename_i h
    exact hmul _ _ hx (snd_ne y h)

theorem norm_reps :
    letI := gStr a b ha
    ∃ S : Set (NN K), IsCompact S ∧
      ∀ w : NN K, ∃ s ∈ S, ∃ x : K, ∃ hx : x ≠ 0, w = scalar x hx * s := by
  let _g := gStr a b ha
  let A : 𝒪[K] → NN K := fun y => ⟨(1,y), by simp⟩
  let B : 𝒪[K] → NN K := fun y => ⟨(y,1), by simp⟩
  have hA : Continuous A :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hB : Continuous B :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  refine ⟨range A ∪ range B, (isCompact_range hA).union (isCompact_range hB), ?_⟩
  intro w
  by_cases h : (valuation K).restrict w.val.2 ≤ (valuation K).restrict w.val.1
  · have hn := fst_ne w h
    have hr : w.val.2 / w.val.1 ∈ (valuation K).integer := by
      rw [Valuation.mem_integer_iff, map_div₀, div_le_one₀ (by simp [zero_lt_iff, hn])]
      exact (valuation K).restrict_le_iff.mp h
    let y : 𝒪[K] := ⟨_,hr⟩
    refine ⟨A y, Or.inl ⟨y,rfl⟩, w.val.1, hn, ?_⟩
    apply Subtype.ext
    change w.val = mul a b (w.val.1,0) (1,w.val.2 / w.val.1)
    simp [mul, mul_div_cancel₀ _ hn]
  · have hn := snd_ne w h
    have hr : w.val.1 / w.val.2 ∈ (valuation K).integer := by
      rw [Valuation.mem_integer_iff, map_div₀, div_le_one₀ (by simp [zero_lt_iff, hn])]
      exact (valuation K).restrict_le_iff.mp (le_of_not_ge h)
    let y : 𝒪[K] := ⟨_,hr⟩
    refine ⟨B y, Or.inr ⟨y,rfl⟩, w.val.2, hn, ?_⟩
    apply Subtype.ext
    change w.val = mul a b (w.val.2,0) (w.val.1 / w.val.2,1)
    simp [mul, mul_div_cancel₀ _ hn]

end
end Ext61
open Ext61

theorem extension (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (a b : K) (hdisc : a^2 + 4*b ≠ 0) (η : K → ℂ)
    (hη : ∀ x : K, x ≠ 0 → η x ^ 2 = 1 ∧ (η x = 1 ↔ ∃ z : L K, nm a b z = x))
    (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → η (x*y) = η x * η y)
    (hcont : ContinuousOn η {x | x ≠ 0}) :
    ∃ (d : ℕ) (Y : L K → ℂ), 0 < d ∧ ContinuousOn Y {x | nm a b x ≠ 0} ∧
      (∀ x : K, (x ≠ 0 → Y (x,0) = η x)) ∧
      (∀ x : L K, (nm a b x ≠ 0 → Y x ^ d = 1 ∧ ‖Y x‖ = 1)) ∧
      ∀ x y : L K, (nm a b x ≠ 0 → nm a b y ≠ 0 → Y (mul a b x y) = Y x * Y y) := by
  classical
  by_cases htr : ∀ x : K, x ≠ 0 → η x = 1
  · exact ⟨1, fun _ => 1, Nat.one_pos, continuousOn_const,
      fun x hx => (htr x hx).symm, fun _ _ => by simp, fun _ _ _ _ => by simp⟩
  push Not at htr
  obtain ⟨c, hc, hcn⟩ := htr
  have ha := aniso a b hdisc c (fun H => hcn ((hη c hc).2.mpr H))
  let _g := gStr a b ha
  have _cm : ContinuousMul (NN K) := by
    constructor
    have h : Continuous (fun w : NN K × NN K => mul a b w.1.val w.2.val) := by
      unfold mul
      fun_prop
    exact h.subtype_mk (fun w => nprod a b ha w.1 w.2)
  have hsq : ∀ x : K, x ≠ 0 → η x ^ 2 = 1 := fun x hx => (hη x hx).1
  have h1 : Ext61.F η (1 : NN K) = 1 := by
    change Ext61.F η (scalar 1 one_ne_zero) = 1
    rw [F_scalar]
    exact (hη 1 one_ne_zero).2.mpr ⟨(1,0), by simp [nm]⟩
  obtain ⟨S,hS,hrep⟩ := norm_reps a b ha
  have hd (w : NN K) : ∃ s ∈ S, ∃ z : NN K, w = z*s ∧ good (Ext61.F η) z := by
    obtain ⟨s,hs,x,hx,hw⟩ := hrep w
    exact ⟨s, hs, scalar x hx, hw, F_good a b ha η hsq hmul x hx⟩
  obtain ⟨d,χ,hd',hcχ,hpow,hval⟩ := lift_sign (Ext61.F η) (F_lc η hsq hcont) h1 S hS hd
    (scalar c hc) (F_good a b ha η hsq hmul c hc) (by rwa [F_scalar])
  let Y : L K → ℂ := fun x => if h : x ≠ 0 then χ ⟨x,h⟩ else 1
  have hy (x : NN K) : Y x.val = χ x := by simp [Y, x.property]
  have hn (x : L K) (hx : nm a b x ≠ 0) : x ≠ 0 := by
    rintro rfl
    exact hx (by simp [nm])
  refine ⟨d,Y,hd',?_,?_,?_,?_⟩
  · refine ContinuousOn.mono (s := {x : L K | x ≠ 0}) ?_ (fun x hx => hn x hx)
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : NN K => Y x.val)
    simpa only [hy] using (show Continuous (fun x : NN K => χ x) from hcχ)
  · intro x hx
    exact (hy (scalar x hx)).trans ((hval _ (F_good a b ha η hsq hmul x hx)).trans
      (F_scalar η x hx))
  · intro x hx
    have hp : Y x ^ d = 1 := (congrArg (· ^ d) (hy ⟨x,hn x hx⟩)).trans (hpow _)
    exact ⟨hp, Complex.norm_eq_one_of_pow_eq_one hp hd'.ne'⟩
  · intro x y hx hy'
    let u : NN K := ⟨x,hn x hx⟩
    let w : NN K := ⟨y,hn y hy'⟩
    change Y (u*w).val = Y u.val * Y w.val
    rw [hy, hy, hy, map_mul]

end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory Filter
open scoped ENNReal NNReal
variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

def nScale (x : K) : ℝ≥0 := by
  classical
  exact if hx : x ≠ 0 then addEquivAddHaarChar (ContinuousAddEquiv.mulLeft (Units.mk0 x hx)) else 0

omit [ContinuousInv₀ K] [T2Space K] [SecondCountableTopology K] in
lemma nScale_eq {x : K} (hx : x ≠ 0) :
    nScale x = addEquivAddHaarChar (ContinuousAddEquiv.mulLeft (Units.mk0 x hx)) := by
  simp [nScale, hx]

lemma nScale_pos {x : K} (hx : x ≠ 0) : 0 < nScale x := by
  rw [nScale_eq hx]
  exact addEquivAddHaarChar_pos _

lemma nScale_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : nScale (x*y) = nScale x * nScale y := by
  rw [nScale_eq (mul_ne_zero hx hy), nScale_eq hx, nScale_eq hy, ← addEquivAddHaarChar_trans]
  congr 1
  apply ContinuousAddEquiv.ext
  intro z
  change (x*y)*z = y*(x*z)
  ring

lemma nScale_one : nScale (1 : K) = 1 := by
  rw [nScale_eq one_ne_zero, ← addEquivAddHaarChar_refl (G := K)]
  congr 1
  apply ContinuousAddEquiv.ext
  intro z
  exact one_mul z

lemma nScale_inv {x : K} (hx : x ≠ 0) : nScale x⁻¹ = (nScale x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← nScale_mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, nScale_one]

variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U) (huc : IsCompact U) (hun : U.Nonempty)
include hu huc hun

lemma absK_eq {x : K} (hx : x ≠ 0) : absK μ U x = (nScale x : ℝ) := by
  have hv : (μ U).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hu.measure_pos μ hun).ne' (huc.measure_lt_top.ne)).ne'
  let e := ContinuousAddEquiv.mulLeft (Units.mk0 x hx)
  have h := addEquivAddHaarChar_smul_preimage μ (X := e '' U) e
  rw [Set.preimage_image_eq _ e.injective, Measure.nnreal_smul_coe_apply] at h
  unfold absK
  rw [nScale_eq hx]
  change (μ (e '' U)).toReal / _ = _
  rw [← h, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_div_cancel_right₀ _ hv]

lemma absK_one : absK μ U 1 = 1 := by
  rw [absK_eq μ U hu huc hun one_ne_zero, nScale_one, NNReal.coe_one]

lemma absK_pos {x : K} (hx : x ≠ 0) : 0 < absK μ U x := by
  rw [absK_eq μ U hu huc hun hx]
  exact nScale_pos hx

lemma absK_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    absK μ U (x*y) = absK μ U x * absK μ U y := by
  rw [absK_eq μ U hu huc hun (mul_ne_zero hx hy), absK_eq μ U hu huc hun hx,
    absK_eq μ U hu huc hun hy, nScale_mul hx hy, NNReal.coe_mul]

end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory Filter
open scoped ENNReal NNReal
variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

lemma nMap {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] (m : Measure X) [m.IsAddHaarMeasure] (e : X ≃ₜ+ X) :
    m.map e = (addEquivAddHaarChar e)⁻¹ • m := by
  have h := congrArg (fun n : Measure X => (addEquivAddHaarChar e)⁻¹ • n)
    (addEquivAddHaarChar_smul_map m e)
  simpa only [smul_smul, inv_mul_cancel₀ (addEquivAddHaarChar_pos e).ne', one_smul] using h

lemma nMapK (μ : Measure K) [μ.IsAddHaarMeasure] {x : K} (hx : x ≠ 0) :
    μ.map (fun y => x*y) = (nScale x)⁻¹ • μ := by
  rw [nScale_eq hx]
  exact nMap μ (ContinuousAddEquiv.mulLeft (Units.mk0 x hx))

variable (a b : K)

def nBar : L K ≃ₜ+ L K where
  toFun := bar a
  invFun := bar a
  left_inv x := by ext <;> simp [bar]
  right_inv x := by ext <;> simp [bar]
  map_add' x y := by ext <;> simp [bar] <;> ring
  continuous_toFun := by unfold bar; fun_prop
  continuous_invFun := by unfold bar; fun_prop

lemma nMulNm (x y : L K) : nm a b (mul a b x y) = nm a b x * nm a b y := by
  unfold nm mul
  ring

def nMul {z : L K} (hz : nm a b z ≠ 0) : L K ≃ₜ+ L K where
  toFun := mul a b z
  invFun y := (nm a b z)⁻¹ • mul a b (bar a z) y
  left_inv y := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul, bar] <;>
      field_simp <;> unfold nm <;> ring
  right_inv y := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul, bar] <;>
      field_simp <;> unfold nm <;> ring
  map_add' x y := by ext <;> simp [mul] <;> ring
  continuous_toFun := by unfold mul; fun_prop
  continuous_invFun := by unfold mul; fun_prop

lemma nMulChar (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U)
    (huc : IsCompact U) (hun : U.Nonempty) {z : L K} (hz : nm a b z ≠ 0) :
    addEquivAddHaarChar (nMul a b hz) = nScale (nm a b z) := by
  let E := nMul a b hz
  let B := nBar a
  let F := B.trans (E.trans B)
  have hc : addEquivAddHaarChar F = addEquivAddHaarChar E := by
    have hbb : B.trans B = ContinuousAddEquiv.refl _ := by
      apply ContinuousAddEquiv.ext
      intro x
      change bar a (bar a x) = x
      ext <;> simp [bar]
    have he := congrArg (fun f : L K ≃ₜ+ L K => addEquivAddHaarChar f) hbb
    rw [addEquivAddHaarChar_trans, addEquivAddHaarChar_refl] at he
    unfold F
    rw [addEquivAddHaarChar_trans, addEquivAddHaarChar_trans, mul_left_comm, he, mul_one]
  have hp : ⇑(E.trans F) = Prod.map (fun y => nm a b z * y) (fun y => nm a b z * y) := by
    ext x
    · change (bar a (mul a b z (bar a (mul a b z x)))).1 = nm a b z * x.1
      unfold bar mul nm
      ring
    · change (bar a (mul a b z (bar a (mul a b z x)))).2 = nm a b z * x.2
      unfold bar mul nm
      ring
  let V := (fun y => nm a b z * y) '' U
  have he : (E.trans F) ⁻¹' (V ×ˢ V) = U ×ˢ U := by
    rw [hp]
    have hi : Function.Injective (fun y => nm a b z * y) := mul_right_injective₀ hz
    ext p
    simp [V, hi.eq_iff]
  have h := addEquivAddHaarChar_smul_preimage (μ.prod μ) (X := V ×ˢ V) (E.trans F)
  rw [he, addEquivAddHaarChar_trans, hc, Measure.nnreal_smul_coe_apply, Measure.prod_prod,
    Measure.prod_prod] at h
  have hu0 := (hu.measure_pos μ hun).ne'
  have hut := huc.measure_lt_top (μ := μ) |>.ne
  have hV : μ V = (nScale (nm a b z) : ℝ≥0∞) * μ U := by
    let e := ContinuousAddEquiv.mulLeft (Units.mk0 _ hz)
    have h' := addEquivAddHaarChar_smul_preimage μ (X := e '' U) e
    rw [Set.preimage_image_eq _ e.injective, Measure.nnreal_smul_coe_apply] at h'
    rw [nScale_eq hz]
    exact h'.symm
  rw [hV, mul_mul_mul_comm _ (μ U), ← ENNReal.coe_mul] at h
  have heq := ENNReal.coe_inj.mp ((ENNReal.mul_left_inj (mul_ne_zero hu0 hu0)
    (ENNReal.mul_ne_top hut hut)).mp h)
  exact (sq_eq_sq₀ zero_le zero_le).mp (by simpa [sq] using heq)
end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory Filter
open scoped ENNReal NNReal
variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U) (huc : IsCompact U) (hun : U.Nonempty)

lemma nLinMap (P : Measure K) {x : K} {c : ℝ≥0}
    (hm : P.map (fun y => x*y) = c • P)
    (f : K → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f (x*y) ∂P) = (c : ℝ≥0∞) * ∫⁻ y, f y ∂P := by
  rw [← lintegral_map hf (show Measurable (fun y => x*y) by fun_prop),
    hm, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

include hu huc hun in
lemma nRelHaar [NullSingletonClass μ] (P : Measure K) [SFinite P] (hp0 : P {0} = 0)
    (hP : ∀ x : K, x ≠ 0 → P.map (fun y => x*y) = (nScale x)⁻¹ • P) :
    ∃ c : ℝ≥0∞, P = c • μ := by
  let u := U.indicator (1 : K → ℝ≥0∞)
  have hum : Measurable u := measurable_one.indicator hu.measurableSet
  let W := fun x : K => (∫⁻ y, u (x*y) ∂μ) / μ U
  have hW : Measurable W := by
    have hm : Measurable (Function.uncurry (fun x y : K => u (x*y))) :=
      hum.comp (measurable_fst.mul measurable_snd)
    exact hm.lintegral_prod_right.div_const _
  have hu0 := (hu.measure_pos μ hun).ne'
  have hut := (huc.measure_lt_top (μ := μ)).ne
  have hw (x : K) (hx : x ≠ 0) : W x = ((nScale x)⁻¹ : ℝ≥0) := by
    unfold W
    rw [nLinMap μ (nMapK μ hx) u hum, show (∫⁻ y, u y ∂μ) = μ U from
      lintegral_indicator_one hu.measurableSet, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel hu0 hut, mul_one]
  have hpae : ∀ᵐ x ∂P, x ≠ (0 : K) := by
    rw [ae_iff]
    simpa using hp0
  have hmae : ∀ᵐ x ∂μ, x ≠ (0 : K) := by simp [ae_iff]
  let v := fun z : K => W z * u z⁻¹
  have hvm : Measurable v := hW.mul (hum.comp measurable_inv)
  let C := ∫⁻ z, v z * W z ∂P
  refine ⟨C / μ U, ?_⟩
  ext S hs
  let s := S.indicator (1 : K → ℝ≥0∞)
  have hsm : Measurable s := measurable_one.indicator hs
  let f := fun x y : K => (s x * W x) * u (x⁻¹ * y)
  have hfm : Measurable (Function.uncurry f) :=
    ((hsm.comp measurable_fst).mul (hW.comp measurable_fst)).mul
      (hum.comp (measurable_fst.inv.mul measurable_snd))
  have hfst : (∫⁻ x, ∫⁻ y, f x y ∂μ ∂P) = P S * μ U := by
    rw [← lintegral_indicator_one (μ := P) hs, ← lintegral_mul_const _ hsm]
    refine lintegral_congr_ae ?_
    filter_upwards [hpae] with x hx
    unfold f
    rw [lintegral_const_mul (f := fun y => u (x⁻¹ * y)) _ (hum.comp (measurable_const.mul measurable_id)),
      nLinMap μ (nMapK μ (inv_ne_zero hx)) u hum, hw _ hx, nScale_inv hx, inv_inv,
      show (∫⁻ y, u y ∂μ) = μ U from lintegral_indicator_one hu.measurableSet,
      mul_assoc, ← mul_assoc _ _ (μ U), ← ENNReal.coe_mul,
      inv_mul_cancel₀ (nScale_pos hx).ne', ENNReal.coe_one, one_mul]
  have hsub (y : K) (hy : y ≠ 0) :
      (∫⁻ x, f x y ∂P) = ∫⁻ z, v z * s (z*y) ∂P := by
    have hf : Measurable (fun x => f x y) := hfm.comp (measurable_id.prodMk measurable_const)
    have hm := nLinMap P (hP y⁻¹ (inv_ne_zero hy)) (fun z => f (y*z) y)
      (hf.comp (measurable_const.mul measurable_id))
    simp only [mul_inv_cancel_left₀ hy, nScale_inv hy, inv_inv] at hm
    rw [hm, ← lintegral_const_mul (f := fun z => f (y*z) y) _ (hf.comp (measurable_const.mul measurable_id))]
    refine lintegral_congr_ae ?_
    filter_upwards [hpae] with z hz
    unfold f v
    rw [hw _ (mul_ne_zero hy hz), nScale_mul hy hz, mul_inv_rev, hw _ hz,
      mul_inv_rev, mul_assoc z⁻¹, inv_mul_cancel₀ hy, mul_one, ENNReal.coe_mul, mul_comm z y]
    have hc := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) (mul_inv_cancel₀ (nScale_pos hy).ne')
    rw [ENNReal.coe_mul, ENNReal.coe_one] at hc
    conv_rhs => rw [← one_mul (↑((nScale z)⁻¹ : ℝ≥0) * u z⁻¹ * s (y * z)), ← hc]
    ring
  have he : P S * μ U = C * μ S := by
    rw [← hfst, lintegral_lintegral_swap hfm.aemeasurable,
      lintegral_congr_ae (show ∀ᵐ y ∂μ, (∫⁻ x, f x y ∂P) = ∫⁻ z, v z * s (z*y) ∂P from
        hmae.mono hsub)]
    have hm : Measurable (Function.uncurry (fun y z => v z * s (z*y))) :=
      (hvm.comp measurable_snd).mul (hsm.comp (measurable_snd.mul measurable_fst))
    unfold C
    rw [lintegral_lintegral_swap hm.aemeasurable, ← lintegral_mul_const (f := fun z => v z * W z) _ (hvm.mul hW)]
    refine lintegral_congr_ae ?_
    filter_upwards [hpae] with z hz
    rw [lintegral_const_mul (f := fun y => s (z*y)) _ (hsm.comp (measurable_const.mul measurable_id)),
      nLinMap μ (nMapK μ hz) s hsm, hw _ hz,
      show (∫⁻ y, s y ∂μ) = μ S from lintegral_indicator_one hs, mul_assoc (v z)]
  rw [smul_apply, smul_eq_mul]
  apply (ENNReal.mul_left_inj hu0 hut).mp
  rw [he, mul_right_comm _ _ (μ U), ENNReal.div_mul_cancel hu0 hut]
end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory Filter
open scoped ENNReal NNReal
variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T2Space K] [LocallyCompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

variable (a b : K) (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K) (hu : IsOpen U)
  (huc : IsCompact U) (hun : U.Nonempty) (m : Measure (L K)) [m.IsAddHaarMeasure]

def nPart (t : K) := (nScale t) • m.map (fun z => t * nm a b z)

lemma nPart_map {x t : K} (hx : x ≠ 0) (ht : t ≠ 0) :
    (nPart a b m t).map (fun y => x*y) = (nScale x)⁻¹ • nPart a b m (x*t) := by
  have hm : Measurable (fun y => x*y) := by fun_prop
  have hf : Measurable (fun z => t * nm a b z) := by unfold nm; fun_prop
  unfold nPart
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_map hm hf, nScale_mul hx ht, smul_smul,
    inv_mul_cancel_left₀ (nScale_pos hx).ne']
  simp only [Function.comp_def, mul_assoc]

include μ hu huc hun in
lemma nPart_norm {x t : K} (hx : x ≠ 0) (ht : t ≠ 0) (hn : ∃ z, nm a b z = x) :
    nPart a b m (x*t) = nPart a b m t := by
  obtain ⟨z, rfl⟩ := hn
  let e := nMul a b hx
  have he : (fun y => nm a b z * t * nm a b y) = (fun y => t * nm a b y) ∘ e := by
    funext y
    change _ = t * nm a b (mul a b z y)
    rw [nMulNm]
    ring
  have hf : Measurable (fun y => t * nm a b y) := by unfold nm; fun_prop
  unfold nPart
  rw [he, ← Measure.map_map hf (show Measurable e from e.continuous.measurable), nMap m e,
    nMulChar a b μ U hu huc hun hx, Measure.map_smul _ hf.aemeasurable,
    smul_smul, nScale_mul hx ht, mul_right_comm, mul_inv_cancel₀ (nScale_pos hx).ne', one_mul]

include hu huc hun in
lemma nPart_sum [NullSingletonClass μ] [NullSingletonClass m]
    (η : K → ℂ)
    (hη : ∀ x : K, x ≠ 0 → η x ^ 2 = 1 ∧ (η x = 1 ↔ ∃ z : L K, nm a b z = x))
    (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → η (x*y) = η x * η y)
    (d : K) (hd : d ≠ 0) (hdη : η d = -1) (hns : ∀ x : L K, nm a b x = 0 → x = 0) :
    ∃ c : ℝ≥0∞, m.map (nm a b) + (nScale d) • m.map (fun z => d * nm a b z) = c • μ := by
  have hP : nPart a b m 1 = m.map (nm a b) := by
    simp [nPart, nScale_one]
  rw [← hP]
  change ∃ c : ℝ≥0∞, nPart a b m 1 + nPart a b m d = c • μ
  have hzero (t : K) (ht : t ≠ 0) : nPart a b m t {0} = 0 := by
    have hm : Measurable (fun z => t * nm a b z) := by unfold nm; fun_prop
    have H : (fun z => t * nm a b z) ⁻¹' {0} ⊆ ({0} : Set (L K)) := by
      intro z hz
      exact hns z ((mul_eq_zero.mp hz).resolve_left ht)
    rw [nPart, smul_apply, Measure.map_apply hm (measurableSet_singleton _),
      measure_mono_null H (measure_singleton _), smul_zero]
  have : SFinite (nPart a b m 1 + nPart a b m d) := by unfold nPart; infer_instance
  apply nRelHaar μ U hu huc hun
  · rw [add_apply, hzero 1 one_ne_zero, hzero d hd, add_zero]
  intro x hx
  rw [Measure.map_add _ _ (by fun_prop), nPart_map a b m hx one_ne_zero,
    nPart_map a b m hx hd, ← smul_add]
  congr 1
  rcases sq_eq_one_iff.mp (hη x hx).1 with h | h
  · have hx' := (hη x hx).2.mp h
    rw [nPart_norm a b μ U hu huc hun m hx one_ne_zero hx',
      nPart_norm a b μ U hu huc hun m hx hd hx']
  have hxd := mul_ne_zero hx hd
  have hxd' := (hη (x*d) hxd).2.mp (by rw [hmul _ _ hx hd, h, hdη]; simp)
  have hq := div_ne_zero hx hd
  have hi : η (x / d) = 1 := by
    have he := hmul _ d hq hd
    rw [div_mul_cancel₀ _ hd, h, hdη, mul_neg_one, neg_inj] at he
    exact he.symm
  have he := nPart_norm a b μ U hu huc hun m hq hd ((hη _ hq).2.mp hi)
  rw [div_mul_cancel₀ _ hd] at he
  have hf := nPart_norm a b μ U hu huc hun m hxd one_ne_zero hxd'
  rw [mul_one] at hf
  rw [mul_one, he, hf, add_comm]

end Osc61
end
end

section
namespace Osc61
noncomputable section
open ValuativeRel Filter Topology
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
private lemma osc_tube {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} (hS : IsCompact S) {T : Set Y} (hT : IsOpen T)
    (f : K → X → Y) (hf : Continuous (fun p : K × X => f p.1 p.2))
    (hz : ∀ x ∈ S, f 0 x ∈ T) :
    ∀ᶠ c in 𝓝 (0:K), ∀ x ∈ S, f c x ∈ T := by
  obtain ⟨U,V,hU,_,hu,hv,h⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:K)))
    hS (hT.preimage hf) (by
      rintro ⟨c,x⟩ ⟨hc,hx⟩
      change c = 0 at hc
      subst c
      exact hz x hx)
  filter_upwards [hU.mem_nhds (hu rfl)] with c hc
  exact fun x hx => h (show (c,x) ∈ U ×ˢ V from ⟨hc,hv hx⟩)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma osc_nm_smul (a b c : K) (x : L K) :
    nm a b (c • x) = c^2 * nm a b x := by
  change (c*x.1)^2 + a*(c*x.1)*(c*x.2) - b*(c*x.2)^2 = _
  unfold nm
  ring

private lemma osc_nm_cont (a b : K) : Continuous (nm a b) := by
  unfold nm
  fun_prop



theorem norm_proper (a b : K) (hns : ∀ x : L K, nm a b x = 0 → x = 0) :
    IsProperMap (nm a b) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨osc_nm_cont a b, ?_⟩
  intro S hS
  let O : Set K := {x | valuation K x ≤ 1}
  let T : Set (L K) := ({1} ×ˢ O) ∪ (O ×ˢ {1})
  have hO : IsCompact O := IsNonarchimedeanLocalField.isCompact_closedBall K 1
  have hT : IsCompact T := (isCompact_singleton.prod hO).union (hO.prod isCompact_singleton)
  have h0 : (0:K) ∈ (nm a b '' T)ᶜ := by
    rintro ⟨x, hx, hx0⟩
    rw [hns x hx0] at hx
    simp [T] at hx
  have hsmall := osc_tube hS (hT.image (osc_nm_cont a b)).isClosed.isOpen_compl
    (fun c : K => fun z => c^2 * z) (by fun_prop) (fun z _ => by simpa [zero_lt_iff] using h0)
  obtain ⟨r, hr, hbound⟩ := (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mp hsmall
  have hc := IsNonarchimedeanLocalField.isCompact_closedBall K r⁻¹
  apply (hc.prod hc).of_isClosed_subset (hS.isClosed.preimage (osc_nm_cont a b))
  rintro ⟨x,y⟩ hxy
  have hcontrol (z : K) (hz : z ≠ 0) (ht : z⁻¹ • (x,y) ∈ T) : valuation K z ≤ r⁻¹ := by
    by_contra! h
    have hi : valuation K (z⁻¹) < r := by
      rw [map_inv₀, inv_lt_comm₀ (by simp [zero_lt_iff,hz]) (by simpa [zero_lt_iff] using hr)]
      exact h
    exact (hbound hi _ hxy) ⟨_,ht,osc_nm_smul _ _ _ _⟩
  change valuation K x ≤ r⁻¹ ∧ valuation K y ≤ r⁻¹
  rcases le_total (valuation K y) (valuation K x) with h|h
  · have h1 : valuation K x ≤ r⁻¹ := by
      by_cases hx : x = 0
      · simp [zero_lt_iff,hx]
      apply hcontrol x hx
      left
      change x⁻¹ * x = 1 ∧ valuation K (x⁻¹ * y) ≤ 1
      refine ⟨inv_mul_cancel₀ hx, ?_⟩
      rw [← div_eq_inv_mul, map_div₀]
      exact (div_le_one₀ (by simp [zero_lt_iff,hx])).mpr h
    exact ⟨h1,h.trans h1⟩
  · have h2 : valuation K y ≤ r⁻¹ := by
      by_cases hy : y = 0
      · simp [zero_lt_iff,hy]
      apply hcontrol y hy
      right
      change valuation K (y⁻¹ * x) ≤ 1 ∧ y⁻¹ * y = 1
      refine ⟨?_,inv_mul_cancel₀ hy⟩
      rw [← div_eq_inv_mul, map_div₀]
      exact (div_le_one₀ (by simp [zero_lt_iff,hy])).mpr h
    exact ⟨h.trans h2,h2⟩

private lemma osc_nonzero {P : K → Prop} (h : ∀ᶠ c in 𝓝 (0:K), P c) :
    ∃ c : K, c ≠ 0 ∧ P c := by
  obtain ⟨r, hr, hbound⟩ := (IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff.mp h
  obtain ⟨u, rfl⟩ := ValuativeRel.valuation_surjective r
  obtain ⟨z,hz,hz1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
  refine ⟨u*z, mul_ne_zero (by simpa [zero_lt_iff] using hr) hz, hbound ?_⟩
  change valuation K (u*z) < valuation K u
  rw [map_mul]
  simpa using mul_lt_mul_of_pos_left hz1 (show 0 < valuation K u by simpa [zero_lt_iff] using hr)

private lemma osc_unit_lat (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    lat (valuation K).integer.toAddSubgroup := by
  refine ⟨IsNonarchimedeanLocalField.isCompact_closedBall K 1, ?_⟩
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  exact Valued.isOpen_integer K

private lemma osc_cover_small {f : L K → K} (hp : IsProperMap f)
    (hsc : ∀ c : K, ∀ x, f (c • x) = c^2 * f x) (hf : f 0 = 0)
    (D : AddSubgroup K) (hD : lat D) (B : AddSubgroup (L K)) (hB : lat B) :
    ∀ᶠ c : K in 𝓝 0, let E := (fun z => c^2 * f z) ⁻¹' (D : Set K)
                     (B : Set (L K)) ⊆ E ∧ ∀ x ∈ E, ∀ y ∈ B, x + y ∈ E := by
  let E := f ⁻¹' (D : Set K)
  have hEc : IsCompact E := hp.isCompact_preimage hD.1
  have hEo : IsOpen E := hD.2.preimage hp.continuous
  have hsmall := osc_tube (hEc.prod hB.1) hEo
    (fun (c : K) (p : L K × L K) => p.1 + c • p.2) (by fun_prop)
    (by intro p hp'; simpa using hp'.1)
  filter_upwards [hsmall] with c hc
  have hiff (z : L K) : c^2 * f z ∈ D ↔ c • z ∈ E := by
    change _ ↔ f (c • z) ∈ D
    rw [hsc]
  constructor
  · intro y hy
    apply (hiff y).mpr
    have h0 : (0 : L K) ∈ E := by
      change f 0 ∈ D
      rw [hf]
      exact D.zero_mem
    simpa using hc (0,y) ⟨h0,hy⟩
  · intro x hx y hy
    apply (hiff _).mpr
    rw [smul_add]
    exact hc (c • x,y) ⟨(hiff _).mp hx,hy⟩

theorem norm_cover (a b t : K) (ht : t ≠ 0) (hns : ∀ x : L K, nm a b x = 0 → x = 0)
    (B C : AddSubgroup (L K)) (hB : lat B) (hC : lat C) (w : K) :
    ∃ D : AddSubgroup K, lat D ∧ w ∈ D ∧
      (let E := nm a b ⁻¹' (D : Set K)
       IsCompact E ∧ (B : Set (L K)) ⊆ E ∧ ∀ x ∈ E, ∀ y ∈ B, x + y ∈ E) ∧
      (let E := (fun z => t * nm a b z) ⁻¹' (D : Set K)
       IsCompact E ∧ (C : Set (L K)) ⊆ E ∧ ∀ x ∈ E, ∀ y ∈ C, x + y ∈ E) := by
  let U := (valuation K).integer.toAddSubgroup
  have hU : lat U := osc_unit_lat K
  have hp := norm_proper a b hns
  have hp' : IsProperMap (fun z => t * nm a b z) :=
    (Homeomorph.mulLeft₀ t ht).isProperMap.comp hp
  have hb := osc_cover_small hp (osc_nm_smul a b) (by simp [nm]) U hU B hB
  have hc := osc_cover_small hp' (by
    intro c x
    rw [osc_nm_smul, mul_left_comm t]) (by simp [nm]) U hU C hC
  have hw : ∀ᶠ c : K in 𝓝 0, c^2 * w ∈ U := by
    have h : Continuous (fun c : K => c^2 * w) := by fun_prop
    exact h.continuousAt.eventually (hU.2.eventually_mem (by simp))
  obtain ⟨c,hc0,hcw,hcb,hcc⟩ := osc_nonzero (hw.and (hb.and hc))
  let D := U.comap (AddMonoidHom.mulLeft (c^2))
  have hd : lat D := by
    change IsCompact ((fun z => c^2 * z) ⁻¹' (U : Set K)) ∧ IsOpen ((fun z => c^2 * z) ⁻¹' (U : Set K))
    exact ⟨(Homeomorph.mulLeft₀ (c^2) (pow_ne_zero _ hc0)).isProperMap.isCompact_preimage hU.1,
      hU.2.preimage (by fun_prop)⟩
  exact ⟨D,hd,hcw,⟨hp.isCompact_preimage hd.1,hcb⟩,hp'.isCompact_preimage hd.1,hcc⟩

theorem nonnorm_aniso {K : Type} [Field K] (a b t : K) (hdisc : a^2 + 4*b ≠ 0)
    (hnt : ¬ ∃ z : L K, nm a b z = t) : ∀ x : L K, nm a b x = 0 → x = 0 := by
  rintro ⟨u,v⟩ h
  change u^2 + a*u*v - b*v^2 = 0 at h
  by_cases hv : v = 0
  · subst v
    simp at h
    simp [h]
  have hne : 2*u + a*v ≠ 0 := by
    intro h0
    apply mul_ne_zero hdisc (pow_ne_zero 2 hv)
    calc
      _ = (2*u+a*v)^2 - 4 * (u^2 + a*u*v - b*v^2) := by ring
      _ = 0 := by rw [h0,h]; ring
  let c := (t - 1) / (2*u + a*v)
  apply False.elim
  apply hnt
  refine ⟨(1 + c*u, c*v), ?_⟩
  have hc : c * (2*u + a*v) = t - 1 := div_mul_cancel₀ _ hne
  calc
    _ = 1 + c * (2*u + a*v) + c^2 * (u^2 + a*u*v - b*v^2) := by
      unfold nm; dsimp; ring
    _ = t := by rw [hc,h]; ring

open MeasureTheory

theorem ortho_zero {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]
    (ψ : K → ℂ) (_hψ : Continuous ψ) (hadd : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (D : AddSubgroup K) (hD : lat D) (w : K) (hw : w ∈ D) (hnw : ψ w ≠ 1) :
    (∫ x in (D : Set K), ψ (-x) ∂μ) = 0 := by
  let f : K → ℂ := (D : Set K).indicator (fun x => ψ (-x))
  have hshift (x : K) : f (-w+x) = ψ w * f x := by
    have hiff : -w+x ∈ D ↔ x ∈ D := by
      constructor
      · intro h; simpa using D.add_mem hw h
      · exact fun h => D.add_mem (D.neg_mem hw) h
    by_cases hx : x ∈ D
    · simp only [f, Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mpr hx)]
      rw [neg_add, neg_neg,hadd]
    · simp [f,hx,hiff]
  rw [← integral_indicator hD.2.measurableSet]
  change (∫ x, f x ∂μ) = 0
  have he := integral_add_left_eq_self (μ := μ) f (-w)
  simp_rw [hshift,integral_const_mul] at he
  exact (mul_eq_zero.mp (show (ψ w - 1) * (∫ x, f x ∂μ) = 0 by
    rw [sub_mul,one_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hnw)

end
end Osc61
end

section
namespace Osc61
noncomputable section
open MeasureTheory
open scoped NNReal

private theorem osc_stable_map {X : Type} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (m : Measure X) [m.IsAddHaarMeasure] (e : X ≃ₜ+ X)
    (f : X → ℂ) (r : ℂ) (hr : stable m f r) :
    stable m (fun x => f (e x)) (r * ((addEquivAddHaarChar e : ℝ) : ℂ)⁻¹) := by
  obtain ⟨B,hB,h⟩ := hr
  let g := e.toAddEquiv.toAddMonoidHom
  refine ⟨B.comap g, ⟨e.toHomeomorph.isProperMap.isCompact_preimage hB.1,
    hB.2.preimage e.continuous⟩, ?_⟩
  intro A hA hle
  have hi : lat (A.map g) := ⟨hA.1.image e.continuous, e.toHomeomorph.isOpenMap _ hA.2⟩
  have hbi : B ≤ A.map g := by
    intro y hy
    refine ⟨e.symm y,hle ?_,e.apply_symm_apply _⟩
    change e (e.symm y) ∈ B
    rwa [e.apply_symm_apply]
  have he : (∫ y in (A.map g : Set X), f y ∂m.map e) =
      ∫ x in e ⁻¹' (e '' (A : Set X)), f (e x) ∂m :=
    setIntegral_map_equiv e.toHomeomorph.toMeasurableEquiv f _
  rw [Set.preimage_image_eq _ e.injective,nMap,Measure.restrict_smul,integral_smul_nnreal_measure,
    h _ hi hbi] at he
  rw [← he]
  change (((addEquivAddHaarChar e)⁻¹ : ℝ≥0) : ℝ) • r = _
  rw [NNReal.coe_inv,Complex.real_smul,Complex.ofReal_inv,mul_comm]

theorem norm_stable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [ContinuousInv₀ K] [T2Space K] [LocallyCompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (a b : K) (μ : Measure K) [μ.IsAddHaarMeasure]
    (U : Set K) (hu : IsOpen U) (huc : IsCompact U) (hun : U.Nonempty)
    (m : Measure (L K)) [m.IsAddHaarMeasure] (ψ : K → ℂ) (_hψ : Continuous ψ)
    (z : L K) (hz : nm a b z ≠ 0) (r : ℂ) (hr : stable m (fun x => ψ (-(1 * nm a b x))) r) :
    stable m (fun x => ψ (-(nm a b z * nm a b x))) (r * (absK μ U (nm a b z) : ℂ)⁻¹) := by
  have h := osc_stable_map m (nMul a b hz) _ _ hr
  rw [nMulChar a b μ U hu huc hun hz] at h
  rw [absK_eq μ U hu huc hun hz]
  change stable m (fun x => ψ (-(1 * nm a b (mul a b z x)))) _ at h
  simpa only [one_mul,nMulNm] using h

end
end Osc61
end

section
noncomputable section
namespace Osc61
open MeasureTheory
open scoped ENNReal NNReal Topology
open ValuativeRel

theorem eta_law (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (a b : K) (hdisc : a^2 + 4*b ≠ 0)
    (ψ η : K → ℂ) (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (huc : IsCompact U) (hun : U.Nonempty)
    (hψ : Continuous ψ) (h0 : ψ 0 = 1) (hne : ∃ x, ψ x ≠ 1)
    (hadd : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hη : ∀ x : K, x ≠ 0 → η x ^ 2 = 1 ∧ (η x = 1 ↔ ∃ z : L K, nm a b z = x))
    (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → η (x*y) = η x * η y)
    (hcont : ContinuousOn η {x | x ≠ 0}) (m : Measure (L K)) [m.IsAddHaarMeasure]
    (g : K → ℂ) (hg : ∀ d : K, d ≠ 0 → settled m (fun x => ψ (-(d * nm a b x))) (g d)) :
    ∀ d : K, d ≠ 0 → g d = g 1 * η d * (absK μ U d : ℂ)⁻¹ := by
  clear h0 hcont
  intro d hd
  by_cases hn : η d = 1
  · obtain ⟨z, rfl⟩ := (hη d hd).2.mp hn
    rw [hn, mul_one]
    exact (hg _ hd).stable.unique (norm_stable a b μ U hu huc hun m ψ hψ z hd _
      (hg 1 one_ne_zero).stable)
  have hηd := (sq_eq_one_iff.mp (hη d hd).1).resolve_left hn
  have hns := nonnorm_aniso a b d hdisc (mt (hη d hd).2.mpr hn)
  have hK : (𝓝[≠] (0 : K)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot,
      mem_closure_iff_nhds_basis (IsValuativeTopology.hasBasis_nhds_zero' K)]
    intro γ hγ
    obtain ⟨u, rfl⟩ := ValuativeRel.valuation_surjective γ
    obtain ⟨v, hv, hv'⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
    refine ⟨u*v, mul_ne_zero (fun h => hγ (by simp [h])) hv, ?_⟩
    change valuation K (u*v) < valuation K u
    rw [map_mul]
    exact (mul_lt_mul_of_pos_left hv' (pos_iff_ne_zero.mpr hγ)).trans_eq (mul_one _)
  have hL := Module.punctured_nhds_neBot K (L K) 0
  obtain ⟨c, hc⟩ := nPart_sum a b μ U hu huc hun m η hη hmul d hd hηd hns
  obtain ⟨B, hB, hB'⟩ := hg 1 one_ne_zero
  obtain ⟨C, hC, hC'⟩ := hg d hd
  obtain ⟨w, hw⟩ := hne
  obtain ⟨D, hD, hwD, hE, hF⟩ := norm_cover a b d hd hns B C hB hC w
  let f := fun x : K => ψ (-x)
  have hf : Continuous f := hψ.comp continuous_neg
  have hs := hD.2.measurableSet
  have hi (q : L K → K) (hq : Continuous q) (hcomp : IsCompact (q ⁻¹' (D : Set K))) :
      Integrable f ((m.map q).restrict (D : Set K)) := by
    rw [Measure.restrict_map hq.measurable hs]
    exact (integrable_map_measure hf.aestronglyMeasurable hq.measurable.aemeasurable).mpr
      ((hf.comp hq).continuousOn.integrableOn_compact hcomp)
  have hq : Continuous (nm a b) := by unfold nm; fun_prop
  have hr : Continuous (fun x => d * nm a b x) := continuous_const.mul hq
  have hI : (∫ x in (D : Set K), f x ∂m.map (nm a b)) = g 1 := by
    rw [setIntegral_map hs hf.aestronglyMeasurable hq.measurable.aemeasurable]
    simpa only [one_mul] using hB' _ hE.1 hE.2.1 hE.2.2
  have hJ : (∫ x in (D : Set K), f x ∂m.map (fun z => d * nm a b z)) = g d := by
    rw [setIntegral_map hs hf.aestronglyMeasurable hr.measurable.aemeasurable]
    exact hC' _ hF.1 hF.2.1 hF.2.2
  have hs0 : (∫ x in (D : Set K), f x ∂μ) = 0 :=
    ortho_zero μ ψ hψ hadd D hD w hwD hw
  have h := congrArg (fun n : Measure K => ∫ x in (D : Set K), f x ∂n) hc
  rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    integral_add_measure (hi _ hq hE.1) (hi _ hr hF.1).smul_measure_nnreal,
    integral_smul_measure, hs0, smul_zero, hI, ENNReal.smul_def, integral_smul_measure,
    ENNReal.coe_toReal, hJ, Complex.real_smul] at h
  rw [hηd, absK_eq μ U hu huc hun hd, eq_neg_of_add_eq_zero_left h]
  have hne' : ((nScale d : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (show (nScale d : ℝ) ≠ 0 from NNReal.coe_ne_zero.mpr (nScale_pos hd).ne')
  field_simp

end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory
open scoped ComplexConjugate

theorem psi_sum {K : Type} [Field K] {ψ : K → ℂ} (h0 : ψ 0 = 1)
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) {j : ℕ} (x : Fin j → K) :
    ψ (∑ i, x i) = ∏ i, ψ (x i) := by
  generalize (Finset.univ : Finset (Fin j)) = s
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,ha,ih]

theorem prod_rule {K R : Type} [Field K] [CommMonoid R] (f : K → R) (h1 : f 1 = 1)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → f (x*y) = f x * f y) {j : ℕ}
    (t : Fin j → K) (ht : ∀ i, t i ≠ 0) : f (∏ i, t i) = ∏ i, f (t i) := by
  generalize (Finset.univ : Finset (Fin j)) = s
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      hm _ _ (ht i) (Finset.prod_ne_zero_iff.mpr (fun i _ => ht i)),ih]

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

def ft (a b : K) (ψ : K → ℂ) {j : ℕ} (m : Measure (V K j)) (f : V K j → ℂ) (x : V K j) :=
  ∫ y, f y * ψ (∑ i, pair a b (x i) (y i)) ∂m

theorem self_all (a b : K) (ψ : K → ℂ) (h0 : ψ 0 = 1)
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) {j : ℕ} (m : Measure (V K j))
    (hF : ∀ f : V K j → ℂ, IsLocallyConstant f → HasCompactSupport f →
      ∀ x : V K j, ft a b ψ m (ft a b ψ m f) x = f (-x)) :
    SelfD m (kp (pk a b ψ h0 ha 1) j) := by
  intro f hf hc
  have h := hF f hf hc 0
  have he (x : V K j) : (∑ i, pair a b ((0 : V K j) i) (x i)) = 0 := by
    simp [pair,tr,mul,bar]
  simp only [ft,he,h0,mul_one,neg_zero] at h
  simpa only [kp,pk,one_mul,psi_sum h0 ha] using h

theorem main_stable (a b : K) (hdisc : a^2 + 4*b ≠ 0) (ψ η : K → ℂ)
    (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (huc : IsCompact U) (hun : U.Nonempty)
    (h0 : ψ 0 = 1) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y) (hp : IsLocallyConstant ψ)
    (hη1 : η 1 = 1) (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → η (x*y) = η x * η y)
    (ν : Measure (L K)) [ν.IsAddHaarMeasure] (hs : SelfD ν (pk a b ψ h0 ha 1))
    (g : K → ℂ) (hg : ∀ d, d ≠ 0 → settled ν (fun x => ψ (-(d * nm a b x))) (g d))
    (hlaw : ∀ d, d ≠ 0 → g d = g 1 * η d * (absK μ U d : ℂ)⁻¹)
    {j : ℕ} (m : Measure (V K j)) [m.IsAddHaarMeasure]
    (hn : SelfD m (kp (pk a b ψ h0 ha 1) j))
    (T : Matrix (Fin j) (Fin j) (L K)) (d : K) (hh : herm a T)
    (hd : det a b T = (d,0)) (hne : d ≠ 0) :
    stable m (fun x => ψ (-quad a b T x)) ((((g 1)⁻¹)^j)⁻¹ * η d * (absK μ U d : ℂ)⁻¹) := by
  obtain ⟨t,ht,htd,e,he,hq⟩ := diagonalize a b hdisc T d hh hd hne m
  apply stable_pull m e he
  have hphase : (fun x => ψ (-quad a b T (e x))) =
      (fun x => ∏ i, ψ (-(t i * nm a b (x i)))) := by
    funext x
    rw [hq,← Finset.sum_neg_distrib, psi_sum h0 ha]
  rw [hphase]
  have H := stable_diag a b ψ h0 ha hp ν hs g hg t ht m hn
  have hprod : (∏ i, g (t i)) = ((((g 1)⁻¹)^j)⁻¹ * η d * (absK μ U d : ℂ)⁻¹) := by
    rw [← htd, Finset.prod_congr rfl (fun i _ => hlaw (t i) (ht i)),Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_inv_distrib,← Complex.ofReal_prod,← prod_rule η hη1 hmul t ht,
      ← prod_rule (absK μ U) (absK_one μ U hu huc hun)
        (fun _ _ hx hy => absK_mul μ U hu huc hun hx hy) t ht, inv_pow, inv_inv]
  rwa [hprod] at H

theorem det_one (a b : K) :
    det a b (fun _ _ : Fin 1 => ((1,0) : L K)) = (1,0) := by
  unfold det
  rw [Fintype.sum_unique]
  rw [show (default : Equiv.Perm (Fin 1)) = 1 from Subsingleton.elim _ _]
  simp [List.ofFn_succ,mul]

end Osc61
end
end

section
noncomputable section
namespace Osc61
open MeasureTheory
open scoped ComplexConjugate

theorem conclude (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K] (a b : K) (hdisc : a^2 + 4*b ≠ 0)
    (ψ η : K → ℂ) (μ : Measure K) [μ.IsAddHaarMeasure] (U : Set K)
    (hu : IsOpen U) (huc : IsCompact U) (hun : U.Nonempty)
    (hψ : Continuous ψ) (h0 : ψ 0 = 1) (hne : ∃ x, ψ x ≠ 1)
    (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hη : ∀ x : K, x ≠ 0 → η x ^ 2 = 1 ∧ (η x = 1 ↔ ∃ z : L K, nm a b z = x))
    (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → η (x*y) = η x * η y)
    (hcont : ContinuousOn η {x | x ≠ 0}) (m : ∀ j, Measure (V K j)) [∀ j, (m j).IsAddHaarMeasure]
    (hF : ∀ (j : ℕ) (f : V K j → ℂ), IsLocallyConstant f → HasCompactSupport f →
      ∀ x : V K j, ft a b ψ (m j) (ft a b ψ (m j) f) x = f (-x)) :
    ∃! c : ℂ, ‖c‖ = 1 ∧ c^2 = η (-1) ∧ ((∃ x : K, x^2 = a*x+b) → c = 1) ∧
      ∀ (j : ℕ) (T : Matrix (Fin j) (Fin j) (L K)) (d : K),
        0 < j → herm a T → det a b T = (d,0) → d ≠ 0 →
        stable (m j) (fun x => ψ (-quad a b T x)) ((c ^ j)⁻¹ * η d * (absK μ U d : ℂ)⁻¹) := by
  classical
  have : SecondCountableTopology K := count_top K
  have hs (j : ℕ) := self_all a b ψ h0 ha (m j) (hF j)
  obtain ⟨ν,hν,hself⟩ := self_one _ (m 1) (hs 1)
  obtain ⟨hp,hn⟩ := psi_facts p ψ hψ h0 ha
  obtain ⟨g,hg,hg1,hgn⟩ := gauss_main a b ψ h0 ha hp hn ν hself
  have law := eta_law p K a b hdisc ψ η μ U hu huc hun hψ h0 hne ha hη hmul hcont ν g hg
  have hη1 : η 1 = 1 := (hη 1 one_ne_zero).2.mpr ⟨(1,0),by simp [nm]⟩
  have h1 := absK_one μ U hu huc hun
  have H (j : ℕ) := main_stable a b hdisc ψ η μ U hu huc hun h0 ha hp hη1 hmul
    ν hself g hg law (m j) (hs j)
  have hnz : g 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hg1]; exact one_ne_zero)
  refine ⟨(g 1)⁻¹, ⟨by rw [norm_inv,hg1,inv_one], ?_, ?_, fun j T d _ => H j T d⟩, ?_⟩
  · have hminus : absK μ U (-1) = 1 := by
      have q := absK_mul μ U hu huc hun (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
      rw [neg_mul_neg,one_mul,h1,← sq] at q
      exact (pow_eq_one_iff_of_nonneg
        (absK_pos μ U hu huc hun (neg_ne_zero.mpr one_ne_zero)).le (by decide : (2:ℕ) ≠ 0)).mp q.symm
    have eq := law (-1) (neg_ne_zero.mpr one_ne_zero)
    rw [hgn,hminus,Complex.ofReal_one,inv_one,mul_one] at eq
    have hi : (g 1)⁻¹ = conj (g 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [Complex.mul_conj',hg1]
      simp
    rw [sq,hi,← hi,show (g 1)⁻¹ * (g 1)⁻¹ = (g 1)⁻¹ * (g 1 * η (-1)) from
      congrArg ((g 1)⁻¹ * ·) (hi.trans eq), inv_mul_cancel_left₀ hnz]
  · intro hsp
    rw [split_one a b hdisc ψ hψ h0 ha ν (g 1) (hg 1 one_ne_zero).stable hg1 hsp, inv_one]
  · rintro c ⟨_,_,_,h⟩
    let T : Matrix (Fin 1) (Fin 1) (L K) := fun _ _ => (1,0)
    have ht : herm a T := by intro i l; simp [T,bar]
    have e := (h 1 T 1 (by decide) ht (det_one a b) one_ne_zero).unique
      (H 1 T 1 ht (det_one a b) one_ne_zero)
    simpa only [pow_one,hη1,h1,Complex.ofReal_one,inv_one,mul_one,inv_inj] using e

end Osc61
end
end

theorem Conjectures.LanglandsBridges.HermitianOscillatoryIntegral : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
      [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
      [MeasurableSpace K] [BorelSpace K] (a b : K),
      a ^ 2 + 4 * b ≠ 0 →
      let L := K × K
      let mul := fun x y : L =>
        (x.1*y.1 + b*x.2*y.2, x.1*y.2 + x.2*y.1 + a*x.2*y.2)
      let bar := fun x : L => (x.1 + a*x.2, -x.2)
      let nm := fun x : L => x.1^2 + a*x.1*x.2 - b*x.2^2
      let tr := fun x : L => 2*x.1 + a*x.2
      let unit : L := (1,0)
      let split := ∃ x : K, x^2 = a*x+b
      ∀ (ψ η : K → ℂ) (μ : MeasureTheory.Measure K) [μ.IsAddHaarMeasure]
        (U : Set K), IsOpen U → IsCompact U → U.Nonempty →
        let abs := fun x : K => (μ ((fun y => x*y) '' U)).toReal / (μ U).toReal
        Continuous ψ → ψ 0 = 1 → (∃ x, ψ x ≠ 1) →
        (∀ x y, ψ (x+y) = ψ x * ψ y) →
        (∀ x : K, (x ≠ 0 → η x ^ 2 = 1 ∧ (η x = 1 ↔ ∃ z : L, nm z = x))) →
        (∀ x y : K, (x ≠ 0 → y ≠ 0 → η (x*y) = η x * η y)) →
        ContinuousOn η {x | x ≠ 0} →
        let V := fun j => Fin j → L
        let herm := fun {j : ℕ} (T : Matrix (Fin j) (Fin j) L) =>
          ∀ i l, T i l = bar (T l i)
        let det := fun {j : ℕ} (T : Matrix (Fin j) (Fin j) L) =>
          ∑ σ : Equiv.Perm (Fin j),
            ((Equiv.Perm.sign σ).val : ℤ) •
              (List.ofFn (fun i => T i (σ i))).foldl mul unit
        let quad := fun {j : ℕ} (T : Matrix (Fin j) (Fin j) L) (x : V j) =>
          (∑ i, ∑ l, mul (bar (x i)) (mul (T i l) (x l))).1
        let lattice := fun {j : ℕ} (B : AddSubgroup (V j)) =>
          IsCompact (B : Set (V j)) ∧ IsOpen (B : Set (V j))
        ∀ (m : ∀ j : ℕ, MeasureTheory.Measure (V j)) [∀ j, (m j).IsAddHaarMeasure],
          let F := fun {j : ℕ} (f : V j → ℂ) (x : V j) =>
            MeasureTheory.integral (m j) (fun y =>
              f y * ψ (∑ i, tr (mul (bar (x i)) (y i))))
          (∀ (j : ℕ) (f : V j → ℂ), (IsLocallyConstant f → HasCompactSupport f →
            ∀ x : V j, F (F f) x = f (-x))) →
          (∃ (d : ℕ) (Y : L → ℂ), 0 < d ∧ ContinuousOn Y {x | nm x ≠ 0} ∧
            (∀ x : K, (x ≠ 0 → Y (x,0) = η x)) ∧
            (∀ x : L, (nm x ≠ 0 → Y x ^ d = 1 ∧ ‖Y x‖ = 1)) ∧
            ∀ x y : L, (nm x ≠ 0 → nm y ≠ 0 → Y (mul x y) = Y x * Y y)) ∧
          ∃! c : ℂ, ‖c‖ = 1 ∧ c^2 = η (-1) ∧ (split → c = 1) ∧
            ∀ (j : ℕ) (T : Matrix (Fin j) (Fin j) L) (d : K),
              (0 < j → herm T → det T = (d,0) → d ≠ 0 →
                ∃ B : AddSubgroup (V j), lattice B ∧
                  ∀ A : AddSubgroup (V j), (lattice A → B ≤ A →
                    MeasureTheory.integral ((m j).restrict (A : Set (V j)))
                      (fun x => ψ (-quad T x)) =
                      (c ^ j)⁻¹ * η d * (abs d : ℂ)⁻¹))) := by
  classical
  intro p _ K _ _ _ _ _ _ _ a b hdisc L mul bar nm tr unit split
  intro ψ η μ _ U hu huc hun abs hψ h0 hne ha hη hmul hcont
  intro V herm det quad lattice m _ F hF
  exact ⟨Osc61.extension p K a b hdisc η hη hmul hcont,
    Osc61.conclude p K a b hdisc ψ η μ U hu huc hun hψ h0 hne ha hη hmul hcont m hF⟩
