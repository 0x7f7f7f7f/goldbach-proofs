import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5e

/- Degrees of the finite weighted product. Adapted from openai/math
25d68c071b4859f800ddbe07a3d51f37830104d2, RADCOM/C03/Slope/Ops
(Apache-2.0) and the verified M03_SlopePure port. Its foundation module
also defines the ultralimit used by the independent stage construction. -/

noncomputable section
namespace Conjectures.Bsd.SeedC03.Deg
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Set Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology

variable {L M V W : Type*}

section Basic


lemma ext {d e : Deg L V} (hr : ∀ x, d.Reg x ↔ e.Reg x)
    (hd : ∀ x, d.deg x = e.deg x) : d = e :=
  congrArg₂ Deg.mk (funext (fun x => propext (hr x))) (funext hd)

variable (d e : Deg L V)

@[simp] lemma reg_ofFun (f : L → V) (x) : (ofFun f).Reg x := trivial
@[simp] lemma deg_ofFun (f : L → V) : (ofFun f).deg = f := rfl
@[simp] lemma reg_zero [Zero V] (x) : (0 : Deg L V).Reg x := trivial
@[simp] lemma deg_zero [Zero V] (x) : (0 : Deg L V).deg x = 0 := rfl
@[simp] lemma reg_add [Add V] (x) : (d + e).Reg x ↔ d.Reg x ∧ e.Reg x := Iff.rfl
@[simp] lemma deg_add [Add V] (x) : (d + e).deg x = d.deg x + e.deg x := rfl
@[simp] lemma reg_comap (f : M → L) (x) : (d.comap f).Reg x ↔ d.Reg (f x) := Iff.rfl
@[simp] lemma deg_comap (f : M → L) (x) : (d.comap f).deg x = d.deg (f x) := rfl
@[simp] lemma reg_map (f : V → W) : (d.map f).Reg = d.Reg := rfl
@[simp] lemma deg_map (f : V → W) (x) : (d.map f).deg x = f (d.deg x) := rfl
@[simp] lemma reg_plus [Add V] (f : L → V) : (d.plus f).Reg = d.Reg := rfl
@[simp] lemma deg_plus [Add V] (f : L → V) (x) :
    (d.plus f).deg x = d.deg x + f x := rfl
@[simp] lemma reg_restrict (p) (x) : (d.restrict p).Reg x ↔ d.Reg x ∧ p x := Iff.rfl
@[simp] lemma deg_restrict (p) : (d.restrict p).deg = d.deg := rfl
@[simp] lemma reg_interval [Preorder L] [Sub V] (x y : L) (z : Icc x y) :
    (d.interval x y).Reg z ↔ d.Reg z := Iff.rfl
@[simp] lemma deg_interval [Preorder L] [Sub V] (x y : L) (z : Icc x y) :
    (d.interval x y).deg z = d.deg z - d.deg x := rfl

lemma plus_eq_add [Add V] (f : L → V) : d.plus f = d + ofFun f := ext (by simp) (by simp)

instance [AddCommMonoid V] : AddCommMonoid (Deg L V) := { add_zero := fun _ => ext (by simp) (by simp), zero_add := fun _ => ext (by simp) (by simp), add_assoc := fun _ _ _ => ext (by simp [and_assoc]) (by simp [add_assoc]), add_comm := fun _ _ => ext (by simp [and_comm]) (by simp [add_comm]), nsmul := nsmulRec }

@[simp] lemma reg_sum [AddCommMonoid V] {ι : Type*} (s : Finset ι) (D : ι → Deg L V) (x) :
    (∑ i ∈ s, D i).Reg x ↔ ∀ i ∈ s, (D i).Reg x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hn ih => simp [hn, ih]

@[simp] lemma deg_sum [AddCommMonoid V] {ι : Type*} (s : Finset ι) (D : ι → Deg L V) (x) :
    (∑ i ∈ s, D i).deg x = ∑ i ∈ s, (D i).deg x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hn ih => simp [hn, ih]


instance [SMul ℝ V] : SMul ℝ (Deg L V) := ⟨fun a D => D.map (a • ·)⟩

@[simp] lemma reg_smul [SMul ℝ V] (a : ℝ) : (a • d).Reg = d.Reg := rfl
@[simp] lemma deg_smul [SMul ℝ V] (a : ℝ) (x) : (a • d).deg x = a • d.deg x := rfl

instance [AddCommMonoid V] [Module ℝ V] : DistribMulAction ℝ (Deg L V) where
  one_smul _ := ext (by simp) (by simp)
  mul_smul _ _ _ := ext (by simp) (by simp [mul_smul])
  smul_zero _ := ext (by simp) (by simp)
  smul_add _ _ _ := ext (by simp) (by simp [smul_add])

end Basic

namespace Law

variable [Max L] [Min L] [Bot L] {d e : Deg L V}

section
variable [Add V] [Zero V] [LE V]

lemma comap [Max M] [Min M] [Bot M] (h : d.Law) (f : M → L)
    (bot : f ⊥ = ⊥)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y) : (d.comap f).Law where
  bot := by rw [reg_comap, bot]; exact h.bot
  deg_bot := by rw [deg_comap, bot]; exact h.deg_bot
  sup hx hy := by rw [reg_comap, sup]; exact h.sup hx hy
  inf hx hy := by rw [reg_comap, inf]; exact h.inf hx hy
  supermod hx hy := by simpa only [deg_comap, inf, sup] using h.supermod hx hy

end

section
variable [AddCommMonoid V] [Preorder V]

lemma map [AddCommMonoid W] [Preorder W] (h : d.Law) (f : V → W)
    (zero : f 0 = 0) (add : ∀ x y, f (x+y) = f x + f y)
    (mono : Monotone f) : (d.map f).Law where
  bot := h.bot
  deg_bot := by rw [deg_map, h.deg_bot, zero]
  sup := h.sup
  inf := h.inf
  supermod hx hy := by simpa only [deg_map, ← add] using mono (h.supermod hx hy)

lemma smul [Module ℝ V] [PosSMulMono ℝ V] (h : d.Law) {a : ℝ} (ha : 0 ≤ a) :
    (a • d).Law :=
  h.map _ (smul_zero _) (smul_add _) (fun _ _ le => smul_le_smul_of_nonneg_left le ha)

lemma zero : (0 : Deg L V).Law where
  bot := trivial
  deg_bot := rfl
  sup _ _ := trivial
  inf _ _ := trivial
  supermod _ _ := le_rfl

variable [IsOrderedAddMonoid V]

lemma add (h : d.Law) (k : e.Law) : (d + e).Law where
  bot := ⟨h.bot, k.bot⟩
  deg_bot := by simp [h.deg_bot, k.deg_bot]
  sup hx hy := ⟨h.sup hx.1 hy.1, k.sup hx.2 hy.2⟩
  inf hx hy := ⟨h.inf hx.1 hy.1, k.inf hx.2 hy.2⟩
  supermod hx hy := by
    simp only [deg_add]
    rw [add_add_add_comm]
    exact (add_le_add (h.supermod hx.1 hy.1) (k.supermod hx.2 hy.2)).trans_eq
      (add_add_add_comm ..)

lemma sum {ι : Type*} {s : Finset ι} {D : ι → Deg L V} (h : ∀ i ∈ s, (D i).Law) :
    (∑ i ∈ s, D i).Law :=
  Finset.sum_induction D (·.Law) (fun _ _ => add) zero h

end
end Law

variable {d e : Deg L ℝ}

section Usc
variable [TopologicalSpace L]

def Usc (d : Deg L ℝ) : Prop :=
  IsClosed {p : L × ℝ | d.Reg p.1 ∧ p.2 ≤ d.deg p.1}

lemma Good.usc [Lattice L] [OrderBot L] (h : d.Good) : d.Usc := h.closed

lemma Usc.eventually {x : L} {t : ℝ} (h : d.Usc) (hx : d.Reg x → d.deg x < t) :
    ∀ᶠ y in 𝓝 x, d.Reg y → d.deg y < t := by
  have hc : IsClosed {y | d.Reg y ∧ t ≤ d.deg y} :=
    h.preimage (continuous_id.prodMk continuous_const)
  have : x ∈ {y | d.Reg y ∧ t ≤ d.deg y}ᶜ := fun k => (hx k.1).not_ge k.2
  filter_upwards [hc.isOpen_compl.mem_nhds this] with y hy ry
  exact lt_of_not_ge fun le => hy ⟨ry, le⟩

lemma usc_of_eventually
    (h : ∀ x t, (d.Reg x → d.deg x < t) → ∀ᶠ y in 𝓝 x, d.Reg y → d.deg y < t) :
    d.Usc := by
  rw [Usc, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, t⟩ hx
  obtain ⟨s, hxs, hst⟩ : ∃ s : ℝ, (d.Reg x → d.deg x < s) ∧ s < t := by
    by_cases r : d.Reg x
    · obtain ⟨s, hs, hs'⟩ := exists_between (show d.deg x < t from lt_of_not_ge fun l => hx ⟨r,l⟩)
      exact ⟨s, fun _ => hs, hs'⟩
    · exact ⟨t-1, fun k => (r k).elim, by linarith⟩
  filter_upwards [(continuous_fst.tendsto (x,t)).eventually (h x s hxs),
    (continuous_snd.tendsto (x,t)).eventually (lt_mem_nhds hst)] with p hp hp'
  exact fun k => ((hp k.1).trans hp').not_ge k.2

lemma Usc.add (h : d.Usc) (k : e.Usc) : (d+e).Usc := by
  apply usc_of_eventually
  intro x t ht
  obtain ⟨s, hd, he⟩ : ∃ s : ℝ,
      (d.Reg x → d.deg x < s) ∧ (e.Reg x → e.deg x < t - s) := by
    by_cases a : d.Reg x
    · by_cases b : e.Reg x
      · obtain ⟨s, hs, hs'⟩ := exists_between (lt_sub_iff_add_lt.mpr
          (show d.deg x + e.deg x < t from ht ⟨a,b⟩))
        exact ⟨s, fun _ => hs, fun _ => by linarith⟩
      · exact ⟨d.deg x + 1, fun _ => by linarith, fun be => (b be).elim⟩
    · exact ⟨t - e.deg x - 1, fun ad => (a ad).elim, fun _ => by linarith⟩
  filter_upwards [h.eventually hd, k.eventually he] with y hy hy' ry
  rw [deg_add]
  linarith [hy ry.1, hy' ry.2]

lemma usc_ofFun {f : L → ℝ} (hf : Continuous f) : (ofFun f).Usc := by
  simp only [Usc, reg_ofFun, true_and, deg_ofFun]
  exact isClosed_le continuous_snd (hf.comp continuous_fst)

lemma Usc.zero : (0 : Deg L ℝ).Usc := usc_ofFun continuous_const

lemma Usc.sum {ι : Type*} {s : Finset ι} {D : ι → Deg L ℝ}
    (h : ∀ i ∈ s, (D i).Usc) : (∑ i ∈ s, D i).Usc :=
  Finset.sum_induction D (·.Usc) (fun _ _ => Usc.add) Usc.zero h

lemma Usc.comap [TopologicalSpace M] (h : d.Usc) {f : M → L} (hf : Continuous f) :
    (d.comap f).Usc :=
  h.preimage ((hf.comp continuous_fst).prodMk continuous_snd)

lemma Usc.smul (h : d.Usc) {a : ℝ} (ha : 0 < a) : (a • d).Usc := by
  have cf : Continuous (fun p : L × ℝ => (p.1, p.2/a)) := by fun_prop
  unfold Usc
  convert h.preimage cf using 1
  ext p
  change ((a • d).Reg p.1 ∧ p.2 ≤ (a • d).deg p.1) ↔ d.Reg p.1 ∧ p.2 / a ≤ d.deg p.1
  rw [reg_smul, deg_smul, smul_eq_mul, div_le_iff₀' ha]

end Usc

namespace Good
variable [Lattice L] [OrderBot L] [TopologicalSpace L]

lemma add (h : d.Good) (k : e.Good) : (d+e).Good where
  toLaw := h.toLaw.add k.toLaw
  closed := h.usc.add k.usc
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    obtain ⟨b,hb⟩ := k.bdd
    exact ⟨c+b, fun _ hx => add_le_add (hc hx.1) (hb hx.2)⟩
  host := by
    obtain ⟨u,hu⟩ := h.host
    exact ⟨u, fun _ hx => hu hx.1⟩

lemma zero [OrderTop L] : (0 : Deg L ℝ).Good where
  toLaw := Law.zero
  closed := Usc.zero
  bdd := ⟨0, fun _ _ => le_rfl⟩

lemma sum [OrderTop L] {ι : Type*} {s : Finset ι} {D : ι → Deg L ℝ}
    (h : ∀ i ∈ s, (D i).Good) : (∑ i ∈ s, D i).Good :=
  Finset.sum_induction D (·.Good) (fun _ _ => add) zero h

lemma smul (h : d.Good) {a : ℝ} (ha : 0 < a) : (a • d).Good where
  toLaw := h.toLaw.smul ha.le
  closed := h.usc.smul ha
  host := h.host
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    exact ⟨a*c, fun _ hx => mul_le_mul_of_nonneg_left (hc hx) ha.le⟩

lemma comap [Lattice M] [OrderBot M] [OrderTop M] [TopologicalSpace M]
    (h : d.Good) (f : M → L) (bot : f ⊥ = ⊥)
    (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (cont : Continuous f) :
    (d.comap f).Good where
  toLaw := h.toLaw.comap f bot sup inf
  closed := h.usc.comap cont
  bdd := by
    obtain ⟨c,hc⟩ := h.bdd
    exact ⟨c, fun _ hx => hc hx⟩

end Good

section
variable [Lattice L] [OrderBot L] [TopologicalSpace L] {u : L}

lemma Good.full [OrderTop L] (h : d.Good) (ht : d.Reg ⊤) : d.Full where
  toGood := h
  top := ht

end

end Conjectures.Bsd.SeedC03.Deg
end
