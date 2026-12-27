import Conjectures.Bsd.W28P709RoomTask.RoomLift.Probes

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
   RADCOM ALE and C09, supporting slopes, loss estimates and tangent bounds. -/

noncomputable section
open Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.LowerWaveFV1 (Packet Wave)
open scoped Quaternion

open Conjectures.Bsd.SeedC03 (HMat QMat QCol)
open Filter
open scoped Topology Quaternion Classical

namespace Conjectures.Bsd.SpineP677.C09

variable {α β : Type*}

def ALE (l : Filter α) (f g : α → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, f x ≤ g x + ε

namespace ALE

variable {l : Filter α} {m : Filter β} {f g h k : α → ℝ} {a b : ℝ}

theorem of_eventually (h : ∀ᶠ x in l, f x ≤ g x) : ALE l f g :=
  fun _ hε => h.mono fun _ hx => hx.trans (le_add_of_nonneg_right hε.le)

theorem of_forall (h : ∀ x, f x ≤ g x) : ALE l f g :=
  of_eventually (.of_forall h)

theorem refl (f : α → ℝ) : ALE l f f := of_forall fun _ => le_rfl

theorem rfl : ALE l f f := refl _

theorem trans (hfg : ALE l f g) (hgh : ALE l g h) : ALE l f h := by
  intro ε hε
  filter_upwards [hfg _ (half_pos hε), hgh _ (half_pos hε)] with x hx hx'
  exact hx.trans (by grw [hx', add_assoc, add_halves])

instance : Trans (ALE l) (ALE l) (ALE l) := ⟨trans⟩
instance : Trans (ALE l) (EventuallyLE l) (ALE l) :=
  ⟨fun h k => h.trans (of_eventually k)⟩
instance : Trans (EventuallyLE l) (ALE l) (ALE l) :=
  ⟨fun h k => (of_eventually h).trans k⟩
instance : Trans (EventuallyEq l) (ALE l) (ALE l) :=
  ⟨fun h k => (of_eventually h.le).trans k⟩
instance : Trans (ALE l) (EventuallyEq l) (ALE l) :=
  ⟨fun h k => h.trans (of_eventually k.le)⟩

theorem const (hab : a ≤ b) : ALE l (fun _ => a) (fun _ => b) :=
  of_forall fun _ => hab

theorem le_const [l.NeBot] (hab : ALE l (fun _ => a) (fun _ => b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => (hab ε hε).exists.choose_spec

theorem filter_mono (hfg : ALE l f g) {l' : Filter α} (h : l' ≤ l) : ALE l' f g :=
  fun ε hε => h (hfg ε hε)

theorem comp_tendsto (hfg : ALE l f g) {v : β → α} (hv : Tendsto v m l) :
    ALE m (fun x => f (v x)) (fun x => g (v x)) :=
  fun ε hε => hv.eventually (hfg ε hε)

theorem of_eps (h : ∀ ε : ℝ, 0 < ε → ALE l f (fun x => g x + ε)) : ALE l f g := by
  intro ε hε
  simpa [add_assoc] using h _ (half_pos hε) _ (half_pos hε)

/-- Useful with any pointwise linear combination:
comparison of differences suffices to transfer an asymptotic inequality. -/
theorem mono_sub (hfg : ALE l f g)
    (hle : ∀ᶠ x in l, h x - k x ≤ f x - g x) : ALE l h k :=
  fun ε hε => (hle.and (hfg ε hε)).mono fun _ hx =>
    sub_le_iff_le_add'.mp (hx.1.trans (sub_le_iff_le_add'.mpr hx.2))

theorem mono_sub' (hfg : ALE l f g)
    (hle : ∀ x, h x - k x ≤ f x - g x) : ALE l h k :=
  hfg.mono_sub (.of_forall hle)

theorem congr (hfg : ALE l f g) (hf : f =ᶠ[l] h) (hg : g =ᶠ[l] k) : ALE l h k :=
  calc h =ᶠ[l] f := hf.symm
    ALE l _ g := hfg
    _ =ᶠ[l] k := hg

theorem neg (hfg : ALE l f g) : ALE l (fun x => -g x) (fun x => -f x) :=
  hfg.mono_sub' fun _ => le_of_eq (neg_sub_neg _ _)

theorem add (hfg : ALE l f g) (hhk : ALE l h k) :
    ALE l (fun x => f x + h x) (fun x => g x + k x) := by
  intro ε hε
  filter_upwards [hfg _ (half_pos hε), hhk _ (half_pos hε)] with x hx hx'
  grw [hx, hx', add_add_add_comm, add_halves]

theorem sub (hfg : ALE l f g) (hhk : ALE l h k) :
    ALE l (fun x => f x - k x) (fun x => g x - h x) := hfg.add hhk.neg

theorem sum {s : Finset β} {F G : β → α → ℝ} (h : ∀ i ∈ s, ALE l (F i) (G i)) :
    ALE l (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, G i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem max (hfg : ALE l f g) (hhk : ALE l h k) :
    ALE l (fun x => max (f x) (h x)) (fun x => max (g x) (k x)) :=
  fun ε hε => ((hfg ε hε).and (hhk ε hε)).mono fun _ hx => by
    rw [← max_add_add_right]
    exact max_le_max hx.1 hx.2

theorem min (hfg : ALE l f g) (hhk : ALE l h k) :
    ALE l (fun x => min (f x) (h x)) (fun x => min (g x) (k x)) :=
  fun ε hε => ((hfg ε hε).and (hhk ε hε)).mono fun _ hx => by
    rw [← min_add_add_right]
    exact min_le_min hx.1 hx.2

theorem mul_of_bdd (hfg : ALE l f g)
    (hn : ∀ᶠ x in l, 0 ≤ h x) (hb : IsBoundedUnder (· ≤ ·) l h) :
    ALE l (fun x => h x * f x) (fun x => h x * g x) := by
  obtain ⟨b, hb⟩ := hb
  change ∀ᶠ x in l, h x ≤ b at hb
  obtain ⟨c, hc⟩ := exists_gt (Max.max b 0)
  obtain ⟨hbc,hc⟩ := max_lt_iff.mp hc
  intro ε hε
  filter_upwards [hfg _ (div_pos hε hc), hn, hb] with x hx hnx hbx
  calc
    _ ≤ h x * (g x + ε/c) := mul_le_mul_of_nonneg_left hx hnx
    _ ≤ h x * g x + c * (ε/c) := by
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hbx.trans hbc.le) (div_pos hε hc).le)
    _ = _ := by rw [mul_div_cancel₀ _ hc.ne']

theorem const_mul (hfg : ALE l f g) (ha : 0 ≤ a) :
    ALE l (fun x => a * f x) (fun x => a * g x) :=
  hfg.mul_of_bdd (.of_forall fun _ => ha) ⟨a, eventually_map.mpr (.of_forall fun _ => le_rfl)⟩

theorem mul_const (hfg : ALE l f g) (ha : 0 ≤ a) :
    ALE l (fun x => f x * a) (fun x => g x * a) := by
  simpa only [mul_comm a] using hfg.const_mul ha

theorem eventually_lt (hfa : ALE l f (fun _ => a)) (hab : a < b) :
    ∀ᶠ x in l, f x < b := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  filter_upwards [hfa _ (sub_pos.mpr hac)] with x hx
  exact hx.trans_lt (by simpa using hcb)

theorem eventually_gt (haf : ALE l (fun _ => a) f) (hba : b < a) :
    ∀ᶠ x in l, b < f x := by
  simpa using haf.neg.eventually_lt (neg_lt_neg hba)

theorem tendsto (haf : ALE l (fun _ => a) f) (hfa : ALE l f (fun _ => a)) :
    Tendsto f l (𝓝 a) :=
  tendsto_order.mpr ⟨fun _ => haf.eventually_gt, fun _ => hfa.eventually_lt⟩

end ALE
end Conjectures.Bsd.SpineP677.C09

section
open Conjectures.Bsd.SpineP677.C09
variable {α : Type*} {l : Filter α} {f : α → ℝ} {a : ℝ}

theorem Filter.Tendsto.ale (hf : Tendsto f l (𝓝 a)) :
    ALE l f (fun _ => a) :=
  fun _ hε => hf.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))

theorem Filter.Tendsto.ge_ale (hf : Tendsto f l (𝓝 a)) :
    ALE l (fun _ => a) f := by
  simpa using hf.neg.ale.neg

end

namespace Conjectures.Bsd.SpineP677.C09
namespace ALE
variable {α β : Type*} {l : Filter α} {m : Filter β} {f g h k : α → ℝ} {a b : ℝ}

theorem of_tendsto (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hab : a ≤ b) :
    ALE l f g :=
  hf.ale.trans ((const hab).trans hg.ge_ale)

theorem le [l.NeBot] (hfg : ALE l f g)
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) : a ≤ b :=
  (hf.ge_ale.trans (hfg.trans hg.ale)).le_const

theorem tendsto_sub (hfg : ALE l f g) (hgf : ALE l g f) :
    Tendsto (fun x => f x - g x) l (𝓝 0) :=
  tendsto (hgf.mono_sub' fun _ => by simp) (hfg.mono_sub' fun _ => by simp)

theorem of_tendsto_sub (h : Tendsto (fun x => f x - g x) l (𝓝 0)) :
    ALE l f g :=
  h.ale.mono_sub' fun _ => by simp

/-- Positive part of discrepancy tends to zero. -/
theorem tendsto_max_zero (hfg : ALE l f g) :
    Tendsto (fun x => Max.max (f x - g x) 0) l (𝓝 0) :=
  tendsto (of_forall fun x => le_max_right ..) fun ε hε =>
    (hfg ε hε).mono fun _ hx => by
      rw [zero_add]
      exact max_le (sub_le_iff_le_add'.mpr hx) hε.le

theorem of_tendsto_max_zero (h : Tendsto (fun x => Max.max (f x - g x) 0) l (𝓝 0)) :
    ALE l f g :=
  h.ale.mono_sub' fun _ => by simp

theorem curry {F G : α × β → ℝ}
    (h : ∀ᶠ x in l, ALE m (fun y => F (x,y)) (fun y => G (x,y))) :
    ALE (l.curry m) F G :=
  fun ε hε => eventually_curry_iff.mpr (h.mono fun _ hx => hx ε hε)

theorem curry_fst (hfg : ALE l f g) :
    ALE (l.curry m) (fun p => f p.1) (fun p => g p.1) :=
  hfg.comp_tendsto (tendsto_fst.mono_left curry_le_prod)

theorem of_curry_fst [m.NeBot] (hfg : ALE (l.curry m) (fun p => f p.1) (fun p => g p.1)) :
    ALE l f g :=
  fun ε hε => (eventually_curry_iff.mp (hfg ε hε)).mono fun _ hx => hx.exists.choose_spec

theorem const_left_limit [m.NeBot] {v : β → ℝ}
    (hv : Tendsto v m (𝓝 a)) (h : ∀ᶠ i in m, ALE l (fun _ => v i) f) :
    ALE l (fun _ => a) f := by
  intro ε hε
  obtain ⟨i, hi, hi'⟩ := (h.and (hv.ge_ale _ (half_pos hε))).exists
  filter_upwards [hi _ (half_pos hε)] with x hx
  exact hi'.trans (by grw [hx, add_assoc, add_halves])

theorem const_right_limit [m.NeBot] {v : β → ℝ}
    (hv : Tendsto v m (𝓝 a)) (h : ∀ᶠ i in m, ALE l f (fun _ => v i)) :
    ALE l f (fun _ => a) := by
  simpa using (const_left_limit hv.neg (h.mono fun _ hi => hi.neg)).neg

theorem exists_ge_tendsto (hfa : ALE l f (fun _ => a)) :
    ∃ g, Tendsto g l (𝓝 a) ∧ ∀ x, f x ≤ g x :=
  ⟨fun x => Max.max (f x) a, tendsto
    (of_forall fun _ => le_max_right _ _)
    (by simpa using hfa.max (.refl (fun _ => a))),
    fun _ => le_max_left _ _⟩

theorem exists_le_tendsto (haf : ALE l (fun _ => a) f) :
    ∃ g, Tendsto g l (𝓝 a) ∧ ∀ x, g x ≤ f x :=
  ⟨fun x => Min.min (f x) a, tendsto
    (by simpa using haf.min (.refl (fun _ => a)))
    (of_forall fun _ => min_le_right _ _), fun _ => min_le_left _ _⟩

theorem map_upper (hfa : ALE l f (fun _ => a)) {v : ℝ → ℝ}
    (hc : ContinuousAt v a) (hv : Monotone v) :
    ALE l (fun x => v (f x)) (fun _ => v a) := by
  obtain ⟨u, hu, hlu⟩ := hfa.exists_ge_tendsto
  exact (of_forall fun x => hv (hlu x)).trans (hc.tendsto.comp hu).ale

theorem map_lower (haf : ALE l (fun _ => a) f) {v : ℝ → ℝ}
    (hc : ContinuousAt v a) (hv : Monotone v) :
    ALE l (fun _ => v a) (fun x => v (f x)) := by
  obtain ⟨u, hu, hlu⟩ := haf.exists_le_tendsto
  exact (hc.tendsto.comp hu).ge_ale.trans (of_forall fun x => hv (hlu x))

end ALE
end Conjectures.Bsd.SpineP677.C09


namespace Conjectures.Bsd.SpineP677.C09

section
variable {ι : Type} [Fintype ι]

def entryLin : HMat ι →ₗ[ℝ] PiLp 2 (fun _ : ι => PiLp 2 (fun _ : ι => ℍ)) where
  toFun A := WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => A i j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entryLin_injective : Function.Injective (entryLin (ι := ι)) := by
  intro D E h
  exact HMat.ext_apply fun i j => congrArg (fun F => F i j) h

theorem entryLin_inducing : Topology.IsInducing (entryLin (ι := ι)) := by
  have h : Topology.IsInducing (fun A : HMat ι => fun i j => A i j) := ⟨rfl⟩
  let e := Homeomorph.piCongrRight
    (fun _ : ι => (PiLp.homeomorph 2 (fun _ : ι => ℍ)).symm)
  let g := (PiLp.homeomorph 2 (fun _ : ι => PiLp 2 (fun _ : ι => ℍ))).symm
  exact g.isInducing.comp (e.isInducing.comp h)

instance matNorm : NormedAddCommGroup (HMat ι) := by
  let X : NormedAddCommGroup (HMat ι) :=
    NormedAddCommGroup.induced _ _ entryLin entryLin_injective
  exact { X.replaceTopology entryLin_inducing.eq_induced with
          norm := X.norm
          dist_eq := X.dist_eq }

instance matSpace : NormedSpace ℝ (HMat ι) where
  norm_smul_le t D := norm_smul_le t (entryLin D)

instance matInner : InnerProductSpace ℝ (HMat ι) :=
  { add_left x y z := by rw [map_add, inner_add_left]
    inner x y := inner ℝ (entryLin x) (entryLin y)
    smul_left x y r := by rw [map_smul, inner_smul_left]
    norm_sq_eq_re_inner x := norm_sq_eq_re_inner (entryLin x)
    conj_inner_symm x y := inner_conj_symm (entryLin x) (entryLin y) }

instance matFinite : FiniteDimensional ℝ (HMat ι) :=
  FiniteDimensional.of_injective entryLin entryLin_injective

end

end Conjectures.Bsd.SpineP677.C09

/- C09/Center/Peak -/
namespace Conjectures.Bsd.SpineP677.C09
open Metric Set
open scoped RealInnerProductSpace

section

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tangent data for testing small increments. States `S`, coefficient
`d`, error `e`, volume `v`. -/
structure UpperTest (d : S → E) (e v : S → ℝ) where
  x : ℕ → S
  step : ℕ → ℝ
  step_pos : ∀ n, 0 < step n
  step_lim : Tendsto step atTop (𝓝 0)
  point : E
  err : ℝ
  coeff_lim : Tendsto (fun n => d (x n)) atTop (𝓝 point)
  err_lim : Tendsto (fun n => e (x n)) atTop (𝓝 err)
  lin : E →L[ℝ] ℝ
  N : ℝ
  nonneg : 0 ≤ N
  tangent (u : E) (c : ℝ) (y : ℕ → S)
      (hd : ∀ n, d (y n) = d (x n) + step n • u)
      (he : ∀ n, e (y n) = e (x n) + step n * c) :
    ALE atTop (fun n => (v (y n) - v (x n)) / step n) (fun _ => lin u + N * c)

end

private theorem penalize {X : Type*} [TopologicalSpace X] {K U : Set X}
    {f p : X → ℝ} (hK : IsCompact K) (hU : IsOpen U) (hf : Continuous f)
    (hp : Continuous p) (hn : ∀ x ∈ K, 0 ≤ p x)
    {x₀ : X} (hx : x₀ ∈ K) (hz : p x₀ = 0)
    (h : ∀ x ∈ K, p x = 0 → f x₀ ≤ f x → x ∈ U) :
    ∃ N : ℝ, 0 ≤ N ∧ ∃ x ∈ K, x ∈ U ∧ IsMaxOn (fun x => f x - N * p x) K x := by
  let L := K \ U ∩ {x | f x₀ ≤ f x}
  have hL : IsCompact L := (hK.diff hU).inter_right (isClosed_le continuous_const hf)
  have hpos (x) (hx : x ∈ L) : 0 < p x :=
    (hn x hx.1.1).lt_of_ne' (fun he => hx.1.2 (h x hx.1.1 he hx.2))
  obtain ⟨B,hB⟩ := hL.bddAbove_image
    ((hf.sub (continuous_const (y := f x₀))).continuousOn.div hp.continuousOn fun x hx => (hpos x hx).ne')
  obtain ⟨N,hN⟩ := exists_gt (max B 0)
  obtain ⟨hBN,hN⟩ := max_lt_iff.mp hN
  obtain ⟨x,hxK,hmax⟩ := hK.exists_isMaxOn ⟨_,hx⟩ ((hf.sub (hp.const_mul N)).continuousOn)
  refine ⟨N, hN.le, x, hxK, ?_, hmax⟩
  by_contra hxU
  have hi : f x₀ ≤ f x - N * p x := by simpa [hz] using hmax hx
  have hxL : x ∈ L := ⟨⟨hxK,hxU⟩,
    hi.trans (sub_le_self _ (mul_nonneg hN.le (hn x hxK)))⟩
  have : (f x - f x₀) / p x ≤ B := hB ⟨x, hxL,rfl⟩
  exact ((div_lt_iff₀ (hpos x hxL)).mp (this.trans_lt hBN)).not_ge
    (le_sub_comm.mp hi)

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : S → E} {e v : S → ℝ} {O D H : E} {r h c : ℝ}

private def snap (d : S → E) (e v : S → ℝ) (x : S) :=
  (d x, e x, v x)

private def states (d : S → E) (e v : S → ℝ) (O : E) (r : ℝ) :=
  closure (snap d e v '' {x | dist (d x) O < r ∧ e x < r})

private noncomputable def score (D H : E) (c N : ℝ) (t : ℝ) (p : E × ℝ × ℝ) :=
  p.2.2 - t * c - N * (p.2.1 + ‖p.1 - (D + t • H)‖ ^ 2)

private structure IsPeak (K : Set (E × ℝ × ℝ)) (O D H : E) (r h c N t : ℝ)
    (p : E × ℝ × ℝ) : Prop where
  nonneg : 0 ≤ N
  mem : p ∈ K
  seg : t ∈ Ico 0 h
  point : dist p.1 O < r
  err : p.2.1 < r
  upper {t' q} : t' ∈ Icc 0 h → q ∈ K → score D H c N t' q ≤ score D H c N t p


set_option maxHeartbeats 900000 in
private theorem find_peak {K : Set (E × ℝ × ℝ)} (hh : 0 ≤ h)
    (hK : IsCompact K) (he : ∀ p ∈ K, 0 ≤ p.2.1)
    (hseg : ∀ t ∈ Icc 0 h, dist (D + t • H) O < r)
    {b : ℝ} (hb : (D,0,b) ∈ K)
    (hdrop : ∀ z : ℝ, (D + h • H, 0, z) ∈ K → z - h*c < b) :
    ∃ N t p, IsPeak K O D H r h c N t p := by
  let U : Set (ℝ × E × ℝ × ℝ) :=
    {x | x.1 < h ∧ dist x.2.1 O < r ∧ x.2.2.1 < r}
  have hU : IsOpen U :=
    (isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_snd.fst.dist continuous_const) continuous_const).inter
      (isOpen_lt continuous_snd.snd.fst continuous_const))
  let f (x : ℝ × E × ℝ × ℝ) := x.2.2.2 - x.1 * c
  let p (x : ℝ × E × ℝ × ℝ) := x.2.2.1 + ‖x.2.1 - (D + x.1 • H)‖ ^ 2
  have hx : ((0:ℝ), D, (0:ℝ), b) ∈ Icc 0 h ×ˢ K := ⟨left_mem_Icc.mpr hh,hb⟩
  obtain ⟨N,hN,⟨t,q⟩,htq,hu,hm⟩ := penalize (isCompact_Icc.prod hK) hU
    (f := f) (p := p) (by unfold f; fun_prop) (by unfold p; fun_prop)
    (fun x hx => add_nonneg (he _ hx.2) (sq_nonneg _)) hx (by simp [p]) (by
      rintro ⟨t,d,e,z⟩ ⟨ht,hk⟩ hp hf
      obtain ⟨he',hd⟩ :=
        (add_eq_zero_iff_of_nonneg (he _ hk) (sq_nonneg _)).mp hp
      change e = 0 at he'
      subst e
      have hd' : d = D + t • H := by simpa [sub_eq_zero] using hd
      subst d
      refine ⟨lt_of_le_of_ne ht.2 ?_, hseg t ht, dist_nonneg.trans_lt (hseg t ht)⟩
      change t ≠ h
      rintro rfl
      exact (hdrop z hk).not_ge (by simpa [f] using hf))
  exact ⟨N,t,q,hN,htq.2,⟨htq.1.1,hu.1⟩,hu.2.1,hu.2.2,
    fun {s y} hs hy => hm (show (s,y) ∈ _ from ⟨hs,hy⟩)⟩

variable {N t : ℝ} {p : E × ℝ × ℝ}

private theorem IsPeak.lin_le {K : Set (E × ℝ × ℝ)} (pk : IsPeak K O D H r h c N t p) :
    2 * N * ⟪p.1 - (D + t • H), H⟫ ≤ c := by
  let l := 𝓝[>] (0 : ℝ)
  have clim : Tendsto (fun s => c + N * ‖H‖ ^ 2 * s) l (𝓝 c) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (tendsto_const_nhds (x := c) |>.add
        ((show Tendsto (fun x => x) (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_mul (N * ‖H‖ ^ 2))))
  apply ge_of_tendsto clim
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr pk.seg.2)] with s hs
  have hi := pk.upper (show t + s ∈ Icc 0 h from
    ⟨add_nonneg pk.seg.1 hs.1.le, le_sub_iff_add_le'.mp hs.2⟩) pk.mem
  unfold score at hi
  rw [add_smul, ← add_assoc, ← sub_sub, norm_sub_sq_real, norm_smul,
    Real.norm_of_nonneg hs.1.le, real_inner_smul_right] at hi
  apply le_of_mul_le_mul_left _ hs.1
  linear_combination hi

private theorem approx {X : Type*} [MetricSpace X] {A : Set S} {F : S → X}
    {z : X} (hz : z ∈ closure (F '' A)) {g : X → ℝ} (hg : Continuous g)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hlim : Tendsto s atTop (𝓝 0)) :
    ∃ x : ℕ → S, Tendsto (fun n => F (x n)) atTop (𝓝 z) ∧
      ∀ n, g z ≤ g (F (x n)) + s n ^ 2 := by
  have ex (n) : ∃ x, dist (F x) z < s n ∧ g z ≤ g (F x) + s n ^ 2 := by
    obtain ⟨p,⟨x,hx,rfl⟩,hb,hg⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually
      ((eventually_mem_set.mpr (ball_mem_nhds z (hs n))).and
        ((hg.tendsto z).eventually (le_mem_nhds
          (sub_lt_self (g z) (pow_pos (hs n) 2)))))).exists
    exact ⟨x, hb, sub_le_iff_le_add.mp hg⟩
  choose x hb hg using ex
  exact ⟨x, Metric.tendsto_nhds.mpr (fun _ hε =>
    (hlim.eventually (gt_mem_nhds hε)).mono fun n hn => (hb n).trans hn), hg⟩


private theorem IsPeak.test
    (pk : IsPeak (states d e v O r) O D H r h c N t p) :
    ∃ T : UpperTest d e v,
      dist T.point O < r ∧ T.err < r ∧ T.lin H ≤ c := by
  obtain ⟨s,_,hs,hsl⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  obtain ⟨x,hx,hscore⟩ := approx pk.mem
    (show Continuous (score D H c N t) by unfold score; fun_prop) hs hsl
  have hd : Tendsto (fun n => d (x n)) atTop (𝓝 p.1) := by
    exact (continuous_fst.tendsto _).comp hx
  have he : Tendsto (fun n => e (x n)) atTop (𝓝 p.2.1) := by
    exact (continuous_snd.fst.tendsto _).comp hx
  let L := (2*N) • (innerSL ℝ (p.1 - (D + t • H)))
  refine ⟨⟨x,s,hs,hsl,p.1,p.2.1,hd,he,L,N,pk.nonneg,?_⟩, pk.point, pk.err, pk.lin_le⟩
  intro u b y hyd hye
  have hd' : Tendsto (fun n => d (y n)) atTop (𝓝 p.1) := by
    simp_rw [hyd]
    simpa using hd.add (hsl.smul (tendsto_const_nhds (x := u)))
  have he' : Tendsto (fun n => e (y n)) atTop (𝓝 p.2.1) := by
    simp_rw [hye]
    simpa using he.add (hsl.mul_const b)
  have hmem : ∀ᶠ n in atTop, snap d e v (y n) ∈ states d e v O r := by
    filter_upwards [(hd'.dist tendsto_const_nhds).eventually (gt_mem_nhds pk.point),
      he'.eventually (gt_mem_nhds pk.err)] with n h1 h2
    exact subset_closure ⟨y n, ⟨h1,h2⟩,rfl⟩
  have hlim : Tendsto (fun n =>
      2*N*⟪d (x n) - (D + t • H), u⟫ + N*b + (1+N*‖u‖^2)*s n)
      atTop (𝓝 (L u + N*b)) := by
    change Tendsto _ _ (𝓝 (2*N*⟪p.1-(D+t • H),u⟫ + N*b))
    simpa using (((hd.sub_const (D+t • H)).inner (𝕜 := ℝ)
      (tendsto_const_nhds (x := u))).const_mul (2*N) |>.add_const (N*b)).add
        (hsl.const_mul (1+N*‖u‖^2))
  refine (ALE.of_eventually ?_).trans hlim.ale
  filter_upwards [hmem] with n hn
  have hi := (pk.upper (Ico_subset_Icc_self pk.seg) hn).trans (hscore n)
  simp only [score, snap, hyd, hye] at hi
  rw [add_sub_right_comm, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (hs n).le,
    real_inner_smul_right] at hi
  apply (div_le_iff₀ (hs n)).mpr
  linear_combination hi

structure IsCentered (d : S → E) (e v : S → ℝ) (F : E → ℝ) : Prop where
  nonneg (x : S) : 0 ≤ e x
  bounded (O : E) (r : ℝ) :
    ∃ l u, ∀ x, dist (d x) O < r → v x ∈ Icc l u
  exists_seq (D : E) :
    ∃ x : ℕ → S, Tendsto (fun n => d (x n)) atTop (𝓝 D) ∧
      Tendsto (fun n => e (x n)) atTop (𝓝 0)
  limit (D : E) (x : ℕ → S)
      (hd : Tendsto (fun n => d (x n)) atTop (𝓝 D))
      (he : Tendsto (fun n => e (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => v (x n)) atTop (𝓝 (F D))

variable [ProperSpace E] {F : E → ℝ}

private theorem IsCentered.segment (hF : IsCentered d e v F)
    (hT : ∀ T : UpperTest d e v, dist T.point O < r → T.err < r → c < T.lin H)
    (hh : 0 ≤ h) (hseg : ∀ t ∈ Icc 0 h, dist (D + t • H) O < r) :
    h*c ≤ F (D + h • H) - F D := by
  obtain ⟨l,u,hb⟩ := hF.bounded O r
  let K := states d e v O r
  have hbox : IsCompact (closedBall O r ×ˢ Icc (0:ℝ) r ×ˢ Icc l u) :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : K ⊆ closedBall O r ×ˢ Icc (0:ℝ) r ×ˢ Icc l u := by
    refine closure_minimal ?_ hbox.isClosed
    rintro _ ⟨x,⟨hx,he⟩,rfl⟩
    exact ⟨hx.le, ⟨hF.nonneg x,he.le⟩, hb x hx⟩
  have hk : IsCompact K := hbox.of_isClosed_subset isClosed_closure hsub
  have start : (D,0,F D) ∈ K := by
    obtain ⟨x,hd,he⟩ := hF.exists_seq D
    have hd0 : dist D O < r := by simpa using hseg 0 ⟨le_rfl,hh⟩
    refine hk.isClosed.mem_of_tendsto
      (hd.prodMk_nhds (he.prodMk_nhds (hF.limit D x hd he))) ?_
    filter_upwards [(hd.dist tendsto_const_nhds).eventually (gt_mem_nhds hd0),
      he.eventually (gt_mem_nhds (dist_nonneg.trans_lt hd0))] with n hn hn'
    exact subset_closure ⟨x n,⟨hn,hn'⟩,rfl⟩
  by_contra! hdrop
  obtain ⟨N,t,p,hpk⟩ := find_peak hh hk (fun _ hp => (hsub hp).2.1.1) hseg start (c := c) (by
    intro z hz
    obtain ⟨y,hy,hlim⟩ := mem_closure_iff_seq_limit.mp hz
    choose x _ hx using hy
    replace hlim : Tendsto (fun n => snap d e v (x n)) atTop (𝓝 _) :=
      hlim.congr (fun n => (hx n).symm)
    have heq : z = F (D + h • H) := tendsto_nhds_unique
      ((continuous_snd.snd.tendsto _).comp hlim)
      (hF.limit _ x ((continuous_fst.tendsto _).comp hlim)
        ((continuous_snd.fst.tendsto _).comp hlim))
    rw [heq]
    exact sub_lt_comm.mp hdrop)
  obtain ⟨T,hpt,he,hlin⟩ := hpk.test
  exact (hT T hpt he).not_ge hlin

/-- Peak inequality. To control short secants along `H` from below, it
suffices to bound **all local tangent tests** on `H` from below. Note the
punctured neighbourhood includes both signs. -/
theorem IsCentered.ale_secant (hF : IsCentered d e v F)
    (hT : ∀ b : ℝ, b < c → ∃ r > 0, ∀ T : UpperTest d e v,
      dist T.point D < r → T.err < r → b < T.lin H) :
    ALE (𝓝[≠] (0:ℝ)) (fun _ => c) (fun t => (F (D + t • H) - F D) / t) := by
  intro ε hε
  obtain ⟨r,hr,hrT⟩ := hT (c-ε) (sub_lt_self _ hε)
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, dist (D + t • H) D < r :=
    ((show Continuous (fun t : ℝ => dist (D + t • H) D) by fun_prop).tendsto 0).eventually
      (gt_mem_nhds (by simpa using hr))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hnear
  have hd {t : ℝ} (ht : t ∈ Ioo (-δ) δ) := hδ' (y := t) (by
    simpa [Real.dist_eq] using abs_lt.mpr ht)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)] with t ht hsmall
  apply sub_le_iff_le_add.mp
  rcases (show t ≠ 0 from ht).lt_or_gt with hneg | hpos
  · have hi := hF.segment (D := D + t • H) hrT (neg_nonneg.mpr hneg.le) (by
      intro s hs
      rw [add_assoc, ← add_smul]
      exact hd ⟨hsmall.1.trans_le (le_add_of_nonneg_right hs.1),
        ((add_le_add (le_refl t) hs.2).trans (add_neg_cancel t).le).trans_lt hδ⟩)
    rw [neg_smul, add_neg_cancel_right, neg_mul] at hi
    rw [le_div_iff_of_neg hneg, mul_comm]
    exact neg_le_neg_iff.mp (by simpa using hi)
  · rw [le_div_iff₀ hpos, mul_comm]
    exact hF.segment hrT hpos.le fun s hs =>
      hd ⟨(neg_lt_zero.mpr hδ).trans_le hs.1, hs.2.trans_lt hsmall.2⟩

end Conjectures.Bsd.SpineP677.C09

/- C09/Center/Moving -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky

open Filter
open scoped Topology

variable {ι α : Type} {G : QGroup} {a : ℕ}
variable (S : Sky G a)

lemma aug_add [Finite ι] (D D' : HMat ι) (x y : QCol ι) (s t : ℝ) :
    hmatAug (D+D') (x+y) (s+t) = hmatAug D x s + hmatAug D' y t := by
  apply HMat.ext_apply
  rintro (i|⟨⟩) (j|⟨⟩) <;> simp [hmatAug, QMat.diag_apply]

lemma aug_add_base [Finite ι] (D D' : HMat ι) (x : QCol ι) (t : ℝ) :
    hmatAug (D+D') x t = hmatAug D' x t + hmatAug D 0 0 := by
  rw [← aug_add, add_zero, add_zero, add_comm D D']

variable [Finite ι] [S.LossLaw]

section
variable (B : Edges ι Packet) {l : Filter α} {r A k} {D : HMat ι}
    (h : Centering a l r A k D) (x : QCol ι)
include h

lemma iterLoss (E : HMat ι) (t : ℝ) :
    Tendsto (fun n => S.loss (B + A n) (wdiag a (k n) + E) x t) l
      (𝓝 (S.loss B (D+E) x t)) := by
  unfold loss
  refine (Tendsto.const_mul _ ?_).sub ?_
  · simpa only [add_comm E] using S.iterCenter B h (tendsto_const_nhds (x := E))
  · have hp : ProbeLines l r 0 (fun _ => 0) 0 := fun _ => ProbeLine.zero
    simpa only [wdiag_vaug, zero_div, ← aug_add_base, ← Edges.aug_add, add_zero] using
      S.iterCenter (B.aug 0) (h.probe hp 0) (tendsto_const_nhds (x := hmatAug E x (t/a)))

/-- Upper estimate for centered losses. -/
lemma center_upper {δ c : ℝ} (hδ : 0 < δ)
    (hc : S.rate B (D + δ • HMat.diag (fun i => ‖x i ()‖)) x < c) :
    ∀ᶠ n in l, S.rate (B + A n) (wdiag a (k n)) x < c := by
  let := Fintype.ofFinite ι
  let E := δ • HMat.diag (fun i => ‖x i ()‖)
  obtain ⟨η,hη,hc'⟩ : ∃ η > 0,
      S.rate B (D+E) x + η * budget (widths a D) < c := by
    obtain ⟨η, hη, h⟩ := exists_between (div_pos (sub_pos.mpr hc) (budget_pos (widths a D)))
    exact ⟨η,hη,lt_sub_iff_add_lt'.mp ((lt_div_iff₀ (budget_pos _)).mp h)⟩
  obtain ⟨t,ht,hb⟩ := S.attainment (∑ i, ‖x i ()‖) hδ hη
  have hv := ((continuous_budget.tendsto _).comp (h.tendsto_widths S.pos)).const_mul η
  filter_upwards [((S.iterLoss B h x E t).add hv).eventually_lt_const
    (lt_of_le_of_lt (add_le_add_left (S.loss_le_rate B (D+E) x ht.le) _) hc')] with n hn
  refine lt_of_le_of_lt (hb _ _ x le_rfl) ?_
  rw [widths_wdiag S.pos]
  exact hn

lemma moving_upper {p : α → ι → Packet}
    (hq : ∀ i, Tendsto (fun n => star (p n i).q) l (𝓝 (x i ())))
    (he : ∀ i, Tendsto (fun n => (p n i).δ) l (𝓝 0))
    {δ c : ℝ} (hδ : 0 < δ)
    (hc : S.rate B (D + δ • HMat.diag (fun i => ‖x i ()‖)) x < c) :
    ∀ᶠ n in l, ∀ t, 0 ≤ t → S.probeLoss (B + A n) (k n) (p n) t < c := by
  let := Fintype.ofFinite ι
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  have hb0 := (S.rate_nonneg ..).trans hb.le
  have he' : Tendsto (fun n => S.charge x (p n)) l (𝓝 0) := by
    simpa using S.tendsto_charge_add hq he x 0
  have hv := (continuous_budget.tendsto _).comp (h.tendsto_widths S.pos)
  have hu := ((((hv.mul_const (Real.exp 1)).sqrt).mul he').const_add (√b))
  rw [mul_zero, add_zero] at hu
  filter_upwards [S.center_upper B h x hδ hb,
    hu.eventually_lt_const (Real.sqrt_lt_sqrt hb0 hbc)] with n hn hu'
  intro t ht
  apply lt_of_not_ge; intro hge
  refine (Real.sqrt_le_sqrt hge).not_gt ?_
  refine lt_of_le_of_lt (S.raw_le_loss _ x _ _ ht) ?_
  exact lt_of_le_of_lt (add_le_add_left (Real.sqrt_le_sqrt
    ((S.loss_le_rate _ _ _ ht).trans hn.le)) _) hu'

lemma moving_lower {s p} (hp : ProbeLines l r s p x) {t : α → ℝ} (ht : Tendsto t l atTop)
    {c : ℝ} (hc : c < S.rate B D x) :
    ∀ᶠ n in l, c < S.probeLoss (B + A n) (k n) (p n) (t n) := by
  obtain ⟨u,hu⟩ := ((S.tendsto_loss B D x).eventually_const_lt hc).exists
  filter_upwards [(S.tendsto_probeLoss B h hp u).eventually_const_lt hu,
    ht.eventually (eventually_ge_atTop u)] with n hn hnu
  exact lt_of_lt_of_le hn (S.probeLoss_mono _ _ _ hnu)

end

section

/-- Signed outer-square direction, with target secant lower bound `c`. -/
def Signed (B : Edges ι Packet) (D : HMat ι) (x : QCol ι) (σ c : ℝ) : Prop :=
  (σ = 1 ∧ c = S.rate B D x) ∨
  (σ = -1 ∧ ∃ δ > (0:ℝ), c = -S.rate B (D + δ • HMat.diag (fun i => ‖x i ()‖)) x)

variable {S} {B : Edges ι Packet} {D : HMat ι} {x : QCol ι} {σ c : ℝ}

/-- Conditions on probe loss giving a lower estimate in the specified sign. -/
def FloorAt [Fintype ι] (S : Sky G a) (B : Edges ι Packet) (r : ι → ℕ)
    (D : HMat ι) (x : QCol ι) (σ b α : ℝ) : Prop :=
  ∀ (A : Edges ι Packet) (k : ι → ℝ) (p : ι → Packet) (t : ℝ),
    dist (A.coeff a k) D < α → A.err r < α →
    (∀ i, star (p i).q = x i ()) → (∀ i, (p i).δ < α) → (∀ i, (p i).comass < α) →
    α⁻¹ < t → b ≤ σ * S.probeLoss (B + A) k p t

lemma Signed.floorAt [Fintype ι] (h : S.Signed B D x σ c) (r : ι → ℕ) {b : ℝ} (hb : b < c) :
    ∃ α > 0, S.FloorAt B r D x σ b α := by
  by_contra! hf
  unfold FloorAt at hf
  push Not at hf
  let ε (n : ℕ) := 1/(n+1:ℝ)
  have hp n : 0 < ε n := by unfold ε; positivity
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose A k p t hd ha hq hδ hm ht hb' using fun n => hf _ (hp n)
  have hc : Centering a atTop r A k D :=
    ⟨squeeze_zero (fun _ => Edges.err_nonneg ..) (fun n => (ha n).le) he,
      (tendsto_entries (f := fun n => (A n).coeff a (k n))).mp
        (tendsto_iff_dist_tendsto_zero.mpr
          (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) he))⟩
  obtain ⟨s,hs⟩ := exists_higher_rank r
  have hl : ProbeLines atTop r s p x := by
    intro i
    exact ⟨by simp [hq],
      squeeze_zero (fun _ => Packet.δ_nonneg _) (fun n => (hδ n i).le) he,
      fun _ => squeeze_zero (fun _ => Packet.comass_nonneg _) (fun n => (hm n i).le) he,
      fun h' => ((hs i).not_ge h').elim⟩
  have ht' : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => (ht n).le)
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨he,.of_forall hp⟩))
  rcases h with ⟨rfl,rfl⟩|⟨rfl,δ,hδ,rfl⟩
  · obtain ⟨n,hn⟩ := (S.moving_lower B hc x hl ht' hb).exists
    exact (hb' n).not_ge (by simpa using hn.le)
  · obtain ⟨n,hn⟩ := (S.moving_upper B hc x (fun i => (hl i).entry)
      (fun i => (hl i).error) hδ (c := -b) (by linarith only [hb])).exists
    exact (hb' n).not_ge (by
      rw [neg_one_mul]
      linarith only [hn _ ((inv_pos.mpr (hp n)).trans (ht n)).le])

end
end Conjectures.Bsd.SpineP677.C09.Raw.Sky

/- C09/Center/Tangent -/
namespace Conjectures.Bsd.SpineP677.C09.Raw.Sky

open Filter MeasureTheory
open scoped Topology

variable {G : QGroup} {a : ℕ} {ι : Type} [Fintype ι]

structure Tangent (S : Sky G a) (B : Edges ι Packet) (r : ι → ℕ)
  extends UpperTest
    (fun x : Edges ι Packet × (ι → ℝ) => x.1.coeff a x.2) (fun x => x.1.err r)
    (fun x => S.v (B + x.1) x.2) where

lemma centered (S : Sky G a) [S.BaseLaw] (B : Edges ι Packet)
    {r : ι → ℕ} (hr : r.Injective) :
    IsCentered
      (fun x : Edges ι Packet × (ι → ℝ) => x.1.coeff a x.2) (fun x => x.1.err r)
      (fun x => S.v (B + x.1) x.2) (S.center B) where
  nonneg _ := Edges.err_nonneg ..
  bounded D s := by
    obtain ⟨u,hu⟩ := ((isCompact_closedBall D s).image
      (continuous_budget.comp (continuous_widths a))).bddAbove
    refine ⟨0, u, fun x hx => ⟨S.v_nonneg .., (S.v_budget ..).trans ?_⟩⟩
    exact hu ⟨_,hx.le,by simp [Edges.widths_coeff _ S.pos]⟩
  exists_seq D := by
    have h := Edges.centering_recover S.pos hr D
    exact ⟨fun n => (Edges.recover r D n, widths a D),h.coeff_lim,h.err⟩
  limit D x hd he := S.isCenter B D (r := r) (A := fun n => (x n).1) ⟨he,tendsto_entries.mp hd⟩

namespace Tangent

variable {S : Sky G a} {B : Edges ι Packet} {r : ι → ℕ} (T : Tangent S B r)

section

def k (n : ℕ) := (T.x n).2

def bg (n : ℕ) := B + (T.x n).1

def vol (n : ℕ) := S.v (T.bg n) (T.k n)

def loge (n : ℕ) := Real.log (T.step n)

def weight (n : ℕ) := Real.exp (∑ _ : ι, T.loge n)

/-- Base background in large units. -/
def big (n : ℕ) := (T.bg n).rescale (fun _ => -T.loge n)

def actual (b : ι → ℝ) (n : ℕ) :=
  (T.step n)⁻¹ • T.k n + b + (T.big n).fee

def baseV (C : Edges ι Packet) (v : ι → ℝ) (n : ℕ) :=
  S.v (T.bg n + C.rescale (fun _ => T.loge n)) (T.k n + T.step n • v)

def slope (C : Edges ι Packet) (v : ι → ℝ) (n : ℕ) :=
  (T.baseV C v n - T.vol n) / T.step n

def bound (C : Edges ι Packet) (v : ι → ℝ) :=
  T.lin (C.coeff a v) + T.N * C.err r

def probeV (W : ℝ) (b : ι → ℝ) (p : ι → Profile G) (n : ℕ) :=
  S.raw (((T.big n).profile G).aug p) (vaug (T.actual b n) W)

def phi (W : ℝ) (b : ι → ℝ) (p : ι → Profile G) (n : ℕ) :=
  ((W - ∑ i, (p i).mass) * T.vol n - T.weight n * T.probeV W b p n) / T.step n

lemma exp_loge (n : ℕ) : Real.exp (T.loge n) = T.step n :=
  Real.exp_log (T.step_pos n)

lemma recover_big (n : ℕ) : (T.big n).rescale (fun _ => T.loge n) = T.bg n := by
  unfold big
  rw [Edges.rescale_rescale]
  convert Edges.rescale_zero' _ using 2
  ext; simp

lemma slope_le (C : Edges ι Packet) (v : ι → ℝ) :
    ALE atTop (T.slope C v) (fun _ => T.bound C v) := by
  let A n := C.rescale (fun _ => T.loge n)
  have half n : (T.loge n + T.loge n)/2 = T.loge n := by ring
  have hd n : (A n).coeff a (T.step n • v) = T.step n • C.coeff a v := by
    apply HMat.ext_apply; intro i j
    simp [Edges.coeff_apply,A,half,T.exp_loge,smul_add]
  have he n : (A n).err r = T.step n * C.err r := by
    simp [Edges.err_eq,A,Finset.mul_sum,half,T.exp_loge,mul_add]
  let y n := ((T.x n).1 + A n, (T.x n).2 + T.step n • v)
  unfold bound slope baseV vol k bg
  simpa only [y, A, add_assoc] using T.tangent (C.coeff a v) (C.err r) y
    (fun n => by simp [y,Edges.coeff_add,hd]) (fun n => by simp [y,he])

end

/-! ### Dominated convergence for an upper estimate -/

lemma ale_integral {μ : Measure ℝ} [IsFiniteMeasure μ] (hi : Integrable id μ)
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (h : ∀ x, ALE atTop (fun n => f n x) (fun _ => g x))
    {c : ℝ} (hb : ∀ᶠ n in atTop, ∀ x, f n x - f n 0 ≤ |x| * c) :
    ALE atTop (fun n => ∫ x, f n x ∂μ) (fun _ => ∫ x, g x ∂μ) := by
  let F n x := max (f n x - g x) 0
  have hF n : Integrable (F n) μ := ((hf n).sub hg).sup (integrable_const _)
  have ht : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => max (|x| * c + (g 0 + 1) - g x) 0)
    · exact .of_forall fun n => (hF n).aestronglyMeasurable
    · filter_upwards [hb,h 0 1 one_pos] with n hn hn'
      refine .of_forall fun x => ?_
      unfold F
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le_max (by linarith [hn x]) le_rfl
    · exact (((hi.abs.mul_const c).add (integrable_const _)).sub hg).sup (integrable_const _)
    · exact .of_forall fun x => (h x).tendsto_max_zero
  rw [integral_zero] at ht
  refine ht.ale.mono_sub' fun n => ?_
  rw [sub_zero, ← integral_sub (hf _) hg]
  exact integral_mono ((hf n).sub hg) (hF n) (fun x => le_max_left ..)

variable [S.BaseLaw]

lemma k_lim : Tendsto T.k atTop (𝓝 (widths a T.point)) := by
  unfold k
  simpa only [Function.comp_def, Edges.widths_coeff _ S.pos] using
    ((continuous_widths a).tendsto _).comp T.coeff_lim

omit [Fintype ι] in
lemma atOne_mul (i : ι) (s t : ℝ) : atOne i (s*t) = s • atOne i t := by
  funext j; by_cases h : j = i <;> simp [h]

variable (C : Edges ι Packet) (v : ι → ℝ) (i : ι)

lemma slope_abs (n : ℕ) (x : ℝ) :
    |T.slope C (v+atOne i x) n - T.slope C v n| ≤
      |x| * budget (verase (T.k n + T.step n • v) i) := by
  unfold slope baseV
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (T.step_pos n),
    div_le_iff₀ (T.step_pos n), smul_add, ← atOne_mul, ← add_assoc]
  have h := (S.widthFn_v (T.bg n + C.rescale (fun _ => T.loge n))).secant_abs
    (T.k n + T.step n • v) i (T.step n * x) 0
  rw [atOne_zero, add_zero, sub_zero, abs_mul, abs_of_pos (T.step_pos n)] at h
  exact h.trans (le_of_eq (by ring))

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma integrable_slope (hi : Integrable id μ) (n : ℕ) :
    Integrable (fun x => T.slope C (v+atOne i x) n) μ := by
  have hc : Continuous (fun x => T.slope C (v+atOne i x) n) := by
    unfold slope baseV
    refine (((S.continuous_v _).comp ?_).sub continuous_const).div_const _
    exact (continuous_const (y := T.k n)).add ((continuous_const (y := T.step n)).smul ((continuous_const (y := v)).add (continuous_atOne i)))
  refine ((hi.abs.mul_const (budget (verase (T.k n + T.step n • v) i))).add
    (integrable_const |T.slope C v n|)).mono' hc.aestronglyMeasurable
      (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  rw [← sub_add_cancel (T.slope C (v+atOne i x) n) (T.slope C v n)]
  exact (abs_add_le ..).trans
    (add_le_add_left (T.slope_abs C v i n x) _)

def diagFee (i : ι) := T.lin (wdiag a (atOne i 1))

lemma integral_slope (hi : Integrable id μ) :
    ALE atTop (fun n => ∫ x, T.slope C (v+atOne i x) n ∂μ) (fun _ => μ.real Set.univ * T.bound C v + (∫ x, x ∂μ) * T.diagFee i) := by
  rw [show μ.real Set.univ * T.bound C v + (∫ x, x ∂μ) * T.diagFee i =
      ∫ x, T.bound C v + x * T.diagFee i ∂μ from by
    rw [integral_add (integrable_const _) (show Integrable (fun x => x * T.diagFee i) μ
      from hi.mul_const _), integral_mul_const, integral_const, smul_eq_mul]]
  have ht : Tendsto (fun n => budget (verase (T.k n + T.step n • v) i)) atTop
      (𝓝 (budget (verase (widths a T.point + (0:ℝ) • v) i))) :=
    ((continuous_budget.comp (continuous_verase i)).tendsto _).comp
      (T.k_lim.add (T.step_lim.smul tendsto_const_nhds))
  obtain ⟨c,hc⟩ := ht.isBoundedUnder_le
  apply ale_integral hi (T.integrable_slope C v i hi)
    ((integrable_const _).add (hi.mul_const _)) _ (c := c)
  · exact Eventually.mono (eventually_map.mp hc) fun n hn x => by
      rw [atOne_zero, add_zero]
      exact (le_abs_self _).trans ((T.slope_abs C v i n x).trans
        (mul_le_mul_of_nonneg_left hn (abs_nonneg _)))
  · intro x
    have he : atOne i x = x • atOne i 1 := by rw [← atOne_mul, mul_one]
    refine (T.slope_le C _).trans (ALE.const (le_of_eq ?_))
    unfold bound diagFee
    rw [Edges.coeff_shift, he, wdiag_smul, map_add, map_smul, smul_eq_mul]
    dsimp only [Pi.add_apply,id_eq]
    ring

lemma scale_raw (b : ι → ℝ) (n : ℕ) (x : ℝ) :
    T.weight n *
      S.raw ((T.big n).profile G + C.profile G) (T.actual b n + atOne i x)
        = T.step n * T.slope C (b-C.fee + atOne i x) n + T.vol n := by
  unfold slope baseV weight
  rw [mul_div_cancel₀ _ (T.step_pos n).ne', sub_add_cancel, ← Edges.profile_add,
    S.raw_profile, ← S.v_scale, Edges.rescale_add, T.recover_big]
  congr 1
  unfold actual
  rw [Edges.fee_add]
  funext j
  simp only [T.exp_loge,Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have := (T.step_pos n).ne'
  field_simp; ring

lemma layer (hoff : C.erase i = 0) (b : ι → ℝ)
    (p p' : ι → Profile G) (hp : ∀ j, S.regular (p j)) (hp' : S.regular (p' i))
    (hsame : ∀ j, j ≠ i → p' j = p j) (hle : p i ≤ p' i)
    (hrect : ∀ j, j ≠ i → (p j).Rect ((C i j).profile G) (p' i - p i))
    {W : ℝ} (hW : (p' i).mass < W) :
    ALE atTop (fun n => T.phi W b p' n - T.phi W b p n) (fun _ => ((p' i).mass - (p i).mass) * T.bound C (b - C.fee) +
        (S.price W (p' i) - S.price W (p i)) * T.diagFee i) := by
  obtain ⟨hf,hm,hi,hprice⟩ := Basic.layer_law (hp i) hp' hle hW
  rw [← hprice, ← hm]
  refine ALE.trans (ALE.of_forall fun n => ?_) (T.integral_slope C (b-C.fee) i hi)
  have hreg (A : Edges ι Packet) : (A.profile G).All S.regular :=
    fun _ _ => Basic.regular_profile _
  have hproj := Layered.project i _ _ (hreg (T.big n)) (C.profile_lsc G)
    (by rw [← Edges.profile_add]; exact hreg _)
    (by rw [← Edges.profile_erase, hoff, Edges.profile_zero])
    p p' hp hp' hsame hle hrect (T.actual b n) hW
  have hproj' := mul_le_mul_of_nonneg_left hproj
    (show 0 ≤ T.weight n from (Real.exp_pos _).le)
  rw [← integral_const_mul] at hproj'
  simp only [T.scale_raw] at hproj'
  rw [integral_add ((T.integrable_slope C (b-C.fee) i hi n).const_mul _)
    (integrable_const _), integral_const_mul, integral_const, smul_eq_mul, hm] at hproj'
  have he : (∑ j, (p' j).mass) - (∑ j, (p j).mass) = (p' i).mass - (p i).mass := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hj; rw [hsame j hj, sub_self]
    · simp
  rw [← he] at hproj'
  unfold phi probeV
  rw [← sub_div, div_le_iff₀' (T.step_pos n)]
  linarith only [hproj']

end Tangent
end Conjectures.Bsd.SpineP677.C09.Raw.Sky

end
