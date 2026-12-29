import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D008
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- OAI.NumberTheory.EllipticRank.Apex.Prism.Beacon
-- OAI.NumberTheory.RankCircuits.WTag
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Module
open scoped Pointwise
open scoped NumberField TensorProduct
variable {S : Scene} {p : Nat.Primes} {K α ι : Type} [Field K]
namespace W
variable {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
def branchEval (v : FinEmb K p) (j : ℤ) :
    Over K (W p A) →+* A :=
  Over.lift (ghost j)
    ((algebraMap (Cp p) A).comp (v.comp (algebraMap (𝓞 K) K)))
@[simp] lemma branchEval_tmul (v : FinEmb K p) (j : ℤ) (x : W p A) (y : 𝓞 K) :
    branchEval v j (x ⊗ₜ y) =
      ghost j x * algebraMap (Cp p) A (v (y : K)) := by
  simp [branchEval]
def branch (v : FinEmb K p) (j : ℤ) : Ideal (Over K (W p A)) :=
  RingHom.ker (branchEval v j)
lemma mem_branch (v : FinEmb K p) (j : ℤ) (x : Over K (W p A)) :
    x ∈ branch v j ↔ branchEval v j x = 0 := Iff.rfl
end W
namespace Spectrum
namespace Model
variable (M : Model S (Cp p))
def oe (F : Frame S) (U : Set F.M) :
    Over K (W p M.A) →+ Over K (W p M.A) :=
  Over.lmap (M.wact.e F U).toAddMonoidHom
lemma coord_oe (b : Basis ι ℤ (𝓞 K)) (i : ι) (F : Frame S) (U : Set F.M)
    (x : Over K (W p M.A)) :
    Over.coord b i (M.oe F U x) = M.wact.e F U (Over.coord b i x) := by simp [oe]
lemma branchEval_oe (v : FinEmb K p) (F : Frame S) {U : Set F.M}
    (h : IsCell U) (x : Over K (W p M.A)) :
    W.branchEval v 0 (M.oe F U x) = M.act.e F U (W.branchEval v 0 x) := by
  induction x using OAI_S2Pin.TensorProduct.inductionWithZero with
  | tmul x y =>
    simp only [oe, Over.lmap_tmul, LinearMap.toAddMonoidHom_coe, W.branchEval_tmul,
      ghost_e M F h]
    rw [zpow_zero, one_smul,mul_comm (W.ghost 0 x), mul_comm _ (algebraMap _ _ _),
      ← Algebra.smul_def,← Algebra.smul_def,map_smul]
  | _ => simp_all
end Model
namespace World
variable [NumberField K] (w : World S p α)
def overVal : (α → Over K (Ainf p)) →+* Over K (W p w.M.A) :=
  (Over.map w.x.wval.toRingHom).comp (Over.pi _ _ _).symm.toRingHom
lemma coord_overVal (b : Basis ι ℤ (𝓞 K)) (i : ι) (f : α → Over K (Ainf p)) :
    Over.coord b i (w.overVal f) = w.x.wval (fun a => Over.coord b i (f a)) := by
  simp [overVal]
lemma branchEval_overVal (v : FinEmb K p) (j : ℤ) (f : α → Over K (Ainf p)) :
    W.branchEval v j (w.overVal f) = w.x.val (fun a => W.branchEval v j (f a)) := by
  obtain ⟨z,rfl⟩ := (Over.pi _ _ _).surjective f
  simp [overVal,Over.pi_apply]
  induction z using OAI_S2Pin.TensorProduct.inductionWithZero with
  | zero => simp; exact (map_zero _).symm
  | add _ _ hx hy =>
    simp [hx,hy]
    rw [← map_add]
    rfl
  | tmul x y =>
    simp [Model.Symbol.ghost_wval]
    rw [← w.x.val.commutes,← map_mul]
    rfl
def signal : (α → 𝓞 K) →+* Over K (W p w.M.A) :=
  w.overVal.comp (RingHom.pi fun a => (Over.ofR _).comp (Pi.evalRingHom _ a))
lemma coord_signal (b : Basis ι ℤ (𝓞 K)) (i : ι) (f : α → 𝓞 K) :
    Over.coord b i (w.signal f) = w.x.wval (fun a => (b.repr (f a) i : Ainf p)) := by
  simp [signal,coord_overVal]
lemma branchEval_signal (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) :
    W.branchEval v j (w.signal f) = w.x.val (fun a => v (f a)) := by
  simp [signal,branchEval_overVal,Over.ofR_apply]
def Tag (F : Frame S) (U : Set F.M) (v : FinEmb K p) (n : ℕ)
    (f : α → 𝓞 K) : Prop :=
  w.M.oe F U (w.signal f) ∈ (W.branch v 0) ^ n
lemma tag_one (F : Frame S) {U : Set F.M} (h : IsCell U) (v : FinEmb K p) (f : α → 𝓞 K) :
    w.Tag F U v 1 f ↔ w.M.act.e F U (w.x.val (fun a => v (f a))) = 0 := by
  rw [Tag,pow_one (W.branch (A := w.M.A) v 0),W.mem_branch, w.M.branchEval_oe v F h,branchEval_signal]
end World
end Spectrum
end OAI.NumberTheory.RankCircuits
end
end
-- OAI.NumberTheory.RankCircuits.DeskTheory.Attach
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}
namespace Reel
def install (x : Reel C Ω α) (D : ℝ → Shot C α) : Reel C Ω α where
  shot s := x.shot s.rest + Shot.pull x.port (D s.now)
  port := x.port
variable {x y z : Reel C Ω α} {D : ℝ → Shot C α} {s : Clock}
@[simp] lemma install_shot :
    (x.install D).shot s = x.shot s.rest + Shot.pull x.port (D s.now) := rfl
@[simp] lemma install_port : (x.install D).port = x.port := rfl
lemma Ported.install (hx : x.Ported) (D : ℝ → Shot C α) : (x.install D).Ported :=
  fun s hs => (hx ((s.parts_nonneg).mp hs).2).add
lemma Joined.install (j : Joined x y z) {E F : ℝ → Shot C α}
    (h : ∀ a b, 0 ≤ a → 0 ≤ b → (D a).Adv (E b) (F (a+b))) :
    Joined (x.install D) (y.install E) (z.install F) := by
  refine ⟨j.left,j.right,?_⟩
  intro s t hs ht
  rw [parts_nonneg] at hs ht
  simp only [install_shot,now_add,rest_add,j.left,j.right]
  exact (j.adv hs.2 ht.2).add ((h _ _ hs.1 ht.1).pull _)
lemma Scaled.install {r : ℝ} (j : Scaled x y r) {E : ℝ → Shot C α}
    (h : ∀ a, 0 ≤ a → E (r*a) = Shot.scale r (D a)) :
    Scaled (x.install D) (y.install E) r := by
  refine ⟨j.port,?_⟩
  intro s hs
  rw [parts_nonneg] at hs
  rw [install_shot,install_shot,now_smul,rest_smul,j.port,j.eq hs.2,
    h _ hs.1, Shot.pull_scale,map_add]
variable [Finite Ω] [Nonempty Ω]
lemma install_bill (v : Flavor K) (T : Config S K α) :
    ((x.install D).trial T s).bill v =
      (x.trial ((D s.now).cfg + T) s.rest).bill v - (D s.now).q := by
  simp [Shot.bill,add_assoc,sub_add_eq_sub_sub]
lemma Roll.install_pulse (hx : x.Roll)
    (hg : ∀ t, 0 ≤ t → (D t).cfg.Good)
    (hd : ∀ᶠ t in atTop, x.price .cold (D t).cfg = (D t).q) :
    (x.install D).Pulse where
  light := .step fun t => hx.light.map (fun u => u + Shot.pull x.port (D t))
  valid := by
    intro s hs
    rw [parts_nonneg] at hs
    exact (hx.valid hs.2).add ((good_pull _).mpr (hg _ hs.1))
  capture a := by
    refine tendsto_cons (g := fun _ => 0) ?_ tendsto_const_nhds
    apply Eventually.filter_mono slow_le
    have h := (tendsto_atTop_add_const_right atTop (-a.now) tendsto_id).eventually hd
    simp only [id_eq, ← sub_eq_add_neg] at h
    filter_upwards [h,eventually_ge_atTop a.now] with t ht tt
    have m := hx.tendsto_sub .cold (hg _ (sub_nonneg.mpr tt)) a.rest
    rw [ht] at m
    have n := m.sub_const (D (t-a.now)).q
    rw [sub_self] at n
    exact n.congr (fun s => by
      rw [← trial_zero (x := x.install D), install_bill, add_zero,
        now_sub,rest_sub,now_cons,rest_cons])
def tariff (x : Reel C Ω α) (T : Config S K α) : Shot C α :=
  ⟨T,x.price .cold T⟩
def attach (x : Reel C Ω α) (T : Config S K α) : Reel C Ω α :=
  x.install (fun t => Shot.scale t (x.tariff T))
variable {T U : Config S K α}
lemma attach_shot :
    (x.attach T).shot s =
      x.shot s.rest + Shot.pull x.port (Shot.scale s.now (x.tariff T)) := rfl
@[simp] lemma attach_cfg :
    ((x.attach T).shot s).cfg =
      (x.shot s.rest).cfg + pull x.port (scale s.now T) := rfl
@[simp] lemma attach_q :
    ((x.attach T).shot s).q = (x.shot s.rest).q + s.now * x.price .cold T := rfl
@[simp] lemma attach_port : (x.attach T).port = x.port := rfl
lemma Stock.attach (hx : x.Stock) (hT : T.Good) : (x.attach T).Stock where
  toPulse := hx.roll.install_pulse (fun _ ht => hT.scale ht)
    ((eventually_ge_atTop 0).mono fun _ ht => hx.scale hT ht)
  onto := hx.onto
  ported := hx.ported.install _
  joined := hx.joined.install fun _ _ ha hb => Shot.Adv.along _ ha hb
  hom := fun _ hr _ hs =>
    ((hx.hom.scaled hr).install (D := fun t => Shot.scale t (x.tariff T))
      (fun _ ht => (Shot.scale_scale hr ht).symm)).eq hs
lemma attach_bill (v : Flavor K) (T U : Config S K α) (t : ℝ) (s : Clock) :
    ((x.attach T).trial U (cons t s)).bill v =
      (x.trial (scale t T + U) s).bill v - t * x.price .cold T :=
  install_bill ..
namespace Stock
lemma attach_upper (hx : x.Stock) (v : Flavor K) (hT : T.Good) (hU : U.Good)
    {t : ℝ} (ht : 0 ≤ t) :
    (x.attach T).price v U ≤
      x.price v (Config.scale t T + U) - t * x.price .cold T := by
  apply ge_of_tendsto ((hx.roll.tendsto v ((hT.scale ht).add hU)).sub_const _)
  filter_upwards [eventually_ge 0] with s hs
  rw [← attach_bill]
  exact (hx.attach hT).roll.price_le v hU ((parts_nonneg _).mpr ⟨ht,hs⟩)
lemma attach_tendsto (hx : x.Stock) (v : Flavor K) (hT : T.Good) (hU : U.Good) :
    Tendsto (fun t => x.price v (Config.scale t T + U) - t * x.price .cold T)
      atTop (𝓝 ((x.attach T).price v U)) := by
  refine tendsto_order.mpr ⟨fun b hb => (eventually_ge_atTop 0).mono fun _ ht =>
    hb.trans_le (hx.attach_upper v hT hU ht), fun b hb => ?_⟩
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge 0).and
    (((hx.attach hT).roll.tendsto v hU).eventually (gt_mem_nhds hb))).exists
  rw [parts_nonneg] at hs
  rw [← cons_eta s,attach_bill] at hs'
  have g := (hT.scale hs.1).add hU
  have a := (sub_le_sub_right (hx.roll.price_le v g hs.2) _).trans_lt hs'
  filter_upwards [eventually_ge_atTop s.now] with t ht
  have hp := sub_nonneg.mpr ht
  have k := hx.price_push v g ((hT.scale hp).add (good_collapse U))
    ((Push.along T hs.1 hp).add (Push.stationary U))
  rw [add_sub_cancel, hx.roll.collapse hx.ported (hT.scale hp), hx.scale hT hp, sub_mul] at k
  linarith only [a,k]
lemma attach_base (hx : x.Stock) (v : Flavor K) (hT : T.Good) :
    (x.attach T).price v 0 ≤ x.price v T - x.price .cold T := by
  simpa using hx.attach_upper v hT good_zero zero_le_one
end Stock
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
-- OAI.NumberTheory.RankCircuits.WAPI
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Spectrum
open Set Filter Topology
open scoped NumberField
variable {S : Scene} {p : Nat.Primes} {α β : Type}
def WLabel.Accepts (l : WLabel S) (N : Word S (Cp p) α → ℝ)
    (f : α → Ainf p) (j : ℤ) (h d : ℝ) (n : ℕ) : Prop :=
  let t := l.test f j 0 h d n
  Meets N t.word t.F t.U (fun r => t.h + t.d*r)
def WLabel.shell (p : Nat.Primes) (F : Frame S) (a : ℝ) (ha : 0 < a) (k : ℕ) : WLabel S where
  F := F
  U := strip a (p.val * a)
  cell := F.slab_cell ⟨a, _, ha, by
    simpa using mul_lt_mul_of_pos_right (show 1 < (p.val : ℝ) by
      exact_mod_cast p.property.one_lt) ha⟩
  pos := ⟨a,p.val*a,ha,Subset.rfl⟩
  k := k
namespace World
def Shift (w w' : World S p α) (e : ℝ) : Prop :=
  ∀ (F : Frame S) (U : Set F.M) (h : IsCell U), HBd U → ∀ b,
    (∀ q ∈ U, e*q.fst ≤ b) → ∀ v : Word S (Cp p) α,
      w'.N (v.cut F U h) ≤ Real.exp b * w.N (v.cut F U h)
lemma proj_eq_zero_iff (w : World S p α) (F : Frame S) {U : Set F.M}
    (h : IsCell U) (f : α → Ainf p) :
    w.proj F U f = 0 ↔ ∀ j : ℤ,
      w.N ((Word.leaf (fun a => W.ghost j (f a))).cut F _
        (h.smul (Model.scale_pos p j))) = 0 := by
  simp only [N,Model.Symbol.eval,norm_eq_zero]
  have g (j) : W.ghost j (w.proj F U f) = _ := Eq.trans
    (w.M.ghost_e F h _ j) (congrArg _ (w.x.ghost_wval f j))
  simp only [← g]
  constructor
  · intro e j; rw [e,map_zero]
  · intro e; exact W.ext fun j => by rw [e,map_zero]
lemma hit_map (w : World S p α) (f : α → β) (l : WLabel S) (h d) (g) :
    (w.map f).Hit l h d g ↔ w.Hit l h d (g ∘ f) := by
  change w.M.Clears _ _ _ _ _ ((w.x.map f).wval g) ↔ _
  rw [Model.Symbol.wval_map]
  rfl
class Rules (S : Scene) (p : Nat.Primes) : Prop where
  accepts {α : Type} (w : World S p α) (l : WLabel S) (j : ℤ) (h d) (hj : l.Ready p j h d) (f) :
    w.Hit l h d f ↔ ∀ n < l.k, l.Accepts w.N f j h d n
  hit_mono {α : Type} {w : World S p α} {l : WLabel S} {h d h' d' : ℝ} {k : ℕ} {f} :
    w.Hit l h d f → k ≤ l.k →
    (∀ q ∈ l.U, h' + q.fst*d' ≤ h + q.fst*d) → w.Hit {l with k} h' d' f
  hit_free {α : Type} (w : World S p α) (l : WLabel S) (h d) (f) :
    (∀ q ∈ l.U, h + q.fst*d ≤ 0) → w.Hit l h d f
  shift_hit {α : Type} {w w' : World S p α} {e} {l : WLabel S} {h d f} :
    w.Shift w' e → w.Hit l h d f → w'.Hit l h (d - e) f
  shift_carries {α : Type} {w w' : World S p α} {e} :
    w.Shift w' e → w.Carries id w' id
  carries_closed {α β X : Type} {f : α → X} {g : β → X}
      {w : World S p α} {w' : World S p β} :
    w'.N ∈ closure (World.N '' {u | w.Carries f u g}) → w.Carries f w' g
  digit {α : Type} {w : World S p α} : w.Forward →
    ∀ (x : α → ℤ) {a} (ha : 0 < a) (k : ℕ) (F : Frame S) {d}, 0 ≤ d →
    w.Hit (.shell p F a ha k) 0 d (fun j => x j) →
    ∀ (z : α → Bool), (∀ i j, x i ≡ x j [ZMOD ((p.val : ℤ)^k)] → z i = z j) →
    ∀ b : Band,
      w.N ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab b)
        (F.slab_cell b)) ≤ Real.exp (-(d*b.a))
  quiet_hit {α : Type} {w : World S p α} (f) (l : WLabel S) :
    w.QuietThrough f l.k → ∃ d > 0, w.Hit l 0 d f
  quiet_residue {α ι X : Type} [Finite α] {w : World S p α} :
    w.Forward → ∀ (x : ι → α → ℤ) (k : ι → ℕ),
      (∀ i, w.QuietThrough (fun j => x i j) (k i)) →
      ∀ z : α → X,
      (∀ j j', (∀ i, x i j ≡ x i j' [ZMOD ((p.val : ℤ)^(k i))]) → z j = z j') →
      w.Quiet z
  quiet_mod {α ι X : Type} [Finite α] {w : World S p α} :
    w.Forward → ∀ (x : ι → α → Cp p), (∀ i j, ‖x i j‖ ≤ 1) →
      ∀ (F : Frame S), (∀ i (b : Band),
        w.N ((Word.leaf (x i)).cut F _ (F.slab_cell b)) < 1) →
      ∀ z : α → X,
      (∀ j j', (∀ i, ‖x i j - x i j'‖ < 1) → z j = z j') →
      w.Quiet z
class TagRules (S : Scene) (p : Nat.Primes) : Prop where
  carries_tag {α β K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      {w : World S p α} {w' : World S p β} {F : Frame S} {U : Set F.M}
      {v : FinEmb K p} {n : ℕ} {x : α → 𝓞 K} {y : β → 𝓞 K} :
    w.Carries x w' y → IsCell U → HBd U →
      w.Tag F U v n x → w'.Tag F U v n y
end World
class WAPI : Prop where
  rules (S : Scene) (p : Nat.Primes) : World.Rules S p
  tagRules (S : Scene) (p : Nat.Primes) : World.TagRules S p
instance cabLaunchInst0087x1 : (fun {t : Sort _} (_ : t) => t) (@WAPI.rules) := @WAPI.rules
instance cabLaunchInst0087x2 : (fun {t : Sort _} (_ : t) => t) (@WAPI.tagRules) := @WAPI.tagRules
end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

-- OAI.NumberTheory.EllipticRank.Apex.Mist.Halo
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

open Filter Topology

namespace Mist
variable (k : Sector ι) (d : ℝ)

def tip := d • dir k.solid.choose

@[simp] lemma tip_none : tip k d none = d := by simp [tip]

@[simp] lemma tip_zero : tip k 0 = 0 := by simp [tip]

lemma tip_continuous : Continuous (tip k) := by unfold tip; fun_prop

def halo : Set (Space ι) := {p | tip k d + mom ι p ∈ interior k.cone}

variable {d} (hd : 0 < d)
include hd

lemma tip_inside : tip k d ∈ interior k.cone :=
  Sector.smul_interior hd ((Sector.dir_mem_interior_cone _).mpr k.solid.choose_spec)

lemma halo_cover : mom ι ⁻¹' k.cone ⊆ halo k d :=
  fun _ hp => Sector.interior_add (tip_inside _ hd) hp

lemma halo_cell : IsCell (halo k d) := by
  have h := Cell.univ.inside k (-tip k d) (by simp [tip_inside k hd])
  simp only [Cell,univ_inter,sub_neg_eq_add] at h
  convert h using 1
  ext p; simp [halo,add_comm]

omit hd

lemma halo_settles (p) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), p ∈ halo k e ↔ mom ι p ∈ k.cone := by
  by_cases h : mom ι p ∈ k.cone
  · filter_upwards [self_mem_nhdsWithin] with d hd using iff_of_true (halo_cover _ hd h) h
  · have e : ∀ᶠ d in 𝓝 (0:ℝ), tip k d + mom ι p ∉ k.cone :=
      (k.cone_closed.isOpen_compl.preimage
        ((tip_continuous k).add continuous_const)).mem_nhds (by simp [h])
    exact (e.mono fun _ hh => iff_of_false
      (fun hp => hh (interior_subset hp)) h).filter_mono nhdsWithin_le_nhds

variable (d)

def dab (f : Face ι) := (Real.log 2 / -(f (tip k d))) • f

variable {d}
include hd

lemma halo_iff (p) :
    p ∈ halo k d ↔ ∀ f ∈ k.faces, dab k d f (mom ι p) < Real.log 2 := by
  rw [halo,mem_ofPred_eq,Sector.interior_cone_faces]
  refine forall_congr' fun f => forall_congr' fun hf => ?_
  have hp := neg_pos.mpr (Sector.interior_cone_faces.mp (tip_inside k hd) _ hf)
  rw [map_add,dab,smul_apply,smul_eq_mul,div_mul_eq_mul_div,
    div_lt_iff₀ hp,mul_lt_mul_iff_right₀ (by positivity)]
  constructor <;> intro <;> linarith

lemma dab_low {f} (hf : f ∈ k.faces) (x : Slope ι) (hx : x ∈ k) :
    dab k d f (dir x) ≤ 0 := by
  have hp := neg_pos.mpr (Sector.interior_cone_faces.mp (tip_inside k hd) _ hf)
  rw [dab, smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Sector.mem_iff_faces.mp hx _ hf)

end Mist
end OAI.NumberTheory.EllipticRank.Apex
end
end

-- OAI.NumberTheory.EllipticRank.Apex.Prism.Scale
section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace Laser

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

variable (i : T.Bin) {p : Space ι} {γ : Type} {X : Spot ι γ}

def u (p : Space ι) := (T.c i)⁻¹ • mom ι p

lemma continuous_u : Continuous (u (ι := ι) i) := by unfold u; fun_prop

lemma c_u (p : Space ι) : T.c i • u i p = mom ι p :=
  smul_inv_smul₀ (T.c_pos i).ne' _

lemma fst_u (p : Space ι) : T.c i * u i p none = p.fst :=
  congrFun (c_u i p) none

lemma u_add (p q : Space ι) : u i (p+q) = u i p + u i q := by simp [u,smul_add]

def zone (X : Spot ι γ) := u i ⁻¹' interior X.D

lemma zone_scale : zone i X = T.c i • (mom ι ⁻¹' interior X.D) := by
  ext p
  rw [mem_smul_set_iff_inv_smul_mem₀ (T.c_pos i).ne', mem_preimage,map_smul]
  rfl

lemma home (h : X.Good) : closure (zone i X) ⊆ u i ⁻¹' X.D :=
  closure_minimal (preimage_mono interior_subset)
    (h.compact.isClosed.preimage (continuous_u i))

lemma compact_zone (h : X.Good) : IsCompact (closure (zone i X)) := by
  let e := (mom ι).toHomeomorph.trans
    (Homeomorph.smulOfNeZero _ (inv_ne_zero (T.c_pos i).ne'))
  exact (e.isCompact_preimage.mpr h.compact).of_isClosed_subset isClosed_closure (home i h)

lemma zone_cell (h : X.Good) : IsCell (zone i X) :=
  zone_scale (X := X) i ▸ h.cell.smul (T.c_pos i)

open MeasureTheory Momentum

lemma rate_zone {r : ℝ} (w : (frame a).Window (zone i X))
    (money : X.Offers r) :
    r / T.c i < (frame a).mass (zone i X) := by
  have fin : Λ (Space ι) (zone i X) < ⊤ := by
    obtain ⟨b,hb⟩ := w.bounded
    refine (measure_mono ?_).trans_lt (Λ_tail_lt_top _ b.pos)
    intro p hp
    rw [mem_ofPred_eq,← radius_mom]
    exact (hb hp).1.trans_le ((le_abs_self _).trans (abs_le_radius (mom ι p) none))
  have scale : (fun p : Space ι => T.c i • p) ⁻¹' zone i X = mom ι ⁻¹' interior X.D := by
    ext p
    rw [zone_scale,mem_preimage,smul_mem_smul_set_iff₀ (T.c_pos i).ne']
  have meas : MeasurableSet (zone i X) := w.cell.isOpen.measurableSet
  rw [Spot.Offers,← scale,
    ← Measure.map_apply (by fun_prop) meas,
    map_Λ _ (T.c_pos i),smul_apply,smul_eq_mul,
    ← ofReal_measureReal fin.ne,← ENNReal.ofReal_mul (T.c_pos i).le] at money
  rw [div_lt_iff₀' (T.c_pos i)]
  exact lt_of_not_ge fun e => money.not_ge (ENNReal.ofReal_le_ofReal e)

end Laser
end OAI.NumberTheory.EllipticRank.Apex
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- OAI.NumberTheory.RankCircuits.Grid.SPD
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w z y
open Pin21
def HSPD (I: Obj) : Obj:= (readType _ (fun η => OAI.NumberTheory.RankCircuits.SPD η.2) (push _ (fun _ => Type _) _ empty I))
private abbrev spdImage26 {Γ:Type v} {C:Context Γ} {S:Obj.{u}} {s:Γ → Type u}
    (hs:Val C S s):Image C (HSPD S):=by
  constructor
  apply typeV
  apply pushV
  · exact emptyV
  · exact hs
def stdSPD {i: Type*} (x: OAI.NumberTheory.RankCircuits.SPD i) : HSPD (fixed i) :=by
  refine (im start _ (spdImage26 (s:=fun _ => i) (by exact constV))).pick ?_
  exact fun _ => x
variable {I: Obj}
def pmat (p: HSPD I) : HMatrix I I ℝ:= (by
  refine (im (ad (ad start I ⟨_,constV⟩) p (spdImage26 here)) _ (HMatrix.matImage ℝ here1 here1)).pick ?_
  rintro ⟨⟨_,I⟩,p⟩; exact p.mat)
variable [HIdx I]
instance: One (HSPD I) := ⟨(by
  refine (im (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) _ (spdImage26 here2)).pick ?_
  rintro ⟨⟨⟨_,I⟩,fi⟩,de⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact 1)⟩
instance: Inv (HSPD I) := ⟨fun p => (by
  refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) _ (spdImage26 (prev here2))).pick ?_
  rintro ⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact p⁻¹)⟩
def peval (p: HSPD I) (x: Arr I (fixed ℝ)) : (fixed ℝ) := (by
  refine (im (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) x (HMatrix.vecImage ℝ (prev here2))) _ ⟨_,constV⟩).pick ?_
  rintro ⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,x⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact p.eval x)
def plogdet (p: HSPD I) : (fixed ℝ) := (by
  refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) _ ⟨_,constV⟩).pick ?_
  rintro ⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact SPD.logdet p)
def ppull (p: HSPD I) (g: HGL I ℝ) : HSPD I:= (by
  refine (im (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) g (glImage24 ℝ (prev here2) here2 here1)) _ (spdImage26 (prev (prev here2)))).pick ?_
  rintro ⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,g⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact p.pull g)
def pscale (p: HSPD I) (c: (fixed ℝ)) : HSPD I:= (by
  refine (im (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) c ⟨_,constV⟩) _ (spdImage26 (prev (prev here2)))).pick ?_
  rintro ⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,c⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact p.scale c)
def pdiag (x: Arr I (fixed ℝ)) : HSPD I:= (by
  refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) x (HMatrix.vecImage ℝ here2)) _ (spdImage26 (prev here2))).pick ?_
  rintro ⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,x⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact SPD.diagE x)
def pflat (g: HGL I ℝ) (x: Arr I (fixed ℝ)) : HSPD I:= (by
  refine (im (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) g (glImage24 ℝ here2 here1 here)) x (HMatrix.vecImage ℝ (prev here2))) _ (spdImage26 (prev (prev here2)))).pick ?_
  rintro ⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,g⟩,x⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact SPD.flat g x)
def pdist (p q: HSPD I) : (fixed ℝ) := (by
  refine (im (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) q (spdImage26 (prev here2))) _ ⟨_,constV⟩).pick ?_
  rintro ⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,q⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact dist p q)
def pchord (p q: HSPD I) (t: (fixed ℝ)) : HSPD I:= (by
  refine (im (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) q (spdImage26 (prev here2))) t ⟨_,constV⟩) _ (spdImage26 (prev (prev (prev here2))))).pick ?_
  rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,q⟩,t⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact p.chord q t)
def plogm (p: HSPD I) : HMatrix I I ℝ:= (by
  refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) _ (HMatrix.matImage ℝ (prev here2) (prev here2))).pick ?_
  rintro ⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact p.logm)

section
variable {Γ:Type u} {C:Context Γ} {A:Obj.{v}} {a:Γ→Type v}
private lemma hereTwo26 {x:A} {h:Val C A a} {J:Obj.{w}} {y:J}
    {b:Sigma a → Type w} {g:Val (extend C x h) J b} {K:Obj.{z}} {k:K}
    {c:Sigma b → Type z} {l:Val (extend (extend C x h) y g) K c}
    {d:Sigma c → Type v} {m:∀ t,d t}
    (e:(fun t:Sigma c => a t.1.1.1)=d) (p:HEq (fun t:Sigma c=>t.1.1.2) m):
    Val (extend (extend (extend C x h) y g) k l) x m:=by
  subst d
  obtain rfl:=eq_of_heq p
  exact here2
private lemma arr26 {R:Type w} {S:Type z} {T:Type y} {op:R→S→T}
    {x:Arr A (fixed R)} {b:Arr A (fixed S)}
    {f:∀ t,a t→R} {l:∀ t,a t→S} (r:Val C A a)
    (h:Val C x (a:=fun t=>a t→R) f) (k:Val C b (a:=fun t=>a t→S) l):
    Val C (arrLift op x b) (a:=fun t=>a t→T) (fun t i=>op (f t i) (l t i)):=
  ⟨fun q=>rep_arrLift (r.get q) op (h.get q) (k.get q)⟩
private lemma icon26 {R:Type w} {x:Hy R} {f:Γ→R}
    (r:Val C A a) (h:Val C x (a:=fun _=>R) f):
    Val C (iconst A x) (a:=fun t=>a t→R) (fun t _=>f t):=
  ⟨fun q=>rep_iconst (r.get q) (rep_std _ R) (h.get q)⟩
private abbrev ask26 (C:Context Γ) (p:Prop)
    (d:Claim C p:=by
      constructor
      repeat' first
        | apply here | apply hereD | apply here1 | apply here1D | apply here2 | apply hereTwo26
        | (solve | repeat' first | apply here | apply hereD | apply here1 | apply here1D | apply backV | rfl)
        | apply constV | apply emptyV | apply pushV | apply typeV | apply dataD
        | apply arr26 | apply icon26 | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
        | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV | apply everyV | apply someV
        | (intro;apply laterV) | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
      all_goals try rfl
      all_goals try (simp only [Sigma.casesOn];rfl)):=d
end
variable (p q: HSPD I)
theorem pdist_nonneg: 0 ≤ pdist p q:= by 
  refine (askM (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) q (spdImage26 (prev here2))) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,q⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact dist_nonneg
@[simp] theorem pdist_self: pdist p p = 0:= by 
  refine (askM (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) _).use ?_
  rintro ⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact dist_self _
theorem pdist_comm: pdist p q = pdist q p:= by 
  refine (askM (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) q (spdImage26 (prev here2))) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,q⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact dist_comm ..
theorem pdist_triangle (r: HSPD I) : pdist p r ≤ pdist p q + pdist q r:= by
  
  refine (askM (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) q (spdImage26 (prev here2))) r (spdImage26 (prev (prev here2)))) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,q⟩,r⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact dist_triangle ..
theorem pdist_ppull (g: HGL I ℝ) : pdist (ppull p g) (ppull q g) = pdist p q:= by
  
  refine (askM (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) q (spdImage26 (prev here2))) g (glImage24 ℝ (prev (prev here2)) (prev here2) here2)) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,q⟩,g⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact SPD.dist_pull ..
theorem pdist_pchord (s t: (fixed ℝ)) :
    pdist (pchord p q s) (pchord p q t) = |t-s| * pdist p q:= by
  
  refine (askM (ad (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) q (spdImage26 (prev here2))) s ⟨_,constV⟩) t ⟨_,constV⟩) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,q⟩,s⟩,t⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact SPD.dist_chord ..
set_option maxHeartbeats 600000 in
theorem pdist_pflat (g: HGL I ℝ) (x y: Arr I (fixed ℝ)) :
    pdist (pflat g x) (pflat g y) = hvnorm (y-x) := by
  
  refine (ask26 (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) g (glImage24 ℝ here2 here1 here)) x (HMatrix.vecImage ℝ (prev here2))) y (HMatrix.vecImage ℝ (prev (prev here2)))) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,g⟩,x⟩,y⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de
  simp [SPD.dist_eq,SPD.dsq_flat,Grid.vnorm,dotProduct,sq]
set_option maxHeartbeats 600000 in
theorem exists_pflat: ∃ g a b,p = pflat g a ∧ q = pflat g b:= by
  
  refine (ask26 (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) q (spdImage26 (prev here2))) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,q⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact SPD.exists_flat ..
set_option maxHeartbeats 600000 in
theorem pchord_pflat (g: HGL I ℝ) (x y: Arr I (fixed ℝ)) (t: (fixed ℝ)) :
    pchord (pflat g x) (pflat g y) t = pflat g ((1-t) • x + t • y) := by
  
  refine (ask26 (ad (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) g (glImage24 ℝ here2 here1 here)) x (HMatrix.vecImage ℝ (prev here2))) y (HMatrix.vecImage ℝ (prev (prev here2)))) t ⟨_,constV⟩) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,g⟩,x⟩,y⟩,t⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact SPD.chord_flat ..
theorem peval_nonneg (x: Arr I (fixed ℝ)) : 0 ≤ peval p x:= by
  
  refine (askM (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) x (HMatrix.vecImage ℝ (prev here2))) _).use ?_
  rintro ⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,x⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact SPD.eval_nonneg ..
theorem peval_le (x: Arr I (fixed ℝ)) : peval q x ≤ hexp (pdist p q) * peval p x:= by
  
  refine (askM (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) p (spdImage26 here2)) q (spdImage26 (prev here2))) x (HMatrix.vecImage ℝ (prev (prev here2)))) _).use ?_
  rintro ⟨⟨⟨⟨⟨⟨_,I⟩,fi⟩,de⟩,p⟩,q⟩,x⟩; letI:Fintype I:=fi; letI:DecidableEq I:=de; exact SPD.eval_le ..
theorem pdist_stdSPD {i: Type*} [Fintype i] [DecidableEq i] (x y: OAI.NumberTheory.RankCircuits.SPD i) :
    pdist (stdSPD x) (stdSPD y) = std (dist x y) := by
  have hf:Rep .first (idxFin (I:=fixed i)) (fun _ => (inferInstance:Fintype i)):=
    ((rep_FintObj (rep_std .first i)).exists_represented (fun _ => inferInstance)).choose_spec
  have hd:Rep .first (idxDec (I:=fixed i)) (fun _ => (inferInstance:DecidableEq i)):=
    ((rep_DecEqObj (rep_std .first i)).exists_represented (fun _ => inferInstance)).choose_spec
  have px:Rep .first (stdSPD x) (fun _ => x):=rep_read _ _ _ _ _ _ _ models_empty
  have py:Rep .first (stdSPD y) (fun _ => y):=rep_read _ _ _ _ _ _ _ models_empty
  have e:Rep .first (pdist (stdSPD x) (stdSPD y)) (fun _ => dist x y):=
    rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
        (models_push _ _ _ _ _ _ _ models_empty (rep_std .first i)) hf) hd) px) py)
  exact (e.eq_iff (rep_std _ _)).mpr (Filter.Eventually.of_forall fun _ => rfl)
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.RankCircuits.Leaf.NormalSum
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Normal
open NSA Growth ProbabilityTheory MeasureTheory
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
theorem tail_sum (σ a: ℝ) :
    tail σ a ^ 2 + tail σ (-a) ^ 2 = σ^2 + a^2:= by
  have e: tail σ (-a)^2 = tail (-σ) (-a)^2:= by
    rw [tail_sq,tail_sq]
    conv_lhs =>
      rw [← show Measure.map (fun x => -x) (gaussianReal 0 1) = (gaussianReal 0 1) by rw [gaussianReal_map_neg,neg_zero]]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp
  rw [e,tail_sq,tail_sq,← integral_add (hinge_mem ..).integrable_sq (hinge_mem ..).integrable_sq]
  have key (x: ℝ) :
      max (σ*x+a) 0 ^ 2 + max (-σ*x + -a) 0 ^ 2 = (σ*x+a)^2:= by
    rw [neg_mul,← neg_add]
    rcases le_total (σ*x+a) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  simp_rw [key]
  have m: MemLp (fun x => σ*x) 2 (gaussianReal 0 1) := by
    apply MemLp.const_mul; change MemLp id 2 (gaussianReal 0 1); simpa [id] using memLp_id_gaussianReal (μ:=0) (v:=1) 2
  have i:= m.integrable (by norm_num)
  have v:= variance_eq_sub (show MemLp (fun x => σ*x+a) 2 (gaussianReal 0 1) from m.add (memLp_const a))
  rw [integral_add i (integrable_const a),integral_const_mul,integral_id_gaussianReal,
    variance_add_const i.aestronglyMeasurable,variance_const_mul,variance_fun_id_gaussianReal] at v
  simpa using (eq_sub_iff_add_eq.mp v).symm
theorem htail_sum (σ a: (fixed ℝ)) :
    htail σ a ^ 2 + htail σ (-a) ^ 2 = σ^2 + a^2:= by
  refine (ask (ad (ad start σ) a) _).use ?_; rintro ⟨⟨_,σ⟩,a⟩; exact tail_sum ..
theorem rtail_sum {g: Scale} (σ a: g.R) :
    rtail σ a ^ 2 + rtail σ (-a) ^ 2 = σ^2 + a^2:= by
  have s:=σ.mod
  have b:=a.mod
  have n:=b.neg
  have hm {x:Hy ℝ} (h:g.Mod x):g.Mod (htail σ.val x):=
    (s.abs.add h.abs).of_between (htail_bounds σ.val x).1 (htail_bounds σ.val x).2
  have h:= congrArg g.res (htail_sum σ.val a.val)
  rw [Scale.res_add ((hm b).pow _) ((hm n).pow _),Scale.res_pow (hm b),
    Scale.res_pow (hm n),res_tail s b,res_tail s n,
    Scale.res_neg,Scale.res_add (s.pow _) (b.pow _),Scale.res_pow s,
    Scale.res_pow b] at h
  simpa using h
end OAI.NumberTheory.RankCircuits.Normal
end
end
-- OAI.NumberTheory.RankCircuits.NSA.Range
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
open OAI.NumberTheory.RankCircuits.NSA.Pin21 hiding ask im ad
open OAI.NumberTheory.RankCircuits.NSA.Pin25
variable {G: Scale} {f: (fixed ℕ) → G.R} {n: (fixed ℕ)}
private theorem test (hn: Grow horizonH (n:Hy ℝ) 1) :
    Testable (HFin (n+1)) := by
  rw [testable_iff_card,hcard_hFin,hnatCast_add,hnatCast_one]
  exact OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.add hn
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.refl _)
private lemma lh26 {m:Hy ℕ}:Legal (fun x:HFin m=>hval x):=
  legal_fun fun I _ h => plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto empty I) (legal_auto m I)) h)
theorem Legal.maxNat (hf: Legal f) (hn: Grow horizonH (n:Hy ℝ) 1) :
    ∃ i ≤ n,∀ j ≤ n,f j ≤ f i:= by
  have:= test hn
  have: Nonempty (HFin (n+1)) :=by
    refine (ask (ad start n) _).use ?_; rintro ⟨_,n⟩;infer_instance
  obtain ⟨i,hi⟩ := Legal.exists_max (f:= fun i: HFin (n+1) => f (hval i)) (legal_fun fun _ _ a => hf.map (lh26.map a))
  refine ⟨hval i,?_,fun j hj => ?_⟩
  · refine (ask (ad (ad start n) i) _).use ?_; rintro ⟨⟨_,n⟩,i⟩; exact Nat.le_of_lt_succ i.isLt
  obtain ⟨k,rfl⟩ : ∃ k: HFin (n+1),j = hval k:= by
    revert hj; refine (ask (ad (ad start n) j) _).use ?_; rintro ⟨⟨_,n⟩,j⟩ hj; exact ⟨⟨j,Nat.lt_succ_of_le hj⟩,rfl⟩
  exact hi k
theorem Legal.liftNat (hf: Legal f) (hn: Grow horizonH (n:Hy ℝ) 1) :
    ∃ g: Arr (fixed ℕ) (fixed ℝ),(∀ i,G.Mod (g i)) ∧ (∀ i,G.res (g i) = f (min i n)) := by
  have:= test hn
  obtain ⟨g,hg,e⟩ := Legal.liftRes (f:= fun i: HFin (n+1) => f (hval i)) (legal_fun fun _ _ a => hf.map (lh26.map a))
  obtain ⟨v,hv⟩ : ∃ v: Arr (fixed ℕ) (fixed ℝ),
      ∀ i,∃ j: HFin (n+1),hval j = min i n ∧ v i = g j:= by
    refine (ask (ad (ad start n) g) _).use ?_; rintro ⟨⟨_,n⟩,g⟩
    exact ⟨fun i => g ⟨min i n,Nat.lt_succ_of_le (min_le_right ..)⟩,fun i => ⟨⟨min i n,Nat.lt_succ_of_le (min_le_right ..)⟩,rfl,rfl⟩⟩
  refine ⟨v,fun i => ?_,fun i => ?_⟩ <;> obtain ⟨j,ej,t⟩ := hv i
  · rw [t]; exact hg _
  rw [t,← ej]; exact congrFun e.symm j
theorem Legal.approxNat (hf: Legal f) (hn: Grow horizonH (n:Hy ℝ) 1) :
    ∃ g: Arr (fixed ℕ) (fixed ℝ),∀ i ≤ n,AlmostEq G.v (g i) (f i).val:= by
  obtain ⟨g,h,e⟩ := hf.liftNat hn
  exact ⟨g,fun i hi => by simpa only [e,min_eq_left hi] using Scale.res_approx (h i)⟩
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.EllipticRank.Down.Step
section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
open OAI.NumberTheory.RankCircuits.NSA.Pin21 hiding ask im ad
open OAI.NumberTheory.RankCircuits.NSA.Pin25
variable {G: Scale} {f: (fixed ℕ) → G.R}
open Filter ShelfModel
private lemma finiteStep26 (capture:ℕ) (g:ℕ→ℝ) (h:0<(capture:ℝ)):
    ∃ i<capture,g (i+1)-g i ≤(g capture-g 0)/(capture:ℝ):=by
  by_contra! u
  have hn: 0 < capture:= by exact_mod_cast h
  have:= Finset.sum_lt_sum_of_nonempty (show (Finset.range capture).Nonempty from ⟨0,Finset.mem_range.mpr hn⟩)
    (fun i hi => u i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ h.ne'] at this
  exact lt_irrefl _ this
theorem Legal.has_step (l: Legal f) : ∃ i < horizonN,f (i+1) ≤ f i:= by
  obtain ⟨g,e⟩:=l.approxNat (n:=horizonN) (Grow.base_of_le (le_refl |horizonH|))
  have h:0<(horizonN:Hy ℝ):=horizon_inf.1
  obtain ⟨i,hi,p⟩ : ∃ i < horizonN,
      g (i+1) - g i ≤ (g horizonN - g 0) / horizonH:= by
    obtain ⟨j,N,k⟩:=exists_rep_hy horizonN
    obtain ⟨r,F,y⟩:=(rep_arr (rep_std j ℕ) (rep_std j ℝ)).exists_rep g
    have k:=k.reidx r
    refine (tr_ex _ _ _ (fun t i => i < N (r t) ∧
      F t (i+1)-F t i ≤ (F t (N (r t))-F t 0)/(N (r t):ℝ)) (rep_std r.stage ℕ) ?_).mpr ?_
    · intro x u a ha
      have z:=y.reidx u
      have n:=k.reidx u
      have v {b:Hy ℕ} {a:Sample→ℕ} (h:Rep u.stage b a):=rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) z h
      exact tr_and _ _ _ _ (plt ha n) (ple (ps (v (pa ha (po _))) (v ha))
        (pd (ps (v n) (v (pz _))) (phnat n)))
    · filter_upwards [(plt (pz _) (phnat (α:=ℝ) k)).mp h] with i p
      exact finiteStep26 _ _ p
  refine ⟨i,hi,?_⟩
  have hi':i+1≤ horizonN:=by
    revert hi; refine (ask (ad (ad start horizonN) i) _).use ?_; rintro ⟨⟨_,horizonN⟩,i⟩ hi;exact hi
  have z:(0:Hy ℕ)≤ horizonN:=by
    refine (ask (ad start horizonN) _).use ?_; rintro ⟨_,horizonN⟩;omega
  have m:G.Mod (g horizonN-g 0):=
    Scale.Mod.sub (AlmostEq.bounded (e horizonN le_rfl) (f horizonN).mod)
      (AlmostEq.bounded (e 0 z) (f 0).mod)
  have t:G.Tiny horizonH⁻¹:=by
    intro k
    have a:=Scale.mod_inv_of_nontiny (G:=G) (x:=horizonH⁻¹) (fun l=>l k)
    rw [inv_inv] at a
    exact G.below a
  have b:= t.mul_mod m
  rw [mul_comm,← div_eq_mul_inv] at b
  exact Scale.R.le_iff.mpr ((e (i+1) hi').symm.le.trans (AlmostLE.trans (B35.bound b p) (e i hi.le).le))
end OAI.NumberTheory.RankCircuits.NSA
end
-- OAI.NumberTheory.RankCircuits.Square.WC.BudgetShrink
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj
open scoped HX.Sizes
namespace Curve.Bundle
variable {G σ: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} {t: Roof G} {W: Curve C H t}
  [C.Compact] [W.Graded]
  {X Y: C.Obj} {X' Y' X₀ Y₀: HPrime → H.Obj}
  {a: W.Bundle X X'} {b: W.Bundle Y Y'}
  {a₀: W.Bundle X X₀} {b₀: W.Bundle Y Y₀}
  {i: ∀ p,Hom (X₀ p) (X' p)} {j: ∀ p,Hom (Y₀ p) (Y' p)}
  {s: Scale}
theorem Shrink.fee_mod (h: a.Shrink a₀ i s) (U: X.Sub) :
    t.r.Mod (a.fee i U) := by
  have n:= a.fee_nonneg a₀.legal_hot h.legal_i U
  have e:= h.fee_top_sub U
  have l: 0 ≤ a.fee i ⊤ - a.fee i U:= by rw [e]; exact rebate_nonneg ..
  have e:AlmostEq s.v a₀.vol.val (a.vol.val-(a.fee i ⊤).val):=h.volume
  have m:t.r.Mod (a.vol.val-(a.fee i ⊤).val):=by
    have v:=Scale.Tiny.mod (G:=s) (x:=a₀.vol.val-(a.vol.val-(a.fee i ⊤).val)) e
    have b:=(a₀.mod_vol).sub (v.mono h.le)
    rwa [sub_sub_cancel] at b
  have u:=(a.mod_vol).sub m
  rw [sub_sub_cancel] at u
  exact u.of_between n (sub_nonneg.mp l)
theorem Shrink.damage_mod (h: a.Shrink a₀ i s) (k: b.Shrink b₀ j s) (f: Hom X Y) :
    t.r.Mod (Scale.sumOn t.pays (a.damage b i j f)) := by
  have e: Scale.sumOn t.pays (a.damage b i j f) =
      (Curve.Bundle.prod a b).fee (fun p => (i p).prod (j p)) f.graph - a.fee i ⊤ :=
    Scale.sumOn_sub t.pays ((h.prod k).legal_wear_p _) (h.legal_wear_p _)
  rw [e]
  exact ((h.prod k).fee_mod f.graph).sub (h.fee_mod ⊤)
theorem Shrink.budget_iff (h: a.Shrink a₀ i s) (k: b.Shrink b₀ j s)
    (f: Hom X Y) {c: (fixed ℝ)} (hc: t.r.Mod c) (le: σ ≤ s) :
    a₀.Budget σ b₀ f (c + Scale.sumOn t.pays (a.damage b i j f)) ↔
      a.Budget σ b f c:= by
  constructor
  · intro q
    have pf:= (h.mod_pole k f).mp (q.afford (hc.add (h.damage_mod k f)))
    refine ⟨q.1,B35.combine (B35.right le (h.pole_change k f pf)) q.2 ?_⟩
    exact le_of_eq (by abel)
  · intro q
    refine ⟨q.1,B35.combine (B35.left le (h.pole_change k f (q.afford hc))) q.2 ?_⟩
    exact le_of_eq (by abel)
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Crystal.Maneuver
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Deck
open NSA Igneous
abbrev Legs:= fixed (Fin 2)
abbrev Turns:= HGL Legs ℝ
abbrev Clocks:= ProdObj (fixed ℝ) (fixed ℝ)
open NSA.Pin21 NSA.ShelfModel
section
universe u v w z y
variable {Γ:Type u} {C:Context Γ}
private theorem repSub26 {A:NSA.Obj.{v}} {j:Stage} {a:Sample→Type v}
    (h:Rep j A a) (e:∀ i,Subsingleton (a i)) (x:A) (f:∀ i,a i):Rep j x f:=by
  obtain ⟨y,b⟩:=h.exists_represented f
  suffices x=y by rwa [this]
  obtain ⟨r,Z,k⟩:=h.exists_rep x
  exact (k.eq_iff (b.reidx r)).mpr (Filter.Eventually.of_forall fun i => (e (r i)).elim ..)
private lemma fin26 {α:Type v} [Fintype α] [DecidableEq α]:
    Val C (idxFin (I:=fixed α)) (a:=fun _=> Fintype α) (fun _=>inferInstance):=
  ⟨fun _ =>repSub26 (rep_FintObj (rep_std _ α)) (fun _=>inferInstance) _ _⟩
private lemma dec26 {α:Type v} [Fintype α] [DecidableEq α]:
    Val C (idxDec (I:=fixed α)) (a:=fun _=> DecidableEq α) (fun _=>inferInstance):=
  ⟨fun _ =>repSub26 (rep_DecEqObj (rep_std _ α)) (fun _=>inferInstance) _ _⟩
private abbrev turns26 (C:Context Γ):Image C Turns:=
  glImage24 ℝ (s:=fun _=>Fin 2) constV fin26 dec26
private abbrev clocks26 (C:Context Γ):Image C Clocks:=
  ⟨fun _=>ℝ × ℝ,⟨fun _=>rep_prod (rep_std _ ℝ) (rep_std _ ℝ)⟩⟩
private abbrev shape26 (C:Context Γ):Image C (HSPD Legs):=
  spdImage26 (s:=fun _=>Fin 2) constV
private abbrev askFix26 (C:Context Γ) (p:Prop)
    (d:Claim C p:=by
      constructor
      repeat' first
        | apply here | apply hereD | apply here1 | apply here1D | apply here2 | apply hereTwo26
        | (solve | repeat' first | apply here | apply hereD | apply here1 | apply here1D | apply backV | rfl)
        | apply constV | apply fin26 | apply dec26 | apply emptyV | apply pushV | apply typeV | apply dataD
        | apply arr26 | apply icon26 | apply mapV | apply mapV₂ | apply propV | apply eqV | apply andV | apply orV
        | apply iffV | apply negV | apply impV | apply factV | apply inhabitedV | apply everyV | apply someV
        | (intro;apply laterV) | (dsimp +instances only [im,Sigma.casesOn];rfl) | rfl
      all_goals try rfl
      all_goals try (simp only [Sigma.casesOn];rfl)):=d
end

lemma legs_cases (i: Legs) : i = 0 ∨ i = 1:=by
  refine (askFix26 (ad start i ⟨_,constV⟩) _).use ?_; rintro ⟨_,i⟩; change (i:Fin 2)=0 ∨ (i:Fin 2)=1; fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
def shape (c: Clocks) (z: (fixed ℝ)) : HSPD Legs:=by
  refine (im (ad (ad start c (clocks26 _)) z ⟨_,constV⟩) _ (shape26 _)).pick ?_
  rintro ⟨⟨_,c⟩,z⟩;exact SPD.hv c.1 c.2 z
def slide (c: Clocks) (t: (fixed ℝ)) : Clocks :=
  ipair (t + ifst c) (t + isnd c)
def tick (c: Clocks) (i: Legs) : (fixed ℝ) := (if i = 0 then ifst c else isnd c)
@[simp] lemma tick_h (c: Clocks) : tick c 0 = ifst c:=by simp [tick]
@[simp] lemma tick_v (c: Clocks) : tick c 1 = isnd c:=by
  have v:(1:Legs)≠0:=by
    refine (askFix26 start _).use ?_
    intro
    exact (show (1:Fin 2)≠0 from by decide)
  exact if_neg v
lemma shape_slide (c: Clocks) (t z: (fixed ℝ)) :
    shape (slide c t) z = pscale (shape c z) t:= by
  refine (askFix26 (ad (ad (ad start c (clocks26 _)) t ⟨_,constV⟩) z ⟨_,constV⟩) _).use ?_; rintro ⟨⟨⟨_,c⟩,t⟩,z⟩
  exact (SPD.scale_hv ..).symm
def Room (c: Clocks) (z: (fixed ℝ)) : Prop :=
  (|ifst c| ≤ clockCap ∧ |isnd c| ≤ clockCap) ∧ |z| ≤ expU 4095
lemma Room.bound {c z} (h: Room c z) (i) : |tick c i| ≤ clockCap:= by
  rcases legs_cases i with rfl|rfl
  · rw [tick_h]; exact h.1.1
  · rw [tick_v]; exact h.1.2
open Matrix
inductive Step
| main (L: GL (Fin 2) ℝ)
| localize
| returnMain
abbrev Foot:= fixed Step
def via (L: Turns) : Foot:=by
  refine (im (ad start L (turns26 _)) _ ⟨_,constV⟩).pick ?_;rintro ⟨_,L⟩;exact Step.main L
def outwards: Foot:= std .localize
def inwards: Foot:= std .returnMain
lemma foot_cases (f: Foot) :
    (∃ L,f = via L) ∨ f = outwards ∨ f = inwards:= by
  refine (askFix26 (ad start f ⟨_,constV⟩) _).use ?_; rintro ⟨_,f⟩
  cases f with
  | main L => exact .inl ⟨L,rfl⟩
  | localize => exact .inr (.inl rfl)
  | returnMain => exact .inr (.inr rfl)
def Step.src: Step → Bool
| .returnMain => true
| _ => false
def Step.dst: Step → Bool
| .localize => true
| _ => false
def Step.turn: Step → GL (Fin 2) ℝ
| .main L => L
| _ => 1
def src (f: Foot) : Hy Bool:= (hmap (fun f => f.src) f)
def dst (f: Foot) : Hy Bool:= (hmap (fun f => f.dst) f)
def turn (f: Foot) : Turns:=by
  refine (im (ad start f ⟨_,constV⟩) _ (turns26 _)).pick ?_;rintro ⟨_,f⟩;exact f.turn
@[simp] lemma src_via (L) : src (via L) = std false:=by
  refine (askFix26 (ad start L (turns26 _)) _).use ?_; rintro ⟨_,L⟩; rfl
@[simp] lemma src_outwards: src outwards = std false:=by
  refine (askFix26 start _).use ?_; rintro _; rfl
@[simp] lemma src_inwards: src inwards = std true:=by
  refine (askFix26 start _).use ?_; rintro _; rfl
@[simp] lemma dst_via (L) : dst (via L) = std false:=by
  refine (askFix26 (ad start L (turns26 _)) _).use ?_; rintro ⟨_,L⟩; rfl
@[simp] lemma dst_outwards: dst outwards = std true:=by
  refine (askFix26 start _).use ?_; rintro _; rfl
@[simp] lemma dst_inwards: dst inwards = std false:=by
  refine (askFix26 start _).use ?_; rintro _; rfl
@[simp] lemma turn_via (L) : turn (via L) = L:=by
  refine (askFix26 (ad start L (turns26 _)) _).use ?_; rintro ⟨_,L⟩; rfl
@[simp] lemma turn_outwards: turn outwards = 1:=by
  refine (askFix26 start _).use ?_; rintro _; rfl
@[simp] lemma turn_inwards: turn inwards = 1:=by
  refine (askFix26 start _).use ?_; rintro _; rfl
def Fits (f: Foot) (c: Clocks) (z: (fixed ℝ)) (d: Clocks) (w: (fixed ℝ)) : Prop :=
  hdet (hm (turn f)) = 1 ∧ ppull (shape c z) (turn f) = shape d w
lemma shape_inj {c z d w} : shape c z = shape d w ↔ c = d ∧ z = w:= by
  refine (askFix26 (ad (ad (ad (ad start c (clocks26 _)) z ⟨_,constV⟩) d (clocks26 _)) w ⟨_,constV⟩) _).use ?_; rintro ⟨⟨⟨⟨_,c⟩,z⟩,d⟩,w⟩
  change SPD.hv c.1 c.2 z = SPD.hv d.1 d.2 w ↔ (c:ℝ × ℝ) = d ∧ (z:ℝ)=w
  constructor
  · intro h
    have a:= congrArg SPD.logH h
    have b:= congrArg SPD.logV h
    have t:= congrArg SPD.theta h
    simp only [SPD.logH_hv,SPD.logV_hv,SPD.theta_hv] at a b t
    exact ⟨Prod.ext a b,t⟩
  · rintro ⟨rfl,rfl⟩; rfl
@[simp] lemma fits_via {L c z d w} :
    Fits (via L) c z d w ↔ hdet (hm L) = 1 ∧ ppull (shape c z) L = shape d w:= by
  simp [Fits]
lemma fits_one {f c z d w} (h: turn f = 1) :
    Fits f c z d w ↔ c = d ∧ z = w:= by
  rw [Fits,h,← shape_inj]
  refine (askFix26 (ad (ad (ad (ad start c (clocks26 _)) z ⟨_,constV⟩) d (clocks26 _)) w ⟨_,constV⟩) _).use ?_; rintro ⟨⟨⟨⟨_,c⟩,z⟩,d⟩,w⟩
  simp
@[simp] lemma fits_outwards {c z d w} :
    Fits outwards c z d w ↔ c = d ∧ z = w:= fits_one turn_outwards
@[simp] lemma fits_inwards {c z d w} :
    Fits inwards c z d w ↔ c = d ∧ z = w:= fits_one turn_inwards
variable {f: Foot} {c d: Clocks} {z w: (fixed ℝ)}
lemma Fits.slide (h: Fits f c z d w) (t) :
    Fits f (slide c t) z (slide d t) w:= by
  refine ⟨h.1,?_⟩
  rw [shape_slide,shape_slide,← h.2]
  refine (askFix26 (ad (ad (ad (ad start c (clocks26 _)) z ⟨_,constV⟩) t ⟨_,constV⟩) f ⟨_,constV⟩) _).use ?_; rintro ⟨⟨⟨⟨_,c⟩,z⟩,t⟩,f⟩
  exact SPD.pull_scale ..
lemma Fits.sum_eq (h: Fits f c z d w) :
    ifst c + isnd c = ifst d + isnd d:= by
  revert h; refine (askFix26 (ad (ad (ad (ad (ad start f ⟨_,constV⟩) c (clocks26 _)) z ⟨_,constV⟩) d (clocks26 _)) w ⟨_,constV⟩) _).use ?_; rintro ⟨⟨⟨⟨⟨_,f⟩,c⟩,z⟩,d⟩,w⟩ h
  change (((Step.turn f).val.det) = 1 ∧ (SPD.hv c.1 c.2 z).pull (Step.turn f) = SPD.hv d.1 d.2 w) at h
  change c.1+c.2=d.1+d.2
  have e:= congrArg OAI.NumberTheory.RankCircuits.SPD.logdet h.2
  simpa [SPD.logdet_pull,SPD.logdet_hv,h.1] using e
lemma Fits.back {L} (h: Fits (via L) c z d w) :
    Fits (via L⁻¹) d w c z:= by
  rw [fits_via] at h ⊢
  revert h; refine (askFix26 (ad (ad (ad (ad (ad start L (turns26 _)) c (clocks26 _)) z ⟨_,constV⟩) d (clocks26 _)) w ⟨_,constV⟩) _).use ?_; rintro ⟨⟨⟨⟨⟨_,L⟩,c⟩,z⟩,d⟩,w⟩ h
  change ((L:GL (Fin 2) ℝ).val.det=1 ∧ (SPD.hv c.1 c.2 z).pull L = SPD.hv d.1 d.2 w) at h
  change ((L:GL (Fin 2) ℝ)⁻¹).val.det=1 ∧ (SPD.hv d.1 d.2 w).pull L⁻¹ = SPD.hv c.1 c.2 z
  refine ⟨by simp [h.1],?_⟩
  rw [← h.2,SPD.pull_inv_cancel]
def tiltTurn (t: (fixed ℝ)) : Turns :=
  (by refine (im (ad start t ⟨_,constV⟩) _ (turns26 _)).pick ?_;rintro ⟨_,t⟩;exact (SPD.diagE ((1/2: ℝ) • ![t,-t])).gl)
lemma fits_tilt (c: Clocks) (t) :
    Fits (via (tiltTurn t)) c 0 (ipair (ifst c + t) (isnd c - t)) 0:= by
  rw [fits_via]
  refine (askFix26 (ad (ad start c (clocks26 _)) t ⟨_,constV⟩) _).use ?_; rintro ⟨⟨_,c⟩,t⟩
  change (SPD.diagE ((1/2:ℝ) • ![t,-t])).gl.val.det=1 ∧
    (SPD.hv c.1 c.2 0).pull (SPD.diagE ((1/2:ℝ) • ![t,-t])).gl = SPD.hv (c.1+t) (c.2-t) 0
  constructor
  · simp [SPD.mat_diagE,Fin.prod_univ_two,← Real.exp_add]
  · rw [SPD.hv_zero,SPD.hv_zero]
    have h:= SPD.flat_shift 1 ![t,-t] ![c.1,c.2]
    rw [mul_one,SPD.flat_one,SPD.flat] at h
    rw [h]; congr 1
    ext i; fin_cases i <;> simp <;> ring
def shearAmount (u z: (fixed ℝ)) : (fixed ℤ) :=
  hfloor (z * (shearBase * hsqrt u))
@[simp] lemma shearAmount_zero (u) : shearAmount u 0 = 0:= by
  refine (askFix26 (ad (ad start u ⟨_,constV⟩) shearBase ⟨_,constV⟩) _).use ?_; rintro ⟨⟨_,u⟩,shearBase⟩;simp
lemma shearAmount_exact (k: (fixed ℤ)) {u} (hu: 0 < u) :
    shearAmount u ((k:(fixed ℝ)) / (shearBase * hsqrt u)) = k:= by
  have h:0<shearBase:=(expU_large _).1
  revert hu h; refine (askFix26 (ad (ad (ad start k ⟨_,constV⟩) u ⟨_,constV⟩) shearBase ⟨_,constV⟩) _).use ?_; rintro ⟨⟨⟨_,k⟩,u⟩,shearBase⟩ hu h
  rw [div_mul_cancel₀ _ (by positivity),Int.floor_intCast]
end OAI.NumberTheory.RankCircuits.Crystal.Deck
end
end
-- OAI.NumberTheory.RankCircuits.Glaze.Wire
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX Glaze
variable (z: Station)
abbrev strut:= z.grid.strut
theorem legal_strut: Legal z.strut:= z.grid.legal_strut
lemma strut_mul (M N: z.intGrid) :
    z.strut (M*N) = (z.strut M).comp (z.strut N) :=
  z.grid.strut_mul ..
lemma strut_one: z.strut 1 = Knobs.id _:= z.grid.strut_one
lemma strut_sub (M N: z.intGrid) :
    z.strut (M-N) = z.strut M - z.strut N:= z.grid.strut_sub ..
lemma strut_zero: z.strut 0 = 0:= z.grid.strut_zero
abbrev rung:= z.grid.slide
lemma rung_track (d: (fixed ℕ)) : z.rung d = z.track (z.natMat d) := z.grid.slide_track _
lemma strut_smul (d: (fixed ℕ)) (M: z.intGrid) : z.strut (d • M) = (z.rung d).comp (z.strut M) :=
  z.grid.strut_smul ..
lemma rung_eq (d: (fixed ℕ)) : z.rung d = z.strut (d • 1) := rfl
lemma rung_comm (d: (fixed ℕ)) (M: z.intGrid) :
    (z.rung d).comp (z.strut M) = (z.strut M).comp (z.rung d) :=
  (z.strut_smul d M).symm.trans (z.grid.strut_smul' ..)
variable {z} {x y u: (fixed ℝ)} {M: z.intGrid}
lemma image_strut (h: z.Scoped u (z.gloss M))
    (hx: z.Width x) (hy: z.Width y) (s: AlmostLE z.sharp.v (x+u/z.n) y) :
    (z.v x).image (z.strut M) ≤ z.v y :=
  z.grid.image_strut h hx hy s
namespace Scope
variable {p: z.Scope} {o: Obs z.G}
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow renaming mul → wmul, refl → wrefl
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much renaming abs_lt → wlt, trans_grow → wtrans, add → wadd
private lemma dG26 (z:Station):z.d≤z.G:=by
  have a:z.d<z.r:=lt_of_not_ge fun h => z.gaps_d.2 (z.on_r.2.mono h)
  exact (a.trans z.rG).le
private lemma plus26 {e:Hy ℝ} (hx:z.Width x) (ee:0≤e) (t:Much o.q.v e p.w):z.Width (x+e):=by
  have lt:=wlt t
  rw [abs_of_nonneg ee,abs_of_pos p.bounds.2.1] at lt
  exact ⟨add_nonneg hx.1 ee,hx.2.add (p.width.2.of_between ee lt.le)⟩
private lemma add26 (hx:z.Width x) (hy:z.Width y):z.Width (x+y):=
  ⟨add_nonneg hx.1 hy.1,hx.2.add hy.2⟩
private lemma pay26 (p:z.Scope) (o:Obs z.G):Much o.q.v 1 p.pay:=by
  intro h
  have m:z.sharp.Mod p.pay:=Scale.Mod.mono h (o.le.trans z.sharp_ge)
  have j:=m.mul (p.bounds.2.2.mono z.sharp_ge)
  rw [pay,mul_inv_cancel_right₀ p.bounds.2.1.ne'] at j
  have a:=wlt z.bounds.1
  rw [abs_one] at a
  exact z.bounds.2 (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans j
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
      (by rw [abs_one,abs_pow];exact one_le_pow₀ a.le)))
private lemma paydiv26 (t:Much o.q.v u p.pay):Much o.q.v (u/z.n) p.w:=by
  intro h
  have e:=wmul (wrefl (g:=o.q.v) (z.n:Hy ℝ)) h
  rw [mul_div_cancel₀ _ z.on_n.1.ne'] at e
  exact t e
lemma reduce_width (r: p.Reads o) {e: (fixed ℝ)} (hx: z.Width x)
    (ee: 0 ≤ e) (t: Much o.q.v e p.w) : LeAt o (z.v (x+e)) (z.v x):= by
  have hy:=plus26 hx ee t
  rw [Zone.leAt_iff_vanish,Zone.leak,inf_of_le_right (z.v_mono hx hy (AlmostLE.of_le (le_add_of_nonneg_right ee))),
    z.dim_v hx,z.dim_v hy]
  have de:z.d.Mod e:=by
    have b:=hy.2.sub hx.2
    rwa [add_sub_cancel_left] at b
  have m:=de.mono (dG26 z)
  rw [Scale.res_add (hx.2.mono (dG26 z)) m,add_sub_cancel_left]
  have i:Grow z.G.v 1 o.unit.val:=by
    have q:=wmul (wrefl (g:=z.G.v) o.unit.val) (show Grow z.G.v o.unit.val⁻¹ 1 from (o.unit⁻¹).mod)
    rw [mul_inv_cancel₀ (show o.unit.val≠0 from (show 0<o.unit.val from o.pos).ne'),mul_one] at q
    exact q
  have d:Much o.q.v ((z.G.res e).val-e) o.unit.val:=
    fun h=>wtrans (AlmostEq.symm (Scale.res_approx m)) i (Grow.change h o.le)
  have q:=wadd d (wtrans t r)
  rwa [sub_add_cancel] at q
lemma strut_over (r: p.Reads o) (h: z.Scoped u (z.gloss M))
    (hx: z.Width x) (hy: z.Width y) {e: (fixed ℝ)}
    (ee: 0 ≤ e) (t: Much o.q.v e p.w) (s: AlmostLE z.sharp.v (x+u/z.n) (y+e))
    {a: z.C.Pin o z.w} (ha:(z.v x).contains a) : (z.v y).contains (z.C.act (z.strut M) a) :=
  reduce_width r hy ee t (image_strut h hx (plus26 hy ee t) s (Zone.act_mem_image _ ha))
lemma strut_over_same (r: p.Reads o) (h: z.Scoped u (z.gloss M))
    (nu: 0 ≤ u) (t: Much o.q.v u p.pay)
    {a: z.C.Pin o z.w} (ha:(z.v p.w).contains a) : (z.v p.w).contains (z.C.act (z.strut M) a) :=
  strut_over r h p.width p.width (e:=u/z.n) (div_nonneg nu z.on_n.1.le) (paydiv26 t) (AlmostLE.refl _) ha
lemma strut_over_double (r: p.Reads o) (h: z.Scoped (hlog p.radix + u) (z.gloss M))
    (nu: 0 ≤ u) (t: Much o.q.v u p.pay)
    {a: z.C.Pin o z.w} (ha:(z.v p.w).contains a) : (z.v (p.w+p.w)).contains (z.C.act (z.strut M) a) := by
  refine strut_over r h p.width (add26 p.width p.width) (e:=u/z.n) (div_nonneg nu z.on_n.1.le) (paydiv26 t) ?_ ha
  rw [add_div,← add_assoc]
  exact ((AlmostLE.refl _).add p.radix_fine.le).add (AlmostLE.refl _)
lemma snap_over (r: p.Reads o) {A} (h: p.Tender o A)
    {a:z.C.Pin o z.w} (ha:(z.v p.w).contains a) :
    (z.v (p.w+p.w)).contains (z.C.act (z.strut (p.snap A)) a) := by
  obtain ⟨u,n,t,g⟩ := h
  have f:= p.snapcost g
  rw [add_assoc] at f
  exact strut_over_double r f (add_nonneg n zero_le_one) (wadd t (pay26 p o)) ha
lemma snap_image {A} (h: p.Focused A) :
    (z.v p.w).image (z.strut (p.snap A)) ≤ z.v (p.w+(p.w+p.w)) := by
  refine image_strut (p.snapcost h) p.width (add26 p.width (add26 p.width p.width)) ?_
  have q: p.pay / 2 / z.n = p.w / 2:= by
    rw [pay,div_right_comm,mul_div_cancel_left₀ _ z.on_n.1.ne']
  rw [add_div,add_div,q]
  have v:=pay26 p (⊤:Obs z.G)
  have l:=wlt (wadd v v)
  rw [abs_of_pos (show (0:Hy ℝ)<1+1 by positivity),abs_of_pos (mul_pos z.on_n.1 p.bounds.2.1)] at l
  have k:1/(z.n:Hy ℝ)≤p.w/2:=(div_le_iff₀ z.on_n.1).mpr (by linarith only [l])
  have f:AlmostLE z.sharp.v (hlog p.radix/z.n) p.w:=p.radix_fine.le
  exact B35.move (g:=z.sharp) f (by linarith only [k])
end Scope
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
section
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel
universe w₁ w₂
private structure CapturePack (Γ: Type w₁) where
  data: Env Γ
  holds: (j: Stage) → (Sample → Γ) → Prop
  valid: ∃ j s,Models j data s ∧ holds j s
  move: ∀ {j s},holds j s → ∀ r: Reidx j,holds r.stage (fun i => s (r i))
private abbrev wdBase: CapturePack Unit where
  data:= empty
  holds _ _:= True
  valid:= ⟨.first,_,models_empty,trivial⟩
  move _ _:= trivial
private noncomputable abbrev wdPush {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Type w₂)
    {I: Obj.{w₂}} (x: I)
    (hr: ∀ j s,b.holds j s → Rep j I (fun i => F (s i)) := by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
    CapturePack (Sigma F) where
  data:= push _ F _ b.data x
  holds j u:= b.holds j (fun i => (u i).1) ∧ Rep j x (fun i => (u i).2)
  valid:= by
    obtain ⟨j,s,m,h⟩ := b.valid
    obtain ⟨r,y,k⟩ := (hr j s h).exists_rep x
    exact ⟨_,_,models_push _ _ _ _ _ _ _ (m.reidx r) k,b.move h r,k⟩
  move h r:= ⟨b.move h.1 r,h.2.reidx r⟩
private noncomputable abbrev wdRead {Γ: Type w₁} (b: CapturePack Γ) (F: Γ → Type w₂)
    (f: ∀ u,F u) {I: Obj.{w₂}}
    (hr: ∀ j s,b.holds j s → Rep j I (fun i => F (s i)) := by
      intro j s h
      try casesm* _ ∧ _
      solve_by_elim (maxDepth:= 32) [rep_std,rep_readType,models_push,models_empty,rep_read]) :
    I:= read _ F f b.data I (by
      obtain ⟨j,s,m,h⟩ := b.valid
      exact fits _ _ _ _ _ _ m (hr j s h))
end
open OAI.NumberTheory.RankCircuits.NSA.ShelfModel in
private theorem wdPoint {p: Prop}
    (s: {q: Sample → Prop // Tr .first p q} := by
      refine ⟨?_,?r⟩
      case r =>
        solve_by_elim (maxDepth:= 48) [tr_eq,tr_and,tr_or,tr_not,tr_arrow,tr_iff,
          tr_fact,tr_all,tr_ex,tr_nonempty,tr_std,tr_readProp,rep_read,rep_readType,
          models_push,models_assumeProof,models_empty,rep_std,Rep.reidx])
    (h: ∀ i,s.val i) : p :=
  Transfer.finish p _ s.property h
private theorem wdLaw.{u,v} {α: Sort u} {S: Space.{v}} [Law α S] {x: α}
    (h: ∀ I: Probe,Plot (fun _: I => x) := by
      intro I
      solve_by_elim (maxDepth:= 16) [Legal.plot,Legal.map,Plot.app,plot_fun,
        legal_ieval_const,legal_all,legal_fun,Legal.app]) : Legal x:= h
-- proof adaptations from cadamcat 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- OAI.NumberTheory.EllipticRank.Ambient.Sections.Crochet
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
open HX Obj NSA
namespace Crochet
variable {G: Scale} {k: Sig G} {C: HX G k} {A B: k.Wire}
set_option synthInstance.maxSize 2048 in
def via (Y T: C.Zone B) : C.Obj:= ⟨_,Y ⊔ T,T,le_sup_right⟩
set_option synthInstance.maxSize 2048 in
lemma legal_via : Legal (@via G k C) := by unfold via; exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → k.Wire) (a : Plot x) => plot_fun fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑J)) (x_1 : (j : NSA.Obj.El ↑J_1) → C.Zone (x (ieval r j))) (a : Plot x_1) => plot_fun fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1)) (x_2 : (j : NSA.Obj.El ↑J_2) → C.Zone (x (ieval r (ieval r_1 j)))) (a : Plot x_2) => Plot.app (Plot.app (Plot.app (Plot.app (legal_mk J_2) ((‹Plot x›.reindex r).reindex r_1)) (Plot.app (Plot.app (Plot.app (Zone.legal_sup J_2) ((‹Plot x›.reindex r).reindex r_1)) (‹Plot x_1›.reindex r_1)) ‹Plot x_2›)) ‹Plot x_2›) (plot_proof fun (i : NSA.Obj.El ↑J_2) => (fun {G : Scale} {k : Sig G} {C : HX G k} {B : k.Wire} (Y T : C.Zone B) => le_sup_right) (x_1 (ieval r_1 i)) (x_2 i))
set_option synthInstance.maxSize 2048 in
lemma enter (Y T: C.Zone B) : Descends Y.obj (via Y T) (Knobs.id _) :=
  ⟨Zone.image_le_iff.mpr (fun _ h => by erw [act_id]; exact (show Y ≤ (via Y T).num from le_sup_left) h),
    by change (⊥:C.Zone _).image _ ≤ _; erw [Zone.image_bot];exact bot_le⟩
set_option synthInstance.maxSize 2048 in
lemma approach {X: C.Zone A} {Y T: C.Zone B} {f: k.Arr A B} (h: X.image f ≤ Y ⊔ T) :
    Descends X.obj (via Y T) f:= ⟨h,by change (⊥:C.Zone _).image _ ≤ _; erw [Zone.image_bot];exact bot_le⟩
set_option synthInstance.maxSize 2048 in
lemma access {Y T: C.Zone B} (e: Y ⊓ T = ⊥) : (enter Y T).hom.Bijective:= by
  apply Hom.Injective.bijective
  · rw [Hom.injective_iff]
    intro x
    induction x using El.ind
    rename_i p h
    erw [Descends.hom_view,Obj.view_eq_zero,Obj.view_eq_zero,act_id]
    intro t
    exact (show Y ⊓ T ≤ Y.obj.den from e.le) (Zone.mem_inf.mpr ⟨h,t⟩)
  · rw [Zone.dim_obj]
    change (Y ⊔ T).dim - T.dim ≤ Y.dim
    have d:= Y.dim_inf_add_sup T
    rw [e,Zone.dim_bot] at d
    linarith
set_option synthInstance.maxSize 2048 in
def baste (X: C.Zone A) (Y T: C.Zone B) (f: k.Arr A B)
    (e: Y ⊓ T = ⊥) (h: X.image f ≤ Y ⊔ T) :
    Hom X.obj Y.obj :=
  ((enter Y T).hom.inv (access e)).comp (approach h).hom
set_option synthInstance.maxSize 2048 in
lemma legal_baste : Legal (@baste G k C) := by unfold baste; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_7) (Plot.app (Plot.app (Zone.legal_obj J_7) (((((((‹Plot x›.reindex r).reindex r_1).reindex r_2).reindex r_3).reindex r_4).reindex r_5).reindex r_6)) (((((‹Plot x_2›.reindex r_2).reindex r_3).reindex r_4).reindex r_5).reindex r_6))) (Plot.app (Plot.app (Plot.app (legal_via J_7) ((((((‹Plot x_1›.reindex r_1).reindex r_2).reindex r_3).reindex r_4).reindex r_5).reindex r_6)) ((((‹Plot x_3›.reindex r_3).reindex r_4).reindex r_5).reindex r_6)) (((‹Plot x_4›.reindex r_4).reindex r_5).reindex r_6))) (Plot.app (Plot.app (Zone.legal_obj J_7) ((((((‹Plot x_1›.reindex r_1).reindex r_2).reindex r_3).reindex r_4).reindex r_5).reindex r_6)) ((((‹Plot x_3›.reindex r_3).reindex r_4).reindex r_5).reindex r_6))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_inv J_7) (Plot.app (Plot.app (Zone.legal_obj J_7) ((((((‹Plot x_1›.reindex r_1).reindex r_2).reindex r_3).reindex r_4).reindex r_5).reindex r_6)) ((((‹Plot x_3›.reindex r_3).reindex r_4).reindex r_5).reindex r_6))) (Plot.app (Plot.app (Plot.app (legal_via J_7) ((((((‹Plot x_1›.reindex r_1).reindex r_2).reindex r_3).reindex r_4).reindex r_5).reindex r_6)) ((((‹Plot x_3›.reindex r_3).reindex r_4).reindex r_5).reindex r_6)) (((‹Plot x_4›.reindex r_4).reindex r_5).reindex r_6))) (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_7) (Plot.app (Plot.app (Zone.legal_obj J_7) ((((((‹Plot x_1›.reindex r_1).reindex r_2).reindex r_3).reindex r_4).reindex r_5).reindex r_6)) ((((‹Plot x_3›.reindex r_3).reindex r_4).reindex r_5).reindex r_6))) (Plot.app (Plot.app (Plot.app (legal_via J_7) ((((((‹Plot x_1›.reindex r_1).reindex r_2).reindex r_3).reindex r_4).reindex r_5).reindex r_6)) ((((‹Plot x_3›.reindex r_3).reindex r_4).reindex r_5).reindex r_6)) (((‹Plot x_4›.reindex r_4).reindex r_5).reindex r_6))) (Plot.app (Knobs.Coherent.legal_id J_7) (Plot.app (legal_wire J_7) (Plot.app (Plot.app (Zone.legal_obj J_7) ((((((‹Plot x_1›.reindex r_1).reindex r_2).reindex r_3).reindex r_4).reindex r_5).reindex r_6)) ((((‹Plot x_3›.reindex r_3).reindex r_4).reindex r_5).reindex r_6))))) (plot_proof fun i => enter (x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i))))) (x_4 (ieval r_4 (ieval r_5 (ieval r_6 i))))))) (plot_proof fun i => access (x_6 (ieval r_6 i))))) (Plot.app (Plot.app (Plot.app (Plot.app (Descends.legal_hom J_7) (Plot.app (Plot.app (Zone.legal_obj J_7) (((((((‹Plot x›.reindex r).reindex r_1).reindex r_2).reindex r_3).reindex r_4).reindex r_5).reindex r_6)) (((((‹Plot x_2›.reindex r_2).reindex r_3).reindex r_4).reindex r_5).reindex r_6))) (Plot.app (Plot.app (Plot.app (legal_via J_7) ((((((‹Plot x_1›.reindex r_1).reindex r_2).reindex r_3).reindex r_4).reindex r_5).reindex r_6)) ((((‹Plot x_3›.reindex r_3).reindex r_4).reindex r_5).reindex r_6)) (((‹Plot x_4›.reindex r_4).reindex r_5).reindex r_6))) ((‹Plot x_5›.reindex r_5).reindex r_6)) (plot_proof fun i => approach (x_7 i)))
set_option synthInstance.maxSize 2048 in
lemma baste_eq {X: C.Zone A} {Y T: C.Zone B} {f: k.Arr A B}
    (e: Y ⊓ T = ⊥) (h: X.image f ≤ Y ⊔ T) (l: X.image f ≤ Y) :
    baste X Y T f e h = X.map Y f l:= by
  apply Hom.ext; intro x
  apply (access e).1
  simp only [baste,Hom.comp_apply,Hom.apply_inv]
  induction x using El.ind
  unfold Zone.map
  erw [Descends.hom_view,Descends.hom_view,Descends.hom_view]
  congr 1
  exact (C.act_id _).symm
end Crochet
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Sections.Hem
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open HX NSA Growth Filter
open Square.Params
open scoped Classical
namespace Hem
variable (z: Sheets true)
set_option synthInstance.maxSize 2048 in
class Bound: Prop where
  unit_nonneg: 0 ≤ z.unit
  bound (x) : (z.v x).dim ≤ z.unit * z.B
  dim {x} : (0 ≤ x ∧ x ≤ z.bar) → (z.v x).dim = z.unit * z.G.res x
  height (x) : z.height (z.v x) = 0
  track {x y A} :
    (0 ≤ x ∧ x ≤ z.bar) → (0 ≤ y ∧ y ≤ z.bar) → z.OK A →
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.sharp.v (x + z.ht A) y) →
    (z.v x).image (z.track A) ≤ z.v y
  split {x y} {m: (fixed ℕ)} :
    (0 ≤ x ∧ x ≤ z.bar) → (0 ≤ y ∧ y ≤ z.bar) →
    0 < m → (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.sharp.v (z.logSize m) x) →
    (z.v x).dim + (z.v y).dim ≤
      (z.v x ⊔ (z.v y).image (z.track (z.natMat m))).dim
variable [Bound z] {x y w: (fixed ℝ)} {A: z.mat} {m: (fixed ℕ)}
omit [Bound z] in
private lemma wb26 (h:z.Width x):0≤x ∧ x≤z.bar:=by
  have g:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans_much h.2 z.gaps_d.2
  have t:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt g
  have l:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt z.on_u.2
  have p:=z.gaps.2.2.1
  rw [abs_of_nonneg h.1,abs_of_pos p] at t
  exact ⟨h.1,t.le⟩
omit [Bound z] in
private lemma within26 (h:0≤x ∧ x≤z.bar):z.G.Mod x:=
  (z.on_r.2.mono z.rG.le).of_between h.1 h.2
omit [Bound z] in
private lemma move26 (e:AlmostEq z.sharp.v (x+y) w) (d:AlmostEq z.sharp.v (z.logSize m) x):
    AlmostLE z.sharp.v (y+z.ht (z.natMat m)) w:=
  B35.combine d.le e.le (by linarith only [z.ht_natMat m])
omit [Bound z] in
private lemma moveOne26 (hy:0≤y) (e:AlmostEq z.sharp.v (x+y) w):
    AlmostLE z.sharp.v (x+z.ht 1) w:=by
  rw [z.ht_one,add_zero]
  exact (AlmostLE.of_le (le_add_of_nonneg_right hy)).trans e.le
set_option synthInstance.maxSize 2048 in
lemma track_pass (h: z.Pass x y A) :
    (z.v x).image (z.track A) ≤ z.v y :=
  Bound.track (wb26 z h.left) (wb26 z h.right) h.ok h.covers
set_option synthInstance.maxSize 2048 in
lemma dim_weld (hx: 0 ≤ x ∧ x ≤ z.bar) (hy: 0 ≤ y ∧ y ≤ z.bar)
    (hw: 0 ≤ w ∧ w ≤ z.bar) (d: (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.sharp.v (x + y) w)) :
    (z.v w).dim = (z.v x).dim + (z.v y).dim:= by
  rw [Bound.dim hw,Bound.dim hx,Bound.dim hy,← mul_add]
  congr 1
  rw [← Scale.res_add (within26 z hx) (within26 z hy)]
  exact ((Scale.res_eq_iff ((within26 z hx).add (within26 z hy)) (within26 z hw)).mpr
    (Scale.Tiny.mono d z.sharp_ge)).symm
set_option synthInstance.maxSize 2048 in
lemma weld (hx: 0 ≤ x ∧ x ≤ z.bar) (hy: 0 ≤ y ∧ y ≤ z.bar)
    (p: 0 < m) (e: (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.sharp.v (z.logSize m) x))
    (hw: 0 ≤ w ∧ w ≤ z.bar) (d: (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.sharp.v (x + y) w)) :
    z.v x ⊔ (z.v y).image (z.track (z.natMat m)) = z.v w:= by
  apply Zone.eq_of_le_of_dim_ge
  · apply sup_le _ (Bound.track hy hw (z.ok_natMat _) (move26 z d e))
    intro s a h
    simpa [z.track_one] using (Bound.track hx hw z.ok_one (moveOne26 z hy.1 d))
      (Zone.act_mem_image _ h)
  rw [dim_weld z hx hy hw d]
  exact Bound.split hx hy p e
set_option synthInstance.maxSize 2048 in
lemma apart (hx: 0 ≤ x ∧ x ≤ z.bar) (hy: 0 ≤ y ∧ y ≤ z.bar)
    (p: 0 < m) (e: (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.sharp.v (z.logSize m) x)) :
    z.v x ⊓ (z.v y).image (z.track (z.natMat m)) = ⊥ := by
  rw [← Zone.dim_eq_zero]
  refine le_antisymm ?_ (Zone.dim_nonneg _)
  linarith only [Bound.split hx hy p e,(z.v y).dim_image_le (z.track (z.natMat m)),
    (z.v x).dim_inf_add_sup ((z.v y).image (z.track (z.natMat m)))]
set_option synthInstance.maxSize 2048 in
def pad (y: (fixed ℝ)) : (fixed ℕ) := z.q.nat ^ z.step z.q y
omit [Bound z] in
set_option synthInstance.maxSize 2048 in
lemma pad_pos (y: (fixed ℝ)) : 0 < pad z y:= by
  have h:= z.q.nat_pos
  have pow26 (a b:Hy ℕ) (h:0<a):0<a^b:=by
    obtain ⟨j,x,y,u,v⟩:=pair_rep_hy a b
    apply (plt (pz _) (Lift.rep_map₂ (fun p q:ℕ=>p^q) u v)).mpr
    filter_upwards [(plt (pz _) u).mp h] with i p
    exact pow_pos p _
  exact pow26 _ _ h
omit [Bound z] in
set_option synthInstance.maxSize 2048 in
lemma pad_size (hy: 0 ≤ y) : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.sharp.v (z.logSize (pad z y)) y) := by
  rw [pad,z.logSize_power]
  exact z.step_sharp z.q_mem hy
set_option synthInstance.maxSize 2048 in
def tail (y: (fixed ℝ)) : z.C.Zone z.w :=
  (z.v (z.bar-y)).image (z.track (z.natMat (pad z y)))
omit [Bound z] in
set_option synthInstance.maxSize 2048 in
theorem legal_tail: Legal (tail z):=by
  refine legal_fun fun I y h => ?_
  have p:Plot (fun i=>z.step z.q (y i)):=
    plot_read _ _ _ (plot_push _ _ (legal_auto _ I) h)
  have m:Plot (fun i=>pad z (y i)):=
    Lift.plot_map₂ (fun n k:ℕ=>n^k) (legal_auto z.q.nat I) p
  have n:Plot (fun i=>z.k.nn (pad z (y i))):=
    plot_read _ _ _ (plot_push _ _ (legal_auto _ I) m)
  have q:Plot (fun i=>z.natMat (pad z (y i))):=
    plot_read _ _ _ (plot_push _ _ (plot_push _ _ (legal_auto _ I) n) (legal_auto 1 I))
  exact (((Zone.legal_image.map (legal_auto z.w I)).app (legal_auto z.w I)).app
    (z.legal_v.map (Lift.plot_map₂ (fun a b:ℝ=>a-b) (legal_auto z.bar I) h))).app (z.legal_track.map q)
def Ready (x y: (fixed ℝ)) (A: z.mat) :=
  (0 ≤ x ∧ x ≤ z.bar) ∧ (0 ≤ y ∧ y ≤ z.bar) ∧ z.OK A ∧ x + z.ht A ≤ z.bar
omit [Bound z] in
set_option synthInstance.maxSize 2048 in
lemma ready (h: z.Pass x y A) : Ready z x y A :=
  ⟨wb26 z h.left,wb26 z h.right,h.ok,by
    have q:z.sharp.Tiny (max (x+z.ht A-y) 0):=h.covers
    have t: |max (x+z.ht A-y) 0| < |(1:Hy ℝ)|:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt q
    rw [abs_one,abs_of_nonneg (le_max_right ..)] at t
    have k:=wb26 z (x:=y+1) ⟨add_nonneg h.right.1 zero_le_one,h.right.2.add z.d.mod_one⟩
    linarith only [(le_max_left _ _).trans t.le,k.2]⟩
set_option synthInstance.maxSize 2048 in
lemma reserve (h: Ready z x y A) :
    z.v y ⊓ tail z y = ⊥ ∧ (z.v x).image (z.track A) ≤ z.v y ⊔ tail z y:= by
  obtain ⟨hx,hy,k,n⟩ := h
  have hy' : 0 ≤ z.bar-y ∧ z.bar-y ≤ z.bar:= ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩
  have b: 0 ≤ z.bar ∧ z.bar ≤ z.bar:= ⟨hy.1.trans hy.2,le_rfl⟩
  refine ⟨apart z hy hy' (pad_pos z y) (pad_size z hy.1),?_⟩
  rw [tail,weld z hy hy' (pad_pos z y) (pad_size z hy.1) b (by rw [add_sub_cancel];exact AlmostEq.refl _)]
  exact Bound.track hx b k (AlmostLE.of_le n)
end Hem
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Sections.VerticalStitch
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open HX NSA Growth
open Square.Params
open scoped Classical
namespace Hem
variable (z: Sheets true)
variable [Bound z] {x y w: (fixed ℝ)} {A: z.mat}
def vx (x y: (fixed ℝ)) (A: z.mat) : Hom (z.V x) (z.V y) :=
  if h: Ready z x y A then
    Crochet.baste _ _ _ _ (reserve z h).1 (reserve z h).2
  else 0
omit [Bound z] in
private lemma lready26:Legal (Ready z):=by
  refine legal_fun fun _ _ a => plot_fun fun _ u _ b => plot_fun fun I v x c => ?_
  have A:=(a.reindex u).reindex v
  have B:=b.reindex v
  have m:Plot (fun i=>z.OK (x i)):=plot_readProp _ _ (plot_push _ _ (legal_auto _ I) c)
  have n:Plot (fun i=>NF.ht (x i)):=plot_read _ _ _ (plot_push _ _ (legal_auto _ I) c)
  have k:=Lift.plot_map₂ (fun a b:ℝ=>a/b) n (legal_auto (z.n:Hy ℝ) I)
  have l {x y:I→Hy ℝ} (a:Plot x) (b:Plot y):Plot (fun i=>x i≤y i):=
    legal_truth.map (Lift.plot_map₂ (fun a b:ℝ=>a≤b) a b)
  have r {x:I→Hy ℝ} (a:Plot x):Plot (fun i=>0≤x i ∧ x i≤z.bar):=
    (legal_and.map (l (legal_auto 0 I) a)).app (l a (legal_auto z.bar I))
  exact (legal_and.map (r A)).app ((legal_and.map (r B)).app ((legal_and.map m).app
    (l (Lift.plot_map₂ (fun a b:ℝ=>a+b) A k) (legal_auto z.bar I))))
theorem legal_vx: Legal (vx z):=by
  refine legal_fun fun _ _ a => plot_fun fun _ u _ b => plot_fun fun I v x c => ?_
  have A:=(a.reindex u).reindex v
  have B:=b.reindex v
  refine plot_dite (((lready26 z).map A).app B |>.app c) ?_ ?_
  · refine plot_fun fun J r _ h=>?_
    have t:=(((((Crochet.legal_baste.map (legal_auto z.w J)).app (legal_auto z.w J)).app
      (z.legal_v.map (A.reindex r))).app (z.legal_v.map (B.reindex r))).app
      ((legal_tail z).map (B.reindex r))).app (z.legal_track.map (c.reindex r))
    exact (t.app (plot_proof _)).app (plot_proof _)
  · exact plot_fun fun _ r _ _ => ((Hom.legal_zero.map (z.legal_V.map A)).app (z.legal_V.map B)).reindex r
lemma vx_map (h: z.Pass x y A) :
    vx z x y A = (z.v x).map _ _ (track_pass z h) := by
  erw [vx,dite_eq_left (ready z h)]
  exact Crochet.baste_eq ..
lemma reserve_red {p: HPrime} (hp: z.Has p) (h: Ready z x y A) :
    z.Q.red p (z.v y) ⊓ z.Q.red p (tail z y) = ⊥ ∧
    (z.Q.red p (z.v x)).image (z.track A) ≤ z.Q.red p (z.v y) ⊔ z.Q.red p (tail z y) := by
  have v: z.Q.ht (z.v y) = 0:= Bound.height y
  have t: z.Q.ht (tail z y) = 0 :=
    le_antisymm ((z.Q.ht_image_le ..).trans (Bound.height _).le) (z.Q.ht_nonneg _)
  rw [← z.Q.red_sup v t hp,← z.Q.red_inf v t hp,(reserve z h).1,z.Q.red_bot]
  exact ⟨rfl,z.Q.red_carries _ _ _ _ (reserve z h).2⟩
def vy₂ (p: HPrime) (x y: (fixed ℝ)) (A: z.mat) : Hom (z.V₂ x p) (z.V₂ y p) :=
  if h: z.Has p ∧ Ready z x y A then
    Crochet.baste _ _ _ _ (reserve_red z h.1 h.2).1 (reserve_red z h.1 h.2).2
  else 0
def vy (p: HPrime) (x y: (fixed ℝ)) (A: z.mat) : Hom (z.Vy x p) (z.Vy y p) :=
  (vy₂ z p x y A).crop (z.B/2) z.B
theorem legal_vy₂:Legal (vy₂ z):=by
  refine legal_fun fun _ _ p => plot_fun fun _ r _ a => plot_fun fun _ u _ b => plot_fun fun I v x c => ?_
  have A:=(a.reindex u).reindex v
  have B:=b.reindex v
  have P:=((p.reindex r).reindex u).reindex v
  have m:Legal z.Has:=legal_fun fun J _ h => plot_readProp _ _ (plot_push _ _ (legal_auto _ J) h)
  refine plot_dite ((legal_and.map (m.map P)).app ((((lready26 z).map A).app B).app c)) ?_ ?_
  · refine plot_fun fun J s _ h => ?_
    have l:=(z.legal_red₂.map (P.reindex s)).app (legal_auto z.w J)
    have t:=(((((Crochet.legal_baste.map (legal_auto z.w J)).app (legal_auto z.w J)).app
      (l.app (z.legal_v.map (A.reindex s)))).app (l.app (z.legal_v.map (B.reindex s)))).app
      (l.app ((legal_tail z).map (B.reindex s)))).app (z.legal_track.map (c.reindex s))
    exact (t.app (plot_proof _)).app (plot_proof _)
  · exact plot_fun fun _ s _ _ => ((Hom.legal_zero.map ((z.legal_V₂.map A).app P)).app
      ((z.legal_V₂.map B).app P)).reindex s
theorem legal_vy :Legal (vy z) := by unfold vy; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_crop J_3) (Plot.app (Plot.app (Sheets.legal_V₂ z J_3) ((a_1.reindex r_1).reindex r_2)) (((a.reindex r).reindex r_1).reindex r_2))) (Plot.app (Plot.app (Sheets.legal_V₂ z J_3) (a_2.reindex r_2)) (((a.reindex r).reindex r_1).reindex r_2))) (legal_auto (B z.toParams / 2) J_3)) (legal_auto (B z.toParams) J_3)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_vy₂ z J_3) (((a.reindex r).reindex r_1).reindex r_2)) ((a_1.reindex r_1).reindex r_2)) (a_2.reindex r_2)) a_3)
lemma vy₂_map {p} (hp: z.Has p) (h: z.Pass x y A) :
    vy₂ z p x y A =
      (z.Q.red p (z.v x)).map _ _ (z.Q.red_carries _ _ _ _ (track_pass z h)) := by
  erw [vy₂,dite_eq_left (And.intro hp (ready z h))]
  exact Crochet.baste_eq ..
lemma radix {m: (fixed ℕ)}
    (hx: z.Width x) (hy: z.Width y) (hw: z.Width w)
    (p: 0 < m) (d: (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.sharp.v (x + y) w)) (e: (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.sharp.v (z.logSize m) x)) :
    ((vx z x w 1).copair (vx z y w (z.natMat m))).Bijective:= by
  rw [vx_map z (show z.Pass x w 1 from ⟨hx,hw,z.ok_one,moveOne26 z hy.1 d⟩),
    vx_map z (show z.Pass y w (z.natMat m) from ⟨hy,hw,z.ok_natMat m,move26 z d e⟩)]
  apply Hom.Surjective.bijective
  · rw [Hom.surjective_iff]
    intro c
    have h:(z.v x ⊔ (z.v y).image (z.track (z.natMat m))).contains ((z.v w).val c):= by
      rw [weld z (wb26 z hx) (wb26 z hy) p e (wb26 z hw) d]
      exact Zone.val_mem ..
    obtain ⟨a,ha,b,hb,k⟩ := Zone.mem_sup.mp h
    obtain ⟨b,bm,rfl⟩ := Zone.mem_image.mp hb
    refine ⟨.pair ((z.v x).obj.view a ha) ((z.v y).obj.view b bm),?_⟩
    apply (z.v w).val_inj.mp
    erw [Hom.copair_apply,Obj.El.fst_pair,Obj.El.snd_pair,Zone.val_add,Zone.val_map,Zone.val_map]
    erw [Zone.val_view,Zone.val_view,z.track_one,act_id];exact k
  · change (Obj.prod (z.v x).obj (z.v y).obj).dim ≤ (z.v w).obj.dim
    simp only [Obj.dim_prod,Zone.dim_obj,dim_weld z (wb26 z hx) (wb26 z hy) (wb26 z hw) d,le_refl]
end Hem
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.EllipticRank.Ambient.Sections.SectionSeal
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
open HX NSA Growth
open Square.Params
open scoped Classical
namespace Hem
variable (z: Sheets true)
def stub [Bound z] : Printing z where
  permit:= (wdRead (wdPush (wdPush wdBase (fun _ => Square.StationField) z.k) (fun _ => Type) z.L) (fun η => Stamp → (p: Nat.Primes) → Gauge → Gauge → (FinEmb η.1.2.K p → (η.1.2.K ≃ₐ[ℚ] η.1.2.K) → Matrix η.2 η.2 η.1.2.K) → Prop) (fun _ => fun _ _ _ _ _ => False) (by
    intro j s h
    exact rep_readType _ _ _ _ (models_push _ (fun _=>Type) _ _ z.L _ _
      (models_push _ (fun _=>Square.StationField) _ _ z.k _ _ models_empty h.1.2) h.2)))
  vx:= vx z
  vy₂:= vy₂ z
  vy:= vy z
  ev _ _:= 0
  br _ _:= 0
  res _ _:= 0
  rad _ _:= 0
  Y _ _ _:= (⊥ : z.H.Zone z.w).obj
  ey _ _ _:= 0
  resY _ _ _ _:= 0
  radY _ _ _ _:= 0
  fly _ _ _ _ _:= 0
  cost _ _ _:= 0
  Y₂ _ _:= (⊥ : z.H.Zone z.w).obj
  ey₂ _ _ _:= 0
  ver₂ _ _ _:= 0
  res₂ _ _ _:= 0
  tray _ _ _ _:= ⊥
  pour _ _ _ _:= 0
  Lens _ _ _:= (⊥ : z.H.Zone z.w).obj
  lo _ _ _:= 0
  hi _ _ _:= 0
  focus _ _ _ _ _:= 0
  beam _ _ _ _ _:= 0
  cut _ _ _:= 0
  arc _ _ _ _:= 0
  legal_vx:= by exact fun I => legal_vx z I
  legal_vy₂:= by exact fun I => legal_vy₂ z I
  legal_vy:= by exact fun I => legal_vy z I
  legal_ev:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Hom.legal_zero J_1) (Plot.app (Sheets.legal_V z J_1) ‹Plot x_1›)) (Plot.app (Sheets.legal_X z J_1) (‹Plot x›.reindex r))
  legal_br:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Hom.legal_zero J_1) (Plot.app (Sheets.legal_X z J_1) (‹Plot x›.reindex r))) (Plot.app (Sheets.legal_X z J_1) (‹Plot x›.reindex r))
  legal_res:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Hom.legal_zero J_1) (Plot.app (Sheets.legal_X z J_1) (‹Plot x›.reindex r))) (Plot.app (Sheets.legal_X z J_1) ‹Plot x_1›)
  legal_rad:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Hom.legal_zero J_1) (Plot.app (Sheets.legal_X z J_1) (‹Plot x›.reindex r))) (Plot.app (Sheets.legal_X z J_1) (‹Plot x›.reindex r))
  legal_Y:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto (Zone.obj ⊥) J
  legal_ey:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x_1 a => Plot.app (Plot.app (Hom.legal_zero J) (Plot.app (Plot.app (Sheets.legal_Vy z J) ‹Plot x_1›) (‹Plot x›.reindex r))) (legal_auto (Zone.obj ⊥) J)
  legal_resY:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => plot_fun fun J_2 r x a => legal_auto 0 J_2
  legal_radY:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => plot_fun fun J_2 r x a => legal_auto 0 J_2
  legal_fly:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => legal_auto 0 J_3
  legal_cost:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto 0 J
  legal_Y₂:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => legal_auto (Zone.obj ⊥) J_1
  legal_ey₂:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x_1 a => Plot.app (Plot.app (Hom.legal_zero J) (Plot.app (Plot.app (Sheets.legal_V₂ z J) ‹Plot x_1›) (‹Plot x›.reindex r))) (legal_auto (Zone.obj ⊥) J)
  legal_ver₂:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto 0 J
  legal_res₂:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto 0 J
  legal_tray:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => plot_fun fun J_2 r x a => legal_auto ⊥ J_2
  legal_pour:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => plot_fun fun J_2 r x a => legal_auto 0 J_2
  legal_Lens:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto (Zone.obj ⊥) J
  legal_lo:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto 0 J
  legal_hi:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => legal_auto 0 J
  legal_focus:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => plot_fun fun J_2 r x a => plot_fun fun J r x a => legal_auto 0 J
  legal_beam:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x a => plot_fun fun J r x a => plot_fun fun J_2 r x_1 a => plot_fun fun J_3 r_1 x_2 a => legal_auto 0 J_3
  legal_cut:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Hom.legal_zero J_2) (Plot.app (Plot.app (Sheets.legal_Vy z J_2) (‹Plot x_1›.reindex r_1)) ((‹Plot x›.reindex r).reindex r_1))) (Plot.app (Plot.app (Sheets.legal_Vy z J_2) ‹Plot x_2›) ((‹Plot x›.reindex r).reindex r_1))
  legal_arc:= by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Hom.legal_zero J_3) (Plot.app (Plot.app (Sheets.legal_Vy z J_3) ((‹Plot x_1›.reindex r_1).reindex r_2)) (((‹Plot x›.reindex r).reindex r_1).reindex r_2))) (Plot.app (Plot.app (Sheets.legal_Vy z J_3) ((‹Plot x_1›.reindex r_1).reindex r_2)) (((‹Plot x›.reindex r).reindex r_1).reindex r_2))
theorem page [Bound z] : SectionPage ⟨z,stub z⟩ where
  unit_nonneg:= Bound.unit_nonneg
  dim_V_mass {x} h:= by
    change (z.v x).obj.dim = _
    rw [Zone.dim_obj]
    change z.Width _ at h
    exact Bound.dim (wb26 z h)
  dim_V_bound_mass x:= by
    change (z.v x).obj.dim ≤ _
    rw [Zone.dim_obj]
    exact Bound.bound _
  ht_v:= Bound.height
  ht_den:= z.Q.ht_bot
  vx_desc h:= ⟨Zone.desc_map _ _ _ (track_pass z h),vx_map z h⟩
  vy₂_desc hp h :=
    ⟨Zone.desc_map _ _ _ (z.Q.red_carries _ _ _ _ (track_pass z h)),vy₂_map z hp h⟩
  slice_vy {p x y A} _ _:= by
    refine ⟨Hom.carries_rollIm ..,?_⟩
    apply Hom.ext; intro t
    rw [Hom.comp_apply,Hom.comp_apply]
    exact (Hom.crop_proj _ _ (vy₂ z p x y A) t).symm
  vx_radix:= radix z
end Hem
end Casting
end EllipticRank
end NumberTheory
end OAI
end
end
-- OAI.NumberTheory.RankCircuits.Square.STA.Halves
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle
namespace Slot
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
structure Halves (s: Slot) (c: (fixed ℝ)) (l r: Slot) : Prop where
  la: l.a = s.a
  lb: l.b = c
  lt: l.t = s.t
  ra: r.a = c
  rb: r.b = s.b
  rt: r.t = s.t
set_option maxHeartbeats 650000 in
theorem exists_halves {s: Slot} {c} (a: s.a < c) (b: c < s.b) :
    ∃ l r,s.Halves c l r:= by
  have pos: 0 < c:= s.a_pos.trans a
  let L:= HB.mk s.a c s.a_pos a
  let R:= HB.mk c s.b pos b
  have hl:L.b≤2*L.a:=by rw [show L.b=c from HB.b_mk ..,show L.a=s.a from HB.a_mk ..];exact b.le.trans s.b_le
  have hr:R.b≤2*R.a:=by rw [show R.b=s.b from HB.b_mk ..,show R.a=c from HB.a_mk ..];exact s.b_le.trans (mul_le_mul_of_nonneg_left a.le zero_le_two)
  refine ⟨mk L s.t s.t_pos hl,mk R s.t s.t_pos hr,?_⟩
  constructor <;> simp only [L,R,Slot.a,Slot.b,I_mk,t_mk,HB.a_mk,HB.b_mk]
namespace Halves
variable {s l r: Slot} {c: (fixed ℝ)} (h: s.Halves c l r)
include h
theorem left: l ≤ s:= by
  rw [le_def,HB.subset]
  exact ⟨⟨h.la.ge,h.lb.le.trans (h.ra.ge.trans (r.I.lt.le.trans h.rb.le))⟩,h.lt.le⟩
theorem right: r ≤ s:= by
  rw [le_def,HB.subset]
  exact ⟨⟨h.la.ge.trans (l.I.lt.le.trans (h.lb.le.trans h.ra.ge)),h.rb.le⟩,h.rt.le⟩
theorem nu: l.nu + r.nu = s.nu:= by
  rw [Slot.nu,Slot.nu,Slot.nu,h.la,h.lb,h.ra,h.rb,h.lt,h.rt,
    ← mul_add,sub_add_sub_cancel]
end Halves
private theorem log_part (s t: Slot) :
    hlog (2/t.ell) ≤ hlog (2/s.ell) + s.ell/t.ell/2:= by
  have hs:= s.ell_pos
  have ht:= t.ell_pos
  generalize s.ell = x,t.ell = y at *
  revert hs ht; refine (ask (ad (ad start x) y) _).use ?_; rintro ⟨⟨_,x⟩,y⟩ hs ht
  change 0 < (x:ℝ) at hs; change 0 < (y:ℝ) at ht
  change Real.log (2/y) ≤ Real.log (2/x) + x/y/2
  have hx: 0 < x/y:= div_pos hs ht
  have h:= Real.log_le_sub_one_of_pos (show 0 < x/y/2 by positivity)
  have two: (0: ℝ) < 2:= by norm_num
  rw [Real.log_div hx.ne' two.ne',Real.log_div hs.ne' ht.ne'] at h
  norm_num
  rw [Real.log_div two.ne' ht.ne',Real.log_div two.ne' hs.ne']
  linarith [Real.log_le_sub_one_of_pos two]
private theorem extra {s t: Slot} (h: t ≤ s) : t.nu * (s.ell/t.ell/2) ≤ s.nu:= by
  rw [le_def,HB.subset] at h
  calc
    _ ≤ (s.t*t.ell/t.a) * (s.ell/t.ell/2) := by
      apply mul_le_mul_of_nonneg_right _ (half_pos (div_pos s.ell_pos t.ell_pos)).le
      exact t.nu_bounds.2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h.2 t.ell_pos.le) t.a_pos.le)
    _ = s.mu / (2*t.a) := by
      unfold mu
      field_simp [t.ell_pos.ne']
    _ ≤ s.mu / s.b:= by
      exact div_le_div_of_nonneg_left s.mu_pos.le s.b_pos (s.b_le.trans (mul_le_mul_of_nonneg_left h.1.1 zero_le_two))
    _ ≤ _:= s.nu_bounds.1
theorem self_part {s t: Slot} (h: t ≤ s) :
    t.self ≤ s.t * t.nu * hlog (2/s.ell) + 2 * s.self:= by
  have pos: 0 ≤ hlog (2/t.ell) := by
    have q:1 ≤ 2/t.ell:=(le_div_iff₀ t.ell_pos).mpr (by rw [one_mul];exact t.ell_lt.le.trans one_le_two)
    generalize 2/t.ell = x at *;revert q;refine (ask (ad start x) _).use ?_; rintro ⟨_,x⟩ q
    exact Real.log_nonneg q
  calc
    _ ≤ s.t * t.nu * (hlog (2/s.ell) + s.ell/t.ell/2) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right ((t.le_def s).mp h).2 t.nu_pos.le)
        (log_part s t) pos (mul_nonneg s.t_pos.le t.nu_pos.le)
    _ ≤ _:= by
      rw [mul_add]
      refine add_le_add le_rfl ?_
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (extra h) s.t_pos.le).trans (by linarith [s.self_bounds.1])
theorem Halves.self_bound {s l r: Slot} {c: (fixed ℝ)} (h: s.Halves c l r) :
    l.self + r.self ≤ 5 * s.self:= by
  have k:= add_le_add (self_part h.left) (self_part h.right)
  rw [add_add_add_comm,← add_mul,← mul_add,h.nu,← self] at k
  linarith
end Slot
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Square.STA.Fork
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle
namespace Fork
variable {G: Scale} {κC: HX.Sig G} {C: HX G κC}
  {X Y Z: C.Obj} {f: Hom X Y} {g: Hom X Z} {D: Hom X X}
structure Shows (k: Hom X (Obj.prod Y Z)) (D: Hom X X) : Prop where
  bij: k.Bijective
  left: k.comp D = ((Hom.id _).prod 0).comp k
theorem combine (bf: f.Surjective) (bg: g.Surjective)
    (kf: f.ker = D.ker) (kg: g.ker = (Hom.id _ - D).ker)
    (cf: f.comp D = f) (cg: g.comp D = 0) :
    Shows (f.pair g) D:= by
  have ef {o} (x: X.El o) : f (D x) = f x:= by simpa using Hom.congr cf x
  have eg {o} (x: X.El o) : g (D x) = 0:= by simpa using Hom.congr cg x
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro o x y h
    have h0: (f.pair g) (x-y) = 0:= by simp only [Hom.apply_sub,h,sub_self]
    have a: f.ker.contains (x-y):= by
      rw [Hom.mem_ker]
      simpa using congrArg (fun v => v.fst) h0
    have b: g.ker.contains (x-y):= by
      rw [Hom.mem_ker]
      simpa using congrArg (fun v => v.snd) h0
    rw [kf,Hom.mem_ker] at a
    rw [kg,Hom.mem_ker,Hom.sub_apply,a,sub_zero,Hom.id_apply,sub_eq_zero] at b
    exact b
  · intro o z
    obtain ⟨x,hx⟩ := bf z.fst
    obtain ⟨y,hy⟩ := bg z.snd
    refine ⟨D x + (y-D y),?_⟩
    apply Obj.El.ext <;> simp [ef,eg,hx,hy]
  · apply Hom.ext;intro x;apply Obj.El.ext <;> simp [ef,eg]
variable {s l r: Slot} {c: (fixed ℝ)}
theorem radial {P: RadialView X} {L: RadialView Y} {R: RadialView Z}
    (h: s.Halves c l r)
    (hp: P.On s.a s.b) (hl: L.On l.a l.b) (hr: R.On r.a r.b)
    (bf: f.Surjective) (bg: g.Surjective)
    (kf: f.ker = (P.slice l.a l.b).ker)
    (kg: g.ker = (P.slice r.a r.b).ker)
    (cf: f.comp (P c) = (L c).comp f)
    (cg: g.comp (P c) = (R c).comp g) :
    Shows (f.pair g) (P c) := by
  rw [h.la,h.lb,hp.slice_left] at kf
  rw [h.ra,h.rb,RadialView.slice,hp.right] at kg
  refine combine bf bg kf kg ?_ ?_
  · rw [cf,hl.of_ge h.lb.le,Hom.id_comp]
  · rw [cg,hr.of_le h.ra.ge];apply Hom.ext;intro x;simp
end Fork

namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z: Station)
  {s t: Slot} {x y: (fixed ℝ)} {p: HPrime} {M N: Swatch}
variable {l r: Slot} {c: (fixed ℝ)}
theorem fork (hs: z.Live s) (h: s.Halves c l r) :
    Fork.Shows ((z.res s l).pair (z.res s r)) (z.rad s c) :=
  Fork.radial h
    (z.rad_sized hs).toOn (z.rad_sized (hs.mono h.left)).toOn (z.rad_sized (hs.mono h.right)).toOn
    (z.res_surj hs h.left) (z.res_surj hs h.right)
    (z.ker_res hs h.left h.lt) (z.ker_res hs h.right h.rt)
    (z.res_rad hs h.left _) (z.res_rad hs h.right _)
theorem forkY (hs: z.Live s) (h: s.Halves c l r)
    (hp: z.Has p) {m} (hm: z.Valid m) :
    Fork.Shows ((z.resY s l p m).pair (z.resY s r p m)) (z.radY s p m c) :=
  Fork.radial h (z.radY_on hs hp hm)
    (z.radY_on (hs.mono h.left) hp hm) (z.radY_on (hs.mono h.right) hp hm)
    (z.resY_surj_thick hs h.left hp hm h.lt) (z.resY_surj_thick hs h.right hp hm h.rt)
    (z.ker_resY hs h.left hp hm h.lt) (z.ker_resY hs h.right hp hm h.rt)
    (z.resY_radY hs h.left hp hm _) (z.resY_radY hs h.right hp hm _)
theorem slot_spec_rad (hs: z.Live s) (hp: z.Has p) (x y: (fixed ℝ))
    (hm: z.Valid (M p)) (c: (fixed ℝ)) :
    (z.slot s x M).Spec (z.slot s y M) p (z.rad s c) (z.radY s p (M p) c) := by
  rcases le_or_gt c s.a with h|a
  · rw [(z.rad_sized hs).of_le h,(z.radY_on hs hp hm).of_le h]
    exact spec_zero _ _ hp
  rcases le_or_gt s.b c with h|b
  · rw [(z.rad_sized hs).of_ge h,(z.radY_on hs hp hm).of_ge h]
    exact z.slot_spec_id hs hp x y hm
  obtain ⟨l,r,h⟩ := Slot.exists_halves a b
  have f (w) := (z.slot_spec_res hs h.left hp w 0 hm).pair (z.slot_spec_res hs h.right hp w 0 hm)
  have j:= z.forkY hs h hp hm
  apply (f y).via_mono j.bij.1
  rw [(z.fork hs h).left,j.left]
  exact ((spec_id (z.slot l 0 M) hp).prod (spec_zero (z.slot r 0 M) (z.slot r 0 M) hp)).comp (f x)
theorem home_spec_rad (hs: z.Live s) (hp: z.Has p)
    {m} (hm: z.Valid m) (c: (fixed ℝ)) :
    (z.home s m).Spec (z.home s m) p (z.rad s c) (z.radY s p m c) :=
  z.slot_spec_rad (M:= .const m) hs hp 0 0 hm c
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Square.STA.Dyad
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX HX.Obj Yard Curve Curve.Bundle
namespace Station
open Params Chassis Sheets Plates Trial Factory
open NSA.Pin21 hiding ask im ad
open NSA.Pin25 ShelfModel Filter NSA.Lift
variable (z: Station)
private theorem thicken {n x: ℝ} (hn: 0 < n) (hx: 0 < x) :
    ∃ y,x ≤ y ∧ y ≤ 2*x ∧ ∃ k: ℕ,⌈n*y⌉₊ = 2^k:= by
  rcases le_total (n*x) 1 with h|h
  · refine ⟨x,le_rfl,by linarith,0,?_⟩
    simpa [Nat.ceil_eq_iff] using And.intro (mul_pos hn hx) h
  obtain ⟨k,l,r⟩ := exists_nat_pow_near h (by norm_num: (1:ℝ)<2)
  refine ⟨2^(k+1)/n,(le_div_iff₀' hn).mpr r.le,(div_le_iff₀' hn).mpr ?_,k+1,?_⟩
  · rw [pow_succ]; linarith
  · rw [mul_div_cancel₀ _ hn.ne']
    simpa using Nat.ceil_natCast (R:= ℝ) (2^(k+1))
theorem dyad_above (s: Slot) : ∃ t,s ≤ t ∧ t.I = s.I ∧ t.t ≤ 2*s.t ∧ z.Dyad t:= by
  have hn: 0 < (z.n: (fixed ℝ)) := z.on_n.1
  unfold Dyad
  obtain ⟨j,S,N,u,v⟩:=pair_rep_hy s z.n
  refine (tr_ex _ _ _ (fun i t=>S i ≤ t ∧ t.toBand=(S i).toBand ∧ t.t≤2*(S i).t ∧
    ∃ k:ℕ,t.m (N i)=2^k) (rep_std j Stamp) ?_).mpr ?_
  · intro t r T w
    have a:=u.reidx r
    have b:=v.reidx r
    refine tr_and _ _ _ _ (rep_truth (rep_map₂ (fun x y:Stamp=>x≤y) a w)) ?_
    refine tr_and _ _ _ _ (tr_eq _ _ _ _ _ _ (rep_map Stamp.toBand w) (rep_map Stamp.toBand a)) ?_
    refine tr_and _ _ _ _ (ple (rep_map Stamp.t w) (pm (rep_std r.stage (2:ℝ)) (rep_map Stamp.t a))) ?_
    exact tr_ex _ _ _ _ (rep_std _ ℕ) (fun _ q _ e=>
      tr_eq _ _ _ _ _ _ (rep_map₂ Stamp.m (w.reidx q) (b.reidx q)) (ppow (rep_std q.stage (2:ℕ)) e))
  · filter_upwards [(plt (pz _) (phnat (α:=ℝ) v)).mp hn] with i p
    obtain ⟨y,l,u,d⟩:=thicken p (S i).t_pos
    exact ⟨⟨(S i).toBand,y,(S i).t_pos.trans_le l,(S i).b_le⟩,⟨fun _ h=>h,l⟩,rfl,u,d⟩
theorem dyad_above_cost {s: Slot} (hs: s.Mod z.u) :
    ∃ t,s ≤ t ∧ t.Mod z.u ∧ z.tax t ≤ 4 * z.tax s ∧ z.Dyad t:= by
  obtain ⟨t,h,i,j,d⟩ := z.dyad_above s
  refine ⟨t,h,?_,?_,d⟩
  · unfold Slot.Mod Slot.a
    rw [i];exact ⟨hs.1,hs.2.1,B35.down (hs.2.2.add hs.2.2) t.t_pos.le (by rw [← two_mul];exact j)⟩
  have e: z.tax t = (t.t / s.t)^2 * z.tax s:= by
    unfold tax Slot.self Slot.nu Slot.a Slot.b Slot.ell
    rw [i]; field_simp [s.t_pos.ne']
  rw [e]
  have l: t.t / s.t ≤ 2:= (div_le_iff₀ s.t_pos).mpr j
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (add_nonneg (zero_le_one.trans z.bound_K0.1) zero_le_two) s.self_pos.le)
  exact (pow_le_pow_left₀ (div_pos t.t_pos s.t_pos).le l 2).trans (by norm_num)
end Station
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Lens.LocalNat
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
open OAI.NumberTheory.RankCircuits.NSA.Pin21 hiding ask im ad
open OAI.NumberTheory.RankCircuits.NSA.Pin25
open Filter ShelfModel
private lemma fm26 (n:ℕ) (f:ℕ→ℝ) (p:0<n):∃ i<n,(n:ℝ)*(f (i+1)-f i)≤f n-f 0:=by
  obtain ⟨i,hi,low⟩ := Finset.exists_min_image (Finset.range n)
    (fun i => f (i+1)-f i) ⟨0,Finset.mem_range.mpr p⟩
  refine ⟨i,Finset.mem_range.mp hi,?_⟩
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_range_sub] using Finset.sum_le_sum low
variable {g G: Scale} {a c x: (fixed ℝ)}
theorem Legal.nat_step {F: (fixed ℕ) → G.R} (lf: Legal F) {n: (fixed ℕ)}
    (p: 0 < n) (m: G.Mod n) :
    ∃ i: (fixed ℕ),i < n ∧ G.res n * (F (i+1) - F i) ≤ F n - F 0:= by
  have a:=OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans_much m G.below
  obtain ⟨f,mf,w⟩ := lf.liftNat (n:=n) (Grow.base_of_le (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much.abs_lt a).le)
  have h: ∃ i: (fixed ℕ),i < n ∧ (n: (fixed ℝ)) * (f (i+1) - f i) ≤ f n - f 0:= by
    obtain ⟨j,N,k⟩:=exists_rep_hy n
    obtain ⟨r,F,y⟩:=(rep_arr (rep_std j ℕ) (rep_std j ℝ)).exists_rep f
    have k:=k.reidx r
    refine (tr_ex _ _ _ (fun t i => i < N (r t) ∧
      (N (r t):ℝ)*(F t (i+1)-F t i) ≤ F t (N (r t))-F t 0) (rep_std r.stage ℕ) ?_).mpr ?_
    · intro x u a ha
      have z:=y.reidx u
      have n:=k.reidx u
      have v {b:Hy ℕ} {a:Sample→ℕ} (h:Rep u.stage b a):=rep_ieval (rep_std _ ℕ) (rep_std _ ℝ) z h
      exact tr_and _ _ _ _ (plt ha n) (ple (pm (phnat n) (ps (v (pa ha (po _))) (v ha))) (ps (v n) (v (pz _))))
    · filter_upwards [(plt (pz _) k).mp p] with i t
      exact fm26 _ _ t
  obtain ⟨i,e,low⟩ := h
  refine ⟨i,e,?_⟩
  have k (j: (fixed ℕ)) (l: j ≤ n) : F j = G.res (f j) := by rw [w,min_eq_left l]
  rw [k (i+1) (by revert e;refine (ask (ad (ad start i) n) _).use ?_; rintro ⟨⟨_,i⟩,n⟩ e;exact e),k i e.le,k n le_rfl,k 0 (by refine (ask (ad start n) _).use ?_; rintro ⟨_,n⟩;omega)]
  rw [← Scale.res_sub (mf _) (mf _),← Scale.res_mul m ((mf _).sub (mf _)),
      ← Scale.res_sub (mf _) (mf _)]
  exact B35.res (m.mul ((mf _).sub (mf _))) ((mf _).sub (mf _)) low
theorem telescope_nat {f: (fixed ℕ) → G.R} (hG: g ≤ G)
    {n: (fixed ℕ)} (m: g.Mod n)
    (step: ∀ i:Hy ℕ,i < n → AlmostLE g.v ((f i).val + x) (f (i+1)).val)
    (lf: Legal f:= by assumption) :
    AlmostLE g.v ((f 0).val+n*x) (f n).val:=by
  rcases eq_or_lt_of_le (show 0 ≤ n by refine (ask (ad start n) _).use ?_; rintro ⟨_,n⟩;omega) with rfl|p
  · rw [hnatCast_zero,zero_mul,add_zero];exact B35.le le_rfl
  obtain ⟨i,e,low⟩:=lf.nat_step p (m.mono hG)
  have s:AlmostLE g.v x (f (i+1)-f i).val:=B35.move (step i e) (by rw [Scale.R.val_sub];exact le_of_eq (by abel))
  have nn:0≤(n:Hy ℝ):=by refine (ask (ad start n) _).use ?_; rintro ⟨_,n⟩;exact Nat.cast_nonneg _
  have a:=B36.scale s nn m
  have b:=B35.left hG ((Scale.res_approx (m.mono hG)).mul_right (f (i+1)-f i).mod)
  have c:=Scale.R.val_le.mpr low
  rw [Scale.R.val_mul,Scale.R.val_sub (f n)] at c
  exact B35.move (B35.seq a (B35.seq b (B35.le c))) (by exact le_of_eq (by abel))
theorem slope_upper {f: (fixed ℕ) → G.R} (hG: g ≤ G)
    (cm: g.Mod c)
    (bound: ∀ n: (fixed ℕ),g.Mod n →
      AlmostLE g.v (f n).val ((f 0).val+n*a+c))
    (step: ∀ n: (fixed ℕ),g.Mod n →
      AlmostLE g.v ((f n).val+x) (f (n+1)).val)
    (lf: Legal f:= by assumption) :
    AlmostLE g.v x a:=by
  by_contra bad
  let r:= (|c|+1)/(x-a)
  have t:0<x-a:=sub_pos.mpr (lt_of_not_ge fun e=>bad (B35.le e))
  have p:0≤r:=(div_pos (by positivity) t).le
  have m:g.Mod r:=by
    unfold r;rw [div_eq_mul_inv]
    exact (cm.abs.add g.mod_one).mul (B36.inv (fun h=>bad (B35.bound h le_rfl)) t)
  obtain ⟨n,l,u⟩ : ∃ n:Hy ℕ,r ≤ n ∧ (n:Hy ℝ)<r+1:=by
    refine ⟨hnceil r,?_⟩;revert p;refine (ask (ad start r) _).use ?_; rintro ⟨_,r⟩ p;exact ⟨Nat.le_ceil _,Nat.ceil_lt_add_one p⟩
  have nm:g.Mod n:=B35.down (m.add g.mod_one) (p.trans l) u.le
  have h:= telescope_nat hG nm (x:=x) (fun i hi => step i (by
    have q:0≤(i:Hy ℝ) ∧ (i:Hy ℝ)≤n:=by
      revert hi;refine (ask (ad (ad start i) n) _).use ?_; rintro ⟨⟨_,i⟩,n⟩ hi;exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hi.le⟩
    exact B35.down nm q.1 q.2)) lf
  have w:=B35.seq h (bound n nm)
  exact B36.err w (z:=1) (by rw [inv_one];exact g.mod_one) zero_lt_one
    (by linarith only [(div_le_iff₀ t).mp l,le_abs_self c])
theorem slope_lower {f: (fixed ℕ) → G.R} (hG: g ≤ G)
    (cm: g.Mod c)
    (bound: ∀ n: (fixed ℕ),g.Mod n →
      AlmostLE g.v ((f 0).val+n*a-c) (f n).val)
    (step: ∀ n: (fixed ℕ),g.Mod n →
      AlmostLE g.v (f (n+1)).val ((f n).val+x))
    (lf: Legal f:= by assumption) :
    AlmostLE g.v a x:=by
  suffices h:AlmostLE g.v (-x) (-a) from B35.move h (by exact le_of_eq (by abel))
  refine slope_upper (f:=fun n=> -f n) hG cm ?_ ?_ (legal_fun fun _ _ x=>Scale.legal_neg.map (lf.map x))
  · intro n m;rw [mul_neg,Scale.R.val_neg,Scale.R.val_neg];exact B35.move (bound n m) (by exact le_of_eq (by abel))
  · intro n m;rw [Scale.R.val_neg,Scale.R.val_neg];exact B35.move (step n m) (by exact le_of_eq (by abel))
theorem slope_sandwich {f: (fixed ℕ) → G.R} (hG: g ≤ G)
    {a b c d x: G.R} (cm: g.Mod c.val) (dm: g.Mod d.val)
    (zero: f 0 = 0)
    (bound: ∀ n: (fixed ℕ),g.Mod n →
      G.res n * a - c ≤ f n ∧ f n ≤ G.res n * b + d)
    (step:∀ n:Hy ℕ,g.Mod n → AlmostEq g.v (f (n+1)).val (f n+x).val)
    (lf: Legal f:= by assumption) :
    AlmostLE g.v a.val x.val ∧ AlmostLE g.v x.val b.val:=by
  constructor
  · refine slope_lower (f:=f) hG cm ?_ ?_ lf
    · intro n m
      rw [zero,Scale.R.val_zero,zero_add]
      have e:=B35.left hG ((Scale.res_approx (m.mono hG)).mul_right a.mod)
      have k:=Scale.R.val_le.mpr (bound n m).1
      rw [Scale.R.val_sub,Scale.R.val_mul] at k
      exact B35.seq (B35.move e (by exact le_of_eq (by abel))) (B35.le k)
    · intro n m;exact B35.left le_rfl (step n m)
  · refine slope_upper (f:=f) hG dm ?_ ?_ lf
    · intro n m
      rw [zero,Scale.R.val_zero,zero_add]
      have e:=B35.right hG ((Scale.res_approx (m.mono hG)).mul_right b.mod)
      have k:=Scale.R.val_le.mpr (bound n m).2
      rw [Scale.R.val_add,Scale.R.val_mul] at k
      exact B35.seq (B35.le k) (B35.move e (by exact le_of_eq (by abel)))
    · intro n m;exact B35.right le_rfl (step n m)
end OAI.NumberTheory.RankCircuits.NSA
end
end
-- OAI.NumberTheory.RankCircuits.Lens.VLIntegral
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
variable {g G: Scale} {κC: HX.Sig G} {C: HX G κC} {κH: HX.Sig G} {H: HX G κH} [H.Rolls]
variable {X: C.Obj} {Y: H.Obj} {B: G.R} {R: X.Sub → Y.Sub}
variable {s: Slot} {P: RadialView X} {E: RadialView Y}
open RateGrid
open Tally NSA.HMeasure
private lemma q26 {I:Probe} {α:I→Sort*} {S:Space} [∀i,Law (α i) S]
  (x: ∀i,α i) (h:Plot x:=by
   with_reducible repeat' first
    | assumption | exact (legal_all _).plot
    | apply PV.mul | apply PV.div | apply PV.add | apply PV.sub | apply PV.hi | apply PV.lo
    | apply PV.inv | apply PV.castN | apply PV.log | apply PV.succ | apply Transfer.Prog.plot_read
    | apply Transfer.Prog.plot_readType | apply Transfer.Prog.plot_readProp | apply Transfer.Prog.plot_push
    | apply Transfer.Prog.plot_assumeProof | apply plot_ite
    | apply Lift.plot_map₂ | apply Lift.plot_map):
  Plot x:=h
private lemma hv26 {n:Hy Nat}:Legal (@hval n):=by
  exact P743Read.indexLeg
private lemma ll26 {G:Scale}:Legal (@l G):=
  legal_fun fun _ _ x=>PV.div (PV.castN (hv26.map x)) (legal_all (size G)).plot
private lemma rr26 {G:Scale}:Legal (@r G):=
  legal_fun fun _ _ x=>PV.div (PV.castN (PV.succ (hv26.map x))) (legal_all (size G)).plot
private lemma fcut26:Legal Slot.fcut:=by
  refine legal_fun fun _ _ hs=>plot_fun fun _ r _ ht=> ?_
  have a:=hs.reindex r
  unfold Slot.fcut Slot.a Slot.b HB.a HB.b Slot.I
  exact q26 _
private lemma ml26 (i:Index G):G.Mod (l i):=
  B35.unit G (bounds i).1 ((bounds i).2.1.le.trans (bounds i).2.2.1)
private lemma mr26 (i:Index G):G.Mod (r i):=
  B35.unit G ((bounds i).1.trans (bounds i).2.1.le) (bounds i).2.2.1
private lemma cap26 (G:Scale) (x:Hy ℝ):G.Mod (min (max x 0) 1):=
  B35.unit G (le_min (le_max_right ..) zero_le_one) (min_le_right ..)
private lemma leg26 (V Q:Y.Sub) (d:G.R):
    Legal (fun x:Hy ℝ=>V.leak (Q ⊔ Y.rollIm (d*G.res (min (max x 0) 1)))):=by
  refine legal_fun fun I x h=>?_
  have m:Plot (fun i=>G.res (min (max (x i) 0) 1)):=
    (G.legal_res'.map (PV.lo (PV.hi h (legal_all (0:Hy ℝ)).plot) (legal_all (1:Hy ℝ)).plot)).app
      (plot_proof (fun i=>cap26 G (x i)))
  exact ((Obj.Sub.legal_leak.app (legal_all Y)).app (legal_all V)).map
    (((Obj.Sub.legal_sup.app (legal_all Y)).app (legal_all Q)).map
      ((Obj.legal_rollIm.app (legal_all Y)).map ((Scale.legal_mul.app (legal_all d)).map m)))
namespace VLWindow
private theorem telescope (V Q: Y.Sub) (d: G.R) :
    V.leak (Q ⊔ Y.rollIm d) = N G * avg G (fun i =>
      V.leak (Q ⊔ Y.rollIm (d * G.res' (r i) (mr26 i))) -
        V.leak (Q ⊔ Y.rollIm (d * G.res' (l i) (ml26 i)))) := by
  let f (x: (fixed ℝ)) := V.leak (Q ⊔ Y.rollIm (d * G.res' (min (max x 0) 1) (cap26 G x)))
  have fl (i: Index G) : f (l i) = V.leak (Q ⊔ Y.rollIm (d * G.res (l i))) := by
    obtain ⟨a,b,c,_⟩ := bounds i
    unfold f Scale.res'; rw [max_eq_left a,min_eq_left (b.le.trans c)]
  have fr (i: Index G) : f (r i) = V.leak (Q ⊔ Y.rollIm (d * G.res (r i))) := by
    obtain ⟨a,b,c,_⟩ := bounds i
    unfold f Scale.res'; rw [max_eq_left (a.trans b.le),min_eq_left c]
  unfold Scale.res'
  simp only [← fl,← fr]
  rw [← RateGrid.telescope f (leg26 V Q d)]
  simp [f,Scale.res']
private lemma diff26 (V Q:Y.Sub) (d:G.R):
    M36.Mean (HDist.unif (Index G)) (V.leak (Q ⊔ Y.rollIm d)) (fun i=>
      N G*(V.leak (Q ⊔ Y.rollIm (d*G.res (r i)))-V.leak (Q ⊔ Y.rollIm (d*G.res (l i))))) := by
  let f (x:Hy ℝ):=V.leak (Q ⊔ Y.rollIm (d*G.res (min (max x 0) 1)))
  have lf:Legal f:=leg26 V Q d
  rw [telescope]
  refine M36.left _ (M36.av _ ?_)
  have e:(fun i:Index G=>V.leak (Q ⊔ Y.rollIm (d*G.res (r i)))-V.leak (Q ⊔ Y.rollIm (d*G.res (l i))))=
      fun i=>f (r i)-f (l i):=by
    funext i
    obtain ⟨a,b,c,_⟩:=bounds i
    unfold f
    rw [max_eq_left a,min_eq_left (b.le.trans c),max_eq_left (a.trans b.le),min_eq_left c]
  unfold Scale.res'
  rw [e]
  exact legal_fun fun _ _ i=>(Scale.legal_sub.map (lf.map (rr26.map i))).app (lf.map (ll26.map i))
variable {Q: Y.Sub} {lo hi: G.R}
theorem fee_upper (w: VLWindow s E Q lo hi) (h: RadialModel B R s P E)
    (s₀: s.InRange G) (p: 0 ≤ hi) (U: X.Sub) :
    (R U).leak Q ≤ hi * P.hl s U:= by
  have t:=diff26 (R U) Q (hi * s.hrate G)
  rw [sup_eq_left.mpr (by rw [s₀.hrate]; exact w.upper_all h.hot)] at t
  have lp: Legal P:= h.cold.legal
  have d0: 0 ≤ hi * s.hrate G:= mul_nonneg p (s.hrate_nonneg G)
  refine M36.le t (M36.left hi (M36.left (s.hrate G) (M36.av _ (legal_fun fun _ _ h=>
    (Obj.Sub.legal_dim.app (legal_all X)).map
      ((((Hom.legal_image.app (legal_all X)).app (legal_all X)).map
        (lp.map ((fcut26.app (legal_all s)).map (ll26.map h)))).app (legal_all U).plot))))) ?_
  intro i
  obtain ⟨l0,lr,r1,_⟩ := bounds i
  have l1:= lr.le.trans r1
  apply le_trans (mul_le_mul_of_nonneg_left
    (h.step_upper (r:=hi * s.hrate G * G.res (r i))
      (mul_nonneg d0 (B35.nonneg (ml26 i) l0)) (mul_le_mul_of_nonneg_left (B35.res (ml26 i) (mr26 i) lr.le) d0)
      (w.stable _) (w.upper_cut s₀ h.hot l0 l1) U)
    (N_pos G).le)
  rw [← mul_sub,← mul_assoc,mul_left_comm (N G),mul_comm (N G),step,mul_one,mul_assoc]
end VLWindow
namespace RadialView
def hlR (P: RadialView X) (s: Slot) (U: X.Sub) :=
  s.hrate G * avg G (fun i => (U ⊓ (P (s.fcut (r i))).range).dim)
theorem legal_hlR:Legal (@hlR G _ C):=
  legal_fun fun _ _ x=>plot_fun fun _ r1 _ w=>plot_fun fun _ r2 _ s=>
  plot_fun fun _ r3 _ y=>
    by
      refine (Scale.legal_mul.map ((Slot.legal_hrate G).map (s.reindex r3))).app ?_
      refine plot_reval (legal_all (Index G)).plot (legal_all (HDist.measure (HDist.unif (Index G)))).plot ?_
      refine plot_fun fun _ r _ i=> ?_
      have b:=(((x.reindex r1).reindex r2).reindex r3).reindex r
      have v:=((w.reindex r2).reindex r3).reindex r
      have u:=(s.reindex r3).reindex r
      have t:=y.reindex r
      have q:=(v.app ((fcut26.map u).app (rr26.map i)))
      exact (Obj.Sub.legal_dim.map b).app (((Obj.Sub.legal_inf.map b).app t).app (((Hom.legal_range.map b).app b).app q))
private lemma meet26 (lp:Legal P) (s:Slot) (U:X.Sub):
    M36.Mean (HDist.unif (Index G)) (P.hlR s U)
      (fun i=>s.hrate G*(U ⊓ (P (s.fcut (r i))).range).dim):=
  M36.left _ (M36.av _ (legal_fun fun _ _ h=>
    (Obj.Sub.legal_dim.app (legal_all X)).map
      (((Obj.Sub.legal_inf.app (legal_all X)).app (legal_all U)).map
        (((Hom.legal_range.app (legal_all X)).app (legal_all X)).map
          (lp.map ((fcut26.app (legal_all s)).map (rr26.map h)))))))
theorem On.hlR_nonneg (p: P.On s.a s.b) (U: X.Sub) : 0 ≤ P.hlR s U:= by
  have lp: Legal P:= p.legal
  refine M36.le (M36.num _ 0) (meet26 lp s U) ?_
  intro; exact mul_nonneg (s.hrate_nonneg G) (Obj.Sub.dim_nonneg _)
theorem On.hlR_eq (p: P.On s.a s.b) (U: X.Sub) :
    P.hlR s U = P.hl' s U - s.hrate G * (N G)⁻¹ * U.dim:= by
  rw [hlR,p.hl'_lag,add_sub_cancel_right]
end RadialView
namespace VLWindow
variable {Q: Y.Sub} {lo hi: G.R}
theorem fee_lower (w: VLWindow s E Q lo hi) (h: RadialModel B R s P E)
    (s₀: s.InRange G) (b: lo * s.hrate G ≤ B) (U: X.Sub) :
    lo * P.hlR s U ≤ (R U).leak Q:= by
  rcases le_total lo 0 with p|p
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg p (h.cold.hlR_nonneg U)) ((R U).leak_nonneg Q)
  have lp: Legal P:= h.cold.legal
  have d0: 0 ≤ lo * s.hrate G:= mul_nonneg p (s.hrate_nonneg G)
  apply le_trans _ (Obj.Sub.leak_anti_right (R U) (le_sup_left (b:=Y.rollIm (lo * s.hrate G))))
  refine M36.le (M36.left lo (RadialView.meet26 lp s U)) (diff26 (R U) Q _) ?_
  intro i
  obtain ⟨l0,lr,r1,_⟩ := bounds i
  have rb:= le_trans (mul_le_of_le_one_right d0 (show G.res (r i) ≤ 1 by simpa only [Scale.res_one] using B35.res (mr26 i) G.mod_one r1)) b
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (h.step_lower (l:=lo * s.hrate G * G.res (l i)) (mul_nonneg d0 (B35.nonneg (ml26 i) l0))
      (mul_le_mul_of_nonneg_left (B35.res (ml26 i) (mr26 i) lr.le) d0) rb
      (w.lower_cut s₀ p (l0.trans lr.le) r1) U)
    (N_pos G).le)
  conv_rhs =>
    rw [← mul_sub,← mul_assoc,mul_left_comm (N G),mul_comm (N G),step,mul_one,mul_assoc]
end VLWindow
end OAI.NumberTheory.RankCircuits.Square
end
end
-- OAI.NumberTheory.RankCircuits.Lens.VLModel
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
structure VLModel (z: Station) (s: Slot) (p: HPrime) (θ: (fixed ℝ))
    {X: z.C.Obj} {Y: z.H.Obj}
    (P: RadialView X) (v: z.mat → Hom X X) (R: X.Sub → Y.Sub)
    (E: RadialView Y) (f: (fixed ℕ) → Hom Y Y) : Prop
    extends VLShape z s p θ E f,RadialModel z.B R s P E where
  action: RadialAction z P v
  power {i: (fixed ℕ)} : z.d.Mod (z.fare p i) → ∀ U,
    (f i).image (R U) ≤ R ((v (z.powMat p i)).image U)
variable {z: Station} {s: Slot} {p: HPrime} {θ: (fixed ℝ)}
variable {X: z.C.Obj} {Y: z.H.Obj}
variable {P: RadialView X} {v: z.mat → Hom X X} {R: X.Sub → Y.Sub}
variable {E: RadialView Y} {f: (fixed ℕ) → Hom Y Y}
namespace VLModel
variable (h: VLModel z s p θ P v R E f)
include h
variable {i: (fixed ℕ)}
private theorem terr26:z.d.Mod θ:=B35.down (h.live.mod.2.2.mul h.bounds.2.1) h.error.1 h.error.2
private theorem pos26 (m:z.d.Mod (z.fare p i)):0≤z.G.res (z.fare p i)+z.G.res θ:=
  (add_nonneg (B35.nonneg (m.mono z.dg35) (z.fare_nonneg _ _)) (B35.nonneg (h.terr26.mono z.dg35) h.error.1))
private theorem low26 (m:z.d.Mod (z.fare p i)):(z.G.res (z.fare p i)-z.G.res θ)*s.hrate z.G≤z.B:=by
  rw [h.live.inRange.hrate]
  have a:=h.live.mod
  have t:=h.terr26
  rw [← Scale.res_sub (m.mono z.dg35) (t.mono z.dg35),
    ← Scale.res_mul ((m.sub t).mono z.dg35) (a.2.1.mono z.dg35)]
  have d:=(m.sub t).mul a.2.1
  exact B35.res (d.mono z.dg35) (z.on_r.2.mono (z.on_h.2.le.trans z.on_G.2.1.le))
    (B35.far d z.gaps_d.2 z.gaps.2.2.1).le
theorem fee_upper (m: z.d.Mod (z.fare p i)) (U: X.Sub) :
    (R U).leak (f i).range ≤ (z.G.res (z.fare p i) + z.G.res θ) * P.hl s U :=
  (h.window m).fee_upper h.toRadialModel h.live.inRange (h.pos26 m) U
theorem fee_lower (m: z.d.Mod (z.fare p i)) (U: X.Sub) :
    (z.G.res (z.fare p i) - z.G.res θ) * P.hlR s U ≤ (R U).leak (f i).range :=
  (h.window m).fee_lower h.toRadialModel h.live.inRange (h.low26 m) U
theorem fee_lipschitz (m: z.d.Mod (z.fare p i)) (U V: X.Sub) :
    (R U).leak (f i).range - (R V).leak (f i).range ≤
      ((z.G.res (z.fare p i) + z.G.res θ) * s.hrate z.G) * U.leak V :=
  h.leak_sub (h.roll_le h.hot m) (mul_nonneg (h.pos26 m) (s.hrate_nonneg _)) U V
theorem bijective (m: z.d.Mod (z.fare p i)) :
    (v (z.powMat p i)).Bijective :=
  h.action.pow_bijective (z.fee35 m)
private theorem free_image (m: z.d.Mod (z.fare p i)) (U: X.Sub) :
    (R ((v (z.powMat p i)).image U)).Free z.B U.dim:= by
  rw [← (h.bijective m).1.dim_image U]
  exact h.free _
theorem saturation (m: z.d.Mod (z.fare p i)) (U: X.Sub) :
    (f i).image (R U) = R ((v (z.powMat p i)).image U) ⊓ (f i).range :=
  Hom.saturation h.ambient h.ambient (h.free U) (h.free_image m U)
    (half_lt_self z.B_pos) (h.roll_half h.hot m) (h.power m U)
theorem cocycle {j: (fixed ℕ)} (m: z.d.Mod (z.fare p i)) (n: z.d.Mod (z.fare p j))
    (U: X.Sub) :
    (R ((v (z.powMat p i)).image U)).leak (f (i+j)).range =
      (R ((v (z.powMat p i)).image U)).leak (f i).range + (R U).leak (f j).range:= by
  rw [h.add]
  have eq: ((f i).comp (f j)).range = (f i).image (f j).range :=
    Hom.image_comp _ _ ⊤
  rw [eq]
  apply Hom.tiling h.ambient h.ambient (h.free U) (h.free_image m U)
    (h.roll_half h.hot m) (h.power m U)
  rw [sub_half]
  exact h.roll_half h.hot n
theorem cocycle_preimage {j: (fixed ℕ)} (m: z.d.Mod (z.fare p i)) (n: z.d.Mod (z.fare p j))
    (U: X.Sub) :
    (R U).leak (f (i+j)).range =
      (R U).leak (f i).range + (R ((v (z.powMat p i)).preimage U)).leak (f j).range:= by
  simpa only [(h.bijective m).2.image_preimage] using
    h.cocycle m n ((v (z.powMat p i)).preimage U)
theorem weaken {θ'} (ge: θ ≤ θ') (bound: θ' ≤ s.t * p.log) :
    VLModel z s p θ' P v R E f :=
  { h with toVLShape:= h.toVLShape.weaken ge bound }
end VLModel
end OAI.NumberTheory.RankCircuits.Square
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- Rank and polarity
-- OAI.NumberTheory.EllipticRank.Dense.Catalyst
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G: Scale} {κ: Sig G} {C: HX G κ} {s: Obs G}
variable {X Y Z: C.Obj} {I J: NSA.Obj.{0}} [G.Small I] [G.Small J]
namespace Dense
private lemma const26 {α:Type*} {S T:Space} [Law α S] {β:Type*} [Law β T] (x:β) [AllLegal β]:Legal (fun _:α=>x):=
  legal_fun fun _ _ _=>(legal_all x).plot
private lemma kr26 {p:I→Hom X Y} (lp:Legal p):Legal (fun i=>(p i).ker):=
  legal_fun fun _ _ h=>((Hom.legal_ker.map (legal_all X).plot).app (legal_all Y).plot).app (lp.map h)
private lemma rg26 {p:I→Hom X Y} (lp:Legal p):Legal (fun i=>(p i).range):=
  legal_fun fun _ _ h=>((Hom.legal_range.map (legal_all X).plot).app (legal_all Y).plot).app (lp.map h)
private lemma rk26 {p:I→Hom X Y} (lp:Legal p):Legal (fun i=>(p i).rank):=
  legal_fun fun _ _ h=>((Hom.legal_rank.map (legal_all X).plot).app (legal_all Y).plot).app (lp.map h)
private lemma af26 {p q:I→Hom X Y} (lp:Legal p) (lq:Legal q) (a:G.Integer):
    Legal (fun i=>p i+a • q i):=
  legal_fun fun _ _ h=>(((Hom.legal_add.map (legal_all X).plot).app (legal_all Y).plot).app (lp.map h)).app
    ((((legal_hsmul.map (legal_all X).plot).app (legal_all Y).plot).app (legal_all a).plot).app (lq.map h))
private lemma pencil26 (u v:Hom X Y) {r:I→G.Integer} (lr:Legal r):
    Legal (fun i=>u+r i • v):=
  legal_fun fun _ _ h=>(((Hom.legal_add.map (legal_all X).plot).app (legal_all Y).plot).app (legal_all u).plot).app
    ((((legal_hsmul.map (legal_all X).plot).app (legal_all Y).plot).app (lr.map h)).app (legal_all v).plot)
lemma rank_pair (f: Hom X Y) (g: Hom X Z) :
    (f.pair g).rank = f.rank + (g.image f.ker).dim:= by
  have h:= (f.pair g).dim_ker_add_range
  rw [show (f.pair g).ker = f.ker ⊓ g.ker by apply Sub.ext;intro x;simp] at h
  unfold Hom.rank
  linarith only [h,f.dim_ker_add_range,g.dim_inf_ker_add_image f.ker]
lemma range_copair (f: Hom X Z) (g: Hom Y Z) :
    (f.copair g).range = f.range ⊔ g.range:= by
  apply Sub.ext;intro x
  simp only [Sub.mem_sup,Hom.mem_range]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,by rw [Hom.copair_apply]⟩
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    exact ⟨x.pair y,by simp⟩
lemma rank_block (f: I → (Hom X Y)) (lf: Legal f:= by assumption) :
    (Hom.block f).rank = Scale.sum (fun i => (f i).rank) := by
  unfold Hom.rank
  rw [Hom.range_block (const26 X) (const26 Y) lf,Sub.dim_pi (fun i => (f i).range) (const26 Y) (rg26 lf)]
lemma rank_pow (f: Hom X Y) (I: NSA.Obj.{0}) [G.Small I] :
    (f.pow I).rank = G.res (hcard I) * f.rank:= by
  rw [Hom.pow,rank_block (fun _: I => f) (const26 f),Scale.sum_const]
lemma rank_kernel {f: Hom X Y} {g: Hom X Z} (h: f.ker ≤ g.ker) : g.rank ≤ f.rank:= by
  unfold Hom.rank
  linarith only [Sub.dim_mono h,g.dim_ker_add_range,f.dim_ker_add_range]
def rows (p: I → (Hom X Y)) (v: Hom X Y) :
    Hom (X.pow I) (Obj.prod (Y.pow I) Y) :=
  (Hom.block p).pair (Hom.copi (fun _ => v))
def cols (p: J → (Hom X Y)) (v: Hom X Y) :
    Hom (Obj.prod (X.pow J) X) (Y.pow J) :=
  (Hom.block p).copair (Hom.pi (fun _ => v))
lemma split_capacity
    (p: I → (Hom X Y)) (q: J → (Hom X Y)) (v: Hom X Y)
    (compat: ∀ i j,v.image (p i).ker ≤ (q j).range)
    (lp: Legal p:= by assumption) (lq: Legal q:= by assumption) :
    (rows p v).rank + (cols q v).rank ≤
      Scale.sum (fun i => (p i).rank) + Scale.sum (fun j => (q j).rank) + v.rank:= by
  let W:= (Hom.copi (fun _: I => v)).image (Hom.block p).ker
  rw [rows,rank_pair,←rank_block p,←rank_block q,cols]
  let copy:= Hom.pi (fun _: J => Hom.id Y)
  have sub {Z: Y.Sub} (hz: ∀ i,v.image (p i).ker ≤ Z) : W ≤ Z:= by
    rw [Sub.le_iff]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hy
    rw [Hom.ker_block (const26 X) (const26 Y) lp,Sub.mem_pi (const26 X) (kr26 lp)] at hx
    rw [Hom.copi_apply (const26 X) (const26 v)]
    refine Z.sum_mem (fun i => hz i (Hom.mem_image.mpr ⟨_,hx i,rfl⟩)) ?_
    refine legal_fun fun _ _ a=>(((Hom.legal_apply.map (legal_all X).plot).app (legal_all Y).plot).app (legal_all v).plot).app ?_
    exact ((((El.legal_eval.map (legal_all I).plot).app (plot_proof fun _=>(inferInstance:G.Small I))).app
      (const26 X).plot).app (legal_all x).plot).app a
  have h₁: W ≤ v.range:= sub fun i => v.image_mono le_top
  have h₂: copy.image W ≤ (Hom.block q).range:= by
    rw [Hom.range_block (const26 X) (const26 Y) lq,Sub.le_iff]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp hy
    rw [Sub.mem_pi (const26 Y) (rg26 lq)]
    intro j
    simpa (disch:= solve_by_elim [const26,legal_all,Legal.app,Legal.map]) [copy] using sub (fun i => compat i j) hx
  have h₃: W.dim + (copy.image v.range).dim ≤ (copy.image W).dim + v.range.dim:= by
    linarith only [copy.dim_inf_ker_add_image W,copy.dim_inf_ker_add_image v.range,
      Sub.dim_mono (inf_le_inf_right copy.ker h₁)]
  change _ + W.dim + _ ≤ _
  unfold Hom.rank
  rw [range_copair,
    show Hom.pi (fun _: J => v) = copy.comp v by apply Hom.ext;intro x;apply El.pi_ext;intro j; simp (disch:= solve_by_elim [const26,legal_all,Legal.app,Legal.map]) [copy],
    show (copy.comp v).range = copy.image v.range from Hom.image_comp ..]
  linarith only [h₃,(Hom.block q).range.dim_inf_add_sup (copy.image v.range),
    Sub.dim_mono (le_inf h₂ (copy.image_mono h₁))]
lemma row_affine (p q: I → (Hom X Y)) (u v: Hom X Y) (a: G.Integer)
    (lp: Legal p:= by assumption) (lq: Legal q:= by assumption) :
    rows (fun i => p i + a • q i) (u + a • v) = rows p u + a • rows q v:= by
  refine Hom.pi_left_ext ?_ (const26 X)
  intro i
  apply Hom.ext;intro x
  apply El.ext
  · have l:=af26 lp lq a; simp (disch:= solve_by_elim [const26,legal_all]) [rows]
  · simp (disch:= solve_by_elim [const26,legal_all]) [rows]
lemma col_affine (p q: J → (Hom X Y)) (u v: Hom X Y) (a: G.Integer)
    (lp: Legal p:= by assumption) (lq: Legal q:= by assumption) :
    cols (fun i => p i + a • q i) (u + a • v) = cols p u + a • cols q v:= by
  have l:=af26 lp lq a
  apply Hom.ext;intro x;apply El.pi_ext;intro j
  simp (disch:= solve_by_elim [const26,legal_all]) [cols,smul_add]
  abel
lemma rank_affine [Flat Y] [Nonempty I] (A B: Hom X Y) (t: I → G.Integer)
    (p: I → (Hom X Y)) (hp: ∀ i,p i = A + t i • B) (ht: Function.Injective t)
    (lp: Legal p:= by assumption) :
    (G.res (hcard I)-1) * A.rank ≤ Scale.sum (fun i => (p i).rank) ∧
    (G.res (hcard I)-1) * B.rank ≤ Scale.sum (fun i => (p i).rank) := by
  let T i:= Hom.scalar Y (t i)
  have h₀: ∀ i W,(T i).image W ≤ W:= fun i W =>
    Hom.image_le_iff.mpr fun _ => smul_mem _
  have h₁: ∀ i j,i ≠ j → (T i - T j).Injective:= by
    intro i j h
    unfold T
    rw [← Hom.scalar_sub]
    exact Flat.inj (sub_ne_zero.mpr (ht.ne h))
  have he: ∀ i,p i = A + (T i).comp B:= hp
  constructor
  · have h:= Pencil.eval ⊤ ⊥ A B T h₀ h₁ p he 0 0 (by
      intro s _ W
      refine le_of_eq (Sub.leak_eq_zero.mpr ?_)
      rw [Hom.image_le_iff]; intro; simp)
    simpa [Hom.rank,show Hom.comp (0: Hom Y Y) B = 0 by apply Hom.ext;intro x; simp] using h
  · have h:= Pencil.leading ⊤ ⊥ B p (Pencil.diff_affine _ _ _ _ _ _ he h₀ h₁)
    simpa [Hom.rank] using h
lemma split_affine [Flat Y] (u v: Hom X Y) (r: I → G.Integer) (c: J → G.Integer)
    (disj: ∀ i j,r i ≠ c j) (z: G.R)
    (a: ∀ i,(u + r i • v).rank ≤ z)
    (b: ∀ j,(u + c j • v).rank ≤ z) (d: v.rank ≤ z)
    (lr: Legal r:= by assumption) (lc: Legal c:= by assumption) :
    (rows (fun i => u + r i • v) v).rank + (cols (fun j => u + c j • v) v).rank ≤
      (G.res (hcard I) + G.res (hcard J) + 1) * z:= by
  refine (split_capacity _ _ v ?_ (pencil26 u v lr) (pencil26 u v lc)).trans ?_
  · intro i j
    rw [Hom.image_le_iff]
    intro x hx
    apply Flat.unsmul_mem (sub_ne_zero.mpr (disj i j).symm)
    refine Hom.mem_range.mpr ⟨x,?_⟩
    have h:= Hom.mem_ker.mp hx
    simp [sub_smul] at h ⊢
    rw [eq_neg_of_add_eq_zero_left h]
    abel
  · rw [add_mul,add_mul,one_mul,← Scale.sum_const,← Scale.sum_const]
    exact add_le_add (add_le_add
      (Scale.sum_mono (rk26 (pencil26 u v lr)) (const26 z) a)
      (Scale.sum_mono (rk26 (pencil26 u v lc)) (const26 z) b)) d
lemma shuffle (a b: G.Integer) (u p v q: Hom X Y) :
    u + a • p + b • (v + a • q) = u + b • v + a • (p + b • q) := by
  rw [smul_add,smul_add,smul_comm b]
  abel
lemma compress {K: NSA.Obj.{0}} [G.Small K] [Nonempty K] [Flat Y]
    (u v p q: Hom X Y) (r: I → G.Integer) (c: J → G.Integer)
    (disj: ∀ i j,r i ≠ c j) (t: K → G.Integer) (ht: Function.Injective t)
    (z: G.R)
    (a: ∀ k i,(u + t k • p + r i • (v + t k • q)).rank ≤ z)
    (b: ∀ k j,(u + t k • p + c j • (v + t k • q)).rank ≤ z)
    (d: ∀ k,(v + t k • q).rank ≤ z)
    (lr: Legal r:= by assumption) (lc: Legal c:= by assumption) (lt: Legal t:= by assumption) :
    (G.res (hcard K)-1) *
      ((rows (fun i => u + r i • v) v).rank + (cols (fun j => p + c j • q) q).rank) ≤
      G.res (hcard K) * ((G.res (hcard I) + G.res (hcard J) + 1) * z) := by
  let row (u v: Hom X Y) := rows (fun i => u + r i • v) v
  let col (u v: Hom X Y) := cols (fun j => u + c j • v) v
  have: Flat (Obj.prod (Y.pow I) Y) := Flat.instProd
  have hr:= (rank_affine (row u v) (row p q) t _ (fun _ => rfl) ht (pencil26 _ _ lt)).1
  have hc:= (rank_affine (col u v) (col p q) t _ (fun _ => rfl) ht (pencil26 _ _ lt)).2
  rw [mul_add]
  refine (add_le_add hr hc).trans ?_
  have rL:=rk26 (pencil26 (row u v) (row p q) lt)
  have cL:=rk26 (pencil26 (col u v) (col p q) lt)
  rw [←Scale.sum_const,←Scale.sum_add rL cL]
  · refine Scale.sum_mono (legal_fun fun _ _ h=>(Scale.legal_add.map (rL.map h)).app (cL.map h)) (const26 _) fun k => ?_
    dsimp [row,col]
    rw [← row_affine (fun i => u + r i • v) (fun i => p + r i • q) _ _ _ (pencil26 _ _ lr) (pencil26 _ _ lr),
        ← col_affine (fun j => u + c j • v) (fun j => p + c j • q) _ _ _ (pencil26 _ _ lc) (pencil26 _ _ lc)]
    have h:= split_affine (u + t k • p) (v + t k • q) r c disj z
      (a k) (b k) (d k)
    simp only [shuffle (t k) _ u p v q] at h
    exact h
end Dense
end OAI.NumberTheory.RankCircuits.HX
end
end
end
