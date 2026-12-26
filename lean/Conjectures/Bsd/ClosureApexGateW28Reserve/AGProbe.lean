import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGVirtual

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.RankCircuits.Virtual.Profiles -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

universe u

namespace Bundle

variable {I : Type 1} (M : I → Model.{u} S L) (l : Filter I)

lemma norm_scalar (N : Model S L) (r : L) : ‖algebraMap L N.A r‖ ≤ ‖r‖ := by
  simpa [Algebra.smul_def] using (norm_smul_le r (1 : N.A)).trans
    (mul_le_of_le_one_right (norm_nonneg _) N.unit)

def yard : Yard L (∀ i, (M i).A) where
  High z a := ∀ᶠ i in l, ‖z i‖ ≤ exp (-a)
  scalar r _ h := Eventually.of_forall fun _ => (norm_scalar _ r).trans h
  weaken h g := h.mono fun _ hi => hi.trans (Real.exp_le_exp.mpr (neg_le_neg g))
  sub {z w} _ h g := by
    filter_upwards [h,g] with i hi gi
    rw [Pi.sub_apply,sub_eq_add_neg]
    exact (IsUltrametricDist.isNonarchimedean_norm ..).trans (max_le hi (by simpa using gi))
  mul h g := by
    filter_upwards [h,g] with i hi gi
    rw [Pi.mul_apply,neg_add,Real.exp_add]
    exact (norm_mul_le ..).trans (by gcongr)
  root n hn _ h := by
    filter_upwards [h] with i hi
    rw [Pi.pow_apply,(M i).power _ n hn,← mul_neg,Real.exp_nat_mul] at hi
    exact le_of_pow_le_pow_left₀ hn.ne' (by positivity) hi

abbrev A := (yard M l).Part

variable {M l}

def component (i : I) : A M l →ₐ[L] (M i).A :=
  (Pi.evalAlgHom _ _ i).comp (yard M l).out

lemma component_ext {x y : A M l} (h : ∀ i, component i x = component i y) : x = y :=
  (yard M l).inj_out (funext h)

variable (M l)

def cut (F : Frame S) (U : Set F.M) : A M l →ₗ[L] A M l :=
  if h : IsCell U then
    { toFun := fun x => ⟨fun i => (M i).act.e F U (component i x), by
        obtain ⟨a,ha⟩ := (yard M l).bound x
        exact ⟨a,Eventually.mono ha fun i hi => ((M i).contraction F h _).trans hi⟩⟩
      map_add' := by
        intro x y
        apply component_ext; intro i
        refine Eq.trans ?_ (map_add (component i) _ _).symm
        change (M i).act.e F U (component i (x+y)) = _
        rw [map_add,map_add]; rfl
      map_smul' := by
        intro r x
        apply component_ext; intro i
        refine Eq.trans ?_ (map_smul (component i) r _).symm
        change (M i).act.e F U (component i (r • x)) = _
        rw [map_smul,map_smul]; rfl }
  else 0

lemma component_cut {F : Frame S} {U : Set F.M} (h : IsCell U) (x) (i) :
    component i (cut M l F U x) = (M i).act.e F U (component i x) := by
  rw [cut,dite_eq_left h]; rfl

variable {M l} in
lemma fixed {F : Frame S} {U : Set F.M} (h : IsCell U)
    {x} (hx : cut M l F U x = x) (i) : (M i).act.e F U (component i x) = component i x := by
  rw [← component_cut M l h, hx]

def action : Action S L (A M l) where
  e := cut M l
  univ _ _ := component_ext fun i => by rw [component_cut M l .univ,(M i).act.univ]
  empty _ _ := component_ext fun i => by rw [component_cut M l .empty,(M i).act.empty,map_zero]
  cut F _ _ _ h _ := component_ext fun i => by
    rw [map_add,component_cut M l h.left,component_cut M l h.flip.left,
      component_cut M l h.cell,(M i).act.cut F h]
  inter F _ _ h g _ := component_ext fun i => by
    rw [component_cut M l h,component_cut M l g,component_cut M l (h.inter g),(M i).act.inter F h g]
  one F _ h g := component_ext fun i => by rw [component_cut M l h,map_one,(M i).act.one F h g]
  one_zero F _ h g := component_ext fun i => by
    rw [component_cut M l h,map_one,map_zero,(M i).act.one_zero F h g]
  mul F _ _ _ h g j k _ _ hx hy := component_ext fun i => by
    rw [component_cut M l j,map_mul,(M i).act.mul F h g j k (fixed h hx i) (fixed g hy i)]
  cross h _ hx := component_ext fun i => by
    rw [component_cut M l h.symm.cell,(M i).act.cross h (fixed h.cell hx i)]

variable {M l}

lemma norm_upper {x : A M l} {a}
    (h : ∀ᶠ i in l, ‖component i x‖ ≤ exp (-a)) : ‖x‖ ≤ exp (-a) :=
  (yard M l).norm_le h

lemma norm_lower {x : A M l} {a}
    (h : ‖x‖ < exp (-a)) : ∀ᶠ i in l, ‖component i x‖ ≤ exp (-a) :=
  (yard M l).of_lt h

variable (M l) in
def room : Room S L (A M l) where
  act := action M l
  contraction F U h x := by
    change ‖cut M l F U x‖ ≤ ‖x‖
    refine exp_test (norm_nonneg _) fun a ha => norm_upper ?_
    filter_upwards [norm_lower ha] with i hi
    rw [component_cut M l h]
    exact ((M i).contraction F h _).trans hi
  unit := (yard M l).unit
  power := (yard M l).power
  ultra := (yard M l).ultra

end Bundle

variable {α : Type} [Finite α]

lemma leaf_bound (f : α → L) : ∃ c, 0 ≤ c ∧ ∀ a, ‖f a‖ ≤ c := by
  obtain ⟨c,h⟩ := (finite_range fun a => ‖f a‖).bddAbove
  exact ⟨max 0 c,le_max_left ..,fun a => le_max_of_le_right (h ⟨a,rfl⟩)⟩

namespace Bundle
variable {I : Type 1} {M : I → Model.{u} S L} (l : Filter I) (x : ∀ i, (M i).Symbol α)

def symbol : (α → L) →ₐ[L] A M l :=
  (AlgHom.pi (fun i => (x i).val)).codRestrict (yard M l).bounded fun f => by
    obtain ⟨c,hc,h⟩ := leaf_bound f
    obtain ⟨a,ha⟩ := exp_bound c
    exact ⟨a,Eventually.of_forall fun i => ((x i).bound f hc h).trans ha⟩

lemma component_eval (w) (i) :
    component i ((room M l).eval (symbol l x) w) = (x i).eval w := by
  induction w with
  | leaf => rfl
  | add v w hv hw => rw [Room.eval,map_add,hv,hw,Model.Symbol.eval]
  | mul v w hv hw => rw [Room.eval,map_mul,hv,hw,Model.Symbol.eval]
  | cut F U h w hw =>
    rw [Room.eval,Model.Symbol.eval,← hw]
    exact component_cut M l h _ i

lemma realistic : Realizable.{max 1 u} (fun w => ‖(room M l).eval (symbol l x) w‖) := by
  refine Room.realizes _ _ fun f c hc hf => exp_test hc fun a ha => norm_upper ?_
  exact Eventually.of_forall fun i => ((x i).bound f hc hf).trans ha.le

end Bundle

omit [Finite α] in
lemma real_nn {N : Word S L α → ℝ} (h : Realizable.{u} N) (w) : 0 ≤ N w := by
  obtain ⟨M,x,h⟩ := h
  rw [← h]; exact norm_nonneg _

open Bundle in
lemma realize_filter {I : Type 1} {N : I → Word S L α → ℝ}
    (h : ∀ i, Realizable.{u} (N i)) (l : Filter I) :
    ∃ n, Realizable.{max 1 u} n ∧ ∀ w c,
      (n w ≤ c ↔ 0 ≤ c ∧ ∀ d > c, ∀ᶠ i in l, N i w ≤ d) := by
  choose M x hx using h
  refine ⟨_,realistic l x,fun w c => ⟨fun hc => ?_, fun ⟨hc,hd⟩ => ?_⟩⟩
  · have hc0 := (norm_nonneg _).trans hc
    refine ⟨hc0,fun d hd => ?_⟩
    obtain ⟨a,rfl⟩ := exp_surj (hc0.trans_lt hd)
    simpa only [component_eval,hx] using norm_lower (hc.trans_lt hd)
  · exact exp_test hc fun a ha => norm_upper (by simpa only [component_eval,hx] using hd _ ha)

lemma realize_sup {I : Type 1} {N : I → Word S L α → ℝ}
    (h : ∀ i, Realizable.{u} (N i)) :
    ∃ n, Realizable.{max 1 u} n ∧ (∀ i w, N i w ≤ n w) ∧
      ∀ w c, 0 ≤ c → (∀ i, N i w ≤ c) → n w ≤ c := by
  obtain ⟨n,r,hn⟩ := realize_filter h ⊤
  simp only [eventually_top] at hn
  refine ⟨n,r, fun i w => ?_, fun w c hc g => (hn w c).mpr ⟨hc, fun d hd i => (g i).trans hd.le⟩⟩
  by_contra! h
  obtain ⟨d,hd,h'⟩ := exists_between h
  exact h'.not_ge (((hn w _).mp le_rfl).2 d hd i)

lemma realize_lift {N : Word S L α → ℝ} (h : Realizable.{0} N) : Realizable.{1} N := by
  obtain ⟨n,r,a,b⟩ := realize_sup (fun _ : PUnit => h)
  have : n = N := funext fun w => le_antisymm (b w _ (real_nn h w) fun _ => le_rfl) (a ⟨⟩ w)
  exact this ▸ r

theorem compact (S : Scene) (L : Type) [NormedField L] : ModelCompact S L := by
  intro α inst
  let I := {N : Word S L α → ℝ | Realizable.{1} N}
  refine isCompact_iff_compactSpace.mpr ⟨isCompact_iff_ultrafilter_le_nhds'.mpr ?_⟩
  intro (f : Ultrafilter I) _
  obtain ⟨n,r,h⟩ := realize_filter (show ∀ i : I, Realizable.{1} i.val from fun i => i.2) f
  refine ⟨⟨n,r⟩,trivial,tendsto_id'.mp (tendsto_subtype_rng.mpr ?_)⟩
  apply tendsto_pi_nhds.mpr
  intro w
  refine tendsto_order.2 ⟨fun c hc => ?_,fun c hc => ?_⟩
  · rcases f.mem_or_compl_mem {i | c < i.val w} with hi|hi
    · exact hi
    have hi : ∀ᶠ i in (f:Filter I), i.val w ≤ c := by simpa [Set.compl_ofPred] using! hi
    obtain ⟨i,hi'⟩ := hi.exists
    exact (hc.not_ge ((h w c).mpr ⟨(real_nn i.2 w).trans hi',
      fun d hd => hi.mono fun _ h => h.trans hd.le⟩)).elim
  · obtain ⟨d,hd,hd'⟩ := exists_between hc
    exact (((h w _).mp le_rfl).2 d hd).mono fun _ h => h.trans_lt hd'

end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Logic -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

variable {K α β : Type} [Field K]

omit [NormedField L] in
lemma all_imp {w : Word S L α} {P Q}
    (h : w.All P) (g : ∀ f, P f → Q f) : w.All Q := by
  induction w with
  | leaf f => exact g f h
  | cut _ _ _ _ ih => exact ih h
  | add _ _ ih jh | mul _ _ ih jh => exact ⟨ih h.1,jh h.2⟩

structure Theory (v : K →+* L) (c : Config S K α) (ts : Multiset (ATest S L α))
    (N : ℝ → Word S L α → ℝ) : Prop where
  model (x) : Realizable.{1} (N x)
  transport {x y w} (hx : Word.All (c.Holds (S.core x)) w)
      (hy : Word.All (c.Holds (S.core y)) w)
      (F : Frame S) {U} (h : IsCell U) (d : ℝ) (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
    N y (w.cut F U h) ≤ exp d * N x (w.cut F U h)
  wall (x) (F : Frame S) (z : F.M) (f : α → L)
      (hx : c.Holds (S.core x) f) (hz : c.Holds (Scene.shift x (F.site z)) f)
      (hf : ∀ a, ‖f a‖ ≤ 1) {U} (h : IsCell U) (b : ℝ) (hb : ∀ k ∈ U, b ≤ ⟪z,k⟫) :
    N x ((Word.leaf f).cut F U h) ≤ exp (-b)
  test {t} (ht : t ∈ ts) :
    Meets (N t.center) t.word t.F t.U (fun r => t.h+t.d*r)
  sensor {z} (hz : z ∈ c.sensors)
      {x} (hx : x ∈ Ioo z.minus z.plus) (hr : c.Holds (S.core x) z.read)
      (F : Frame S) (i : Band) (t : ℝ) (ht : ∀ r ∈ Ioo i.a i.b, t ≤ z.tent x r) :
    N x ((Word.leaf (fun j => v (z.read j))).cut F (F.slab i) (F.slab_cell i)) ≤ exp (-t)

variable (v : K →+* L) (c : Config S K α) (ts : Multiset (ATest S L α))

lemma exists_worst [Finite α] : ∃ N, Theory v c ts N ∧ ∀ n, Theory v c ts n → n ≤ N := by
  choose N model low high using fun x => realize_sup (fun i : {n // Theory v c ts n} => i.2.model x)
  refine ⟨N,⟨model,?_,?_,?_,?_⟩, fun n h x => low x ⟨n,h⟩⟩
  · intro x y w hx hy F U h d hd
    exact high _ _ _ (mul_nonneg (Real.exp_pos _).le (real_nn (model x) _)) fun i =>
      (i.2.transport hx hy F h d hd).trans
        (mul_le_mul_of_nonneg_left (low x i _) (Real.exp_pos _).le)
  · intros
    apply high _ _ _ (Real.exp_pos _).le
    intro i; apply i.2.wall <;> assumption
  · exact fun ht V h g b hb => high _ _ _ (Real.exp_pos _).le fun i => i.2.test ht V h g b hb
  · exact fun hz _ hx hr F i t h => high _ _ _ (Real.exp_pos _).le fun j => j.2.sensor hz hx hr F i t h

def worst [Finite α] := (exists_worst v c ts).choose

lemma worst_theory [Finite α] : Theory v c ts (worst v c ts) :=
  (exists_worst v c ts).choose_spec.1

variable {v c ts}

lemma Theory.le [Finite α] {N} (h : Theory v c ts N) : N ≤ worst v c ts :=
  (exists_worst v c ts).choose_spec.2 N h

lemma Theory.restrict (m : ℝ) (f : β → α) {d us N}
    (h : Theory v (Config.pull f (Config.shift m c) + d)
      ((ts.map (ATest.shift m)).map (ATest.pull f) + us) N) :
    Theory v c ts (fun x w => N (x+m) (w.map f)) := by
  have lift {B : Type} {g : α → B} {x} (hg : c.Holds (S.core x) g) :
      (Config.pull f (Config.shift m c) + d).Holds (S.core (x+m)) (g ∘ f) := by
    rw [← Scene.shift_core]
    exact ((hg.shift m).pull f).add
  constructor
  · exact fun x => (h.model _).map f
  · intro x y w hx hy F U g b hb
    rw [Word.map]
    apply h.transport _ _ F g b
    · simpa using hb
    · rw [Word.all_map]; exact all_imp hx fun _ => lift
    · rw [Word.all_map]; exact all_imp hy fun _ => lift
  · intro x F z a hx hz ha U g b hb
    rw [Word.map,Word.map]
    apply h.wall _ F z _ (lift hx) _ (fun _ => ha _) g b hb
    rw [← Scene.shift_shift]
    exact ((hz.shift m).pull f).add

  · intro t ht V hv g b hb
    refine h.test (t := (t.shift m).pull f) ?_ V hv g b hb
    rw [Multiset.mem_add,Multiset.map_map]
    exact .inl (Multiset.mem_map.mpr ⟨t,ht,rfl⟩)
  · intro z hz x hx hr F i t ht
    rw [Word.map,Word.map]
    let z' : Sensor K β := ⟨z.band, z.read ∘ f, z.center+m, z.size⟩
    have hm : z'.minus = z.minus+m := by simp [Sensor.minus,z']; ring
    have hp : z'.plus = z.plus+m := by simp [Sensor.plus,z']; ring
    refine h.sensor (z := z') ?_ ?_ (lift hr) F i t ?_
    · unfold Config.pull Config.shift
      rw [Config.sensors_add,Config.sensors_map,Config.sensors_map,Multiset.map_map]
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨z,hz,rfl⟩))
    · simpa [hm,hp] using hx
    · intro r hr
      rw [Sensor.tent,hm,hp,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
      exact ht r hr

end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Value -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
  {z w : Sig S L α}

namespace World

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

variable (W)

lemma tap_leaf {f : α → L} {q} (h : W.c.Holds q f) {a}
    (g : ∀ i, ‖f i‖ ≤ exp (-a)) : W.Tap (ofFun f) (rod q a) :=
  tap_held (Eventually.of_forall fun _ => ⟨h,g⟩)

lemma eval_leaf {f : α → L} (h : W.c.Holds (S.core x) f) : W.Eval x (ofFun f) :=
  let ⟨c,_,b⟩ := leaf_bound f
  let ⟨a,g⟩ := exp_bound c
  ⟨a,W.tap_leaf h (fun i => (b i).trans g)⟩

omit [Finite α] in
lemma selector (x) : ∃ r : α → α, W.c.Holds (S.core x) r ∧
    ∀ f : α → L, W.c.Holds (S.core x) f → f ∘ r = f := by
  let view (i) (f : {f : α → L // W.c.Holds (S.core x) f}) := f.1 i
  let r := (Function.invFun view) ∘ view
  have held : W.c.Holds (S.core x) view := fun _ _ h => funext fun f => f.2 h
  exact ⟨r,held.comp _,fun f hf => funext fun i => congrFun
    (Function.invFun_eq (f := view) (b := view i) ⟨_,rfl⟩) ⟨f,hf⟩⟩

def pick (x) := (W.selector x).choose

omit [Finite α] in
lemma holds_pick (x) : W.c.Holds (S.core x) (W.pick x) := (W.selector x).choose_spec.1

def picked (x) : (α → L) →ₐ[L] (W.yard x).Part :=
  ((IsScalarTower.toAlgHom L (α → L) (Sig S L α)).comp
    (AlgHom.pi fun i => Pi.evalAlgHom L (fun _ => L) (W.pick x i))).codRestrict
      (W.yard x).bounded (fun f => W.eval_leaf (f := f ∘ W.pick x) ((W.holds_pick x).comp f))

def leaf (x) : (α → L) →ₐ[L] W.A x := (W.point x).comp (W.picked x)

lemma leaf_eq (x) (f) : W.leaf x f = W.val x (ofFun (f ∘ W.pick x)) :=
  (W.eval_leaf (f := f ∘ W.pick x) ((W.holds_pick x).comp f)).val.symm

lemma norm_leaf (x) (f) (c) (hc : 0 ≤ c) (g : ∀ i, ‖f i‖ ≤ c) : ‖W.leaf x f‖ ≤ c := by
  rw [leaf_eq]
  exact exp_test hc fun _ ha =>
    (W.tap_leaf ((W.holds_pick x).comp f) (fun _ => (g _).trans ha.le)).norm_le

def value (x) := (W.room x).eval (W.leaf x)

def profile (x) (u) := ‖W.value x u‖

lemma realistic (x) : Realizable.{1} (W.profile x) :=
  realize_lift ((W.room x).realizes _ (W.norm_leaf x))

lemma value_leaf {f : α → L} (h : W.c.Holds (S.core x) f) :
    W.value x (.leaf f) = W.val x (ofFun f) := by
  have hr : f ∘ W.pick x = f := (W.selector x).choose_spec.2 _ h
  rw [value,Room.eval,leaf_eq,hr]

lemma value_add (x) (u v) :
    W.value x (.add u v) = W.value x u + W.value x v := by simp [value,Room.eval]

lemma value_mul (x) (u v) :
    W.value x (.mul u v) = W.value x u * W.value x v := by simp [value,Room.eval]

lemma value_cut (x) (h : IsCell U) (u) :
    W.value x (.cut F U h u) = W.e x F U (W.value x u) := by rw [value,Room.eval]; rfl

lemma joint_value {u : Word S L α} (hx : u.All (W.c.Holds (S.core x)))
    (hy : u.All (W.c.Holds (S.core y))) :
    ∃ z, W.Eval x z ∧ W.val x z = W.value x u ∧ W.Eval y z ∧ W.val y z = W.value y u := by
  induction u with
  | leaf => exact ⟨_, W.eval_leaf hx, (W.value_leaf hx).symm,
      W.eval_leaf hy, (W.value_leaf hy).symm⟩
  | add _ _ ih jh =>
    obtain ⟨z,hz,eqz,hz',eqz'⟩ := ih hx.1 hy.1
    obtain ⟨w,hw,eqw,hw',eqw'⟩ := jh hx.2 hy.2
    rw [value_add,value_add,← eqz,← eqw,← eqz',← eqw']
    exact ⟨_,hz.add hw,hz.val_add hw,hz'.add hw',hz'.val_add hw'⟩
  | mul _ _ ih jh =>
    obtain ⟨z,hz,eqz,hz',eqz'⟩ := ih hx.1 hy.1
    obtain ⟨w,hw,eqw,hw',eqw'⟩ := jh hx.2 hy.2
    rw [value_mul,value_mul,← eqz,← eqw,← eqz',← eqw']
    exact ⟨_,hz.mul hw,hz.val_mul hw,hz'.mul hw',hz'.val_mul hw'⟩
  | cut F U h _ ih =>
    obtain ⟨z,hz,eq,hz',eq'⟩ := ih hx hy
    obtain ⟨s,p⟩ := path h
    obtain ⟨w,_,g⟩ := joint p hz hz'
    rw [value_cut,value_cut,← eq,← eq']
    exact ⟨w,g⟩

lemma profile_transport {u : Word S L α} (hx : u.All (W.c.Holds (S.core x)))
    (hy : u.All (W.c.Holds (S.core y))) (h : IsCell U)
    (d : ℝ) (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
    W.profile y (u.cut F U h) ≤ exp d * W.profile x (u.cut F U h) := by
  obtain ⟨z,hz,eq,hz',eq'⟩ := W.joint_value hx hy
  rw [profile,profile,value_cut,value_cut,← eq,← eq']
  exact transport hz hz' h hd

lemma profile_wall (x) (u : F.M) (g : α → L)
    (hx : W.c.Holds (S.core x) g) (hu : W.c.Holds (Scene.shift x (F.site u)) g)
    (hg : ∀ i, ‖g i‖ ≤ 1) (h : IsCell U) (b : ℝ) (hb : ∀ k ∈ U, b ≤ ⟪u,k⟫) :
    W.profile x ((Word.leaf g).cut F U h) ≤ exp (-b) := by
  rw [profile,value_cut,value_leaf W hx]
  have hu' : W.c.Holds (F.site (u+x•F.H)) g := by rw [Frame.site,Frame.H,F.apt.site_shift]; exact hu
  refine (W.tap_leaf (a := 0) hu' (by simpa)).lower_bound h (W.eval_leaf hx) b ?_
  intro k hk
  rw [inner_add_left, real_inner_smul_left,Frame.inner_H]
  linarith only [hb k hk]

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Pull -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β γ : Type} [Field K] {v : K →+* L} {z w : Sig S L α}
  {t u : Tape S L α} {f : β → α} {g : γ → β}

def copy (f : β → α) (t : Tape S L α) : Tape S L β := t.map (Extra.pull f)

lemma used_mono (h : t ≤ u) : used t ⊆ used u :=
  iUnion_mono fun _ => iUnion_mono' fun hx => ⟨Multiset.mem_of_le h hx,subset_rfl⟩

lemma used_fin (t : Tape S L α) : (used t).Finite :=
  (t.finite_toSet).biUnion fun e _ => by
    cases e with
    | tap z => exact z.vars.finite_toSet
    | split r z => exact z.vars.finite_toSet.insert _

lemma sig_id (z : Sig S L α) : signalPull id z = z := MvPolynomial.map_id z

lemma sig_comp (f : β → α) (g : γ → β) (z : Sig S L α) :
    signalPull g (signalPull f z) = signalPull (f ∘ g) z := by
  rw [signalPull,signalPull,MvPolynomial.map_map]
  rfl

lemma sig_vars (hf : Function.Surjective f) (z : Sig S L α) : vars (signalPull f z) = vars z := by
  rw [vars,vars,signalPull,MvPolynomial.vars_map_of_injective]
  intro a b h
  exact funext fun i => by obtain ⟨j,rfl⟩ := hf i; exact congrFun h j

lemma sig_leaf (f : β → α) (a : α → L) :
    signalPull f (ofFun a : Sig S L α) = ofFun (a ∘ f) := MvPolynomial.map_C _ _

lemma sig_var (f : β → α) (r : Row S L) :
    signalPull f (variableAt r : Sig S L α) = variableAt r := MvPolynomial.map_X _ _

lemma copy_id (t : Tape S L α) : copy id t = t := by
  unfold copy
  rw [show Extra.pull (S:=S) (R:=Row S L) (L:=L) (id : α → α) = id from
    funext fun e => by cases e <;> simp [Extra.pull,sig_id], Multiset.map_id]

lemma copy_comp (f : β → α) (g : γ → β) (t : Tape S L α) :
    copy g (copy f t) = copy (f ∘ g) t := by
  unfold copy
  rw [Multiset.map_map]
  congr 1
  funext e
  cases e <;> simp [Extra.pull,sig_comp]

lemma copy_mono (f : β → α) (h : t ≤ u) : copy f t ≤ copy f u := Multiset.map_le_map h

lemma copy_zero (f : β → α) : copy f (0 : Tape S L α) = 0 := by simp [copy]

lemma copy_add (f : β → α) (t u : Tape S L α) :
    copy f (t+u) = copy f t + copy f u := by simp [copy]

lemma copy_single (f : β → α) (e : Extra S (Row S L) L α) :
    copy f {e} = {e.pull f} := by simp [copy]

lemma used_copy (hf : Function.Surjective f) (t : Tape S L α) : used (copy f t) = used t := by
  have eq (e : Extra S (Row S L) L α) : (e.pull f).vars = e.vars := by
    cases e <;> simp [Extra.pull,Extra.vars,sig_vars hf]
  ext r; simp [used,copy,eq]

lemma physical_zero : Physical (0 : Tape S L α) := by simp [Physical,used_zero]

lemma Physical.copy (p : Physical t) (hf : Function.Surjective f) : Physical (copy f t) := by
  rwa [Physical,used_copy hf]

lemma Physical.add (p : Physical t) (q : Physical u) : Physical (t+u) := by
  rw [Physical,used_add]
  exact union_subset p q

def World.after (W : World S v α) (p : Physical t) : World S v α :=
  ⟨⟨W.c,W.good,W.tape+t,W.physical.add p⟩,W.eng⟩

def Own (t : Tape S L α) (z : Sig S L α) := vars z ⊆ used t

lemma Own.mono (o : Own t z) (h : t ≤ u) : Own u z := Subset.trans o (used_mono h)

lemma Own.copy (o : Own t z) (hf : Function.Surjective f) : Own (copy f t) (signalPull f z) := by
  rwa [Own,sig_vars hf,used_copy hf]

lemma Own.sub (o : Own t z) (p : Own t w) : Own t (z-w) := vars_sub o p
lemma Own.mul (o : Own t z) (p : Own t w) : Own t (z*w) := vars_mul o p
lemma Own.add (o : Own t z) (p : Own t w) : Own t (z+w) :=
  fun _ hr => union_subset o p (Finset.mem_union.mp (MvPolynomial.vars_add_subset z w hr))

def Apart (t : Tape S L α) (u : Tape S L β) := Disjoint (used t) (used u)

lemma Apart.symm {w : Tape S L β} (h : Apart t w) : Apart w t := Disjoint.symm h

lemma apart_add {w : Tape S L β} : Apart w (t+u) ↔ Apart w t ∧ Apart w u := by
  simp [Apart,used_add]

lemma apart_zero (t : Tape S L α) : Apart t (0 : Tape S L β) := by simp [Apart,used_zero]

end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Block -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β γ : Type} [Field K] {v : K →+* L} {z w : Sig S L α}
  {t u : Tape S L α} {f : β → α} {g : γ → β}

structure Job (S : Scene) (v : K →+* L) (α : Type) where
  word : Word S L α
  center : ℝ
  avoid : Set (Row S L)
  fin : avoid.Finite
  seed : Tape S L α

structure Trial (J : Job S v α) where
  β : Type
  [fin : Finite β]
  [ne : Nonempty β]
  f : β → α
  surj : Function.Surjective f
  W : World S v β
  held : (J.word.map f).All (W.c.Holds (S.core J.center))

instance {J : Job S v α} (x : Trial J) : Finite x.β := x.fin
instance {J : Job S v α} (x : Trial J) : Nonempty x.β := x.ne

variable {J : Job S v α}

def Trial.after (x : Trial J) (p : Physical t) : Trial J :=
  { x with W := x.W.after (p.copy x.surj) }

structure Block (J : Job S v α) where
  tape : Tape S L α
  physical : Physical tape
  fresh : Disjoint J.avoid (used tape)
  free (x : Trial J) (d : Disjoint (used x.W.tape \ used J.seed) (used tape)) :
    x.W.eng.cost x.W.c (x.W.tape + copy x.f tape) = x.W.eng.cost x.W.c (x.W.tape + copy x.f J.seed)

instance : Preorder (Block J) := .lift Block.tape

def Block.first (J : Job S v α) (p : Physical J.seed)
    (a : Disjoint J.avoid (used J.seed)) : Block J :=
  ⟨J.seed,p,a,fun _ _ => rfl⟩

variable {B C : Block J} {x : Trial J}

def Trial.Has (x : Trial J) (B : Block J) := copy x.f B.tape ≤ x.W.tape

lemma Trial.Has.down (h : x.Has C) (g : B ≤ C) : x.Has B :=
  (copy_mono _ g).trans h

abbrev Block.Owns (B : Block J) := Own B.tape

lemma Block.Owns.up (o : B.Owns z) (g : B ≤ C) : C.Owns z := o.mono g

namespace Block
variable {F : Frame S} {T : Lines F}

lemma extend [Nonempty α] (o : B.Owns z)
    (tap : ∀ x : Trial J, x.Has B → x.W.Tapped F (signalPull x.f z) T)
    (R : Recipe F T) :
    ∃ C, B ≤ C ∧ ∃ r, C.Owns (variableAt r) ∧
      ∀ x : Trial J, x.Has C → x.W.HasRecipe r (signalPull x.f z) R := by
  obtain ⟨r,pr,fr⟩ := (rows_infinite S L).exists_notMem_finite ((J.fin.union (used_fin B.tape)).union (used_fin J.seed))
  obtain ⟨fr,frSeed⟩ := not_or.mp fr
  let t := B.tape + {Extra.split r z (design F R.s)}
  have u : used t = insert r (used B.tape) := by
    rw [used_add,used_single,Extra.vars,union_insert,union_eq_left.mpr o]
  have phys : Physical t := by rw [Physical,u]; exact insert_subset pr B.physical
  have fresh : Disjoint J.avoid (used t) := by
    rw [u, disjoint_insert_right]; exact ⟨fun h => fr (.inl h), B.fresh⟩
  have free (x : Trial J) (d : Disjoint (used x.W.tape \ used J.seed) (used t)) :
      x.W.eng.cost x.W.c (x.W.tape + copy x.f t) = x.W.eng.cost x.W.c (x.W.tape + copy x.f J.seed) := by
    rw [copy_add,copy_single,← add_assoc]
    rw [u,disjoint_insert_right] at d
    refine Eq.trans ?_ (B.free x d.2)
    let y := x.after B.physical
    have h : y.Has B := (le_add_self : copy x.f B.tape ≤ x.W.tape + _)
    apply ((tap y h).ready R).install ((o.copy y.surj).mono h) r pr
    change r ∉ used (x.W.tape + copy x.f B.tape)
    rw [used_add,used_copy x.surj]
    exact not_or.mpr ⟨fun h => d.1 ⟨h,frSeed⟩,fun m => fr (.inr m)⟩
  refine ⟨⟨t,phys,fresh,free⟩,(le_self_add : B.tape ≤ t),r,?_,fun x h => ?_⟩
  · change vars _ ⊆ used t
    rw [vars_var,u]; simp
  · apply World.exposes_mem
    refine Multiset.mem_of_le (h : copy x.f t ≤ x.W.tape) ?_
    rw [copy_add,copy_single]
    simp [Extra.pull]

open World

variable [Nonempty α] {c h : ℝ}

lemma branch_pos (o : B.Owns z)
    (tap : ∀ x : Trial J, x.Has B → x.W.Tapped F (signalPull x.f z) T)
    (ax : axis F c h ∈ T) {f : Fence F} (hf : 0 ≤ f.b) :
    ∃ C, B ≤ C ∧ ∃ l r, C.Owns l ∧ C.Owns r ∧ ∀ x : Trial J, x.Has C →
      x.W.Branch T c h f (signalPull x.f z) (signalPull x.f l) (signalPull x.f r) := by
  obtain ⟨b,R,pr⟩ := promise_error ax (f.loc c)
  obtain ⟨A,ba,s,os,a⟩ := extend o tap R
  let m := spare f c b
  let w := z - variableAt s
  have ow : A.Owns w := (o.up ba).sub os
  have st (x : Trial J) (ha : x.Has A) :
      x.W.Substitute T m (signalPull x.f z) (signalPull x.f w) := by
    rw [map_sub,sig_var]
    exact (a x ha).substitute pr (tap x (ha.down ba))
  have ax' : axis F c h ∈ insert m T := Finset.mem_insert_of_mem ax
  obtain ⟨R',pr'⟩ := promise_exact ax' hf (.inl ⟨b,Finset.mem_insert_self ..⟩)
  obtain ⟨C,ac,r,orr,d⟩ := extend ow (fun x g => (st x g).tapped) R'
  refine ⟨C,ba.trans ac,w-variableAt r,_,(ow.up ac).sub orr,orr, fun x g => ?_⟩
  rw [map_sub,sig_var]
  have u := st x (g.down ac)
  exact u.branch ((d x g).branch pr' u.tapped)

lemma branch (o : B.Owns z)
    (tap : ∀ x : Trial J, x.Has B → x.W.Tapped F (signalPull x.f z) T)
    (ax : axis F c h ∈ T) (f : Fence F) :
    ∃ C, B ≤ C ∧ ∃ l r, C.Owns l ∧ C.Owns r ∧ ∀ x : Trial J, x.Has C →
      x.W.Branch T c h f (signalPull x.f z) (signalPull x.f l) (signalPull x.f r) := by
  rcases le_total 0 f.b with hn|hn
  · exact branch_pos o tap ax hn
  obtain ⟨C,d,l,r,ol,orr,b⟩ := branch_pos o tap ax (f:=f.flip) (neg_nonneg.mpr hn)
  exact ⟨C,d,r,l,orr,ol,fun x g => (b x g).flip⟩

lemma project (o : B.Owns z)
    (tap : ∀ x : Trial J, x.Has B → x.W.Tapped F (signalPull x.f z) T)
    (ax : axis F c h ∈ T) {U : Set F.M} {s} (p : Path U s) :
    ∃ C, B ≤ C ∧ ∃ w, C.Owns w ∧ ∀ x : Trial J, x.Has C →
      x.W.Run T c h (signalPull x.f z) U s (signalPull x.f w) := by
  induction p with
  | start => exact ⟨B,le_rfl,z,o,fun x g => start_run c h (tap x g)⟩
  | cut p f ok ih =>
    obtain ⟨A,d,v,ov,r⟩ := ih
    obtain ⟨C,e,w,_,ow,-,b⟩ :=
      branch ov (fun x g => (r x g).trail_ok) (trail_mem ax) f
    exact ⟨C,d.trans e,w,ow,fun x g => (r x (g.down e)).cut p ok (b x g)⟩

lemma compile [Finite α] (B : Block J) (w : Word S L α)
    (held : ∀ x : Trial J, (w.map x.f).All (x.W.c.Holds (S.core c))) :
    ∃ C, B ≤ C ∧ ∃ z, C.Owns z ∧ ∃ h : ℝ, ∀ x : Trial J, x.Has C →
      x.W.Tap (signalPull x.f z) (rod (S.core c) h) ∧
      x.W.val c (signalPull x.f z) = x.W.value c (w.map x.f) := by
  induction w generalizing B with
  | leaf f =>
    obtain ⟨b,-,hb⟩ := leaf_bound f
    obtain ⟨h,hh⟩ := exp_bound b
    refine ⟨B,le_rfl,ofFun f,by simp [Owns,Own,vars_ofFun],h,fun x _ => ?_⟩
    rw [sig_leaf,Word.map]
    have a : x.W.c.Holds (S.core c) (f ∘ x.f) := by simpa [Word.map,Word.All] using held x
    exact ⟨x.W.tap_leaf a (fun i => (hb _).trans hh),(x.W.value_leaf a).symm⟩
  | add w w' i j =>
    simp only [Word.map,Word.All] at held
    obtain ⟨A,d,y,o,a,r⟩ := i B (fun x => (held x).1)
    obtain ⟨C,e,z,p,b,s⟩ := j A (fun x => (held x).2)
    refine ⟨C,d.trans e,y+z,(o.up e).add p,min a b,fun x g => ?_⟩
    obtain ⟨t,v⟩ := r x (g.down e)
    obtain ⟨t',v'⟩ := s x g
    rw [map_add,Word.map,value_add,t.eval.val_add t'.eval,v,v']
    exact ⟨(t.lower (min_le_left ..)).add (t'.lower (min_le_right ..)),rfl⟩
  | mul w w' i j =>
    simp only [Word.map,Word.All] at held
    obtain ⟨A,d,y,o,a,r⟩ := i B (fun x => (held x).1)
    obtain ⟨C,e,z,p,b,s⟩ := j A (fun x => (held x).2)
    refine ⟨C,d.trans e,y*z,(o.up e).mul p,a+b,fun x g => ?_⟩
    obtain ⟨t,v⟩ := r x (g.down e)
    obtain ⟨t',v'⟩ := s x g
    rw [map_mul,Word.map,value_mul,t.eval.val_mul t'.eval,v,v']
    exact ⟨t.mul_rod t',rfl⟩
  | cut F U h w i =>
    simp only [Word.map,Word.All] at held
    obtain ⟨A,d,y,o,a,r⟩ := i B held
    obtain ⟨s,p⟩ := path h
    have ax := Finset.mem_singleton_self (axis F c a)
    obtain ⟨C,e,z,oz,R⟩ := project o (fun x g =>
      tapped_singleton.mpr (by rw [plot_axis]; exact (r x g).1)) ax p
    refine ⟨C,d.trans e,z,oz,a,fun x g => ⟨(R x g).tapped.on_axis ax,?_⟩⟩
    rw [Word.map,value_cut,(R x g).val ax,(r x (g.down e)).2]

end Block
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Recover -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
  {z w : Sig S L α}

namespace World

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

lemma recover (hx : W.Eval x z) (hy : W.Eval y z)
    (h : F.Window U) {b : ℝ}
    (known : ∀ V, IsCell V → V ⊆ U → ∀ t : ℝ, (∀ k ∈ V, t ≤ b+(y-x)*k.fst) →
      ‖W.e x F V (W.val x z)‖ ≤ exp (-t)) :
    ‖W.e y F U (W.val y z)‖ ≤ exp (-b) := by
  refine le_exp_slack fun ε he => ?_
  obtain ⟨i,hi⟩ := h.bounded
  obtain ⟨T,m⟩ := mesh F i (by positivity : 0 < (ε/2)/(|y-x|+1))
  let := W.ultra y
  refine m.use (glue (W.action y) F (W.val y z) _) h.cell hi ?_
  intro j hj V hV vu vj
  have osc (k) (hk : k ∈ V) : |(y-x)*(k.fst - j.a)| ≤ ε/2 := by
    have h := (m.tiny j hj).2.2
    have u := (vj hk).1
    have v := (vj hk).2
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr u.le)]
    have h₀ := (lt_div_iff₀ (by positivity : 0 < |y-x|+1)).mp h
    nlinarith only [h₀, mul_le_mul_of_nonneg_left v.le (abs_nonneg (y-x)),u,v]
  exact transport_bound hx hy hV
    (known V hV vu (b+(y-x)*j.a-ε/2) (fun k hk => by linarith only [(abs_le.mp (osc k hk)).1]))
    (fun k hk => by linarith only [(abs_le.mp (osc k hk)).2])

lemma across (F : Frame S) {lo hi : ℝ} (l : 0 < lo) (r : 0 < hi)
    {P} (g : Glues F P) {U} (h : IsCell U)
    (out : ∀ V, IsCell V → V ⊆ U → (∀ k ∈ V, k.fst ∉ Ioo lo hi) → P V)
    (inside : ∀ V, lo < hi → IsCell V → V ⊆ U → (∀ k ∈ V, k.fst ∈ Ioo lo hi) → P V) :
    P U := by
  rcases lt_or_ge lo hi with m|m
  · have c : IsCut U F.H lo := ⟨h,F.H_ne_zero,fun _ => l.ne'⟩
    refine g c (out _ c.left inter_subset_left ?_) ?_
    · simp only [mem_inter_iff,mem_half,F.inner_H]; exact fun _ hk b => hk.2.not_gt b.1
    have d : IsCut (U ∩ half (-F.H) (-lo)) F.H hi :=
      ⟨c.flip.left,F.H_ne_zero,fun _ => r.ne'⟩
    apply g d
    · refine inside _ m d.left (fun _ hk => hk.1.1) ?_
      simp only [mem_inter_iff,mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]
      exact fun _ hk => ⟨hk.1.2,hk.2⟩
    · refine out _ d.flip.left (fun _ hk => hk.1.1) ?_
      simp only [mem_inter_iff,mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]
      exact fun _ hk b => hk.2.not_gt b.2
  · exact out _ h subset_rfl (by simp [Ioo_eq_empty_of_le m])

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Sensor -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip NumberField

variable {K α : Type} [Field K] {m : Sensor K α} {x : ℝ} {v : K →+* L}

def Integral (v : K →+* L) := ∀ i : 𝓞 K, ‖v i‖ ≤ 1

abbrev Interior (m : Sensor K α) (x) := x ∈ Ioo m.minus m.plus

lemma Interior.size (h : Interior m x) : 0 < m.size := by
  have u := h.1
  have v := h.2
  unfold Sensor.minus at u
  unfold Sensor.plus at v
  linarith only [u,v]

abbrev peak (m : Sensor K α) := (m.band.a+m.band.b)/2

lemma peak_pos (m : Sensor K α) : 0 < peak m := by unfold peak; exact half_pos (add_pos m.band.pos m.band.pos')

abbrev rightH (m : Sensor K α) := -(m.band.a*m.size)
abbrev leftH (m : Sensor K α) := m.band.b*m.size

abbrev readVal (v : K →+* L) (m : Sensor K α) := fun i => v (m.read i)
abbrev readWord (S : Scene) (v : K →+* L) (m : Sensor K α) : Word S L α := .leaf (readVal v m)

namespace World
variable [Finite α] [Nonempty α] {W : World S v α}

open Fence

omit [Finite α] [Nonempty α] in
lemma holds_read (hr : W.c.Holds (S.core x) m.read) :
    W.c.Holds (S.core x) (readVal v m) := hr.comp (fun i => v i)

lemma value_read (hr : W.c.Holds (S.core x) m.read) :
    W.value x (readWord S v m) = W.val x (reading v m) :=
  W.value_leaf (holds_read hr)

structure Piece (W : World S v α) (m : Sensor K α) (x : ℝ) {F : Frame S} (f : Fence F)
    (z : Sig S L α) : Prop where
  tap : W.Tap z (rod (S.core x) 0)
  steep : W.Steep z x f
  ne : f.b ≠ 0
  eq : W.e x F f.side (W.value x (readWord S v m)) = W.val x z

variable {F : Frame S} {f : Fence F} {z w : Sig S L α}

lemma Steep.fixed (h : W.Steep z x f) (ne : f.b ≠ 0) {y} (e : W.Eval y z) :
    W.e y F f.side (W.val y z) = W.val y z :=
  (e_fixed (Path.single f ne).cell).mpr ((keeps_singleton.mpr h).band (Path.single f ne) e)

lemma piece (ne : f.b ≠ 0) (hr : W.c.Holds (S.core x) m.read)
    (tz : W.Tap z (rod (S.core x) 0)) (sz : W.Steep z x f)
    (tw : W.Tap w (rod (S.core x) 0)) (sw : W.Steep w x f.flip)
    (add : reading v m = z + w) :
    W.Piece m x f z := by
  refine ⟨tz,sz,ne,?_⟩
  have nr : f.flip.b ≠ 0 := neg_ne_zero.mpr ne
  have zero : W.e x F f.side (W.val x w) = 0 :=
    (W.action x).disjoint_range F (Path.single _ ne).cell (Path.single _ nr).cell
      (fence_disjoint f) (sw.fixed nr tw.eval)
  rw [value_read hr, add, tz.eval.val_add tw.eval, map_add, zero, add_zero, sz.fixed ne tz.eval]

lemma slice (I : Integral v) (hr : W.c.Holds (S.core x) m.read) (F : Frame S) :
    ∃ z w, W.Piece m x (east F (peak m)) z ∧ W.Piece m x (west F (peak m)) w ∧
      reading v m = z + w := by
  have h : W.Tapped F (reading v m) {axis F x 0} := by
    refine tapped_singleton.mpr ?_
    rw [plot_axis]
    exact W.tap_leaf (holds_read hr) fun i => by simpa [readVal] using I (m.read i)
  have ax := Finset.mem_singleton_self (axis F x 0)
  have p : 0 < (east F (peak m)).b := peak_pos m
  obtain ⟨z,w,b,eq⟩ := split_exact h ax p.le (.inr ⟨rfl,_,rfl⟩)
  have l := b.left.on_axis ax
  have r := b.right.on_axis ax
  refine ⟨z,w,piece p.ne' hr l b.left_steep r b.right_steep eq,
    piece (neg_ne_zero.mpr p.ne') hr r b.right_steep l ?_ (eq.trans (add_comm ..)), eq⟩
  simpa using b.left_steep

lemma sensor_taps (mem : m ∈ W.c.sensors) (pos : 0 < m.size) :
    ∃ z w, W.Tap z (rod (S.core m.plus) (rightH m)) ∧
      W.Tap w (rod (S.core m.minus) (leftH m)) ∧ reading v m = z+w := by
  obtain ⟨c,hc⟩ : ∃ c, W.c = c + Config.sensor m := by
    refine ⟨⟨W.c.records,W.c.sensors.erase m⟩,?_⟩
    apply Config.ext <;> simp
    rw [add_comm,Multiset.singleton_add,Multiset.cons_erase mem]
  have good : c.Good := (Config.good_add.mp (hc ▸ W.good)).1
  let s : Shape S.Site := fun _ => sensorSplit S pos
  have p (n) : minus S m ∈ (s n).B.pairs := by simp [s,sensorSplit,Book.single,Book.pairs]
  have e : W.Exposes (name (reading v m) s) (reading v m) s := by
    apply Can.split (can_of (P:=fun _ => True) fun _ _ => trivial)
    refine fun t _ => ⟨by simp [reading,vars_ofFun], fun r hr => ?_⟩
    let a : Extra S _ _ _ := .split r (reading v m) s
    rw [hc, W.eng.free_sensor good pos (variableAt r) _, W.eng.sensor good pos r hr]
    have ha : a ∈ t + {a} := by simp
    exact Eventually.of_forall fun n =>
      ⟨⟨a,ha,.inl ⟨rfl,_,p n,fits_refl _⟩⟩,⟨a,ha,.inr ⟨rfl,fits_refl _⟩⟩⟩
  exact ⟨_,_,e.lo,e.row (Eventually.of_forall fun n => ⟨_,p n,fits_refl _⟩),
    (sub_add_cancel ..).symm⟩

lemma sensor (I : Integral v) (mem : m ∈ W.c.sensors) (hx : Interior m x)
    (hr : W.c.Holds (S.core x) m.read) (F : Frame S)
    (i : Band) (t) (ht : ∀ r ∈ Ioo i.a i.b, t ≤ m.tent x r) :
    W.profile x ((readWord S v m).cut F (F.slab i) (F.slab_cell i)) ≤ exp (-t) := by
  obtain ⟨z,w,a,b,sum⟩ := slice I hr F
  obtain ⟨r,l,tr,tl,rl⟩ := sensor_taps mem hx.size
  have dif : r - z = w - l := by
    rw [← sub_eq_iff_eq_add.mpr rl,sum]; abel
  have ev : W.Eval x (r-z) := by
    refine Eval.bridge ?_ (tr.eval.sub (a.steep.right a.tap.eval hx.2)) hx
    rw [dif]; exact (b.steep.left b.tap.eval hx.1).sub tl.eval
  have er : W.Eval x r := by simpa using ev.add a.tap.eval
  have el : W.Eval x l := by simpa [dif] using b.tap.eval.sub ev
  rw [profile, W.value_cut, value_read hr, rl, er.val_add el, map_add]
  refine (W.ultra x ..).trans (max_le ?_ ?_)
  · rw [← site_core F] at tr
    refine tr.lower_bound (F.slab_cell i) er t fun k hk => ?_
    rw [real_inner_smul_left,F.inner_H]
    unfold rightH; linarith only [(le_min_iff.mp (ht k.fst hk)).1]
  · rw [← site_core F] at tl
    refine tl.lower_bound (F.slab_cell i) el t fun k hk => ?_
    rw [real_inner_smul_left,F.inner_H]
    unfold leftH; linarith only [(le_min_iff.mp (ht k.fst hk)).2]

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.InstallSensor -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip NumberField MeasureTheory Momentum

variable {K α : Type} [Field K] {m : Sensor K α} {x d : ℝ}
  {F : Frame S} {v : K →+* L}

abbrev slide (m : Sensor K α) (d) := { m with center := m.center + d }

lemma Interior.lo (h : Interior m x) : 0 < m.lo x :=
  div_pos (mul_pos m.band.pos h.size) (sub_pos.mpr h.2)

lemma Interior.hi (h : Interior m x) : 0 < m.hi x :=
  div_pos (mul_pos m.band.pos' h.size) (sub_pos.mpr h.1)

lemma Interior.band (h : Interior m x) (r) :
    0 < m.tent x r ↔ r ∈ Ioo (m.lo x) (m.hi x) := by
  rw [Sensor.tent, lt_min_iff,mem_Ioo,Sensor.lo, Sensor.hi,
    div_lt_iff₀ (sub_pos.mpr h.2), lt_div_iff₀ (sub_pos.mpr h.1)]
  constructor <;> intro <;> constructor <;> linarith

lemma slide_tent (m : Sensor K α) (d x r) :
    (slide m d).tent x r = m.tent x r + d*r := by
  unfold Sensor.tent Sensor.plus Sensor.minus
  simp only [← min_add_add_right]
  congr 1 <;> ring

lemma toll (F : Frame S) (h : Interior m x) (hd : 0 ≤ d) :
    ∃ g : F.M → ℝ, Integrable g (Λ F.M) ∧ (∀ k, 0 ≤ g k) ∧
      (∀ k : F.M, 0 < m.tent x k.fst → d*k.fst ≤ g k) ∧
      ∫ k, g k ∂(Λ F.M) ≤ d * max 0 (Real.log (m.hi x / m.lo x)) := by
  rcases lt_or_ge (m.lo x) (m.hi x) with l|l
  · let i : Band := ⟨_,_,h.lo,l⟩
    obtain ⟨a,b⟩ := charge_info (F.slab_window i) 0 d
    refine ⟨_,a,charge_nn (fun k hk => by rw [zero_add]; exact mul_nonneg hd (i.pos.trans hk.1).le), fun k hk => ?_, ?_⟩
    · rw [charge,indicator_of_mem (show k ∈ F.slab i from (h.band _).mp hk), zero_add]
    · rw [b,fee,mul_zero,zero_add,F.moment_slab,mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right ..) hd
  · refine ⟨fun _ => 0, integrable_zero _ _ _, fun _ => le_rfl, ?_, by rw [integral_zero]; exact mul_nonneg hd (le_max_left _ _)⟩
    simp [h.band, Ioo_eq_empty_of_le l]

namespace World
variable [Finite α] [Nonempty α] {W : World S v α} {f : Fence F} {z : Sig S L α}

lemma e_smaller {U V : Set F.M} (u : IsCell U) (v : IsCell V) (sub : U ⊆ V)
    (a : W.A x) : W.e x F U (W.e x F V a) = W.e x F U a := by
  simpa only [inter_eq_left.mpr sub] using! (W.action x).inter F u v a

abbrev Known (W : World S v α) (m : Sensor K α) (x) (F : Frame S) :=
  Slabs (W.profile x) (readWord S v m) F (m.lo x) (m.hi x) (m.tent x)

variable {y b : ℝ}

lemma Piece.endpoint (p : W.Piece m x f z) (h : Interior m x)
    (known : W.Known m x F) (e : W.Eval y z)
    (side : ∀ k ∈ f.side, m.tent x k.fst = b+(y-x)*k.fst) :
    W.Weak z (S.core y) b := by
  apply e.weak
  rw [← p.steep.fixed p.ne e]
  have cell := (Path.single _ p.ne).cell
  refine across F h.lo h.hi (glue (W.action y) F (W.val y z) _) cell ?_ ?_
  · intro V v sub out
    refine transport_bound p.tap.eval e v ((W.contraction x F v _).trans p.tap.norm_le)
      (fun k hk => ?_)
    rw [← side k (sub hk)]
    exact not_lt.mp (fun a => out k hk ((h.band _).mp a))
  · intro V lt v sub inside
    let i : Band := ⟨_,_,h.lo,lt⟩
    have vs : V ⊆ F.slab i := fun k => inside k
    refine recover p.tap.eval e ⟨v,i,vs⟩ ?_
    intro U u uv t ht
    have a := via_slabs (W.realistic x) (by unfold Sensor.tent; fun_prop) i known
      U (uv.trans vs) u t (fun k hk => (ht k hk).trans (side k (sub (uv hk))).ge)
    rw [profile,W.value_cut] at a
    rw [← p.eq,e_smaller u cell (uv.trans sub)]
    exact a

lemma Piece.pay (p : W.Piece m x f z) (h : Interior m x)
    (known : W.Known m x F) (e : W.Eval y z)
    (side : ∀ k ∈ f.side, m.tent x k.fst = b+(y-x)*k.fst)
    (low : Away {f} ∨ b < 0) {y'} (eq : y' = y + d) (e' : W.Eval y' z)
    {g} (hg : Integrable g (Λ F.M)) (nn : ∀ k, 0 ≤ g k)
    (ok : ∀ k : F.M, 0 < (slide m d).tent x k.fst → d*k.fst ≤ g k) :
    W.Can (∫ k, f.side.indicator g k ∂Λ F.M) (Lit z (rod (S.core y') b)) := by
  have a := p.tap.weak
  have c := p.endpoint h known e side
  rw [← site_core F] at a c
  have s := Path.single _ p.ne
  refine (keeps_singleton.mpr p.steep).guard.improve e' a c b low _
    (hg.indicator s.cell.isOpen.measurableSet)
    (indicator_nonneg (fun k _ => nn k)) ?_
  rw [s.eq]
  intro k hk
  rw [real_inner_smul_left, real_inner_smul_left, F.inner_H,indicator_of_mem hk, eq]
  by_cases ht : 0 < (slide m d).tent x k.fst
  · linarith only [ok k ht,le_max_right (0 + x * k.fst) (b + y * k.fst)]
  · rw [slide_tent, side k hk] at ht
    linarith only [not_lt.mp ht, nn k,le_max_left (0 + x * k.fst) (b + y * k.fst)]

lemma pay_sensor {w : Sig S L α} {r l : ℝ}
    (cz : W.Can r (Lit z (rod (S.core m.plus) (rightH m))))
    (cw : W.Can l (Lit w (rod (S.core m.minus) (leftH m))))
    (sum : reading v m = z+w) (pos : 0 < m.size) (le : r+l ≤ b) :
    W.eng.cost (W.c + Config.sensor m) W.tape ≤ W.eng.cost W.c W.tape + b := by
  have can := (cz.pair cw (fun _ _ h e => e.mono h)).weaken le
  have good := Config.good_add.mpr ⟨W.good,Config.good_sensor.mpr pos.le⟩
  simpa using can.finish good (t:=0) (by simp [Physical,used_zero]) (fun u _ h => by
    rw [add_zero]
    exact W.eng.free_sensor W.good pos w (by rw [sum,add_sub_cancel_right]; exact h.2.and h.1))

open Fence

lemma pay_slide (I : Integral v) (h : Interior m x) (hr : W.c.Holds (S.core x) m.read)
    (known : W.Known m x F) (hd : 0 ≤ d) (h' : Interior (slide m d) x) :
    W.eng.cost (W.c + Config.sensor (slide m d)) W.tape ≤ W.eng.cost W.c W.tape +
      ↑(d * max 0 (Real.log ((slide m d).hi x / (slide m d).lo x))) := by
  obtain ⟨z,w,r,l,sum⟩ := slice I hr F
  obtain ⟨g,hg,nn,ok,fee⟩ := toll F h' hd
  have rr {y} := r.steep.right r.tap.eval (y:=y)
  have ll {y} := l.steep.left l.tap.eval (y:=y)
  refine pay_sensor
    (r.pay (b:=rightH m) h known (rr h.2) ?_ (.inr (neg_lt_zero.mpr (mul_pos m.band.pos h.size)))
      (by simp [Sensor.plus]; ring) (rr h'.2) hg nn ok)
    (l.pay (b:=leftH m) h known (ll h.1) ?_ (.inl ⟨_, Finset.mem_singleton_self _,
        neg_lt_zero.mpr (peak_pos m)⟩)
      (by simp [Sensor.minus]; ring) (ll h'.1) hg nn ok)
    sum h'.size ?_
  · intro k hk
    have h₁ := mul_le_mul_of_nonneg_left ((east_side _ k).mp hk).le h.size.le
    unfold peak at h₁
    unfold Sensor.tent Sensor.plus Sensor.minus rightH
    rw [min_eq_left (by linarith only [h₁])]
    ring
  · intro k hk
    have h₁ := mul_le_mul_of_nonneg_left ((west_side _ k).mp hk).le h.size.le
    unfold peak at h₁
    unfold Sensor.tent Sensor.plus Sensor.minus leftH
    rw [min_eq_right (by linarith only [h₁])]
    ring
  apply le_trans _ fee
  have a := hg.indicator (Path.single _ r.ne).cell.isOpen.measurableSet
  have b := hg.indicator (Path.single _ l.ne).cell.isOpen.measurableSet
  rw [← integral_add a b]
  refine integral_mono (a.add b) hg (fun k => ?_)
  simp only [indicator,east_side,west_side]
  split_ifs <;> linarith [nn k]

lemma install_sensor (I : Integral v) (h : Interior m x) (hr : W.c.Holds (S.core x) m.read)
    (known : W.Known m x F) :
    W.eng.cost (W.c + Config.sensor m) W.tape = W.eng.cost W.c W.tape := by
  apply le_antisymm _ (W.eng.mono W.good (Config.good_sensor.mpr h.size.le))
  have eq : slide m 0 = m := by apply Sensor.ext <;> simp
  simpa [eq] using pay_slide I h hr known le_rfl (by rwa [eq])

lemma shift_sensor (I : Integral v) (mem : m ∈ W.c.sensors)
    (h : Interior m x) (hr : W.c.Holds (S.core x) m.read)
    (hd : 0 ≤ d) (h' : Interior (slide m d) x) :
    W.eng.cost (W.c + Config.sensor (slide m d)) W.tape ≤ W.eng.cost W.c W.tape +
      ↑(d * max 0 (Real.log ((slide m d).hi x / (slide m d).lo x))) :=
  pay_slide (F:=Classical.ofNonempty) I h hr (fun i _ _ => sensor I mem h hr _ i) hd h'

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Probe -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

abbrev Test := ATest
variable {K α β : Type} [Field K] {v : K →+* L} {t : Test S L α}
  {z : Sig S L α} {f : β → α}

abbrev retarget (t : Test S L α) (h d : ℝ) := { t with h, d }

omit [NormedField L] in
lemma pull_pull {γ : Type} (t : Test S L α) (f : β → α) (g : γ → β) :
    (t.pull f).pull g = t.pull (f ∘ g) := by
  simp only [ATest.pull,Word.map_map]

omit [NormedField L] in
lemma pull_id (t : Test S L α) : t.pull id = t := by simp [ATest.pull]

namespace World
variable [Finite α] [Nonempty α] {W : World S v α}

def Output (W : World S v α) (t : Test S L α) (z : Sig S L α) :=
  (∀ x, W.Eval x z) ∧
  W.val t.center z = W.e t.center t.F t.U (W.value t.center t.word) ∧
  ∃ s, Path t.U s ∧ W.Keeps z t.center s ∧ Away s

lemma Output.sub (o : W.Output t z) {V : Set t.F.M} (h : IsCell V) (sub : V ⊆ t.U) :
    W.e t.center t.F V (W.val t.center z) = W.value t.center (t.word.cut t.F V h) := by
  rw [o.2.1,e_smaller h t.window.cell sub,value_cut]

end World

structure Prep (v : K →+* L) (t : Test S L α) (p : Tape S L α)
    (z : Sig S L α) : Prop where
  physical : Physical p
  owns : Own p z
  spec {β : Type} [Finite β] [Nonempty β] {f : β → α} (hf : Function.Surjective f)
    (W : World S v β) (h : (t.pull f).Held W.c) :
    (Apart W.tape p → W.eng.cost W.c (W.tape + copy f p) = W.eng.cost W.c W.tape) ∧
    (copy f p ≤ W.tape → W.Output (t.pull f) (signalPull f z))

variable {p : Tape S L α}

lemma Prep.retarget (P : Prep v t p z) (h d) : Prep v (retarget t h d) p z :=
  ⟨P.physical,P.owns,fun hf W g => P.spec hf W g⟩

lemma Prep.copy (P : Prep v t p z) (hf : Function.Surjective f) :
    Prep v (t.pull f) (copy f p) (signalPull f z) := by
  refine ⟨P.physical.copy hf,P.owns.copy hf,?_⟩
  intro γ _ _ g hg W h
  rw [pull_pull] at h
  rw [pull_pull,sig_comp,copy_comp,Apart,used_copy hf]
  exact P.spec (hf.comp hg) W h

open Fence World

lemma prepare [Finite α] [Nonempty α] (v : K →+* L) (t : Test S L α)
    {D} (d : Set.Finite D) :
    ∃ p z, Prep v t p z ∧ Disjoint D (used p) := by
  obtain ⟨i,hi⟩ := t.window.bounded
  obtain ⟨s,a⟩ := path t.window.cell
  have b := a.append (east t.F i.b) (fun k hk => (east_side _ _).mpr (hi hk).2)
  have c := b.append (west t.F i.a) (fun k hk => (west_side _ _).mpr (hi hk).1)
  let J : Job S v α := ⟨t.word,t.center,D,d,0⟩
  obtain ⟨A,-,y,o,h,r⟩ := (Block.first J physical_zero (by simp [J,used_zero])).compile t.word Trial.held
  have ax := Finset.mem_singleton_self (axis t.F t.center h)
  obtain ⟨B,e,z,oz,R⟩ := Block.project o (fun x g =>
    tapped_singleton.mpr (by rw [plot_axis]; exact (r x g).1)) ax c
  refine ⟨_,_,⟨B.physical,oz,?_⟩,B.fresh⟩
  intro β _ _ f hf W held
  let x : Trial J := ⟨β,f,hf,W,held⟩
  refine ⟨fun d => ?_,fun g => ?_⟩
  · simpa only [show J.seed = 0 by rfl, copy_zero,add_zero] using
      B.free x (Disjoint.mono_left sdiff_subset d)
  have g : x.Has B := g
  have run := R x g
  refine ⟨?_,?_,_,c, run.keeps,_, Finset.mem_insert_self .., neg_lt_zero.mpr i.pos⟩
  · have ev := (run.tapped.on_axis ax).eval
    obtain ⟨w,k⟩ := keeps_insert.mp run.keeps
    intro u
    rcases lt_trichotomy u t.center with h|h|h
    · exact w.left ev h
    · exact h ▸ ev
    · exact (keeps_insert.mp k).1.right ev h
  · exact (run.val ax).trans (congrArg _ (r x (g.down e)).2)

abbrev target (t : Test S L α) := rod (S.core (t.center + t.d)) t.h
abbrev finalTape (t : Test S L α) (z : Sig S L α) : Tape S L α := {Extra.tap z (target t)}

abbrev depth (t : Test S L α) (a b : ℝ) := fun r => (t.h-a)+(t.d-b)*r

abbrev Pass (N : ℝ → Word S L α → ℝ) (t : Test S L α) :=
  Meets (N t.center) t.word t.F t.U (fun r => t.h+t.d*r)

abbrev Near (N : ℝ → Word S L α → ℝ) (t : Test S L α) (a b) :=
  Meets (N t.center) t.word t.F t.U (depth t a b)

abbrev Accept (t : Test S L α) (a b : ℝ) := ∀ k ∈ t.U, 0 ≤ a + b*k.fst

variable [Finite α] [Nonempty α] {W : World S v α}

lemma Prep.here (P : Prep v t p z) (h : t.Held W.c) :
    (Apart W.tape p → W.eng.cost W.c (W.tape + p) = W.eng.cost W.c W.tape) ∧
    (p ≤ W.tape → W.Output t z) := by
  simpa only [sig_id,copy_id,pull_id] using P.spec Function.surjective_id W (by rwa [pull_id])

namespace World

lemma Output.pass (o : W.Output t z) (mem : finalTape t z ≤ W.tape) :
    Pass W.profile t := by
  intro V sub h b hb
  have tap := tap_mem (Multiset.mem_of_le mem (Multiset.mem_singleton_self _))
  rw [target,← site_core t.F] at tap
  rw [profile, ← o.sub h sub]
  refine tap.lower_bound h (o.1 _) b (fun k hk => ?_)
  rw [real_inner_smul_left,t.F.inner_H]
  linarith only [hb k hk]

lemma Output.buy (o : W.Output t z) (physical : vars z ⊆ rows S L)
    {a b} (g : Accept t a b) (near : Near W.profile t a b) :
    W.eng.cost W.c (W.tape + finalTape t z) ≤ W.eng.cost W.c W.tape + ↑(fee t.F t.U a b) := by
  obtain ⟨_,p,u,h⟩ := o.2.2
  have base : W.Weak z (S.core (t.center+t.d-b)) (t.h-a) := by
    apply (o.1 _).weak
    rw [← (e_fixed p.cell).mpr (u.band p (o.1 _))]
    refine recover (o.1 t.center) (o.1 _) t.window ?_
    intro V v sub l hl
    rw [o.sub v sub]
    exact near V sub v l fun k hk => by unfold depth; linarith only [hl k hk]
  obtain ⟨i,e⟩ := charge_info t.window a b
  rw [← site_core t.F] at base
  rw [← e]
  refine Can.install_tap (u.guard.improve (o.1 _) base base _ (.inl h) _ i (charge_nn g) ?_)
    physical
  rw [p.eq]
  intro k hk
  rw [charge,indicator_of_mem hk,real_inner_smul_left,t.F.inner_H,max_self]
  linarith

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Implement -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] {v : K →+* L}
  {t : Test S L α} {z : Sig S L α} {p q : Tape S L α} {f : β → α}
  {ts us : Multiset (Test S L α)} {c : Config S K α}

inductive Impl (v : K →+* L) : Multiset (Test S L α) → Tape S L α → Prop
| zero : Impl v 0 0
| single {t : _} {p : _} {z : _} : Prep v t p z → Impl v {t} (p + finalTape t z)
| add {ts : _} {p : _} {us : _} {q : _} : Impl v ts p → Impl v us q → Apart p q → Impl v (ts+us) (p+q)

lemma Prep.footprint (P : Prep v t p z) :
    used (p + finalTape t z) = used p := by
  rw [used_add,used_single,Extra.vars,union_eq_left.mpr P.owns]

lemma Impl.physical (i : Impl v ts p) : Physical p := by
  induction i with
  | zero => exact physical_zero
  | single P => rw [Physical,P.footprint]; exact P.physical
  | add _ _ _ h g => exact h.add g

lemma Impl.copy (i : Impl v ts p) (hf : Function.Surjective f) :
    Impl v (ts.map (ATest.pull f)) (copy f p) := by
  induction i with
  | zero => rw [Multiset.map_zero,copy_zero]; exact .zero
  | single P =>
    rw [Multiset.map_singleton,copy_add,copy_single]
    exact .single (P.copy hf)
  | add _ _ d h g =>
    rw [Multiset.map_add,copy_add]
    exact .add h g (by rwa [Apart,used_copy hf,used_copy hf])

variable [Finite α] [Nonempty α] {W : World S v α}

lemma implement_fresh (v : K →+* L) (ts : Multiset (Test S L α))
    {D} (d : Set.Finite D) : ∃ p, Impl v ts p ∧ Disjoint D (used p) := by
  induction ts using Multiset.induction_on with
  | empty => exact ⟨0,.zero, by simp [used_zero]⟩
  | cons t _ ih =>
    obtain ⟨p,i,dp⟩ := ih
    obtain ⟨q,z,P,g⟩ := prepare v t (d.union (used_fin p))
    rw [← P.footprint,disjoint_union_left] at g
    rw [← Multiset.singleton_add]
    exact ⟨_,.add (.single P) i g.2.symm, by rw [used_add,disjoint_union_right]; exact ⟨g.1,dp⟩⟩

lemma implement (v : K →+* L) (ts : Multiset (Test S L α)) : ∃ p, Impl v ts p := by
  obtain ⟨p,i,-⟩ := implement_fresh v ts finite_empty
  exact ⟨p,i⟩

lemma Impl.pass (i : Impl v ts p) (mem : t ∈ ts)
    (has : p ≤ W.tape) (held : t.Held W.c) : Pass W.profile t := by
  induction i with
  | zero => simp at mem
  | single P =>
    obtain rfl := Multiset.mem_singleton.mp mem
    exact ((P.here held).2 (le_self_add.trans has)).pass (le_add_self.trans has)
  | add _ _ _ l r =>
    rcases Multiset.mem_add.mp mem with a | b
    · exact l a (le_self_add.trans has)
    · exact r b (le_add_self.trans has)

lemma Impl.theory (i : Impl v ts p) (I : Integral v)
    (has : p ≤ W.tape) (g : Valid W.c ts) : Theory v W.c ts W.profile :=
  ⟨W.realistic,fun hx hy _ _ h => W.profile_transport hx hy h,
    fun x _ z f a b c _ => W.profile_wall x z f a b c,
    fun ht => i.pass ht has (g.held _ ht),
    fun hz _ hx hr => World.sensor I hz hx hr⟩

lemma Prep.buy (P : Prep v t p z) (d : Apart W.tape p) (h : t.Held W.c)
    {a b} (ok : Accept t a b) (near : Near (W.after P.physical).profile t a b) :
    W.eng.cost W.c (W.tape + (p + finalTape t z)) ≤ W.eng.cost W.c W.tape + ↑(fee t.F t.U a b) := by
  rw [← add_assoc,← (P.here h).1 d]
  exact ((P.here (W:=W.after P.physical) h).2 le_add_self).buy
    (Subset.trans P.owns P.physical) ok near

lemma Impl.mono (i : Impl v ts p) (d : Apart W.tape p)
    (h : ∀ t ∈ ts, t.Held W.c) :
    W.eng.cost W.c W.tape ≤ W.eng.cost W.c (W.tape + p) := by
  induction i generalizing W with
  | zero => rw [add_zero]
  | single P =>
    rw [← add_assoc]
    exact ((P.here (h _ (by simp))).1 (apart_add.mp d).1).ge.trans (W.eng.mono_tap W.good ..)
  | add i _ g l r =>
    obtain ⟨a,b⟩ := apart_add.mp d
    rw [← add_assoc]
    exact (l a (fun _ m => h _ (Multiset.mem_add.mpr (.inl m)))).trans
      (r (W := W.after i.physical) (apart_add.mpr ⟨b.symm,g.symm⟩).symm
        (fun _ m => h _ (Multiset.mem_add.mpr (.inr m))))

lemma Impl.dup_le (i : Impl v ts p) (d : Apart W.tape p)
    (j : Impl v us q) (has : q ≤ W.tape)
    (h : ∀ t ∈ ts, t.Held W.c ∧ t ∈ us) :
    W.eng.cost W.c (W.tape + p) ≤ W.eng.cost W.c W.tape := by
  induction i generalizing W with
  | zero => rw [add_zero]
  | @single t _ _ P =>
    obtain ⟨held,mem⟩ := h t (by simp)
    have pass := j.pass (W := W.after P.physical) mem (has.trans le_self_add) held
    simpa only [fee,mul_zero,add_zero,EReal.coe_zero] using
      P.buy (apart_add.mp d).1 held (show Accept t 0 0 by simp [Accept])
        (by unfold Near depth; simpa [Pass] using pass)
  | add i _ g l r =>
    obtain ⟨a,b⟩ := apart_add.mp d
    rw [← add_assoc]
    refine le_trans ?_ (l a has (fun _ m => h _ (Multiset.mem_add.mpr (.inl m))))
    exact r (W := W.after i.physical) (apart_add.mpr ⟨b.symm,g.symm⟩).symm
      (has.trans le_self_add) (fun _ m => h _ (Multiset.mem_add.mpr (.inr m)))

abbrev Eng (S : Scene) (v : K →+* L) := Engine S (Row S L) v

variable (E : Eng S v)

def Impl.site (i : Impl v ts p) (g : Valid c ts) : World S v α :=
  ⟨⟨c,g.config.good,p,i.physical⟩,E⟩

lemma Impl.dup (i : Impl v ts p) (j : Impl v ts q) (g : Valid c ts) (d : Apart p q) :
    E.cost c (p+q) = E.cost c p :=
  le_antisymm (j.dup_le (W:=i.site E g) d i le_rfl fun _ m => ⟨g.held _ m,m⟩)
    (j.mono (W:=i.site E g) d g.held)

lemma Impl.uniq_disj (i : Impl v ts p) (j : Impl v ts q) (g : Valid c ts) (d : Apart p q) :
    E.cost c p = E.cost c q := by
  rw [← i.dup E j g d, add_comm, j.dup E i g d.symm]

lemma Impl.uniq (i : Impl v ts p) (j : Impl v ts q) (g : Valid c ts) :
    E.cost c p = E.cost c q := by
  obtain ⟨r,k,d⟩ := implement_fresh v ts ((used_fin p).union (used_fin q))
  rw [disjoint_union_left] at d
  rw [i.uniq_disj E k g d.1,j.uniq_disj E k g d.2]

end OAI.NumberTheory.RankCircuits.Virtual
end
end
