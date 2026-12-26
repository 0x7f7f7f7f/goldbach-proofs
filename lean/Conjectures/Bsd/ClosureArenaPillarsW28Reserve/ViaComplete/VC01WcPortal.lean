import Mathlib
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.W0bSpec
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.RcBundleBuild.B19Final
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.FR02WcExtra

section V01aWcCore

/-!
Milestone 1 (BlockViaComplete): WC.{Basic,Spec,Grade} onto ClosureShaAvImpossibleV1.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

open Filter Topology
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower

namespace Conjectures.Bsd.ShaAvImpossibleV1

/-! ## Ported from `Bundle/WC/Basic.lean` -/

/-!
Basic degree and interval API.
-/


namespace WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)


omit [W.Sound] in
theorem good_of_le {U} {c : ℝ} (h : ↑c ≤ A.deg U) : A.Good U :=
  ((WithBot.bot_lt_coe c).trans_le h).ne'

theorem good_bot : A.Good ⊥ := by rw [Good, A.deg_bot]; simp

theorem deg_top : A.deg ⊤ = ↑A.mass := A.good_top.price


theorem price_bot : A.price ⊥ = 0 := A.price_eq A.deg_bot

section
omit [W.Sound]
variable {A}


theorem Semistable.mass (h : A.Semistable) : A.mass = 0 := A.price_eq h.top
end


theorem neutral_bot : A.Neutral ⊥ := A.deg_bot

theorem deg_subWith (U R e h) (X : U.sub.Cut) :
    (A.subWith U R e h).deg X = A.deg (U.incl.map X) := by
  obtain rfl := funext e
  exact A.deg_sub U h X


theorem good_sub (U h) (X : U.sub.Cut) :
    (A.sub U h).Good X ↔ A.Good (U.incl.map X) := by
  change (A.sub U h).deg X ≠ ⊥ ↔ A.deg (U.incl.map X) ≠ ⊥
  rw [show (A.sub U h).deg X = A.deg (U.incl.map X) from A.deg_sub U h X]

theorem good_quot (U h) (X : U.quot.Cut) :
    (A.quot U h).Good X ↔ A.Good (U.proj.comap X) := by
  change (A.quot U h).deg X ≠ ⊥ ↔ A.deg (U.proj.comap X) ≠ ⊥
  rw [show (A.quot U h).deg X = A.deg (U.proj.comap X) + ↑(-A.price U) from A.deg_quot U h X]
  simp

theorem mass_sub (U h) : (A.sub U h).mass = A.price U := by
  apply price_eq
  have hd : (A.sub U h).deg ⊤ = A.deg (U.incl.map ⊤) := A.deg_sub U h ⊤
  rw [hd, Obj.Hom.map_top, Cut.range_incl]
  exact h.price

theorem mass_quot (U h) : (A.quot U h).mass = A.mass - A.price U := by
  apply price_eq
  have hd : (A.quot U h).deg ⊤ = A.deg (U.proj.comap ⊤) + ↑(-A.price U) := A.deg_quot U h ⊤
  rw [hd, Obj.Hom.comap_top, deg_top, sub_eq_add_neg, WithBot.coe_add]

theorem mass_prod : (A.prod B).mass = A.mass + B.mass := by
  apply price_eq
  have h : (A.prod B).deg (Cut.prod ⊤ ⊤) = A.deg ⊤ + B.deg ⊤ := A.deg_prod B ⊤ ⊤
  have htop : Cut.prod (⊤ : A.obj.Cut) (⊤ : B.obj.Cut) = ⊤ :=
    Cut.ext fun ⟨_, _⟩ => ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
  have heq : (A.prod B).deg ⊤ = (A.prod B).deg (Cut.prod ⊤ ⊤) := congrArg (A.prod B).deg htop.symm
  rw [heq, h, deg_top, deg_top, WithBot.coe_add]

section
variable (D N : A.obj.Cut) (le : D ≤ N) (hd : A.Good D) (hn : A.Good N)

theorem span_good (le : D ≤ N) (hd : A.Good D) (hn : A.Good N) :
    (A.quot D hd).Good (D.proj.map N) := by
  rw [good_quot, Obj.Hom.comap_map, Cut.ker_proj, sup_eq_right.mpr le]
  exact hn


def interval (le : D ≤ N) (hd : A.Good D) (hn : A.Good N) : W.Bundle :=
  (A.quot D hd).subWith _ _ (A.spanSub_eq D N le) (A.span_good D N le hd hn)

theorem comap_map_interval {C : Stage} {X : C.Obj} {D N : X.Cut}
    (le : D ≤ N) (U : (D.interval N).Cut) :
    D.proj.comap ((D.proj.map N).incl.map U) = D.pre N U := by
  apply Cut.ext; intro x
  rw [Obj.Hom.mem_comap, Obj.Hom.mem_map, Cut.mem_pre]
  constructor
  · rintro ⟨y,hy,e⟩
    have hx : x ∈ D.proj.comap (D.proj.map N) :=
      Obj.Hom.mem_comap.mpr (e ▸ (D.proj.map N).incl_mem y)
    rw [Obj.Hom.comap_map, Cut.ker_proj, sup_eq_right.mpr le] at hx
    refine ⟨hx, ?_⟩
    exact (show y = D.cls N ⟨x,hx⟩ from (D.proj.map N).incl_injective e) ▸ hy
  · exact fun ⟨hx,k⟩ => ⟨_,k,rfl⟩

theorem deg_interval (X : (D.interval N).Cut) :
    ((Bundle.interval A D N le hd hn)).deg X =
      A.deg (D.pre N X) + ↑(-A.price D) := by
  unfold Bundle.interval
  have h1 : ((A.quot D hd).subWith _ _ (A.spanSub_eq D N le) (A.span_good D N le hd hn)).deg X =
      (A.quot D hd).deg ((D.proj.map N).incl.map X) :=
    deg_subWith (A.quot D hd) _ _ _ _ X
  have h2 : (A.quot D hd).deg ((D.proj.map N).incl.map X) =
      A.deg (D.proj.comap ((D.proj.map N).incl.map X)) + ↑(-A.price D) :=
    A.deg_quot D hd _
  rw [h1, h2, comap_map_interval le]

theorem good_interval (X : (D.interval N).Cut) :
    ((Bundle.interval A D N le hd hn)).Good X ↔ A.Good (D.pre N X) := by
  change (Bundle.interval A D N le hd hn).deg X ≠ ⊥ ↔ A.deg (D.pre N X) ≠ ⊥
  rw [deg_interval]
  simp

theorem mass_interval :
    ((Bundle.interval A D N le hd hn)).mass = A.price N - A.price D := by
  apply price_eq
  have h := deg_interval A D N le hd hn ⊤
  rw [Cut.pre_top, hn.price] at h
  rw [sub_eq_add_neg, WithBot.coe_add]
  exact h

end


/-- Transport along a face identification. -/
def transport {G} (e : A.face.Iso G) : W.Bundle :=
  (Sound.transport_ex A e).choose.bundle

theorem basisChange {G} (e : A.face.Iso G) : A.BasisChange (A.transport e) e :=
  (Sound.transport_ex A e).choose_spec

end WC.Bundle


/-! ## Ported from `Bundle/WC/Grade.lean` -/

/-! Degree and pole inequalities. -/


namespace WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)

theorem good_prod {X Y} :
    (A.prod B).Good (X.prod Y) ↔ A.Good X ∧ B.Good Y := by
  simp [Good,deg_prod]

variable {A B} {C : W.Bundle}
variable {f g : Stage.Obj.Hom (A.obj) (B.obj)} {f' : Stage.Obj.Hom (B.obj) (C.obj)} {k t : ℝ} {X : A.obj.Cut} {Y : B.obj.Cut}

omit [W.Sound] in
theorem Fee.mono (h : A.Fee B f k) (hle : k ≤ t) : A.Fee B f t :=
  le_trans h (by gcongr)

omit [W.Sound] in
theorem Fee.rational (h : A.Fee B f k) : A.Rational B f := ⟨_,h⟩

theorem Fee.grade (h : A.Fee B f k) (X Y) :
    A.deg X + B.deg Y ≤ A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) + ↑k := by
  simpa using h.rebate X Y ∅ 0 (by simp)

theorem Integral.grade (h : A.Integral B f) (X Y) :
    A.deg X + B.deg Y ≤ A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) := by
  simpa using Fee.grade h X Y

theorem Fee.nonneg (h : A.Fee B f k) : 0 ≤ k := by
  have t := h.grade ⊥ ⊥
  rw [A.deg_bot, B.deg_bot, Obj.Hom.map_bot, bot_sup_eq, bot_inf_eq, A.deg_bot, B.deg_bot] at t
  simpa using t


theorem Fee.map (h : A.Fee B f k) (X) :
    A.deg X ≤ A.deg (X ⊓ f.ker) + B.deg (f.map X) + ↑k := by
  have t := h.grade X ⊥
  rwa [B.deg_bot, add_zero, sup_bot_eq] at t

theorem Integral.map (h : A.Integral B f) (X) :
    A.deg X ≤ A.deg (X ⊓ f.ker) + B.deg (f.map X) := by
  have t := h.grade X ⊥
  rwa [B.deg_bot, add_zero, sup_bot_eq] at t

theorem Integral.map_inj (h : A.Integral B f) (hf : Function.Injective f) (X) :
    A.deg X ≤ B.deg (f.map X) := by
  have t := h.map X
  rwa [Obj.Hom.ker_eq_bot.mpr hf, inf_bot_eq, A.deg_bot, zero_add] at t

theorem supermod (A : W.Bundle) (X Y) :
    A.deg X + A.deg Y ≤ A.deg (X ⊓ Y) + A.deg (X ⊔ Y) := by
  have t := A.integral_id.grade X Y
  rwa [show A.obj.id.comap Y = Y from Cut.ext fun _ => Iff.rfl, Obj.Hom.id_map] at t

theorem Rational.grade (h : A.Rational B f) (hx : A.Good X) (hy : B.Good Y) :
    A.Good (X ⊓ f.comap Y) ∧ B.Good (f.map X ⊔ Y) := by
  obtain ⟨k,h⟩ := h
  have t := h.grade X Y
  rw [hx.price,hy.price,← WithBot.coe_add] at t
  simpa [Good] using ((WithBot.bot_lt_coe _).trans_le t).ne'

theorem Rational.map (h : A.Rational B f) (hx : A.Good X) : B.Good (f.map X) := by
  simpa [sup_bot_eq] using (h.grade hx B.good_bot).2

theorem Rational.comap (h : A.Rational B f) (hy : B.Good Y) : A.Good (f.comap Y) := by
  simpa [top_inf_eq] using (h.grade A.good_top hy).1


theorem Rational.ker (h : A.Rational B f) : A.Good f.ker := h.comap B.good_bot
theorem Rational.range (h : A.Rational B f) : B.Good f.range := h.map A.good_top

theorem Good.inf {X' : A.obj.Cut} (hx : A.Good X) (hy : A.Good X') : A.Good (X ⊓ X') := by
  have t := (A.integral_id.rational.grade hx hy).1
  rwa [show A.obj.id.comap X' = X' from Cut.ext fun _ => Iff.rfl] at t

theorem Good.sup {X' : A.obj.Cut} (hx : A.Good X) (hy : A.Good X') : A.Good (X ⊔ X') := by
  have t := (A.integral_id.rational.grade hx hy).2
  rwa [Obj.Hom.id_map] at t

theorem Good.prod (hx : A.Good X) (hy : B.Good Y) : (A.prod B).Good (X.prod Y) :=
  (A.good_prod B).mpr ⟨hx,hy⟩

theorem Rational.graph (h : A.Rational B f) : (A.prod B).Good f.graph := by
  obtain ⟨k,h⟩ := h
  simpa [Good] using ((bot_lt_iff_ne_bot.mpr A.good_top).trans_le h).ne'

theorem rational_iff : A.Rational B f ↔ (A.prod B).Good f.graph := by
  refine ⟨Rational.graph, fun h => ⟨A.mass - (A.prod B).price f.graph, ?_⟩⟩
  rw [Fee,h.price,deg_top,← WithBot.coe_add,add_sub_cancel]


theorem Fee.comp_integral (h : B.Fee C f' k) (hf : A.Integral B f) :
    A.Fee C (f'.comp f) k := by simpa using Fee.comp h hf

theorem Integral.comp_fee (h : B.Integral C f') (hf : A.Fee B f k) :
    A.Fee C (f'.comp f) k := by simpa using Fee.comp h hf

theorem Integral.comp (h : B.Integral C f') (hf : A.Integral B f) :
    A.Integral C (f'.comp f) := h.comp_fee hf

theorem Integral.add (h : A.Integral B f) (hg : A.Integral B g) : A.Integral B (f+g) := by
  simpa using Fee.add h hg

theorem Integral.neg (h : A.Integral B f) : A.Integral B (-f) := Fee.neg h

theorem Fee.sub (h : A.Fee B f k) (hg : A.Fee B g t) : A.Fee B (f-g) (k+t) := by
  rw [sub_eq_add_neg]; exact h.add hg.neg

theorem Integral.sub (h : A.Integral B f) (hg : A.Integral B g) : A.Integral B (f-g) := by
  rw [sub_eq_add_neg]; exact h.add hg.neg

theorem Rational.comp (h : B.Rational C f') (hf : A.Rational B f) :
    A.Rational C (f'.comp f) := by
  obtain ⟨_,h⟩ := h; obtain ⟨_,hf⟩ := hf
  exact (h.comp hf).rational

theorem Rational.add (h : A.Rational B f) (hg : A.Rational B g) : A.Rational B (f+g) := by
  obtain ⟨_,h⟩ := h; obtain ⟨_,hg⟩ := hg
  exact (h.add hg).rational


theorem Rational.neg (h : A.Rational B f) : A.Rational B (-f) := by
  obtain ⟨_,h⟩ := h; exact h.neg.rational

theorem Fee.prod {g : Stage.Obj.Hom (A.obj) (C.obj)} (h : A.Fee B f k) (hg : A.Fee C g t) :
    A.Fee (B.prod C) (f.prod g) (k+t) := by
  have u := ((B.integral_inl C).comp_fee h).add ((B.integral_inr C).comp_fee hg)
  have hf : (B.obj.inl C.obj).comp f + (B.obj.inr C.obj).comp g = f.prod g :=
    Obj.Hom.ext fun _ => Prod.ext (add_zero _) (zero_add _)
  exact hf ▸ u

theorem Integral.prod {g : Stage.Obj.Hom (A.obj) (C.obj)} (h : A.Integral B f) (hg : A.Integral C g) :
    A.Integral (B.prod C) (f.prod g) := by simpa using Fee.prod h hg

theorem Integral.prodMap {D : W.Bundle} {g : Stage.Obj.Hom (C.obj) (D.obj)}
    (h : A.Integral B f) (hg : C.Integral D g) :
    (A.prod C).Integral (B.prod D) (f.prodMap g) :=
  (h.comp (A.integral_fst C)).prod (hg.comp (A.integral_snd C))

theorem Integral.map_iso {g : Stage.Obj.Hom (B.obj) (A.obj)}
    (h : A.Integral B f) (k : B.Integral A g)
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f) (X) :
    B.deg (f.map X) = A.deg X := by
  apply le_antisymm _ (h.map_inj l.injective X)
  have t := k.map_inj r.injective (f.map X)
  rwa [← Obj.Hom.comp_map, show g.comp f = A.obj.id from Obj.Hom.ext l,
    Obj.Hom.id_map] at t


theorem swap_degree (A B : W.Bundle) (Z : (Stage.Obj.prod (A.obj) (B.obj)).Cut) :
    (B.prod A).deg (((A.obj.snd B.obj).prod (A.obj.fst B.obj)).map Z) =
      (A.prod B).deg Z :=
  ((A.integral_snd B).prod (A.integral_fst B)).map_iso
    ((B.integral_snd A).prod (B.integral_fst A))
    (fun _ => rfl) (fun _ => rfl) Z

omit [W.Sound] in
theorem graph_swap {g : Stage.Obj.Hom (B.obj) (A.obj)}
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f) :
    ((A.obj.snd B.obj).prod (A.obj.fst B.obj)).map f.graph = g.graph := by
  apply Cut.ext; rintro ⟨y,x⟩
  rw [Obj.Hom.mem_map]
  change _ ↔ g y = x
  refine ⟨?_,fun h => ⟨(x,y), h ▸ r y, rfl⟩⟩
  rintro ⟨⟨x,y⟩,h,e⟩
  change f x = y at h
  subst y
  cases e
  exact l x


theorem Fee.inverse (h : A.Fee B f k) {g : Stage.Obj.Hom (B.obj) (A.obj)}
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f) :
    B.Fee A g (k + (B.mass - A.mass)) := by
  rw [Fee,deg_top,← graph_swap l r,swap_degree,WithBot.coe_add,← add_assoc]
  apply le_trans _ (add_le_add_left h _)
  rw [deg_top,← WithBot.coe_add,add_sub_cancel]

theorem Integral.inverse (h : A.Integral B f) {g : Stage.Obj.Hom (B.obj) (A.obj)}
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f)
    (hm : B.mass ≤ A.mass) :
    B.Integral A g :=
  (Fee.inverse h l r).mono (by rw [zero_add]; exact sub_nonpos.mpr hm)

theorem Rational.inverse (h : A.Rational B f) {g : Stage.Obj.Hom (B.obj) (A.obj)}
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f) : B.Rational A g := by
  obtain ⟨_,h⟩ := h
  exact (h.inverse l r).rational

end WC.Bundle


end Conjectures.Bsd.ShaAvImpossibleV1

end
end V01aWcCore

section V01bWcCore

/-!
Milestone 1 (BlockViaComplete): WC.{Exact,Modify,Rebate,Neutral} onto ClosureShaAvImpossibleV1.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

open Filter Topology
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower

namespace Conjectures.Bsd.ShaAvImpossibleV1

/-! ## Ported from `Bundle/WC/Exact.lean` -/

/-! Fee reflection, induced maps on subbundles and quotients. -/


namespace WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)

variable {A B} {C : W.Bundle} {f : Stage.Obj.Hom (A.obj) (B.obj)} {k : ℝ}

theorem Integral.map_eq_of_mass (h : A.Integral B f)
    (hi : Function.Injective f) (he : B.deg f.range ≤ A.deg ⊤) (X) :
    B.deg (f.map X) = A.deg X := by
  apply le_antisymm _ (h.map_inj hi X)
  have t := h.grade ⊤ (f.map X)
  rw [top_inf_eq, Obj.Hom.comap_map_of_injective hi, Obj.Hom.map_top,
    sup_eq_left.mpr (f.map_le_range X)] at t
  apply (WithBot.add_le_add_iff_left A.good_top).mp
  exact t.trans ((add_le_add_right he _).trans (add_comm ..).le)

theorem fee_of_post_mono {i : Stage.Obj.Hom (B.obj) (C.obj)}
    (h : B.Integral C i) (hi : Function.Injective i)
    (he : C.deg i.range ≤ B.deg ⊤)
    (hf : A.Fee C (i.comp f) k) : A.Fee B f k := by
  let u := A.obj.id.prodMap i
  have hu : Function.Injective u :=
    fun _ _ e => Prod.ext (without_expected_type congrArg Prod.fst e) (hi (without_expected_type congrArg Prod.snd e))
  have ur : u.range = (⊤ : A.obj.Cut).prod i.range := by
    apply Cut.ext; intro ⟨x,y⟩
    rw [Obj.Hom.mem_range,Cut.mem_prod,Obj.Hom.mem_range]
    constructor
    · rintro ⟨⟨x,y⟩,h⟩; cases h
      exact ⟨trivial,y,rfl⟩
    · rintro ⟨_,z,rfl⟩; exact ⟨(x,z),rfl⟩

  have um : u.map f.graph = (i.comp f).graph := by
    apply Cut.ext; intro ⟨x,y⟩
    rw [Obj.Hom.mem_map]
    change _ ↔ i (f x) = y
    constructor
    · rintro ⟨⟨x,z⟩,h,e⟩; cases e
      exact congrArg i h
    · rintro rfl; exact ⟨_,f.graph_mem x,rfl⟩
  have ue : (A.prod C).deg u.range ≤ (A.prod B).deg ⊤ := by
    have htop : Cut.prod (⊤ : A.obj.Cut) (⊤ : B.obj.Cut) = ⊤ :=
      Cut.ext fun ⟨_, _⟩ => ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
    have h1 : (A.prod C).deg u.range = (A.prod C).deg (Cut.prod ⊤ i.range) :=
      congrArg (A.prod C).deg ur
    have h2 : (A.prod C).deg (Cut.prod ⊤ i.range) = A.deg ⊤ + C.deg i.range :=
      A.deg_prod C ⊤ i.range
    have h3 : (A.prod B).deg ⊤ = (A.prod B).deg (Cut.prod ⊤ ⊤) :=
      congrArg (A.prod B).deg htop.symm
    have h4 : (A.prod B).deg (Cut.prod ⊤ ⊤) = A.deg ⊤ + B.deg ⊤ :=
      A.deg_prod B ⊤ ⊤
    rw [h1, h2, h3, h4]
    exact add_le_add_right he _
  have hme : (A.prod B).deg f.graph = (A.prod C).deg (u.map f.graph) :=
    ((A.integral_id.prodMap h).map_eq_of_mass hu ue f.graph).symm
  rw [Fee, hme, um]
  exact hf

theorem fee_of_pre_epi {p : Stage.Obj.Hom (C.obj) (A.obj)}
    (h : C.Integral A p) (hs : Function.Surjective p)
    (he : C.deg p.ker + A.deg ⊤ ≤ C.deg ⊤)
    (hf : C.Fee B (f.comp p) k) : A.Fee B f k := by
  let u := p.prodMap B.obj.id
  have um : u.map (f.comp p).graph = f.graph := by
    apply Cut.ext; intro ⟨x,y⟩
    rw [Obj.Hom.mem_map]
    constructor
    · rintro ⟨⟨x,z⟩,h,e⟩; cases e; exact h
    · obtain ⟨x,rfl⟩ := hs x
      exact fun h => ⟨(x,y),h,rfl⟩
  have ker : (f.comp p).graph ⊓ u.ker = p.ker.prod ⊥ := by
    apply Cut.ext; intro ⟨x,y⟩
    change (f (p x) = y ∧ (p x,y) = (0,0)) ↔ p x = 0 ∧ y = 0
    simp +contextual

  have t := (h.prodMap B.integral_id).map (f.comp p).graph
  change (C.prod B).deg (f.comp p).graph ≤
    (C.prod B).deg ((f.comp p).graph ⊓ u.ker) + (A.prod B).deg (u.map (f.comp p).graph) at t
  have ht1 : (C.prod B).deg ((f.comp p).graph ⊓ u.ker) = (C.prod B).deg (p.ker.prod ⊥) :=
    congrArg (C.prod B).deg ker
  have ht2 : (C.prod B).deg (p.ker.prod ⊥) = C.deg p.ker + B.deg ⊥ :=
    C.deg_prod B p.ker ⊥
  have ht3 : (A.prod B).deg (u.map (f.comp p).graph) = (A.prod B).deg f.graph :=
    congrArg (A.prod B).deg um
  rw [ht1, ht2, B.deg_bot, add_zero, ht3] at t
  apply (WithBot.add_le_add_iff_left h.rational.ker).mp
  rw [← add_assoc]
  exact he.trans (le_trans hf (add_le_add_left t _))

theorem fee_incl_iff {U : B.obj.Cut} {f : Stage.Obj.Hom (A.obj) (U.sub)} (h : B.Good U) :
    A.Fee (B.sub U h) f k ↔ A.Fee B (U.incl.comp f) k := by
  have hi := B.integral_incl U h
  constructor
  · intro hf
    exact hi.comp_fee hf
  intro hf
  refine fee_of_post_mono (B := B.sub U h) (f := f) hi U.incl_injective ?_ hf
  have h1 : (B.sub U h).deg ⊤ = B.deg (U.incl.map ⊤) := B.deg_sub U h ⊤
  rw [Obj.Hom.map_top] at h1
  exact h1.symm.le

theorem fee_proj_iff {U : A.obj.Cut} {f : Stage.Obj.Hom (U.quot) (B.obj)} (h : A.Good U) :
    (A.quot U h).Fee B f k ↔ A.Fee B (f.comp U.proj) k := by
  have hp := A.integral_proj U h
  constructor
  · intro hf
    exact hf.comp_integral hp
  intro hf
  refine fee_of_pre_epi (A := A.quot U h) (f := f) hp U.proj_surjective ?_ hf
  have h1 : (A.quot U h).deg ⊤ = ↑(A.mass - A.price U) := by rw [deg_top, mass_quot]
  have hk : (U.proj : A.obj.Hom U.quot).ker = U := Cut.ker_proj U
  have hdeg : A.deg (U.proj : A.obj.Hom U.quot).ker = ↑(A.price U) := by rw [hk, h.price]
  have hgoal : (↑(A.price U) : WithBot ℝ) + ↑(A.mass - A.price U) ≤ A.deg ⊤ := by
    rw [deg_top, ← WithBot.coe_add, add_sub_cancel]
  exact hdeg ▸ h1 ▸ hgoal


theorem integral_inclWith (A : W.Bundle) (U R e h) :
    (A.subWith U R e h).Integral A U.incl := by
  obtain rfl := funext e
  exact A.integral_incl U h

theorem spec_inclWith (A : W.Bundle) (U R e h v) :
    (A.subWith U R e h).Spec A U.incl v (R v).incl := by
  obtain rfl := funext e
  exact A.spec_incl U h v

theorem fee_inclWith_iff {U : B.obj.Cut} {R e h} {f : Stage.Obj.Hom (A.obj) (U.sub)} :
    A.Fee (B.subWith U R e h) f k ↔ A.Fee B (U.incl.comp f) k := by
  obtain rfl := funext e
  exact fee_incl_iff h

section
variable (U : A.obj.Cut) (X : B.obj.Cut) (hu : A.Good U) (hx : B.Good X)
variable {v : V} {g : Tower.Hom (A.loc v) (B.loc v)}

theorem Fee.subMapWith (h : A.Fee B f k) (hl : f.map U ≤ X) {R r S s} :
    (A.subWith U R r hu).Fee (B.subWith X S s hx) (f.subMap U X hl) k :=
  fee_inclWith_iff.mpr (h.comp_integral (A.integral_inclWith U R r hu))


theorem Fee.subMap (h : A.Fee B f k) (hl : f.map U ≤ X) :
    (A.sub U hu).Fee (B.sub X hx) (f.subMap U X hl) k :=
  h.subMapWith U X hu hx hl

theorem Fee.quotMap (h : A.Fee B f k) (hl : f.map U ≤ X) :
    (A.quot U hu).Fee (B.quot X hx) (f.quotMap U X hl) k :=
  (fee_proj_iff _).mpr ((B.integral_proj X hx).comp_fee h)

theorem Sync.subMapWith (h : A.Sync B f v g) (hl : f.map U ≤ X)
    {R r S s} (hc : g.Carries (R v) (S v)) :
    (A.subWith U R r hu).Sync (B.subWith X S s hx) (f.subMap U X hl) v
      (g.subMap _ _ hc) :=
  (B.spec_inclWith X S s hx v).sync.of_comp_injective Subtype.val_injective
    (h.comp (A.spec_inclWith U R r hu v).sync)

theorem Sync.subMap (h : A.Sync B f v g) (hl : f.map U ≤ X) :
    (A.sub U hu).Sync (B.sub X hx) (f.subMap U X hl) v
      (g.subMap _ _ (h.carries hl)) :=
  h.subMapWith U X hu hx hl _

theorem Sync.quotMap (h : A.Sync B f v g) (hl : f.map U ≤ X) :
    (A.quot U hu).Sync (B.quot X hx) (f.quotMap U X hl) v
      (g.quotMap _ _ (h.carries hl)) :=
  (A.spec_proj U hu v).sync.of_comp_surjective (A.red v U).proj_surjective
    ((B.spec_proj X hx v).sync.comp h)


theorem Integral.subMap (h : A.Integral B f) (hl : f.map U ≤ X) :
    (A.sub U hu).Integral (B.sub X hx) (f.subMap U X hl) :=
  Fee.subMap U X hu hx h hl

theorem Spec.subMap (h : A.Spec B f v g) (hl : f.map U ≤ X) :
    (A.sub U hu).Spec (B.sub X hx) (f.subMap U X hl) v
      (g.subMap _ _ (h.carries hl)) :=
  ⟨h.sync.subMap U X hu hx hl,h.sends.subMap _⟩

theorem Integral.quotMap (h : A.Integral B f) (hl : f.map U ≤ X) :
    (A.quot U hu).Integral (B.quot X hx) (f.quotMap U X hl) :=
  Fee.quotMap U X hu hx h hl

theorem Spec.quotMap (h : A.Spec B f v g) (hl : f.map U ≤ X) :
    (A.quot U hu).Spec (B.quot X hx) (f.quotMap U X hl) v
      (g.quotMap _ _ (h.carries hl)) :=
  ⟨h.sync.quotMap U X hu hx hl,h.sends.quotMap _⟩

end
end WC.Bundle


/-! ## Ported from `Bundle/WC/Modify.lean` -/

/-! Changing lattices. -/


namespace WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)


section
variable (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v)

omit [W.Sound] in
theorem deg_modify_vc01 (X) :
    (A.modify L h).deg X =
      A.deg X + ↑(∑ᶠ v, wt v * (A.red v X).idx (L v) (A.base v)) := by
  have hf (M N : A.Bases) (e : ∀ᶠ v in cofinite, M v = N v) :
      Function.HasFiniteSupport (fun v => wt v * (A.red v X).idx (M v) (N v)) :=
    show ∀ᶠ v in cofinite, _ = 0 from
      e.mono (fun v t => by rw [t,Tower.Sub.idx_self,mul_zero])
  change (W.d A.coat.label X + ↑(∑ᶠ v, wt v * (A.red v X).idx (L v) (A.coat.origin v))) =
    (W.d A.coat.label X + ↑(∑ᶠ v, wt v * (A.red v X).idx (A.base v) (A.coat.origin v))) +
    ↑(∑ᶠ v, wt v * (A.red v X).idx (L v) (A.base v))
  rw [add_assoc, ← WithBot.coe_add,
    ← finsum_add_distrib (hf _ _ A.coat.near) (hf _ _ h)]
  refine congrArg (_ + ·) (congrArg _ (finsum_congr fun v => ?_))
  rw [← mul_add, add_comm, Tower.Sub.idx_add]



omit [W.Sound] in
theorem deg_modify_sum_vc01 (s : Finset V) (hs : ∀ v ∉ s, L v = A.base v) (X) :
    (A.modify L h).deg X =
      A.deg X + ↑(∑ v ∈ s, wt v * (A.red v X).idx (L v) (A.base v)) := by
  rw [deg_modify_vc01,finsum_eq_sum_of_support_subset _ (s:=s)]
  intro v hv
  rw [Function.mem_support] at hv
  by_contra hn
  rw [hs v hn,Tower.Sub.idx_self,mul_zero] at hv
  contradiction


end

section
variable {A B} (L : A.Bases) (K : B.Bases)
  (h : ∀ᶠ v in cofinite, L v = A.base v)
  (i : ∀ᶠ v in cofinite, K v = B.base v)
  {f : Stage.Obj.Hom (A.obj) (B.obj)} {k : ℝ}









end


theorem rational_modify_iff {L K h i} {f : Stage.Obj.Hom (A.obj) (B.obj)} :
    (A.modify L h).Rational (B.modify K i) f ↔ A.Rational B f := by
  have h1 : (A.modify L h).Rational (B.modify K i) f ↔
      ((A.modify L h).prod (B.modify K i)).Good f.graph := rational_iff
  have h2 : A.Rational B f ↔ (A.prod B).Good f.graph := rational_iff
  rw [h1, h2]
  exact (((A.modify L h).prod (B.modify K i)).good_iff f.graph).trans ((A.prod B).good_iff f.graph).symm



end WC.Bundle


/-! ## Ported from `Bundle/WC/Rebate.lean` -/

/-! Defect formulas. -/


namespace WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)


variable {A B} {f : Stage.Obj.Hom (A.obj) (B.obj)} {k : ℝ}
variable {v} {g : Tower.Hom (A.loc v) (B.loc v)}

theorem Fee.test (hf : A.Fee B f k) (h : A.Spec B f v g) (X Y d) :
    A.deg X + B.deg Y + ↑(wt v * h.defect X Y d) ≤
      A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) + ↑k := by
  classical
  simpa using hf.rebate X Y {v} (fun _ => h.defect X Y d)
    (by simpa using (show ∃ g d', ∃ q : A.Spec B f v g, h.defect X Y d ≤ q.defect X Y d'
      from ⟨_,_,h,le_rfl⟩))

namespace Spec
variable (h : A.Spec B f v g) (X : A.obj.Cut) (Y : B.obj.Cut)

theorem pass_le (d) :
    (h.bar d).map (A.trace v d X) ⊔ B.trace v d Y ≤ B.trace v d (f.map X ⊔ Y) :=
  sup_le (h.bar_map_le _ le_sup_left) (B.trace_mono _ _ le_sup_right)

theorem le_stop (d) :
    A.trace v d (X ⊓ f.comap Y) ≤
      A.trace v d X ⊓ (h.bar d).comap (B.trace v d Y) :=
  le_inf (A.trace_mono _ _ inf_le_left)
    (((h.bar d).gc _ _).mp (h.bar_map_le _ ((f.gc _ _).mpr inf_le_right)))


theorem defect_nonneg (d) : 0 ≤ h.defect X Y d :=
  sub_nonneg.mpr (len_mono (h.pass_le X Y d))

theorem defect_eq_gap {d} (hd : 0 ≤ d) :
    h.defect X Y d = gap (f.map X) Y * d -
      gap ((h.bar d).map (A.trace v d X)) (B.trace v d Y) := by
  rw [defect,gap_eq_sup,gap_eq_sup,B.len_trace v hd,B.len_trace v hd]
  ring

theorem defect_eq_stop {d} (hd : 0 ≤ d) :
    h.defect X Y d =
      len (A.trace v d X ⊓ (h.bar d).comap (B.trace v d Y)) -
      len (A.trace v d (X ⊓ f.comap Y)) := by
  rw [defect_eq_gap h X Y hd, Obj.Hom.gap_map,Obj.Hom.gap_map,
    gap_eq,gap_eq,A.len_trace v hd,A.len_trace v hd]
  ring

theorem exact_of_zero {d} (hd : 0 ≤ d) (h0 : h.defect X Y d = 0) :
    A.trace v d (X ⊓ f.comap Y) =
      A.trace v d X ⊓ (h.bar d).comap (B.trace v d Y) ∧
    B.trace v d (f.map X ⊔ Y) =
      (h.bar d).map (A.trace v d X) ⊔ B.trace v d Y := by
  constructor
  · rw [h.defect_eq_stop _ _ hd,sub_eq_zero] at h0
    exact eq_of_len_eq (h.le_stop X Y d) h0.symm
  · rw [defect,sub_eq_zero] at h0
    exact (eq_of_len_eq (h.pass_le X Y d) h0.symm).symm

end WC.Bundle.Spec


/-! ## Ported from `Bundle/WC/Neutral.lean` -/

/-! Neutral exactness. -/


namespace WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)



variable {A B}






theorem Semistable.interval (ha : A.Semistable) {D N} (dn : D ≤ N)
    (hd : A.Neutral D) (hn : A.Neutral N) :
    (Bundle.interval A D N dn hd.good hn.good).Semistable where
  top := by rw [Neutral,deg_top,mass_interval,hd.price,hn.price,sub_zero,WithBot.coe_zero]
  le Y := by
    have hdi : (Bundle.interval A D N dn hd.good hn.good).deg Y =
        A.deg (D.pre N Y) + ↑(-A.price D) :=
      deg_interval A D N dn hd.good hn.good Y
    rw [hdi, hd.price, neg_zero, WithBot.coe_zero, add_zero]; exact ha.le _

theorem Semistable.isClosed_neutral (ha : A.Semistable) : IsClosed {X | A.Neutral X} := by
  have e : {X | A.Neutral X} = {X | 0 ≤ A.deg X} :=
    Set.ext fun X => ⟨fun hx => le_of_eq (Eq.symm hx), le_antisymm (ha.le X)⟩
  rw [e]
  exact A.usc 0


namespace Semistable

variable {f : Stage.Obj.Hom (A.obj) (B.obj)} {v} {g : Tower.Hom (A.loc v) (B.loc v)}
variable (ha : A.Semistable) (hb : B.Semistable) (hf : A.Integral B f)
include ha hb hf

theorem neutral_graph : (A.prod B).Neutral f.graph :=
  le_antisymm ((ha.prod hb).le _) (by
    rw [← ha.top]
    simpa [Fee] using hf)

variable {X : A.obj.Cut} {Y : B.obj.Cut}


theorem defect (p : A.Spec B f v g) (hx : A.Neutral X) (hy : B.Neutral Y) (d) :
    p.defect X Y d = 0 := by
  obtain ⟨hs,hp⟩ := ha.grade hb hf hx hy
  have t := hf.test p X Y d
  rw [hx,hy,hs,hp,add_zero,zero_add,zero_add,WithBot.coe_le_coe] at t
  exact le_antisymm (nonpos_of_mul_nonpos_right t (W.pos v)) (p.defect_nonneg ..)


theorem trace_grade (p : A.Spec B f v g) (hx : A.Neutral X) (hy : B.Neutral Y)
    {d} (hd : 0 ≤ d) :
    A.trace v d (X ⊓ f.comap Y) =
      A.trace v d X ⊓ (p.bar d).comap (B.trace v d Y) ∧
    B.trace v d (f.map X ⊔ Y) =
      (p.bar d).map (A.trace v d X) ⊔ B.trace v d Y :=
  p.exact_of_zero X Y hd (ha.defect hb hf p hx hy d)

theorem map (hx : A.Neutral X) : B.Neutral (f.map X) := by
  have t := (ha.grade hb hf hx B.neutral_bot).2
  rwa [sup_bot_eq] at t

theorem comap (hy : B.Neutral Y) : A.Neutral (f.comap Y) := by
  have t := (ha.grade hb hf ha.top hy).1
  rwa [top_inf_eq] at t

theorem range : B.Neutral f.range := ha.map hb hf ha.top

theorem ker : A.Neutral f.ker := ha.comap hb hf B.neutral_bot

theorem trace_map (p : A.Spec B f v g) (hx : A.Neutral X) {d} (hd : 0 ≤ d) :
    B.trace v d (f.map X) = (p.bar d).map (A.trace v d X) := by
  have t := (ha.trace_grade hb hf p hx B.neutral_bot hd).2
  rwa [sup_bot_eq, B.trace_bot v d, sup_bot_eq] at t

theorem trace_comap (p : A.Spec B f v g) (hy : B.Neutral Y) {d} (hd : 0 ≤ d) :
    A.trace v d (f.comap Y) = (p.bar d).comap (B.trace v d Y) := by
  have t := (ha.trace_grade hb hf p ha.top hy hd).1
  rwa [top_inf_eq, A.trace_top v d, top_inf_eq] at t


omit hb hf
variable {X' : A.obj.Cut}

theorem inf (hx : A.Neutral X) (hy : A.Neutral X') : A.Neutral (X ⊓ X') := by
  have t := (ha.grade ha A.integral_id hx hy).1
  rwa [show A.obj.id.comap X' = X' from Cut.ext fun _ => Iff.rfl] at t

theorem sup (hx : A.Neutral X) (hy : A.Neutral X') : A.Neutral (X ⊔ X') := by
  have t := (ha.grade ha A.integral_id hx hy).2
  rwa [Obj.Hom.id_map] at t

end WC.Bundle.Semistable


end Conjectures.Bsd.ShaAvImpossibleV1

end
end V01bWcCore

section V03PortalPrereqs

/-!
Milestone 1 (BlockViaComplete): Bundle.{ScoreDiagonal,StagePortal.Squares}.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

open Filter Topology
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower

namespace Conjectures.Bsd.ShaAvImpossibleV1

/-! ## Ported from `Bundle/StagePortal/Squares.lean` -/

/-!
# Squares and cuts through links
-/





namespace StagePortal.Link

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage} {P : StagePortal s C D}
variable {X Y Z U : ObFam C} {x y z u : D.Obj}
variable (l : P.Link X x) (m : P.Link Y y) (n : P.Link Z z) (o : P.Link U u)

theorem map_triangle {f : X.Arrow Y} {g : Y.Arrow Z} {h : X.Arrow Z}
    (e : ∀ i, (g i).comp (f i) = h i) :
    (m.map n g).comp (l.map m f) = l.map n h := by
  rw [← map_comp, funext e]

theorem map_square {f : X.Arrow Y} {g : Y.Arrow U} {h : X.Arrow Z} {k : Z.Arrow U}
    (e : ∀ i, (g i).comp (f i) = (k i).comp (h i)) :
    (m.map o g).comp (l.map m f) = (n.map o k).comp (l.map n h) := by
  rw [← map_comp, ← map_comp, funext e]

theorem range_inf_range {f : X.Arrow Z} {g : Y.Arrow Z}
    (h : ∀ i, (f i).range ⊓ (g i).range = ⊥) :
    (l.map n f).range ⊓ (m.map n g).range = ⊥ := by
  rw [← cut_range, ← cut_range, ← cut_inf, funext h, cut_bot]

theorem cut_finset_sup {ι : Type*} (t : Finset ι) (V : ι → X.Cuts) :
    l.cut (fun i => t.sup (fun j => V j i)) = t.sup (fun j => l.cut (V j)) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact l.cut_bot
  | insert j t _ ih => simp_rw [Finset.sup_insert, cut_sup, ih]

theorem cut_iSup [∀ i, (C i).Full] [D.Full] {ι : Type*} [Finite ι] (V : ι → X.Cuts) :
    l.cut (fun i => ⨆ j, V j i) = ⨆ j, l.cut (V j) := by
  let := Fintype.ofFinite ι
  simpa [Finset.sup_eq_iSup] using l.cut_finset_sup Finset.univ V

end StagePortal.Link


end Conjectures.Bsd.ShaAvImpossibleV1

end
end V03PortalPrereqs

section V03bTowerPortal

/-!
Milestone 1 (BlockViaComplete): Bundle/TowerPortal.{Relink,Prod}.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

open Filter Topology
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower

namespace Conjectures.Bsd.ShaAvImpossibleV1

/-! ## Ported from `Bundle/TowerPortal/Relink.lean` -/

/-! Relinking through a tower isomorphism. -/

open Filter
open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}
namespace StagePortal.Swing.TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y} {n : S.TLink Z z}
variable {L K : X.Lats} {L' K' : x.Lat} {A B : Y.Lats} {A' B' : y.Lat}
variable {f g : X.Arrow Y} {f' g' : Tower.Hom (x) (y)}

variable [D.Strict]

/-- Variant using `down 0`. -/
theorem maps_of_down_peek (h : l.Join L L') (k : m.Join A A')
    (p : ∀ᶠ i in s.filter, (f i).Sends (L i) (A i))
    (p' : f'.Sends L' A')
    (e : ∀ t, (l.window (h.down 0) (h.down t)).map (m.window (k.down 0) (k.down t))
      (f.peek _ _ _ _) = f'.peek _ _ _ _) :
    l.Maps m f f' := by
  apply maps_of_peek h k p p'
  intro t
  suffices ∀ S0 S1 D0 D1 (i : l.Join S0 S1) (j : m.Join D0 D1),
      S0 = L → S1 = L' → D0 = A → D1 = A' →
      (l.window i (h.down t)).map (m.window j (k.down t)) (f.peek _ _ _ _) = f'.peek _ _ _ _ →
      (l.window h (h.down t)).map (m.window k (k.down t)) (f.peek _ _ _ _) = f'.peek _ _ _ _ from
    this _ _ _ _ (h.down 0) (k.down 0)
      (funext fun i => (L i).down_zero) (L'.down_zero)
      (funext fun i => (A i).down_zero) (A'.down_zero) (e t)
  rintro _ _ _ _ _ _ rfl rfl rfl rfl v; exact v

omit [D.Strict] in
private theorem win_iso (e : Tower.Iso (x) (y)) (L K : x.Lat) (A B : y.Lat)
    (h : e.lat L = A) (k : e.lat K = B) :
    ∃ d : Stage.Obj.Iso (L.window K) (A.window B), d.hom = e.hom.peek L K A B := by
  subst A; subst B
  rw [Tower.Hom.peek_eq (e.sends _) (e.sends _)]
  refine ⟨⟨_, e.win_injective L K, ?_⟩, rfl⟩
  intro z
  obtain ⟨⟨v, hv⟩, rfl⟩ := (e.lat L).cls_surj _ z
  obtain ⟨u, rfl⟩ := e.bijective.2 v
  exact ⟨_, Tower.Hom.win_cls _ _ _ ⟨u, (e.apply_mem_lat ..).mp hv⟩⟩

theorem exists_relink (l : S.TLink X x) (e : Tower.Iso (x) (y)) :
    ∃ k : S.TLink X y, k.root = l.root ∧
      l.Maps k (fun i => (X i).id) e.hom ∧ k.Maps l (fun i => (X i).id) e.inv := by
  let R := l.lat l.root
  have h := l.join_root
  choose d hd using fun a b => win_iso e _ _ _ _ (e.lat_down R a) (e.lat_down R b)
  let G : S.Grid l.root (e.lat R) := {
    cell := fun a b => (l.window (h.down a) (h.down b)).relink (d a b)
    resonant := by
      intro t a b c v ha hb z
      obtain ⟨w, rfl⟩ := (d a b).surjective z
      erw [S.post_relink]

      erw [l.resonant _ _ _ _ t (.of_forall fun i => (l.root i).down_down_le ha)
                             (.of_forall fun i => (l.root i).down_down_le hb)]
      erw [← Obj.Iso.hom_apply, hd, ← Obj.Iso.hom_apply, hd]
      have hs := (e.sends R).down
      exact (Tower.Hom.peek_square (hs _) (hs _) (hs _) (hs _) t
        (R.down_down_le ha) (R.down_down_le hb)
        ((e.lat R).down_down_le ha) ((e.lat R).down_down_le hb) w).symm
  }
  obtain ⟨k, q, r, w⟩ := G.extend
  have fwd : l.Maps k (fun i => (X i).id) e.hom := by
    apply maps_of_down_peek h q (.of_forall fun _ => .id) (e.sends R)
    intro t
    rw [w]
    erw [← hd]
    exact (congrArg _ (funext fun i => Lat.peek_id _ _)).trans
      ((l.window (h.down 0) (h.down t)).map_relink (d 0 t))
  refine ⟨k, r, fwd, ?_⟩

  have b : k.Bounded l (fun i => (X i).id) :=
    bounded_of_sends q.bound h.bound (.of_forall fun _ => .id)
  have eq := (fwd.comp b.maps).eq k.maps_id (.of_forall fun _ => rfl)
  have eq' : k.map l (fun i => (X i).id) = e.inv := Tower.Hom.ext fun z =>
    e.bijective.1 ((DFunLike.congr_fun eq z).trans (e.right z).symm)
  exact maps_iff.mpr ⟨b, eq'⟩

end StagePortal.Swing.TLink


/-! ## Ported from `Bundle/TowerPortal/Prod.lean` -/

/-! Binary product of tower links. -/


open Stage Stage.Obj Tower

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N}
namespace StagePortal.Swing.TLink

variable {X Y Z : TowerFam M} {x y z : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y} {n : S.TLink Z z}
variable {L K : X.Lats} {L' K' : x.Lat} {A B : Y.Lats} {A' B' : y.Lat}
variable {f g : X.Arrow Y} {f' g' : Tower.Hom (x) (y)}

variable [D.Strict]

theorem exists_prod (l : S.TLink X x) (m : S.TLink Y y) :
    ∃ k : S.TLink (fun i => Tower.prod (X i) (Y i)) (Tower.prod (x) (y)),
      k.root = (fun i => (l.root i).prod (m.root i)) ∧
      k.Maps l (fun i => (X i).fst (Y i)) (x.fst y) ∧
      k.Maps m (fun i => (X i).snd (Y i)) (x.snd y) ∧
      l.Maps k (fun i => (X i).inl (Y i)) (x.inl y) ∧
      m.Maps k (fun i => (X i).inr (Y i)) (x.inr y) := by
  have fit : s.FitsTower (fun i => Tower.prod (X i) (Y i)) := by
    refine (l.fits.add m.fits).congr fun i => ?_
    rw [← mul_add]
    congr 1
    unfold Tower.rank
    rw [← add_div, ← vol_prod]
    rfl
  obtain ⟨z, n, r⟩ := S.hasTowerRoot fit (fun i => (l.root i).prod (m.root i))
  have b : n.Bound (fun i => (l.root i).prod (m.root i)) := r ▸ n.bound_root
  let f := n.map l (fun i => (X i).fst (Y i))
  let g := n.map m (fun i => (X i).snd (Y i))
  let p := l.map n (fun i => (X i).inl (Y i))
  let q := m.map n (fun i => (X i).inr (Y i))

  have F : n.Maps l (fun i => (X i).fst (Y i)) f :=
    (bounded_of_sends b l.bound_root (.of_forall fun _ _ h => h.1)).maps
  have G : n.Maps m (fun i => (X i).snd (Y i)) g :=
    (bounded_of_sends b m.bound_root (.of_forall fun _ _ h => h.2)).maps
  have P : l.Maps n (fun i => (X i).inl (Y i)) p :=
    (bounded_of_sends l.bound_root b (.of_forall fun _ _ h => ⟨h, Lat.zero_mem _⟩)).maps
  have Q : m.Maps n (fun i => (X i).inr (Y i)) q :=
    (bounded_of_sends m.bound_root b (.of_forall fun _ _ h => ⟨Lat.zero_mem _, h⟩)).maps
  have iden := ((P.comp F).add (Q.comp G)).eq n.maps_id (.of_forall fun i =>
    Tower.Hom.ext fun _ => Prod.ext (add_zero _) (zero_add _))
  have fp (a) : f (p a) = a :=
    DFunLike.congr_fun ((F.comp P).eq l.maps_id (.of_forall fun _ => rfl)) a
  have gq (a) : g (q a) = a :=
    DFunLike.congr_fun ((G.comp Q).eq m.maps_id (.of_forall fun _ => rfl)) a
  have fq (a) : f (q a) = 0 :=
    DFunLike.congr_fun ((F.comp Q).eq (m.maps_zero l) (.of_forall fun _ => rfl)) a
  have gp (a) : g (p a) = 0 :=
    DFunLike.congr_fun ((G.comp P).eq (l.maps_zero m) (.of_forall fun _ => rfl)) a

  let e : Tower.Iso (z) (Tower.prod (x) (y)) := {
    hom := f.prod g
    inv := p.comp (x.fst y) + q.comp (x.snd y)
    left a := DFunLike.congr_fun iden a
    right a := Prod.ext
      (by change f (p a.1 + q a.2) = a.1; rw [map_add, fp, fq, add_zero])
      (by change g (p a.1 + q a.2) = a.2; rw [map_add, gp, gq, zero_add])
  }
  obtain ⟨k, w, j, j'⟩ := n.exists_relink e
  have ep : e.hom.comp p = x.inl y := Tower.Hom.ext fun _ => Prod.ext (fp _) (gp _)
  have eq : e.hom.comp q = x.inr y := Tower.Hom.ext fun _ => Prod.ext (fq _) (gq _)
  have fe : f.comp e.inv = x.fst y := Tower.Hom.ext fun a => congrArg Prod.fst (e.right a)
  have ge : g.comp e.inv = x.snd y := Tower.Hom.ext fun a => congrArg Prod.snd (e.right a)
  refine ⟨k, w.trans r, ?_⟩
  rw [← fe, ← ge, ← ep, ← eq]
  exact ⟨F.comp j', G.comp j', j.comp P, j.comp Q⟩

variable (l m)

/-- Product of tower links; the projections and inclusions transfer. -/
def prod : S.TLink (fun i => Tower.prod (X i) (Y i)) (Tower.prod (x) (y)) := (l.exists_prod m).choose

theorem prod_root : (l.prod m).root = (fun i => (l.root i).prod (m.root i)) :=
  (l.exists_prod m).choose_spec.1

theorem maps_fst : (l.prod m).Maps l (fun i => (X i).fst (Y i)) (x.fst y) :=
  (l.exists_prod m).choose_spec.2.1

theorem maps_snd : (l.prod m).Maps m (fun i => (X i).snd (Y i)) (x.snd y) :=
  (l.exists_prod m).choose_spec.2.2.1

theorem maps_inl : l.Maps (l.prod m) (fun i => (X i).inl (Y i)) (x.inl y) :=
  (l.exists_prod m).choose_spec.2.2.2.1

theorem maps_inr : m.Maps (l.prod m) (fun i => (X i).inr (Y i)) (x.inr y) :=
  (l.exists_prod m).choose_spec.2.2.2.2

theorem sub_prod (U : X.Subs) (V : Y.Subs) :
    (l.prod m).sub (fun i => (U i).prod (V i)) = (l.sub U).prod (m.sub V) := by
  let W := fun i => (U i).prod (V i)
  let R := (l.prod m).sub W
  have f : (x.fst y).Carries R (l.sub U) :=
    (l.maps_fst m).carries (.of_forall fun _ _ h => h.1)
  have g : (x.snd y).Carries R (m.sub V) :=
    (l.maps_snd m).carries (.of_forall fun _ _ h => h.2)

  have p : (x.inl y).Carries (l.sub U) R :=
    (l.maps_inl m).carries (.of_forall fun _ _ h => ⟨h, Tower.Sub.zero_mem _⟩)
  have q : (x.inr y).Carries (m.sub V) R :=
    (l.maps_inr m).carries (.of_forall fun _ _ h => ⟨Tower.Sub.zero_mem _, h⟩)
  refine le_antisymm (fun _ h => ⟨f h, g h⟩) ?_
  intro z hz
  have ez : z = x.inl y z.1 + x.inr y z.2 := (Prod.ext (add_zero _) (zero_add _)).symm
  rw [ez]
  exact R.add_mem (p hz.1) (q hz.2)

variable {l m}

private theorem down_prod {H : Stage} {N : H.Motion} {x y : Tower N} (L : x.Lat) (K : y.Lat) (t : ℝ) :
    (L.prod K).down t = (L.down t).prod (K.down t) := by
  apply Tower.Lat.ext; intro z
  obtain ⟨u, rfl⟩ := ((Tower.prod (x) (y)).roll t).surjective z
  rw [Lat.roll_mem_down, Lat.mem_prod, Lat.mem_prod]
  exact (and_congr Lat.roll_mem_down Lat.roll_mem_down).symm

theorem Bound.prod (h : l.Bound L) (k : m.Bound A) :
    (l.prod m).Bound (fun i => (L i).prod (A i)) := by
  rw [Bound, prod_root]

  constructor
  · obtain ⟨t, a, b⟩ := (h.root_near.upper.and k.root_near.upper).exists
    use t
    filter_upwards [a, b] with i u v
    rw [down_prod]
    exact fun _ h => ⟨u h.1, v h.2⟩
  · obtain ⟨t, a, b⟩ := (h.root_near.lower.and k.root_near.lower).exists
    use t
    filter_upwards [a, b] with i u v
    rw [down_prod]
    exact fun _ h => ⟨u h.1, v h.2⟩

theorem Join.prod (h : l.Join L L') (k : m.Join A A') :
    (l.prod m).Join (fun i => (L i).prod (A i)) (L'.prod A') := by
  let R := (l.prod m).lat (fun i => (L i).prod (A i))
  have j := (h.bound.prod k.bound).join
  suffices R = L'.prod A' from this ▸ j
  have f := (l.maps_fst m).sends j h (.of_forall fun _ _ z => z.1)
  have g := (l.maps_snd m).sends j k (.of_forall fun _ _ z => z.2)
  have p := (l.maps_inl m).sends h j (.of_forall fun _ _ z => ⟨z, Lat.zero_mem _⟩)
  have q := (l.maps_inr m).sends k j (.of_forall fun _ _ z => ⟨Lat.zero_mem _, z⟩)
  refine le_antisymm (fun _ hz => ⟨f hz, g hz⟩) ?_
  intro z hz
  have ez : z = x.inl y z.1 + x.inr y z.2 := (Prod.ext (add_zero _) (zero_add _)).symm
  rw [ez]
  exact R.add_mem (p hz.1) (q hz.2)

theorem Maps.prod {g : X.Arrow Z} {g' : Tower.Hom (x) (z)}
    (p : l.Maps m f f') (q : l.Maps n g g') :
    l.Maps (m.prod n) (fun i => (f i).prod (g i)) (f'.prod g') := by
  have e : f'.prod g' = (y.inl z).comp f' + (y.inr z).comp g' :=
    Tower.Hom.ext fun _ => (Prod.ext (add_zero _) (zero_add _)).symm
  rw [e]
  exact (((m.maps_inl n).comp p).add ((m.maps_inr n).comp q)).congr
    (.of_forall fun _ => Tower.Hom.ext fun _ => Prod.ext (add_zero _) (zero_add _))

theorem Maps.prodMap {U : TowerFam M} {u : Tower N} {k : S.TLink U u}
    {g : Z.Arrow U} {g' : Tower.Hom (z) (u)}
    (p : l.Maps m f f') (q : n.Maps k g g') :
    (l.prod n).Maps (m.prod k) (fun i => (f i).prodMap (g i)) (f'.prodMap g') :=
  (p.comp (l.maps_fst n)).prod (q.comp (l.maps_snd n))

end StagePortal.Swing.TLink


end Conjectures.Bsd.ShaAvImpossibleV1

end
end V03bTowerPortal

section V04aWcPortal

/-!
Milestone 1 (BlockViaComplete): Bundle/Portal.{Frame,Scores,Cap,Faces,Defs,Bounds}.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

open Filter Topology
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower

namespace Conjectures.Bsd.ShaAvImpossibleV1

/-! ## Ported from `Bundle/Portal/Frame.lean` -/

/-!
# Horizontal relaxation: the frame

We work with a family of weak curves indexed by a score scale.
In a stage portal for each constituent category, a family of
bundles gives cold and hot links transferring lattices and reductions
to a fixed face (see also `Faces`). The weak curve to be built
on top of this frame will produce relaxed coats for these faces.
-/




open Stage WC

variable {V I : Type} {wt : V → ℝ}

/-- A family of bundles in a family of curves. -/
abbrev BundleFam (W : I → WC wt) := ∀ i, (W i).Bundle

variable {W : I → WC wt}

namespace BundleFam

abbrev obj (A : BundleFam W) : ObFam (fun i => (W i).C) := fun i => (A i).obj

abbrev loc (A : BundleFam W) (v) : TowerFam (fun i => (W i).motion v) := fun i => (A i).loc v

abbrev prod (A B : BundleFam W) : BundleFam W := fun i => (A i).prod (B i)

/-- Observing a degree. -/
def Scores (A : BundleFam W) (s : ScoreScale I) (X : A.obj.Cuts) (r : ℝ) : Prop :=
  (∀ᶠ i in s.filter, (A i).Good (X i)) ∧ s.Reads (fun i => (A i).price (X i)) r

end BundleFam

/-- Retention criterion. -/
structure ScoreScale.FitsBundle (s : ScoreScale I) (A : BundleFam W) : Prop where
  vol : s.Fits A.obj
  mass : s.Bound fun i => (A i).mass
  upper : ∃ g : I → ℝ, s.Bound g ∧ ∀ᶠ i in s.filter, ∀ X, (A i).deg X ≤ ↑(g i)


variable {C : Stage} {H : V → Stage} {s : ScoreScale I}

/-- Relation between target cuts and observed real degrees. -/
def BundleFam.Cap (A : BundleFam W)
    {P : StagePortal s (fun i => (W i).C) C} {x} (c : P.Link A.obj x)
    (u : x.Cut) (r : ℝ) : Prop :=
  ∃ X, c.cut X = u ∧ A.Scores s X r

/-- Stages carrying the links; parameters for the target curve to be built on them. -/
structure PortalFrame (s : ScoreScale I) (W : I → WC wt)
    (C : Stage) {H : V → Stage} (M : ∀ v, (H v).Motion) where
  cold : StagePortal s (fun i => (W i).C) C
  hot (v) : StagePortal s (fun i => (W i).H v) (H v)
  swing (v) : (hot v).Swing (fun i => (W i).motion v) (M v)
  unit (v) : (M v).unit = 1

namespace PortalFrame

variable {M : ∀ v, (H v).Motion} (P : PortalFrame s W C M)

/-- Ready for relaxation onto this fixed face. -/
structure Ready (A : BundleFam W) (F : Contour C M)
    (c : P.cold.Link A.obj F.obj)
    (h : ∀ v, (P.swing v).TLink (A.loc v) (F.loc v)) : Prop where
  fits : s.FitsBundle A
  join (v) : (h v).Join (fun i => (A i).base v) (F.base v)
  track (v X) : (h v).sub (fun i => (A i).red v (X i)) = F.red v (c.cut X)

end PortalFrame


/-! ## Ported from `Bundle/Portal/Scores.lean` -/

/-!
# Score limits and degree inequalities
-/




open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

namespace BundleFam

variable {A B : BundleFam W} {X U : A.obj.Cuts} {Y T : B.obj.Cuts} {r t : ℝ}

theorem Scores.le (hx : A.Scores s X r) {g : I → ℝ} (hg : s.Reads g t)
    (h : ∀ᶠ i in s.filter, (A i).deg (X i) ≤ ↑(g i)) : r ≤ t := by
  refine hx.2.le' hg ?_
  filter_upwards [hx.1,h] with i hi h
  rwa [hi.price, WithBot.coe_le_coe] at h

theorem scores_of_deg {g : I → ℝ} (hg : s.Reads g t)
    (h : ∀ᶠ i in s.filter, (A i).deg (X i) = ↑(g i)) : A.Scores s X t := by
  refine ⟨?_, hg.congr' (h.mono fun i hi => ((A i).price_eq hi).symm)⟩
  filter_upwards [h] with i hi
  rw [Bundle.Good, hi]; simp

theorem exists_scores (ha : s.FitsBundle A) {f : I → ℝ} (hf : s.Bound f)
    (h : ∀ᶠ i in s.filter, ↑(f i) ≤ (A i).deg (X i)) :
    ∃ t, A.Scores s X t := by
  obtain ⟨g,hg,hu⟩ := ha.upper
  have hx : ∀ᶠ i in s.filter, (A i).Good (X i) :=
    h.mono fun i hi => ((WithBot.bot_lt_coe _).trans_le hi).ne'
  refine ⟨_, hx, (hf.between' hg ?_ ?_).reads⟩
  · filter_upwards [hx,h] with i hi h
    rwa [hi.price, WithBot.coe_le_coe] at h
  · filter_upwards [hx,hu] with i hi hu
    specialize hu (X i)
    rwa [hi.price, WithBot.coe_le_coe] at hu

private theorem sub_le {x y : ℝ} {z : WithBot ℝ} (h : ↑x ≤ z + ↑y) :
    ↑(x - y) ≤ z := by
  rw [sub_eq_add_neg, WithBot.coe_add]
  refine (add_le_add_left h _).trans ?_
  rw [add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero]

theorem exists_scores₂ (ha : s.FitsBundle A) (hb : s.FitsBundle B)
    {f : I → ℝ} (hf : s.Bound f)
    (h : ∀ᶠ i in s.filter, ↑(f i) ≤ (A i).deg (X i) + (B i).deg (Y i)) :
    (∃ u, A.Scores s X u) ∧ (∃ v, B.Scores s Y v) := by
  obtain ⟨g,hg,hu⟩ := ha.upper
  obtain ⟨k,hk,hv⟩ := hb.upper
  constructor
  · apply exists_scores ha (hf.sub hk)
    filter_upwards [h,hv] with i hi hv
    exact sub_le (hi.trans (add_le_add_right (hv _) _))
  · apply exists_scores hb (hf.sub hg)
    filter_upwards [h,hu] with i hi hu
    rw [add_comm] at hi
    exact sub_le (hi.trans (add_le_add_right (hu _) _))

/-- Transfer any two-cut inequality. -/
theorem Scores.two (ha : s.FitsBundle A) (hb : s.FitsBundle B)
    (hx : A.Scores s X r) (hy : B.Scores s Y t)
    {a b : ℝ} {f g : I → ℝ} (hf : s.Reads f a) (hg : s.Reads g b)
    (h : ∀ᶠ i in s.filter,
      (A i).deg (X i) + (B i).deg (Y i) + ↑(f i) ≤
      (A i).deg (U i) + (B i).deg (T i) + ↑(g i)) :
    ∃ u v, A.Scores s U u ∧ B.Scores s T v ∧ r+t+a ≤ u+v+b := by
  have l := (hx.2.add hy.2).add hf
  have e : ∀ᶠ i in s.filter,
      ↑((A i).price (X i) + (B i).price (Y i) + f i - g i) ≤
        (A i).deg (U i) + (B i).deg (T i) := by
    filter_upwards [h,hx.1,hy.1] with i hi hx hy
    rw [hx.price, hy.price, ← WithBot.coe_add, ← WithBot.coe_add] at hi
    exact sub_le hi
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := exists_scores₂ ha hb (l.sub hg).bound e
  refine ⟨u,v,hu,hv,sub_le_iff_le_add.mp ((l.sub hg).le' (hu.2.add hv.2) ?_)⟩
  filter_upwards [e,hu.1,hv.1] with i hi hu hv
  rwa [hu.price,hv.price, ← WithBot.coe_add, WithBot.coe_le_coe] at hi

variable {C : Stage} {P : StagePortal s (fun i => (W i).C) C}
variable {x y : C.Obj}

theorem relax_grade (c : P.Link A.obj x) (d : P.Link B.obj y)
    (ha : s.FitsBundle A) (hb : s.FitsBundle B)
    {da : x.Cut → WithBot ℝ} {db : y.Cut → WithBot ℝ} {i j : ℝ}
    (ra : Relax (A.Cap c) da i) (rb : Relax (B.Cap d) db j)
    (F : A.obj.Arrow B.obj) (F' : Stage.Obj.Hom (x) (y)) (e : c.map d F = F')
    {a b : ℝ} (u v)
    (h : ∀ X Y, c.cut X = u → d.cut Y = v →
      ∃ f g, s.Reads f a ∧ s.Reads g b ∧ ∀ᶠ i in s.filter,
      (A i).deg (X i) + (B i).deg (Y i) + ↑(f i) ≤
      (A i).deg (X i ⊓ (F i).comap (Y i)) +
        (B i).deg ((F i).map (X i) ⊔ Y i) + ↑(g i)) :
    da u + db v + ↑a ≤ da (u ⊓ F'.comap v) + db (F'.map u ⊔ v) + ↑b := by
  subst F'
  apply ra.two rb
  rintro r t ⟨X,rfl,hx⟩ ⟨Y,rfl,hy⟩
  obtain ⟨f,g,hf,hg,hfg⟩ := h X Y rfl rfl
  obtain ⟨p,q,hp,hq,e⟩ := hx.two ha hb hy hf hg hfg
  refine ⟨p,q,⟨_,?_,hp⟩,⟨_,?_,hq⟩,e⟩
  · rw [c.cut_inf,c.cut_comap d]
  · rw [d.cut_sup,c.cut_map d]

end BundleFam

variable [∀ i, (W i).Sound]

namespace ScoreScale.FitsBundle

variable {A B : BundleFam W}

theorem prod (ha : s.FitsBundle A) (hb : s.FitsBundle B) :
    s.FitsBundle (A.prod B) where
  vol := (ha.vol.add hb.vol).congr fun i => (Obj.vol_prod _ _).symm
  mass := (ha.mass.add hb.mass).congr fun i => (Bundle.mass_prod _ _).symm
  upper := by
    obtain ⟨f,hf,hu⟩ := ha.upper
    obtain ⟨g,hg,hv⟩ := hb.upper
    refine ⟨_,hf.add hg,?_⟩
    filter_upwards [hu,hv] with i hu hv X
    rw [WithBot.coe_add]
    exact (Bundle.deg_le_split _ _ X).trans (add_le_add (hu _) (hv _))

end ScoreScale.FitsBundle


/-! ## Ported from `Bundle/Portal/Cap.lean` -/

/-!
# Closedness for degree relaxation
-/




open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

namespace BundleFam

variable {C : Stage} {P : StagePortal s (fun i => (W i).C) C}
variable {A : BundleFam W} {x : C.Obj}
variable (c : P.Link A.obj x)

theorem closed_cap [C.Full] (hs : s.Free) : IsClosed {p : x.Cut × ℝ | A.Cap c p.1 p.2} := by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨u,r⟩ h
  obtain ⟨U,rfl⟩ := c.cut_surj u
  let f : Bool → ∀ i, (A i).obj.Cut → ℝ
    | false => fun i X => d1 (U i) X
    | true => fun i X => (A i).price X
  let t := fun b : Bool => if b then r else 0
  have hd (X : A.obj.Cuts) :
      s.Reads (fun i => f false i (X i)) (dist (c.cut U) (c.cut X)) := by
    simp only [f, dist_eq_d1, d1_eq]
    exact (c.reads_gap U X).add (c.reads_gap X U)
  obtain ⟨X,hx,hX⟩ := s.diagonal hs f t (fun i => (A i).Good) (by
    intro _ ε hε
    obtain ⟨⟨v,q⟩, hq, hd'⟩ := Metric.mem_closure_iff.mp h ε hε
    change A.Cap c v q at hq
    obtain ⟨Y,rfl,hy⟩ := hq
    rw [Prod.dist_eq,max_lt_iff] at hd'
    refine ⟨Y,hy.1,?_⟩
    rintro (_|_) -
    · exact ((hd Y).tendsto.dist tendsto_const_nhds).eventually_lt_const
        (by simpa [t, Real.dist_eq] using hd'.1)
    · exact (hy.2.tendsto.dist tendsto_const_nhds).eventually_lt_const
        (by rw [dist_comm]; exact hd'.2))
  exact ⟨X,(dist_eq_zero.mp ((hd X).unique (hX false))).symm,hx,hX true⟩

theorem cap_bdd (ha : s.FitsBundle A) : ∃ t, ∀ u r, A.Cap c u r → r ≤ t := by
  obtain ⟨g,hg,h⟩ := ha.upper
  refine ⟨s.score g,?_⟩
  rintro _ _ ⟨X,rfl,hx⟩
  exact hx.le hg.reads (h.mono fun _ hi => hi _)

variable [∀ i, (W i).Sound]

theorem cap_bot : A.Cap c ⊥ 0 :=
  ⟨_,c.cut_bot,scores_of_deg s.reads_zero (.of_forall fun i => (A i).deg_bot)⟩

theorem cap_top (ha : s.FitsBundle A) : ∃ t, A.Cap c ⊤ t :=
  ⟨_,_,c.cut_top,scores_of_deg ha.mass.reads (.of_forall fun i => (A i).deg_top)⟩

end BundleFam


/-! ## Ported from `Bundle/Portal/Faces.lean` -/

/-!
# Passing reductions through the horizontal limit
-/




open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

variable {C : Stage} {H : V → Stage} {M : ∀ v, (H v).Motion}

namespace PortalFrame

variable {P : PortalFrame s W C M}

variable [∀ i, (W i).Sound] {A : BundleFam W}

section
variable {x : C.Obj} (c : P.cold.Link A.obj x)
variable {v : V} {y : Tower (M v)} (l : (P.swing v).TLink (A.loc v) y)

private theorem rank (X : A.obj.Cuts) :
    (l.sub (fun i => (A i).red v (X i))).rank = len (c.cut X) := by
  have h := l.reads_sub_rank (fun i => (A i).red v (X i))
  rw [P.unit,one_mul] at h
  refine h.unique ((c.reads_len X).congr fun i => ?_)
  rw [(W i).unit,one_mul,(A i).rank_red]

variable [(H v).Strict]

private theorem mono {X Y : A.obj.Cuts} (h : c.cut X ≤ c.cut Y) :
    l.sub (fun i => (A i).red v (X i)) ≤ l.sub (fun i => (A i).red v (Y i)) := by
  let Z := fun i => X i ⊓ Y i
  refine le_trans ?_ (l.sub_mono (.of_forall fun i => (A i).red_mono v (show Z i ≤ _ from inf_le_right)))
  apply le_of_eq
  symm
  apply Tower.Sub.eq_of_rank
  · exact l.sub_mono (.of_forall fun i => (A i).red_mono v inf_le_left)
  · rw [rank c l, rank c l, c.cut_inf X Y, inf_eq_left.mpr h]

private theorem exists_red :
    ∃ red : x.Cut → y.Sub, Monotone red ∧
      ∀ X, l.sub (fun i => (A i).red v (X i)) = red (c.cut X) := by
  choose lift eq using c.cut_surj
  refine ⟨fun u => l.sub (fun i => (A i).red v (lift u i)), ?_, ?_⟩
  · exact fun u v h => mono c l (by rwa [eq,eq])
  · exact fun X => le_antisymm (mono c l (by rw [eq])) (mono c l (by rw [eq]))

end

variable [∀ v, (H v).Strict]

theorem contour (ha : s.FitsBundle A)
    {x : C.Obj} {y : ∀ v, Tower (M v)} {L : ∀ v, (y v).Lat}
    (c : P.cold.Link A.obj x) (h : ∀ v, (P.swing v).TLink (A.loc v) (y v))
    (base : ∀ v, (h v).Join (fun i => (A i).base v) (L v)) :
    ∃ red mono, P.Ready A ⟨⟨x,y,red,mono⟩,L⟩ c h := by
  choose red mono track using fun v => exists_red c (h v)
  exact ⟨red,mono,ha,base,track⟩

theorem has (P : PortalFrame s W C M) (ha : s.FitsBundle A) :
    ∃ F c h, P.Ready A F c h := by
  have fits (v) : s.FitsTower (A.loc v) :=
    ha.vol.congr fun i => by rw [(W i).unit,one_mul,(A i).rank_loc]
  choose y h bd using fun v =>
    (P.swing v).hasTower (fits v) (fun i => (A i).base v)
  obtain ⟨_,_,hx⟩ := contour ha (P.cold.root ha.vol) h (fun v => (bd v).join)
  exact ⟨_,_,_,hx⟩

namespace Ready

variable {F c h} (e : P.Ready A F c h)
omit [∀ v, (H v).Strict]
include e

theorem rank_red (v X) : (F.red v X).rank = len X := by
  obtain ⟨U,rfl⟩ := c.cut_surj X
  rw [← e.track]
  exact rank c (h v) U

theorem red_bot (v) : F.red v ⊥ = ⊥ := by
  rw [← c.cut_bot, ← e.track]
  rw [show (fun i => (A i).red v ⊥) = (fun _ => ⊥) from funext fun i => (A i).red_bot v]
  exact (h v).sub_bot

theorem red_top (v) : F.red v ⊤ = ⊤ := by
  rw [← c.cut_top, ← e.track]
  rw [show (fun i => (A i).red v ⊤) = (fun _ => ⊤) from funext fun i => (A i).red_top v]
  exact (h v).sub_top

end Ready
end PortalFrame


/-! ## Ported from `Bundle/Portal/Defs.lean` -/

/-!
# Certificates of relaxation

Given source bundles A and target bundle a, with links for the underlying
stages and towers, a `Pass` certifies the transfer of lattices and reductions
and the degree relaxation property. In particular it includes a real
bias, the normalization constant accounting for loss of degree concentrated
on sets shrinking to zero length.

We also consider certificates for a pair of families: then we ask additionally
for the transfer and relaxation property on their product. We use this
to relate arrows (control of pole budgets and synchronization). We won't
need triples or higher compatibility.

The portal constructs target bundles with these certificates; they can also
be propagated through bounded finite-place modifications.
-/




open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

/-- Certificate of relaxation for a single link. -/
structure PortalFrame.Pass {R : WC wt} (P : PortalFrame s W R.C R.motion)
    (A : BundleFam W) (a : R.Bundle)
    (c : P.cold.Link A.obj a.obj)
    (h : ∀ v, (P.swing v).TLink (A.loc v) (a.loc v))
    extends P.Ready A a.face c h where
  bias : ℝ
  relax : Relax (A.Cap c) a.deg bias

namespace PortalFrame.Pass
variable {R : WC wt} {P : PortalFrame s W R.C R.motion}
variable {A B : BundleFam W} {a b : R.Bundle}
variable {c : P.cold.Link A.obj a.obj} {h : ∀ v, (P.swing v).TLink (A.loc v) (a.loc v)}
variable {d : P.cold.Link B.obj b.obj} {k : ∀ v, (P.swing v).TLink (B.loc v) (b.loc v)}

/-- Certificate that a pair of passes works also on products. -/
abbrev Pair (_ : P.Pass A a c h) (_ : P.Pass B b d k) :=
  P.Pass (A.prod B) (a.prod b) (c.prod d) (fun v => (h v).prod (k v))

end PortalFrame.Pass

/-- The portal creates compatible target bundles, on prescribed faces. -/
structure WCPortal (s : ScoreScale I) (W : I → WC wt) (R : WC wt)
    extends frame : PortalFrame s W R.C R.motion where
  coat {A F c h} (e : frame.Ready A F c h) : R.Coat F
  pass {A F c h} (e : frame.Ready A F c h) :
    frame.Pass A (coat e).bundle c h
  pair {A B F G c h d k} (e : frame.Ready A F c h) (f : frame.Ready B G d k) :
    (pass e).Pair (pass f)


/-! ## Ported from `Bundle/Portal/Bounds.lean` -/

/-!
# Degree inequalities from relaxation
-/




open Stage WC

variable {V I : Type} {wt : V → ℝ} {s : ScoreScale I} {W : I → WC wt}

namespace PortalFrame.Pass

variable {R : WC wt} {P : PortalFrame s W R.C R.motion}
variable {A B : BundleFam W} {a b : R.Bundle}
variable {c : P.cold.Link A.obj a.obj} {h : ∀ v, (P.swing v).TLink (A.loc v) (a.loc v)}
variable {d : P.cold.Link B.obj b.obj} {k : ∀ v, (P.swing v).TLink (B.loc v) (b.loc v)}

variable (p : P.Pass A a c h)
variable [R.Sound] [∀ i, (W i).Sound]

theorem bias_nonneg : 0 ≤ p.bias := by
  have e := p.relax.lower (BundleFam.cap_bot c)
  rw [a.deg_bot, ← WithBot.coe_zero, WithBot.coe_le_coe] at e
  linarith

omit [R.Sound] [∀ i, (W i).Sound] in
theorem bound {g : I → ℝ} {v : ℝ} (hg : s.Reads g v)
    (h : ∀ᶠ i in s.filter, ∀ X, (A i).deg X ≤ ↑(g i)) (u) :
    a.deg u ≤ ↑(v - p.bias) := by
  apply p.relax.bound
  rintro _ ⟨X,rfl,hx⟩
  exact hx.le hg (h.mono fun _ hi => hi _)

omit [∀ i, (W i).Sound] in
theorem mass_le {g : I → ℝ} {v : ℝ} (hg : s.Reads g v)
    (h : ∀ᶠ i in s.filter, ∀ X, (A i).deg X ≤ ↑(g i)) :
    a.mass + p.bias ≤ v := by
  rw [← le_sub_iff_add_le, ← WithBot.coe_le_coe, ← a.deg_top]
  exact p.bound hg h ⊤

section
variable (ha : ∀ i, (A i).Semistable)
include ha

omit [R.Sound] [∀ i, (W i).Sound] in
private theorem uniform :
    ∀ u, a.deg u ≤ ↑(0 - p.bias) :=
  p.bound s.reads_zero (.of_forall fun i => (ha i).le)

theorem bias_zero : p.bias = 0 := by
  have e := uniform p ha ⊥
  rw [a.deg_bot, ← WithBot.coe_zero, WithBot.coe_le_coe] at e
  linarith [p.bias_nonneg]

include p

theorem neutral {X} (hx : ∀ᶠ i in s.filter, (A i).Neutral (X i)) :
    a.Neutral (c.cut X) :=
  uniform p ha _ |>.trans_eq (by rw [p.bias_zero ha]; simp) |>.antisymm (by
    have e := p.relax.lower ⟨X,rfl,BundleFam.scores_of_deg s.reads_zero hx⟩
    simpa [p.bias_zero ha] using e)

theorem semistable : a.Semistable where
  top := by
    rw [← c.cut_top]
    exact p.neutral ha (.of_forall fun i => (ha i).top)
  le u := by simpa [p.bias_zero ha] using uniform p ha u

end

end PortalFrame.Pass


end Conjectures.Bsd.ShaAvImpossibleV1

end
end V04aWcPortal
