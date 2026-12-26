import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase15
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07
import Mathlib.Algebra.MvPolynomial.Cardinal
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Mathlib.Topology.Instances.EReal.Lemmas
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase09
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase06

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.RankCircuits.Virtual.Names -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

abbrev Line (X : Type) := ℕ → Pair X
abbrev Shape (X : Type) := ℕ → Split X

abbrev Aux (S : Scene) (L : Type) := ℕ ⊕ L ⊕ Shape S.Site
abbrev Row (S : Scene) (L : Type) := ℕ ⊕ Aux S L
abbrev rows (S : Scene) (L : Type) : Set (Row S L) := range Sum.inl

abbrev Sig (S : Scene) (L α : Type) [Field L] := Signal (Row S L) L α
abbrev Tape (S : Scene) (L α : Type) [Field L] := Extras S (Row S L) L α

lemma rows_infinite (S : Scene) (L : Type) : (rows S L).Infinite :=
  infinite_range_of_injective Sum.inl_injective

variable {α β : Type}
open Cardinal

section
variable [Finite α]

def key : Sig S L α × Shape S.Site ↪ Aux S L :=
  Classical.choice (show #(Sig S L α × Shape S.Site) ≤ #(Aux S L) by
    have h := aleph0_le_mk (Aux S L)
    have hl : #L ≤ #(Aux S L) :=
      ⟨⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩⟩
    have hs : #(Shape S.Site) ≤ #(Aux S L) :=
      ⟨⟨Sum.inr ∘ Sum.inr, Sum.inr_injective.comp Sum.inr_injective⟩⟩
    rw [mk_prod,lift_id,lift_id]
    refine mul_le_of_le h (MvPolynomial.cardinalMk_le_max.trans ?_) hs
    refine sup_le (sup_le ?_ ?_) h
    · rw [mk_arrow,lift_id,lift_id]
      refine (power_le_power_right hl).trans ?_
      cases nonempty_fintype α
      rw [mk_fintype α,power_natCast]
      exact power_nat_le h
    · rw [Row,mk_sum,lift_id,lift_id,mk_nat]
      exact add_le_of_le h h le_rfl)

def name (z : Sig S L α) (s : Shape S.Site) : Row S L := .inr (key (z,s))

lemma not_rows (z : Sig S L α) (s) : name z s ∉ rows S L := by simp [name,rows]

lemma name_inj {z w : Sig S L α} {s t} (h : name z s = name w t) : z = w ∧ s = t :=
  Prod.mk.inj (key.injective (Sum.inr.inj h))

end

variable {t u : Tape S L α} {z w : Sig S L α} {D : Set (Row S L)}

lemma vars_ofFun (f : α → L) : vars (ofFun f : Sig S L α) = ∅ := by
  simp [vars,ofFun]

lemma vars_var [Nonempty α] (r) : vars (variableAt r : Sig S L α) = {r} := by
  simp [vars,variableAt,MvPolynomial.vars_X]

lemma vars_sub (hz : vars z ⊆ D) (hw : vars w ⊆ D) : vars (z-w) ⊆ D :=
  fun _ h => (Finset.mem_union.mp (MvPolynomial.vars_sub_subset z h)).elim (fun h => hz h) (fun h => hw h)

lemma vars_mul (hz : vars z ⊆ D) (hw : vars w ⊆ D) : vars (z*w) ⊆ D :=
  fun _ h => (Finset.mem_union.mp (MvPolynomial.vars_mul z w h)).elim (fun h => hz h) (fun h => hw h)

lemma used_zero : used (0 : Tape S L α) = ∅ := by simp [used]
lemma used_single (e : Extra S (Row S L) L α) : used {e} = e.vars := by simp [used]
lemma used_add (t u : Tape S L α) : used (t+u) = used t ∪ used u := by
  ext; simp [used,or_and_right,exists_or]

lemma has_used [Nonempty α] {n p} (h : Has t n z p) : vars z ⊆ used t := by
  obtain ⟨e,he,h⟩ := h
  refine subset_trans (b := e.vars) ?_ (fun _ g => Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨he,g⟩⟩)
  cases e with
  | tap => exact h.1 ▸ subset_rfl
  | split =>
    rcases h with ⟨rfl,-⟩ | ⟨rfl,-⟩
    · simp [vars_var,Extra.vars]
    · exact vars_sub (subset_insert ..) (by simp [vars_var,Extra.vars])

variable {K : Type} [Field K]

lemma free_used [Nonempty α] {c : Config S K α} {n p} (h : Free c t n z p) :
    vars z ⊆ used t := by
  cases h with
  | weaken h | bridge h | root _ _ h => exact has_used h
  | held => simp [vars_ofFun]
  | sub h g => exact vars_sub (has_used h) (has_used g)
  | mul h g => exact vars_mul (has_used h) (has_used g)

def Lit (z : Sig S L α) (p : Line S.Site) (t : Tape S L α) :=
  ∀ᶠ n in atTop, Has t n z (p n)

variable {p q : Line S.Site}

lemma Lit.mono (h : Lit z p t) (hu : t ≤ u) : Lit z p u :=
  Eventually.mono h fun _ ⟨e,he,h⟩ => ⟨e,Multiset.mem_of_le hu he,h⟩

lemma fits_refl {X : Type} (p : Pair X) : p.Fits p := ⟨rfl,le_rfl⟩

lemma fits_trans {X : Type} {a b c : Pair X} (h : a.Fits b) (g : b.Fits c) : a.Fits c :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩

lemma has_weaken {n a b} (h : Has t n z a) (g : b.Fits a) : Has t n z b := by
  obtain ⟨e,he,h⟩ := h
  refine ⟨e,he,?_⟩
  cases e with
  | tap => exact ⟨h.1,fits_trans g h.2⟩
  | split =>
    rcases h with ⟨r,p,hp,h⟩ | ⟨r,h⟩
    · exact Or.inl ⟨r,p,hp,fits_trans g h⟩
    · exact Or.inr ⟨r,fits_trans g h⟩

lemma Lit.weaken (h : Lit z p t) (g : ∀ᶠ n in atTop, (q n).Fits (p n)) : Lit z q t :=
  Eventually.mp h (g.mono fun _ h g => has_weaken g h)

lemma lit_mem (h : Extra.tap z p ∈ t) : Lit z p t :=
  Eventually.of_forall fun _ => ⟨_,h,rfl,fits_refl _⟩

end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Acquire -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] {v : K →+* L}

def Physical (u : Tape S L α) := used u ⊆ rows S L

structure Base (S : Scene) (K L α : Type) [Field K] [NormedField L] where
  c : Config S K α
  good : c.Good
  tape : Tape S L α
  physical : Physical tape

structure World (S : Scene) (v : K →+* L) (α : Type) extends Base S K L α where
  eng : Engine S (Row S L) v

namespace World

variable [Finite α] (W : World S v α)

structure Ok (u : Tape S L α) : Prop where
  seed : W.tape ≤ u
  keeps : used u ∩ rows S L ⊆ used W.tape
  designated {z s} : name z s ∈ used u → Extra.split (name z s) z s ∈ u

lemma ok : W.Ok W.tape :=
  ⟨le_rfl, inter_subset_left,fun h => (not_rows _ _ (W.physical h)).elim⟩

variable [Nonempty α]

def Bound (D : Base S K L α) (t : Tape S L α) (b : ℝ) :=
  W.eng.cost D.c (t + D.tape) ≤ W.eng.cost W.c t + b

def Can (b : ℝ) (P : Tape S L α → Prop) :=
  ∀ ⦃D t r⦄, W.Ok t →
    (∀ u, t ≤ u → W.Ok u → P u → W.Bound D u r) → W.Bound D t (r+b)

variable {W} {t u : Tape S L α} {P Q : Tape S L α → Prop}
    {a b : ℝ} {D : Base S K L α}

lemma Can.apply (h : W.Can 0 P) (ht : W.Ok t)
    (g : ∀ u, t ≤ u → W.Ok u → P u → W.Bound D u a) : W.Bound D t a := by
  simpa using h ht g

lemma can_close (h : ∀ r > a, W.Can r P) : W.Can a P := by
  intro D t r ht g
  let C := W.eng.cost W.c t
  have htend : Tendsto (fun x : ℝ => C + ↑(r+x)) (𝓝[>] a) (𝓝 (C + ↑(r+a))) :=
    (EReal.continuousAt_add (p := (C,↑(r+a))) (by simp) (.inr (EReal.coe_ne_top _))).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr
        (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))))
  exact ge_of_tendsto htend (Eventually.mono self_mem_nhdsWithin fun x hx => h x hx ht g)

lemma Can.weaken (h : W.Can a P) (hab : a ≤ b) : W.Can b P :=
  fun _ _ _ ht g => le_trans (h ht g) (by gcongr)

lemma Can.map (h : W.Can a P) (g : ∀ u, P u → Q u) : W.Can a Q :=
  fun _ _ _ ht f => h ht fun u le ok hu => f u le ok (g u hu)

lemma Can.pair (h : W.Can a P) (g : W.Can b Q) (m : Monotone P) :
    W.Can (a+b) (fun u => P u ∧ Q u) := by
  intro D t r ht f
  rw [add_comm a,← add_assoc]
  exact h ht fun _ le ok hu => g ok fun u le' ok' hu' => f u (le.trans le') ok' ⟨m le' hu,hu'⟩

lemma can_of (h : ∀ u, W.Ok u → P u) : W.Can 0 P := by
  intro D t r ht f
  rw [add_zero]
  exact f t le_rfl ht (h t ht)

lemma Bound.step (g : W.Bound D u a)
    (mono : W.eng.cost D.c (t + D.tape) ≤ W.eng.cost D.c (u + D.tape))
    (inc : W.eng.cost W.c u ≤ W.eng.cost W.c t + b) :
    W.Bound D t (a+b) := by
  rw [Bound,add_comm a b,EReal.coe_add,← add_assoc]
  exact mono.trans (le_trans g (by gcongr))

variable {z w : Sig S L α} {p q : Line S.Site} {s : Shape S.Site}

omit [Nonempty α] in
lemma Ok.tap (ht : W.Ok t) (hz : vars z ⊆ used t) : W.Ok (t + {.tap z p}) := by
  have hu : used (t + {.tap z p}) = used t := by
    rw [used_add,used_single,Extra.vars,union_eq_left.mpr hz]
  exact ⟨ht.seed.trans le_self_add, by rw [hu]; exact ht.keeps,
    fun h => Multiset.mem_add.mpr (.inl (ht.designated (hu ▸ h)))⟩

omit [Nonempty α] in
lemma Ok.split (ht : W.Ok t) (hz : vars z ⊆ used t) :
    W.Ok (t + {.split (name z s) z s}) := by
  have hu : used (t + {.split (name z s) z s}) = insert (name z s) (used t) := by
    rw [used_add,used_single,Extra.vars,union_insert,union_eq_left.mpr hz]
  refine ⟨ht.seed.trans le_self_add,?_,?_⟩
  · rw [hu]
    rintro r ⟨(rfl | hr),h⟩
    · exact (not_rows _ _ h).elim
    · exact ht.keeps ⟨hr,h⟩
  · intro w s' h
    rw [hu] at h
    rcases h with h | h
    · obtain ⟨rfl,rfl⟩ := name_inj h
      simp
    · exact Multiset.mem_add.mpr (.inl (ht.designated h))

lemma Can.tap (h : W.Can 0 P)
    (step : ∀ u, P u → vars z ⊆ used u ∧
      W.eng.cost W.c (u + {.tap z p}) ≤ W.eng.cost W.c u + b) :
    W.Can b (Lit z p) := by
  intro D t r ht f
  refine h.apply ht ?_
  intro u le ok hu
  obtain ⟨hz,g⟩ := step u hu
  refine Bound.step (f _ (le.trans le_self_add) (ok.tap hz) (lit_mem (by simp))) ?_ g
  rw [add_right_comm u _ D.tape]
  exact W.eng.mono_tap D.good z p

def Exposes (W : World S v α) (r) (z : Sig S L α) (s) :=
  W.Can 0 (fun t => Extra.split r z s ∈ t)

lemma Can.split (h : W.Can 0 P)
    (step : ∀ u, P u → vars z ⊆ used u ∧
      ∀ r, r ∉ used u → W.eng.cost W.c (u + {.split r z s}) = W.eng.cost W.c u) :
    W.Exposes (name z s) z s := by
  intro D t b ht f
  refine h.apply ht ?_
  intro u le ok hu
  obtain ⟨hz,g⟩ := step u hu
  by_cases hr : name z s ∈ used u
  · rw [add_zero]; exact f u le ok (ok.designated hr)
  refine Bound.step (f _ (le.trans le_self_add) (ok.split (s := s) hz) (by simp)) ?_ (by simp [g _ hr])
  rw [add_right_comm u _ D.tape]
  apply W.eng.mono_split D.good _ _ _ _ (fun x => hr (hz x))
  rw [used_add]
  exact not_or.mpr ⟨hr, fun x => not_rows _ _ (D.physical x)⟩

lemma exposes_mem {r} (h : Extra.split r z s ∈ W.tape) : W.Exposes r z s :=
  can_of fun _ ok => Multiset.mem_of_le ok.seed h

lemma Can.finish (h : W.Can b P) {d : Config S K α} {t} (gd : d.Good) (pt : Physical t)
    (free : ∀ u, W.Ok u → P u → W.eng.cost d (u + t) = W.eng.cost W.c u) :
    W.eng.cost d (W.tape+t) ≤ W.eng.cost W.c W.tape + b := by
  change W.Bound ⟨d,gd,t,pt⟩ W.tape b
  rw [← zero_add b]
  refine h W.ok ?_
  intro u _ ok hu
  simpa [Bound] using (free u ok hu).le

lemma Can.install_tap (h : W.Can b (Lit z p)) (phys : vars z ⊆ rows S L) :
    W.eng.cost W.c (W.tape + {.tap z p}) ≤ W.eng.cost W.c W.tape + b :=
  h.finish W.good (by rwa [Physical,used_single,Extra.vars]) fun _ _ lit =>
    W.eng.free_tap W.good (Eventually.mono lit fun _ => Free.weaken)

structure Ready (W : World S v α) (z : Sig S L α) (s : Shape S.Site) : Prop where
  get : ∃ r, W.Exposes r z s
  install : vars z ⊆ used W.tape → ∀ r ∈ rows S L, r ∉ used W.tape →
    W.eng.cost W.c (W.tape + {.split r z s}) = W.eng.cost W.c W.tape

lemma Can.ready (h : W.Can 0 P)
    (step : ∀ u, P u → vars z ⊆ used u ∧
      ∀ r, r ∉ used u → W.eng.cost W.c (u + {.split r z s}) = W.eng.cost W.c u) :
    W.Ready z s := by
  refine ⟨⟨_,h.split step⟩, fun phys r row fresh => le_antisymm ?_
    (W.eng.mono_split W.good _ _ _ fresh (fun x => fresh (phys x)))⟩
  rw [← add_zero (W.eng.cost _ W.tape), ← EReal.coe_zero]
  apply h.finish W.good
  · rw [Physical,used_single,Extra.vars]
    exact insert_subset row (phys.trans W.physical)
  · exact fun u ok hu => (step u hu).2 r (fun x => fresh (ok.keeps ⟨x,row⟩))

def Tap (W : World S v α) (z : Sig S L α) (p : Line S.Site) :=
  W.Can 0 (Lit z p)

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Tap -/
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

variable {p q : Line S.Site} {P : Tape S L α → Prop}

lemma Can.free (h : W.Can 0 P)
    (step : ∀ u, P u → ∀ᶠ n in atTop, Free W.c u n z (p n)) :
    W.Tap z p :=
  h.tap fun _ hu =>
    have g := step _ hu
    ⟨free_used g.exists.choose_spec, by simp [W.eng.free_tap W.good g]⟩

lemma tap_of (h : Lit z p W.tape) : W.Tap z p :=
  can_of fun _ ok => h.mono ok.seed

lemma tap_mem (h : Extra.tap z p ∈ W.tape) : W.Tap z p :=
  tap_of (lit_mem h)

lemma Tap.can (h : W.Tap z p) : W.Can 0 (Lit z p) := h

lemma Tap.weaken (h : W.Tap z p) (g : ∀ᶠ n in atTop, (q n).Fits (p n)) : W.Tap z q :=
  h.can.map fun _ hu => hu.weaken g

lemma Tap.both (h : W.Tap z p) (g : W.Tap w q) :
    W.Can 0 (fun u => Lit z p u ∧ Lit w q u) := by
  simpa using h.can.pair g.can (fun _ _ le hu => hu.mono le)

lemma tap_held {f : α → L}
    (h : ∀ᶠ n in atTop, W.c.Holds (p n).site f ∧ ∀ i, ‖f i‖ ≤ exp (-(p n).score)) :
    W.Tap (ofFun f) p :=
  (can_of fun _ _ => trivial).free fun _ _ => h.mono fun _ hn => Free.held hn.1 hn.2

lemma tap_scalar (W : World S v α) (r : L)
    (h : ∀ᶠ n in atTop, ‖r‖ ≤ exp (-(p n).score)) :
    W.Tap (algebraMap L _ r) p := by
  have : algebraMap L (Sig S L α) r = ofFun (fun _ => r) := by
    rw [IsScalarTower.algebraMap_apply L (α → L)]
    rfl
  rw [this]
  exact tap_held (h.mono fun _ hn => ⟨fun _ _ _ => rfl,fun _ => hn⟩)

lemma tap_zero (W : World S v α) (p) : W.Tap 0 p := by
  simpa using W.tap_scalar (p := p) 0 (Eventually.of_forall (by intro; rw [norm_zero]; positivity))

lemma Tap.sub (h : W.Tap z p) (g : W.Tap w p) : W.Tap (z - w) p :=
  (h.both g).free fun _ hu => (hu.1.and hu.2).mono fun _ hx => Free.sub hx.1 hx.2

lemma Tap.neg (h : W.Tap z p) : W.Tap (-z) p := by simpa using (W.tap_zero p).sub h

lemma Tap.add (h : W.Tap z p) (g : W.Tap w p) : W.Tap (z+w) p := by simpa using h.sub g.neg

lemma Tap.mul {x : ℕ → S.Site} {a b : ℕ → ℝ}
    (h : W.Tap z (fun n => ⟨x n,a n⟩)) (g : W.Tap w (fun n => ⟨x n,b n⟩)) :
    W.Tap (z*w) (fun n => ⟨x n,a n+b n⟩) :=
  (h.both g).free fun _ hu => (hu.1.and hu.2).mono fun _ hx => Free.mul hx.1 hx.2

end World

def rod {X : Type} (x : X) (a : ℝ) : Line X := fun _ => ⟨x,a⟩

namespace World

variable {x : S.Site} {a b : ℝ}

lemma Tap.lower (h : W.Tap z (rod x a)) (g : b ≤ a) : W.Tap z (rod x b) :=
  h.weaken (Eventually.of_forall fun _ => ⟨rfl,g⟩)

lemma Tap.mul_rod (h : W.Tap z (rod x a)) (g : W.Tap w (rod x b)) : W.Tap (z*w) (rod x (a+b)) :=
  Tap.mul (x := fun _ => x) (a := fun _ => a) (b := fun _ => b) h g

lemma Tap.root (h : W.Tap z (rod x b)) (k : ℕ) (hk : 0 < k)
    (g : W.Tap (z^k) (rod x (k*a))) : W.Tap z (rod x a) :=
  (h.both g).free fun _ hu => (hu.1.and hu.2).mono fun _ hx => Free.root k hk hx.1 hx.2

lemma Tap.bridge {x y : ℝ} {p b : ℕ → ℝ}
    (h : W.Tap z (rod (S.core x) a))
    (g : W.Tap z (fun n => ⟨S.core (p n),b n⟩))
    {d} (hd : ∀ᶠ n in atTop, ∃ t ∈ Ioo (0:ℝ) 1,
      y = (1-t)*x+t*p n ∧ d < (1-t)*a+t*b n) :
    W.Tap z (rod (S.core y) d) := by
  refine (h.both g).free fun _ hu => ?_
  filter_upwards [hu.1,hu.2,hd] with n hx hy ht
  obtain ⟨t,ht,rfl,hb⟩ := ht
  exact Free.bridge hx hy ht hb

variable {r : Row S L} {s : Shape S.Site}

lemma Exposes.lo (h : W.Exposes r z s) :
    W.Tap (z - variableAt r) (fun n => (s n).lo) :=
  Can.map h (fun _ hm => Eventually.of_forall fun _ => ⟨_,hm,.inr ⟨rfl,fits_refl _⟩⟩)

lemma Exposes.row (h : W.Exposes r z s) {p}
    (g : ∀ᶠ n in atTop, ∃ q ∈ (s n).B.pairs, (p n).Fits q) :
    W.Tap (variableAt r) p :=
  Can.map h (fun _ hm => g.mono fun _ hx => ⟨_,hm,.inl ⟨rfl,hx⟩⟩)

end World

variable {F : Frame S}

def plot (F : Frame S) (p : Line F.M) : Line S.Site :=
  fun n => (p n).map F.site

abbrev Lines (F : Frame S) := Finset (Line F.M)

def design (F : Frame S) (s : Shape F.M) : Shape S.Site :=
  fun n => (s n).map F.site

section Data

variable {X Y : Type}

lemma fits_map {p q : Pair X} (h : p.Fits q) (f : X → Y) :
    (p.map f).Fits (q.map f) := ⟨congrArg f h.1,h.2⟩

lemma pairs_map (A : Book X) (f : X → Y) :
    (A.map f).pairs = A.pairs.image (Pair.map f) := by simp [Book.pairs, Book.map]

def Under (p : Pair X) (s : Finset (Pair X)) : Prop :=
  ∃ q ∈ s, p.Fits q

def level (T : Finset (Line X)) (n : ℕ) := T.image (· n)

def Licensed (T : Finset (Line X)) (A : Book X) (n : ℕ) : Prop :=
  ∀ p ∈ A.pairs, Under p (level T n)

end Data

structure Recipe (F : Frame S) (T : Lines F) where
  A : ℕ → Book F.M
  s : Shape F.M
  good : ∀ᶠ n in atTop, SplitGood F (A n) (s n) ∧ Licensed T (A n) n
  bill : AtMost (fun n => splitBill F (A n) (s n)) 0

namespace World

def Tapped (W : World S v α) (F : Frame S) (z : Sig S L α) (T : Lines F) :=
  ∀ p ∈ T, W.Tap z (plot F p)

variable {T : Lines F}

lemma Tapped.insert (h : W.Tapped F z T) {p} (g : W.Tap z (plot F p)) :
    W.Tapped F z (insert p T) := by simpa [Tapped,g] using h

lemma Tapped.acquire (h : W.Tapped F z T) :
    W.Can 0 (fun t => ∀ᶠ n in atTop, ∀ p ∈ T, Has t n z (plot F p n)) := by
  induction T using Finset.induction_on with
  | empty => exact can_of fun _ _ => by simp
  | @insert p T _ ih =>
    have g := (h p (by simp)).can.pair (ih (fun q hq => h q (by simp [hq])))
      (fun _ _ le hx => hx.mono le)
    rw [add_zero] at g
    exact g.map fun _ hu => (hu.1.and hu.2).mono fun n hn => by simpa using hn

omit [Finite α] [Nonempty α] in
private lemma licensed_has {t : Tape S L α} {n} {A : Book F.M}
    (h : Licensed T A n) (g : ∀ p ∈ T, Has t n z (plot F p n)) :
    HasBook t n z (A.map F.site) := by
  intro q hq; rw [pairs_map] at hq
  obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨p,hp,fit⟩ := h q hq'
  obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hp
  exact has_weaken (g p hp') (fits_map fit F.site)

omit [Finite α] in
private lemma from_book {t : Tape S L α} {n A}
    (h : HasBook t n z A) : vars z ⊆ used t := by
  obtain ⟨p,hp⟩ := A.pairs_nonempty
  exact has_used (h p hp)

lemma Tapped.ready (h : W.Tapped F z T) (R : Recipe F T) :
    W.Ready z (design F R.s) := by
  refine h.acquire.ready fun u hu => ?_
  have step := (R.good.and hu).mono fun n hn =>
    And.intro hn.1.1 (licensed_has hn.1.2 hn.2)
  have sub := from_book step.exists.choose_spec.2
  exact ⟨sub, fun r hr => W.eng.split W.good r z hr (fun x => hr (sub x)) F R.A R.s step R.bill⟩

lemma Tapped.buy (h : W.Tapped F z T) (A : ℕ → Book F.M) (p : Line F.M)
    (g : ∀ᶠ n in atTop, TapGood F (A n) (p n) ∧ Licensed T (A n) n)
    {b} (hb : AtMost (fun n => tapBill F (A n) (p n)) b) :
    W.Can b (Lit z (plot F p)) := by
  refine h.acquire.tap fun u hu => ?_
  have step := (g.and hu).mono fun n hn => And.intro hn.1.1 (licensed_has hn.1.2 hn.2)
  exact ⟨from_book step.exists.choose_spec.2,W.eng.tap W.good F A p step b hb⟩

variable {r : Row S L} {s : Shape F.M} {p : Line F.M}

lemma Exposes.lo_line (h : W.Exposes r z (design F s))
    (g : ∀ᶠ n in atTop, (p n).Fits (s n).lo) :
    W.Tap (z - variableAt r) (plot F p) :=
  h.lo.weaken (g.mono fun _ hn => fits_map hn _)

lemma Exposes.row_line (h : W.Exposes r z (design F s))
    (g : ∀ᶠ n in atTop, Under (p n) (s n).B.pairs) :
    W.Tap (variableAt r) (plot F p) := by
  refine h.row ?_
  filter_upwards [g] with n hn
  obtain ⟨q,hq,fit⟩ := hn
  refine ⟨q.map F.site,?_,fits_map fit F.site⟩
  rw [design,Split.map]
  simpa [pairs_map] using Finset.mem_image_of_mem (Pair.map F.site) hq

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Evaluation -/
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

variable (W)

def yard (x : ℝ) : Yard L (Sig S L α) where
  High z a := W.Tap z (rod (S.core x) a)
  scalar r _ h := W.tap_scalar r (Eventually.of_forall fun _ => h)
  weaken h g := h.lower g
  sub h g := h.sub g
  mul h g := h.mul_rod g
  root n hn h g := h.root n hn g

def Eval (x : ℝ) (z : Sig S L α) : Prop :=
  ∃ a, W.Tap z (rod (S.core x) a)

def A (x : ℝ) : Type := SeparationQuotient (W.yard x).Part

instance (x) : NormedCommRing (W.A x) := by unfold A; infer_instance

instance (x) : NormedAlgebra L (W.A x) :=
  SeparationQuotient.instNormedAlgebra (E := (W.yard x).Part) L

open SeparationQuotient

def point (x) : (W.yard x).Part →ₐ[L] W.A x where
  toFun := SeparationQuotient.mk
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl
  commutes' _ := rfl

lemma point_on (x) : Function.Surjective (W.point x) := surjective_mk

lemma norm_point (x q) : ‖W.point x q‖ = ‖q‖ := norm_mk q

lemma norm_unit (x) : ‖(1 : W.A x)‖ ≤ 1 := by
  rw [← map_one (W.point x), W.norm_point]
  exact (W.yard x).unit

lemma ultra (x) (a b : W.A x) : ‖a+b‖ ≤ max ‖a‖ ‖b‖ := by
  obtain ⟨a,rfl⟩ := W.point_on _ a
  obtain ⟨b,rfl⟩ := W.point_on _ b
  rw [← map_add,norm_point,norm_point,norm_point]
  exact (W.yard x).ultra a b

lemma power (x) (a : W.A x) (n : ℕ) (hn : 0 < n) : ‖a^n‖ = ‖a‖^n := by
  obtain ⟨a,rfl⟩ := W.point_on _ a
  rw [← map_pow,norm_point,norm_point]
  exact (W.yard x).power a n hn

instance (x) : IsUltrametricDist (W.A x) := ⟨by
  intro a b c
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  simpa using W.ultra x (a-b) (b-c)⟩

def val (x) (z : Sig S L α) : W.A x :=
  if h : W.Eval x z then W.point x ⟨z,h⟩ else 0

variable {W} {x a : ℝ}

lemma Eval.val (h : W.Eval x z) : W.val x z = W.point x ⟨z,h⟩ := dite_eq_left h

lemma Tap.eval (h : W.Tap z (rod (S.core x) a)) : W.Eval x z := ⟨a,h⟩

lemma Tap.norm_le (h : W.Tap z (rod (S.core x) a)) : ‖W.val x z‖ ≤ exp (-a) := by
  erw [h.eval.val,norm_point]; exact (W.yard x).norm_le h

lemma Eval.tap (h : W.Eval x z) (g : ‖W.val x z‖ < exp (-a)) :
    W.Tap z (rod (S.core x) a) := by
  erw [h.val,norm_point] at g
  exact (W.yard x).of_lt g

variable (W)

lemma exists_eval (x) (a : W.A x) : ∃ z, W.Eval x z ∧ W.val x z = a := by
  obtain ⟨⟨z,hz⟩,rfl⟩ := W.point_on _ a
  exact ⟨z,hz,dite_eq_left hz⟩

lemma eval_zero (x) : W.Eval x 0 := ⟨0,W.tap_zero _⟩

lemma val_zero (x) : W.val x 0 = 0 := by
  rw [(W.eval_zero x).val]; exact map_zero (W.point x)

lemma eval_scalar (x) (r : L) : W.Eval x (algebraMap L _ r) :=
  (W.yard x).bounded.algebraMap_mem _

lemma val_scalar (x) (r : L) : W.val x (algebraMap L _ r) = algebraMap L _ r := by
  rw [(W.eval_scalar x r).val]; exact (W.point x).commutes r

lemma eval_one (x) : W.Eval x 1 := by simpa using W.eval_scalar x 1

lemma val_one (x) : W.val x 1 = 1 := by simpa using W.val_scalar x 1

variable {W}

lemma Eval.add (hz : W.Eval x z) (hw : W.Eval x w) : W.Eval x (z + w) :=
  (W.yard x).bounded.add_mem hz hw

lemma Eval.val_add (hz : W.Eval x z) (hw : W.Eval x w) :
    W.val x (z + w) = W.val x z + W.val x w := by
  erw [(hz.add hw).val, hz.val, hw.val, ← map_add]; rfl

lemma Eval.sub (hz : W.Eval x z) (hw : W.Eval x w) : W.Eval x (z - w) :=
  (W.yard x).bounded.sub_mem hz hw

lemma Eval.val_sub (hz : W.Eval x z) (hw : W.Eval x w) :
    W.val x (z - w) = W.val x z - W.val x w := by
  erw [(hz.sub hw).val, hz.val, hw.val, ← map_sub]; rfl

lemma Eval.mul (hz : W.Eval x z) (hw : W.Eval x w) : W.Eval x (z * w) :=
  (W.yard x).bounded.mul_mem hz hw

lemma Eval.val_mul (hz : W.Eval x z) (hw : W.Eval x w) :
    W.val x (z * w) = W.val x z * W.val x w := by
  erw [(hz.mul hw).val, hz.val, hw.val, ← map_mul]; rfl

lemma Eval.neg (hz : W.Eval x z) : W.Eval x (-z) :=
  (W.yard x).bounded.neg_mem hz

lemma Eval.val_neg (hz : W.Eval x z) : W.val x (-z) = -W.val x z := by
  erw [hz.neg.val, hz.val, ← map_neg]; rfl

lemma Eval.smul (hz : W.Eval x z) (r : L) : W.Eval x (r • z) :=
  (W.yard x).bounded.smul_mem hz r

lemma Eval.val_smul (hz : W.Eval x z) (r : L) : W.val x (r • z) = r • W.val x z := by
  erw [(hz.smul r).val,hz.val,← map_smul]; rfl

lemma Eval.zero_iff (hz : W.Eval x z) :
    W.val x z = 0 ↔ ∀ h, W.Tap z (rod (S.core x) h) :=
  ⟨fun he _ => hz.tap (by rw [he,norm_zero]; positivity), fun g =>
    norm_le_zero_iff.mp (exp_test le_rfl fun a _ => (g a).norm_le)⟩

lemma Eval.bridge {y t : ℝ} (hx : W.Eval x z) (hy : W.Eval y z) (ht : t ∈ Ioo x y) :
    W.Eval t z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  let r := (t-x)/(y-x)
  rcases ht with ⟨h1,h2⟩
  exact ⟨(1-r)*a+r*b-1, ha.bridge (p := fun _ => y) (b := fun _ => b) hb
    (Eventually.of_forall fun _ => ⟨r,⟨by exact div_pos (sub_pos.mpr h1) (sub_pos.mpr (h1.trans h2)),by exact (div_lt_one (sub_pos.mpr (h1.trans h2))).mpr (by linarith)⟩,by have h := sub_pos.mpr (h1.trans h2); unfold r; field_simp; ring,by linarith⟩)⟩

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Fence -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

structure Fence (F : Frame S) where
  u : F.M
  b : ℝ
  ne : u ≠ 0

variable {F : Frame S}

namespace Fence

def flip (f : Fence F) : Fence F := ⟨-f.u, -f.b, neg_ne_zero.mpr f.ne⟩

@[simp] lemma flip_flip (f : Fence F) : f.flip.flip = f := by simp [flip]

def side (f : Fence F) := half f.u f.b

lemma zero_mem (f : Fence F) : 0 ∈ f.side ↔ 0 < f.b := by simp [side]

end Fence

def east (F : Frame S) (r : ℝ) : Fence F := ⟨F.H, r, F.H_ne_zero⟩
abbrev west (F : Frame S) (r : ℝ) := (east F r).flip

lemma east_side (r) (k : F.M) : k ∈ (east F r).side ↔ k.fst < r := by
  simp only [east,Fence.side,mem_half, Frame.inner_H]
lemma west_side (r) (k : F.M) : k ∈ (west F r).side ↔ r < k.fst := by
  simp only [west,east,Fence.side,Fence.flip,mem_half,inner_neg_left, Frame.inner_H, neg_lt_neg_iff]

abbrev Gates (F : Frame S) := Finset (Fence F)

def region (s : Gates F) : Set F.M := {k | ∀ f ∈ s, k ∈ f.side}

@[simp] lemma region_empty : region (∅ : Gates F) = univ := by simp [region]

@[simp] lemma region_insert (s : Gates F) (f) :
    region (insert f s) = region s ∩ f.side := by ext; simp [region,and_comm]

@[simp] lemma region_singleton (f : Fence F) : region {f} = f.side := by simp [region]

def Away (s : Gates F) := ∃ f ∈ s, f.b < 0

lemma Away.insert {s : Gates F} (h : Away s) (f) : Away (insert f s) :=
  let ⟨g,hg,h⟩ := h
  ⟨g, Finset.mem_insert_of_mem hg,h⟩

inductive Path : Set F.M → Gates F → Prop
| start : Path univ ∅
| cut {U s} (h : Path U s) (f : Fence F) (ok : IsCut U f.u f.b) :
    Path (U ∩ f.side) (insert f s)

namespace Path

variable {U : Set F.M} {s : Gates F}

lemma cell (h : Path U s) : IsCell U := by
  cases h with
  | start => exact .univ
  | cut _ _ ok => exact ok.left

lemma eq (h : Path U s) : region s = U := by induction h <;> simp [*]

lemma dichotomy (h : Path U s) : 0 ∈ U ∨ Away s := by
  induction h with
  | start => exact .inl trivial
  | cut _ f ok ih =>
    rcases ih with h|h
    · rcases (ok.allowed h).lt_or_gt with hb|hb
      · exact .inr ⟨f,by simp,hb⟩
      · exact .inl ⟨h,f.zero_mem.mpr hb⟩
    · exact .inr (h.insert _)

lemma single (f : Fence F) (hb : f.b ≠ 0) : Path f.side {f} := by
  simpa using start.cut f ⟨.univ, f.ne, fun _ => hb⟩

lemma append (h : Path U s) (f : Fence F) (hf : U ⊆ f.side) :
    Path U (insert f s) := by
  simpa only [inter_eq_left.mpr hf] using h.cut f
    ⟨h.cell, f.ne, fun h0 => (f.zero_mem.mp (hf h0)).ne'⟩

end Path

lemma fence_disjoint (f : Fence F) : Disjoint f.side f.flip.side := by
  rw [disjoint_left]
  simp only [Fence.side,Fence.flip,mem_half,inner_neg_left,neg_lt_neg_iff]
  exact fun _ h g => h.not_gt g

lemma path {U : Set F.M} (h : IsCell U) : ∃ s, Path U s := by
  induction h with
  | univ => exact ⟨_,.start⟩
  | empty =>
    let f := east F 1
    have g := Path.single f one_ne_zero
    have p := g.cut f.flip ⟨g.cell, f.flip.ne, fun _ => neg_ne_zero.mpr one_ne_zero⟩
    rw [(fence_disjoint f).inter_eq] at p
    exact ⟨_,p⟩
  | cut h u b hu hb ih =>
    obtain ⟨s,p⟩ := ih
    exact ⟨_,p.cut ⟨u,b,hu⟩ ⟨h,hu,hb⟩⟩

lemma core_xy (F : Frame S) (x : ℝ) :
    x • F.H = Scene.xy x 0 := by simp [Frame.H, Scene.up, Scene.xy, ← WithLp.toLp_smul]

lemma site_core (F : Frame S) (x : ℝ) : F.site (x • F.H) = S.core x := by
  rw [core_xy]; exact F.apt.site_xy_zero _

def axis (F : Frame S) (x a : ℝ) : Line F.M := rod (x • F.H) a

lemma plot_rod (F : Frame S) (v a) : plot F (rod v a) = rod (F.site v) a := rfl
lemma plot_axis (F : Frame S) (x a) : plot F (axis F x a) = rod (S.core x) a := by
  rw [axis,plot_rod,site_core]

namespace Fence

def loc (f : Fence F) (x : ℝ) (n : ℕ) := (n:ℝ) • f.u + x • F.H

def line (f : Fence F) (x a : ℝ) : Line F.M :=
  fun n => ⟨f.loc x n, a-n*f.b⟩

lemma line_profile (f : Fence F) (x a n k) :
    (f.line x a n).profile k = a+x*k.fst+n*(⟪f.u,k⟫ - f.b) := by
  simp only [line,Pair.profile,loc,inner_add_left, real_inner_smul_left, Frame.inner_H]
  ring

lemma loc_site (f : Fence F) (x n) :
    F.site (f.loc x n) = Scene.shift x ((n:ℝ) • F.site f.u) :=
  (F.apt.site_shift ..).trans (by rw [F.apt.site_smul (Nat.cast_nonneg _)])

end Fence

lemma east_loc (F : Frame S) (r x n) :
    (east F r).loc x n = ((n:ℝ)+x) • F.H := (add_smul ..).symm
lemma west_loc (F : Frame S) (r x n) :
    (west F r).loc x n = (-(n:ℝ)+x) • F.H := by
  simp [Fence.loc,west,Fence.flip,east,add_smul]

namespace World

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
    {z w : Sig S L α} {x : ℝ} {s : Gates F} {f : Fence F}

def Steep (W : World S v α) (z : Sig S L α) (x : ℝ) (f : Fence F) :=
  ∃ a, W.Tap z (plot F (f.line x a))

def Keeps (W : World S v α) (z : Sig S L α) (x : ℝ) (s : Gates F) :=
  ∀ f ∈ s, W.Steep z x f

def Guard (W : World S v α) (z : Sig S L α) (s : Gates F) :=
  ∀ f ∈ s, ∃ x, W.Steep z x f

lemma Keeps.guard (h : W.Keeps z x s) : W.Guard z s :=
  fun _ hf => ⟨x,h _ hf⟩

lemma keeps_empty (W : World S v α) (z x) : W.Keeps z x (∅ : Gates F) := by simp [Keeps]

lemma keeps_insert : W.Keeps z x (insert f s) ↔ W.Steep z x f ∧ W.Keeps z x s := by simp [Keeps]

lemma keeps_singleton : W.Keeps z x {f} ↔ W.Steep z x f := by simp [Keeps]

lemma Keeps.insert (h : W.Keeps z x s) (hf : W.Steep z x f) : W.Keeps z x (insert f s) :=
  keeps_insert.mpr ⟨hf,h⟩

lemma Guard.insert (h : W.Guard z s) (hf : W.Steep z x f) : W.Guard z (insert f s) := by
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl|hg
  · exact ⟨x,hf⟩
  · exact h g hg

lemma Keeps.capture (h : W.Keeps z x s) :
    ∃ T : Lines F, W.Tapped F z T ∧ ∀ ⦃w⦄, W.Tapped F w T → W.Keeps w x s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Tapped], fun _ _ => keeps_empty _ _ _⟩
  | @insert f s _ ih =>
    obtain ⟨⟨a,ha⟩,g⟩ := keeps_insert.mp h
    obtain ⟨T,hT,q⟩ := ih g
    exact ⟨_,hT.insert ha,fun _ hw =>
      (q (fun _ hp => hw _ (Finset.mem_insert_of_mem hp))).insert ⟨a,hw _ (by simp)⟩⟩

lemma Tap.steep_lower {a b} (h : W.Tap z (plot F (f.line x a))) (g : b ≤ a) :
    W.Tap z (plot F (f.line x b)) :=
  h.weaken (Eventually.of_forall fun _ => ⟨rfl, sub_le_sub g le_rfl⟩)

lemma Steep.sub (h : W.Steep z x f) (g : W.Steep w x f) :
    W.Steep (z-w) x f :=
  let ⟨a,ha⟩ := h
  let ⟨b,hb⟩ := g
  ⟨min a b,(ha.steep_lower (min_le_left ..)).sub (hb.steep_lower (min_le_right ..))⟩

lemma Steep.neg (h : W.Steep z x f) : W.Steep (-z) x f :=
  let ⟨a,ha⟩ := h
  ⟨a,ha.neg⟩

lemma Steep.add (h : W.Steep z x f) (g : W.Steep w x f) : W.Steep (z+w) x f := by
  simpa using h.sub g.neg

lemma Keeps.add (h : W.Keeps z x s) (g : W.Keeps w x s) : W.Keeps (z+w) x s :=
  fun _ hf => (h _ hf).add (g _ hf)

lemma Keeps.sub (h : W.Keeps z x s) (g : W.Keeps w x s) : W.Keeps (z-w) x s :=
  fun _ hf => (h _ hf).sub (g _ hf)

lemma keeps_zero (W : World S v α) (x) (s : Gates F) : W.Keeps 0 x s :=
  fun _ _ => ⟨0,W.tap_zero _⟩

abbrev fence (f : Fence F) (b : ℝ) : Fence F := ⟨f.u,b,f.ne⟩

lemma steep_scalar (W : World S v α) (x) (r : L) {f : Fence F} (hb : 0 ≤ f.b) :
    W.Steep (algebraMap L _ r) x f := by
  obtain ⟨a,ha⟩ := exp_bound ‖r‖
  exact ⟨a,W.tap_scalar r (Eventually.of_forall fun n => ha.trans (Real.exp_le_exp.mpr (by
    change -a ≤ -(a-n*f.b)
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hb])))⟩

lemma steep_mul {a b} (h : W.Steep z x (fence f a)) (g : W.Steep w x (fence f b))
    (le : a + b ≤ f.b) : W.Steep (z*w) x f := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  refine ⟨c+d, (Tap.mul (x := fun n => F.site (f.loc x n))
    (a := fun n => c-n*a) (b := fun n => d-n*b) hc hd).weaken ?_⟩
  exact Eventually.of_forall fun n => ⟨rfl,by change c+d-n*f.b ≤ c-n*a+(d-n*b); linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) n)]⟩

lemma Steep.smul (h : W.Steep z x f) (r : L) : W.Steep (r • z) x f := by
  rw [Algebra.smul_def]
  exact steep_mul (a := 0) (b := f.b) (W.steep_scalar x r le_rfl) h (by simp)

lemma Keeps.smul (h : W.Keeps z x s) (r : L) : W.Keeps (r • z) x s :=
  fun _ hf => (h _ hf).smul r

def Contact (W : World S v α) (z : Sig S L α) (x : ℝ) (f : Fence F) :=
  ∃ a : ℕ → ℝ, W.Tap z (plot F (fun n => ⟨f.loc x n,a n⟩))

lemma Steep.contact (h : W.Steep z x f) : W.Contact z x f :=
  let ⟨a,ha⟩ := h
  ⟨fun n => a-n*f.b,ha⟩

lemma Contact.sub (h : W.Contact z x f) (g : W.Contact w x f) : W.Contact (z-w) x f :=
  let ⟨a,ha⟩ := h
  let ⟨b,hb⟩ := g
  ⟨fun n => min (a n) (b n),
    Tap.sub (ha.weaken (Eventually.of_forall fun _ => ⟨rfl,min_le_left ..⟩))
      (hb.weaken (Eventually.of_forall fun _ => ⟨rfl,min_le_right ..⟩))⟩

variable {r : ℝ}

lemma Steep.right (h : W.Steep z x (east F r)) (hx : W.Eval x z)
    {y} (hy : x < y) : W.Eval y z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := h
  have hb' : W.Tap z (fun n => ⟨S.core (n+x), b-n*r⟩) :=
    hb.weaken (Eventually.of_forall fun n =>
      ⟨by change _ = F.site ((east F r).loc x n); rw [east_loc,site_core], le_rfl⟩)
  refine ⟨min a b - (y-x)*r-1, ha.bridge hb' ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (y-x))] with n hn
  let t := (y-x)/n
  have ht : 0 < t := by exact div_pos (sub_pos.mpr hy) ((sub_pos.mpr hy).trans hn)
  have hg : t < 1 := by exact (div_lt_one ((sub_pos.mpr hy).trans hn)).mpr hn
  have he : t*n = y-x := by exact div_mul_cancel₀ _ ((sub_pos.mpr hy).trans hn).ne'
  exact ⟨t,⟨ht,hg⟩, by linarith only [he], by linarith only [congrArg (fun z : ℝ => z*r) he, mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr hg.le), mul_le_mul_of_nonneg_left (min_le_right a b) ht.le]⟩

lemma Steep.left (h : W.Steep z x (west F r)) (hx : W.Eval x z)
    {y} (hy : y < x) : W.Eval y z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := h
  have hb' : W.Tap z (fun n => ⟨S.core (-(n:ℝ)+x), b-n*(-r)⟩) :=
    hb.weaken (Eventually.of_forall fun n =>
      ⟨by change _ = F.site ((west F r).loc x n); rw [west_loc,site_core], le_rfl⟩)
  refine ⟨min a b - (x-y)*(-r)-1, ha.bridge hb' ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (x-y))] with n hn
  let t := (x-y)/n
  have ht : 0 < t := by exact div_pos (sub_pos.mpr hy) ((sub_pos.mpr hy).trans hn)
  have hg : t < 1 := by exact (div_lt_one ((sub_pos.mpr hy).trans hn)).mpr hn
  have he : t*n = x-y := by exact div_mul_cancel₀ _ ((sub_pos.mpr hy).trans hn).ne'
  exact ⟨t,⟨ht,hg⟩, by linarith only [he], by linarith only [congrArg (fun z : ℝ => z*r) he, mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr hg.le), mul_le_mul_of_nonneg_left (min_le_right a b) ht.le]⟩

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Round -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

section Basic
variable {X : Type}

def bump (d : ℝ) (p : Pair X) : Pair X := ⟨p.site,p.score+d⟩

lemma bump_zero (p : Pair X) : bump 0 p = p := by simp [bump]

variable {A : Book X} {t : Finset (Pair X)} {p q : Pair X} {a b : ℝ}

lemma Under.weaken (h : Under p t) (g : q.Fits p) : Under q t :=
  let ⟨r,hr,f⟩ := h
  ⟨r,hr,fits_trans g f⟩

lemma Under.site (h : Under p A.pairs) : p.site ∈ A.sites :=
  let ⟨r,hr,f⟩ := h
  ⟨r,hr,f.1.symm⟩

lemma score_le (h : p ∈ A.pairs) : p.score ≤ A.row.score := by
  rw [Book.pairs] at h
  rcases Finset.mem_insert.mp h with rfl|h
  · exact le_rfl
  · exact (A.strict p h).le

lemma Under.score_le (h : Under p A.pairs) : p.score ≤ A.row.score :=
  let ⟨_,hr,f⟩ := h
  f.2.trans (Virtual.score_le hr)

structure Round (t : Finset (Pair X)) (a b : ℝ) (A : Book X) : Prop where
  low {p : Pair X} : p ∈ t → Under (bump a p) A.pairs
  high {p : Pair X} : p ∈ A.pairs → ∃ q ∈ t, p.Fits (bump b q)

lemma round_book (hne : t.Nonempty) (hab : a < b) : ∃ A, Round t a b A := by
  obtain ⟨p,hp,h⟩ := t.exists_max_image Pair.score hne
  let A : Book X := {
    row := bump b p
    other := t.image (bump a)
    strict := by
      intro q hq
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
      exact add_lt_add_of_le_of_lt (h r hr) hab
  }
  refine ⟨A,?_,?_⟩
  · exact fun hq => ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq),fits_refl _⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hm
    · exact ⟨p,hp,fits_refl _⟩
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hm
      exact ⟨r,hr,rfl,add_le_add le_rfl hab.le⟩

def spots (t : Finset (Pair X)) := Pair.site '' (↑t : Set (Pair X))

lemma Round.sites (h : Round t a b A) : A.sites = spots t := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨q,hq,f⟩ := h.high hp
    exact ⟨q,hq,f.1.symm⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (h.low hp).site

lemma Round.under (h : Round t a 0 A) (hp : p ∈ A.pairs) : Under p t := by
  simpa only [Under,bump_zero] using h.high hp

lemma Round.over (h : Round t a b A) (ha : 0 ≤ a) (hp : p ∈ t) : Under p A.pairs :=
  (h.low hp).weaken ⟨rfl,le_add_of_nonneg_right ha⟩

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]

lemma bump_profile (a) (p : Pair X) (k) : (bump a p).profile k = p.profile k + a := by
  simp only [bump,Pair.profile]; ring

lemma fits_profile (f : p.Fits q) (k) : p.profile k ≤ q.profile k := by
  rw [Pair.profile,Pair.profile,f.1]; exact add_le_add f.2 le_rfl

lemma Under.profile_le (h : Under p A.pairs) (k) : p.profile k ≤ A.profile k :=
  let ⟨_,hq,f⟩ := h
  (fits_profile f k).trans (Finset.le_sup' (fun r => r.profile k) hq)

lemma Round.below (h : Round t a b A) (hp : p ∈ t) (k) :
    p.profile k + a ≤ A.profile k := by
  rw [← bump_profile]
  exact (h.low hp).profile_le k

lemma Round.above (h : Round t a b A) (k) :
    ∃ p ∈ t, A.profile k ≤ p.profile k + b := by
  rw [Book.profile]
  obtain ⟨q,hq,eq⟩ := A.pairs.exists_mem_eq_sup' A.pairs_nonempty (fun r => r.profile k)
  obtain ⟨p,hp,f⟩ := h.high hq
  exact ⟨p,hp,by rw [eq,← bump_profile]; exact fits_profile f k⟩

lemma pair_cont (p : Pair X) : Continuous p.profile := by
  unfold Pair.profile; fun_prop

lemma book_cont (A : Book X) : Continuous A.profile := by
  unfold Book.profile Pair.profile; fun_prop

end Basic

lemma axis_profile (F : Frame S) (x a n k) :
    (axis F x a n).profile k = a+x*k.fst := by
  simp only [axis,rod,Pair.profile,real_inner_smul_left,Frame.inner_H]

lemma to_level {X : Type} {T : Finset (Line X)} {p} (hp : p ∈ T) (n) : p n ∈ level T n :=
  Finset.mem_image_of_mem _ hp

end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.SplitPoint -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip MeasureTheory Momentum

variable {F : Frame S}

def gapMass (c m : Pair F.M) : ℝ := ‖m.site-c.site‖/(c.score-1-m.score)

structure Craft (F : Frame S) (c m : Pair F.M) (t v : Finset (Pair F.M)) : Prop where
  low : m.score < c.score - 1
  center : c ∈ t
  subset : t ⊆ v
  new {p} (hp : p ∈ v) (hn : p ∉ t) (k) :
    min (p.profile k) (m.profile k) ≤ c.profile k
  sites (A : Book F.M) (s : Split F.M)
    (h : A.sites = spots t) (g : s.B.sites = spots v) (l : s.lo = m) :
    SplitSites F A s

namespace Craft

variable {c m : Pair F.M} {t v : Finset (Pair F.M)}
  (C : Craft F c m t v)
  {d ε : ℝ} {A B : Book F.M}

include C

lemma gapMass_nonneg : 0 ≤ gapMass c m := by
  unfold gapMass; exact div_nonneg (norm_nonneg _) (sub_nonneg.mpr C.low.le)

lemma diff_bound (hd : 0 ≤ d) (he : 0 < ε)
    (hA : Round t (-ε) 0 A) (hB : Round v d (d+ε) B) (k) :
    min (B.profile k) (m.profile k) - A.profile k ≤ d+2*ε := by
  obtain ⟨p,hp,E⟩ := hB.above k
  by_cases hn : p ∈ t
  · linarith only [E,hA.below hn k,min_le_left (B.profile k) (m.profile k)]
  · have h := C.new hp hn k
    have l := hA.below C.center k
    rcases le_total (p.profile k) (m.profile k) with h'|h'
    · rw [min_eq_left h'] at h
      linarith only [h,l,E,min_le_left (B.profile k) (m.profile k)]
    · rw [min_eq_right h'] at h
      linarith only [h,l,hd,he,min_le_right (B.profile k) (m.profile k)]

lemma price_bound (hd : 0 ≤ d) (he : 0 < ε) (he1 : ε ≤ 1)
    (hA : Round t (-ε) 0 A) (hB : Round v d (d+ε) B) :
    ∫ k, max 0 (min (B.profile k) (m.profile k) - A.profile k) ∂Λ F.M ≤
      (d+2*ε)*gapMass c m := by
  let U := {k | c.score-1-m.score < ⟪m.site-c.site,k⟫}
  have meas : MeasurableSet U := measurableSet_halfspace _ _
  have mass : Λ F.M U = ENNReal.ofReal (gapMass c m) :=
    Λ_halfspace _ (sub_pos.mpr C.low)
  have real : (Λ F.M).real U = gapMass c m := by
    rw [Measure.real,mass,ENNReal.toReal_ofReal C.gapMass_nonneg]
  calc
    _ ≤ ∫ k, U.indicator (fun _ => d+2*ε) k ∂Λ F.M := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_left ..)
        ((integrable_indicator_iff meas).mpr (integrableOn_const (by simp [mass])))
        (Eventually.of_forall fun k => ?_)
      by_cases hk : k ∈ U
      · rw [indicator_of_mem hk]
        exact max_le (by positivity) (C.diff_bound hd he hA hB k)
      · rw [indicator_of_notMem hk]
        have g := hA.below C.center k
        simp only [Pair.profile] at g ⊢
        simp only [U, mem_ofPred_eq, inner_sub_left, not_lt] at hk
        apply max_le le_rfl
        exact sub_nonpos.mpr ((min_le_right _ _).trans (by linarith only [g,hk,he1]))
    _ = _ := by rw [integral_indicator meas,setIntegral_const,real,smul_eq_mul,mul_comm]

lemma make (hd : 0 ≤ d) {b} (hb : d*gapMass c m < b) :
    ∃ (A : Book F.M) (s : Split F.M),
      (SplitGood F A s ∧ splitBill F A s ≤ b) ∧
      (∀ p ∈ A.pairs, Under p t) ∧
      (∀ p ∈ v, Under (bump d p) s.B.pairs) ∧
      s.lo = m := by
  obtain ⟨ε,he,he1,budget⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 ∧ (d+2*ε)*gapMass c m ≤ b := by
    have f : Continuous fun ε => (d+2*ε)*gapMass c m := by fun_prop
    have : ∀ᶠ ε in 𝓝[>] (0:ℝ), (d+2*ε)*gapMass c m < b :=
      (f.continuousWithinAt).eventually (gt_mem_nhds (by simpa using hb))

    obtain ⟨ε,hε,h⟩ := ((eventually_mem_set.mpr
      (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).and this).exists
    exact ⟨ε,hε.1,hε.2,h.le⟩
  obtain ⟨A,hA⟩ := round_book ⟨_,C.center⟩ (neg_neg_of_pos he)
  obtain ⟨B,hB⟩ := round_book ⟨_,C.subset C.center⟩ (lt_add_of_pos_right d he)
  have low : m.score < A.row.score := C.low.trans_le
    ((show c.score - 1 ≤ c.score + -ε by linarith only [he1]).trans (hA.low C.center).score_le)
  let s : Split F.M := ⟨B,m,C.low.trans_le
    ((show c.score-1 ≤ c.score by linarith).trans (hB.over hd (C.subset C.center)).score_le)⟩
  refine ⟨A,s,⟨?_,(C.price_bound hd he he1 hA hB).trans budget⟩,
    fun _ => hA.under,fun _ => hB.low,rfl⟩
  refine ⟨?_,low,C.sites A s hA.sites hB.sites rfl,_, C.diff_bound hd he hA hB⟩
  intro p hp
  obtain ⟨q,hq,f⟩ := hA.under hp
  exact (hB.over hd (C.subset hq)).weaken f

end Craft

def slack (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

lemma slack_pos (n) : 0 < slack n := by unfold slack; positivity

lemma slack_small {ε} (h : 0 < ε) : ∀ᶠ n in atTop, slack n ≤ ε :=
  tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds h)

variable {T V : Lines F} {d : ℕ → ℝ} {c m : Line F.M}

structure Promise (V : Lines F) (d : ℕ → ℝ) (m : Line F.M) (R : Recipe F T) : Prop where
  lo : ∀ᶠ n in atTop, (m n).Fits (R.s n).lo
  row (p) (hp : p ∈ V) : ∀ᶠ n in atTop, Under (bump (d n) (p n)) (R.s n).B.pairs

lemma eventual_choice {X : Type*} {P : ℕ → X → Prop}
    (h : ∀ᶠ n in atTop, ∃ x, P n x) : ∃ a : ℕ → X, ∀ᶠ n in atTop, P n (a n) := by
  obtain ⟨_,x,-⟩ := h.exists
  exact ⟨fun n => if g : ∃ x, P n x then g.choose else x, h.mono fun _ hn => by
    beta_reduce; rw [dite_eq_left hn]; exact hn.choose_spec⟩

lemma promising
    (h : ∀ᶠ n in atTop, Craft F (c n) (m n) (level T n) (level V n) ∧
      0 ≤ d n ∧ d n * gapMass (c n) (m n) < slack n) :
    ∃ R : Recipe F T, Promise V d m R := by
  have ex := h.mono fun _ hn => hn.1.make hn.2.1 hn.2.2
  obtain ⟨A,hA⟩ := eventual_choice ex
  obtain ⟨s,hs⟩ := eventual_choice hA
  let R : Recipe F T := {
    A := A
    s := s
    good := hs.mono fun _ hn => ⟨hn.1.1,hn.2.1⟩
    bill := fun _ he => (hs.and (slack_small he)).mono fun _ hn =>
      hn.1.1.2.trans (by simpa using hn.2)
  }
  exact ⟨R, hs.mono (fun n hn => by
    change (m n).Fits (s n).lo
    rw [hn.2.2.2]; exact fits_refl _),
    fun _ hp => hs.mono fun _ hn => hn.2.2.1 _ (to_level hp _)⟩

lemma gap_small (p : Pair F.M) (x : F.M) (d ε : ℝ) (he : 0 < ε) :
    ∃ a < p.score-1, d * gapMass p ⟨x,a⟩ < ε := by
  obtain ⟨b,hb⟩ := exists_gt (max 0 (d * ‖x-p.site‖/ε))
  refine ⟨p.score - 1 - b, by exact sub_lt_self _ (lt_of_le_of_lt (le_max_left _ _) hb),?_⟩
  change d * (‖x-p.site‖/(p.score-1-(p.score-1-b))) < ε
  rw [sub_sub_cancel,← mul_div_assoc]
  have b0 := (max_lt_iff.mp hb).1
  have b1 := (div_lt_iff₀ he).mp (max_lt_iff.mp hb).2
  exact (div_lt_iff₀ b0).mpr (by linarith only [b1])

lemma promise_error (hc : c ∈ T) (u : ℕ → F.M) :
    ∃ (a : ℕ → ℝ) (R : Recipe F T),
      Promise T (fun n => n) (fun n => ⟨u n,a n⟩) R := by
  choose a ha hb using fun n => gap_small (c n) (u n) n _ (slack_pos n)
  refine ⟨a,promising (c := c) (Eventually.of_forall fun n => ?_)⟩
  refine ⟨⟨ha n,to_level hc _,le_rfl,fun h g => (g h).elim,?_⟩,Nat.cast_nonneg _,hb n⟩
  exact fun _ _ h g _ => .inr (.inl (g.trans h.symm))

variable {x h : ℝ} {f : Fence F}

def Allowed (T : Lines F) (x h : ℝ) (f : Fence F) :=
  (∃ a : ℕ → ℝ, (fun n => (⟨f.loc x n, a n⟩ : Pair F.M)) ∈ T) ∨
    (T = {axis F x h} ∧ ∃ r, f = east F r)

lemma spots_level_insert (T : Lines F) (p : Line F.M) (n) :
    spots (level (insert p T) n) = insert (p n).site (spots (level T n)) := by
  simp [level,spots,Set.image_insert_eq]

lemma exact_craft (hc : axis F x h ∈ T) (hf : 0 ≤ f.b) (ok : Allowed T x h f)
    (n) (hn : 0 < n) :
    Craft F (axis F x h n) (f.line x (h-2) n) (level T n)
      (level (insert (f.flip.line x (h-2)) T) n) := by
  refine ⟨?_,to_level hc _,?_,?_,?_⟩
  · change h - 2 - n*f.b < h-1
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hf]
  · simp [level]
  · intro p hp hnot k
    rw [level,Finset.image_insert] at hp
    rcases Finset.mem_insert.mp hp with rfl|h'
    · rw [Fence.line_profile,Fence.line_profile,axis_profile]
      simp only [Fence.flip,inner_neg_left]
      apply min_le_iff.mpr; by_cases h : 0 ≤ (n:ℝ)*(⟪f.u,k⟫ - f.b); · left; linarith
      · right; linarith
    · exact (hnot h').elim

  · intro A s hA hB hm
    rcases ok with ⟨a,ha⟩ | ⟨rfl,r,rfl⟩
    · left
      rw [hA,hm]
      exact ⟨_,to_level ha n,rfl⟩
    · rw [spots_level_insert,← hA] at hB
      have spotsA : A.sites = {Scene.xy x 0} := by
        simp [hA,spots,level,axis,rod]
      right; right
      refine ⟨-(n:ℝ)+x,x,n+x,by linarith only [Nat.cast_pos (α := ℝ) |>.mpr hn],by linarith only [Nat.cast_pos (α := ℝ) |>.mpr hn],spotsA,?_,?_⟩
      · change s.B.sites = insert ((west F r).loc x n) A.sites at hB
        rw [hB,west_loc,core_xy,spotsA,Set.pair_comm]
      · rw [hm]; exact (east_loc ..).trans (core_xy ..)

lemma promise_exact (hc : axis F x h ∈ T) (hf : 0 ≤ f.b) (ok : Allowed T x h f) :
    ∃ R : Recipe F T, Promise (insert (f.flip.line x (h-2)) T) (fun _ => 0) (f.line x (h-2)) R :=
  promising ((eventually_gt_atTop 0).mono fun n hn =>
    ⟨exact_craft hc hf ok n hn,le_rfl,by rw [zero_mul]; exact slack_pos n⟩)

end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Split -/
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

variable {F : Frame S} {T V : Lines F} {p m : Line F.M} {x y h a : ℝ}

lemma Tapped.sub (hz : W.Tapped F z T) (hw : W.Tapped F w T) : W.Tapped F (z-w) T :=
  fun _ hp => (hz _ hp).sub (hw _ hp)

lemma tapped_insert :
    W.Tapped F z (insert p T) ↔ W.Tap z (plot F p) ∧ W.Tapped F z T := by simp [Tapped]

lemma tapped_union :
    W.Tapped F z (T ∪ V) ↔ W.Tapped F z T ∧ W.Tapped F z V := by simp [Tapped,or_imp,forall_and]

lemma tapped_singleton :
    W.Tapped F z {p} ↔ W.Tap z (plot F p) := by simp [Tapped]

lemma Tapped.on_axis (hz : W.Tapped F z T) (h : axis F x a ∈ T) :
    W.Tap z (rod (S.core x) a) := plot_axis F x a ▸ hz _ h

lemma Tapped.with_axis (hz : W.Tapped F z T) (h : W.Tap z (rod (S.core x) a)) :
    W.Tapped F z (Insert.insert (Virtual.axis F x a) T) :=
  hz.insert (by rwa [plot_axis])

variable {r : Row S L} {R : Recipe F T} {d : ℕ → ℝ}

abbrev HasRecipe (W : World S v α) (r z) (R : Recipe F T) :=
  W.Exposes r z (design F R.s)

lemma Tapped.recipe (hz : W.Tapped F z T) (R : Recipe F T) :
    ∃ r, W.HasRecipe r z R := (hz.ready R).get

lemma HasRecipe.tapped (hr : W.HasRecipe r z R)
    (pr : Promise V d m R) (hd : ∀ n, 0 ≤ d n) :
    W.Tapped F (variableAt r) V := by
  intro p hp
  exact hr.row_line ((pr.row p hp).mono fun n hu => hu.weaken ⟨rfl,le_add_of_nonneg_right (hd n)⟩)

structure Substitute (W : World S v α) (T : Lines F) (p : Line F.M) (z w : Sig S L α) : Prop where
  tapped : W.Tapped F w (insert p T)
  val {y a : ℝ} : axis F y a ∈ T → W.val y w = W.val y z

lemma HasRecipe.substitute (hr : W.HasRecipe r z R) (pr : Promise T (fun n => n) m R)
    (hz : W.Tapped F z T) : W.Substitute T m z (z - variableAt r) := by
  have hv := hr.tapped pr (fun _ => Nat.cast_nonneg _)
  refine ⟨(hz.sub hv).insert (hr.lo_line pr.lo), fun {y a} ha => ?_⟩
  have he := (hv.on_axis ha).eval
  rw [(hz.on_axis ha).eval.val_sub he]
  apply sub_eq_self.mpr
  apply he.zero_iff.mpr
  intro b
  rw [← plot_axis F]
  apply hr.row_line
  filter_upwards [pr.row _ ha,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b-a))]
    with n h hn
  exact h.weaken ⟨rfl,by change b ≤ a+n; linarith only [hn]⟩

structure Branch (W : World S v α) (T : Lines F) (x h : ℝ) (f : Fence F)
    (z l r : Sig S L α) : Prop where
  left : W.Tapped F l T
  left_line : W.Tap l (plot F (f.line x (h-2)))
  right : W.Tapped F r T
  right_line : W.Tap r (plot F (f.flip.line x (h-2)))
  add {y a : ℝ} : axis F y a ∈ T → W.val y l + W.val y r = W.val y z

variable {f : Fence F}

lemma HasRecipe.branch (hr : W.HasRecipe r z R)
    (pr : Promise (insert (f.flip.line x (h-2)) T) (fun _ => 0) (f.line x (h-2)) R)
    (hz : W.Tapped F z T) : W.Branch T x h f z (z-variableAt r) (variableAt r) := by
  obtain ⟨ha,hb⟩ := tapped_insert.mp (hr.tapped pr (fun _ => le_rfl))
  exact ⟨hz.sub hb,hr.lo_line pr.lo,hb,ha,fun g => by
    rw [(hz.on_axis g).eval.val_sub (hb.on_axis g).eval, sub_add_cancel]⟩

lemma split_exact (hz : W.Tapped F z T) (hc : axis F x h ∈ T)
    (hf : 0 ≤ f.b) (ok : Allowed T x h f) :
    ∃ l r, W.Branch T x h f z l r ∧ z = l+r := by
  obtain ⟨R,pr⟩ := promise_exact hc hf ok
  obtain ⟨r,hr⟩ := hz.recipe R
  exact ⟨_,_,hr.branch pr hz,(sub_add_cancel ..).symm⟩

abbrev spare (f : Fence F) (x : ℝ) (b : ℕ → ℝ) : Line F.M := fun n => ⟨f.loc x n,b n⟩

lemma substitute (hz : W.Tapped F z T) (hc : axis F x h ∈ T) (f : Fence F) :
    ∃ b w, W.Substitute T (spare f x b) z w := by
  obtain ⟨b,R,pr⟩ := promise_error hc (f.loc x)
  obtain ⟨r,hr⟩ := hz.recipe R
  exact ⟨b,_,hr.substitute pr hz⟩

section
variable {l r : Sig S L α}

lemma Substitute.branch (s : W.Substitute T m z w)
    (b : W.Branch (insert m T) x h f w l r) : W.Branch T x h f z l r :=
  ⟨(tapped_insert.mp b.left).2,b.left_line,(tapped_insert.mp b.right).2,b.right_line,
    fun g => (b.add (Finset.mem_insert_of_mem g)).trans (s.val g)⟩

lemma Branch.left_steep (b : W.Branch T x h f z l r) : W.Steep l x f := ⟨_,b.left_line⟩
lemma Branch.right_steep (b : W.Branch T x h f z l r) : W.Steep r x f.flip := ⟨_,b.right_line⟩

lemma Branch.flip (b : W.Branch T x h f.flip z l r) : W.Branch T x h f z r l :=
  ⟨b.right,by simpa using b.right_line,b.left,b.left_line,fun g => (add_comm ..).trans (b.add g)⟩
end
lemma split_pos (hz : W.Tapped F z T) (hc : axis F x h ∈ T) (hf : 0 ≤ f.b) :
    ∃ l r, W.Branch T x h f z l r := by
  obtain ⟨a,w,s⟩ := substitute hz hc f
  obtain ⟨l,r,b,-⟩ := split_exact s.tapped (Finset.mem_insert_of_mem hc) hf
    (.inl ⟨a,Finset.mem_insert_self ..⟩)
  exact ⟨l,r,s.branch b⟩

lemma split (hz : W.Tapped F z T) (hc : axis F x h ∈ T) (f : Fence F) :
    ∃ l r, W.Branch T x h f z l r := by
  rcases le_total 0 f.b with hf|hf
  · exact split_pos hz hc hf
  obtain ⟨l,r,b⟩ := split_pos hz hc (show 0 ≤ f.flip.b from neg_nonneg.mpr hf)
  exact ⟨_,_,b.flip⟩

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Dominated -/
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip MeasureTheory Momentum

variable {F : Frame S}

lemma upper_integral {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {f : I → F.M → ℝ} {g : F.M → ℝ}
    (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k) (cf : ∀ i, Continuous (f i))
    {C : ℝ} (upper : ∀ᶠ i in l, ∀ k, f i k ≤ C)
    (zero : ∀ᶠ p in l ×ˢ 𝓝 (0 : F.M), f p.1 p.2 ≤ 0)
    (excess : ∀ᵐ k ∂(Λ F.M), ∀ r > g k, ∀ᶠ i in l, f i k < r)
    {b} (hb : (∫ k, g k ∂Λ F.M) < b) :
    ∀ᶠ i in l, (∫ k, max 0 (f i k) ∂Λ F.M) ≤ b := by
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp zero
  obtain ⟨s,hs,hball⟩ := Metric.eventually_nhds_iff.mp hq
  let U := {k : F.M | s/2 < ‖k‖}
  let bound := fun k => g k + U.indicator (fun _ => |C|) k
  have ib : Integrable bound (Λ F.M) :=
    hg.add ((integrable_indicator_iff (measurableSet_lt measurable_const measurable_norm)).mpr
      (integrableOn_const (Λ_tail_lt_top _ (half_pos hs)).ne))
  let w := fun i k => max (g k) (f i k)
  have meas (i) : AEStronglyMeasurable (w i) (Λ F.M) :=
    hg.1.sup (cf i).aestronglyMeasurable
  have bd : ∀ᶠ i in l, ∀ᵐ k ∂Λ F.M, ‖w i k‖ ≤ bound k := by
    filter_upwards [hp, upper] with i hi hu
    apply Eventually.of_forall; intro k
    unfold w bound
    by_cases hk : k ∈ U
    · rw [indicator_of_mem hk]; rw [Real.norm_of_nonneg (le_max_of_le_left (g0 k))]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) ((hu k).trans ((le_abs_self _).trans (le_add_of_nonneg_left (g0 k))))
    · rw [indicator_of_notMem hk]
      have hk' : dist k 0 < s := by
        rw [dist_zero_right]; exact (le_of_not_gt hk).trans_lt (half_lt_self hs)
      have hz : f i k ≤ 0 := h hi (hball hk')
      rw [max_eq_left (hz.trans (g0 k)),Real.norm_of_nonneg (g0 k),add_zero]
  have lim : ∀ᵐ k ∂Λ F.M, Tendsto (fun i => w i k) l (𝓝 (g k)) := excess.mono fun k hx =>
    tendsto_order.2 ⟨fun _ hr => Eventually.of_forall fun _ => hr.trans_le (le_max_left ..),
      fun _ hr => (hx _ hr).mono fun _ hi => max_lt hr hi⟩

  have tend := tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall meas) bd ib lim
  filter_upwards [bd,tend.eventually (ge_mem_nhds hb)] with i hi hle
  exact le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_left ..)
    (ib.mono' (meas i) hi) (Eventually.of_forall fun k => max_le_max (g0 k) le_rfl)) hle

lemma wall_null {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {u : E} (hu : u ≠ 0) (b : ℝ) :
    ∀ᵐ k ∂Λ E, ⟪u,k⟫ ≠ b := by
  let wall : AffineSubspace ℝ E := ⟨{k | ⟪u,k⟫ = b}, by
    intro c x y z hx hy hz
    simp only [mem_ofPred_eq,vsub_eq_sub,vadd_eq_add] at *
    rw [inner_add_right,inner_smul_right,inner_sub_right,hx,hy,hz]
    ring⟩
  rw [ae_iff]
  simp only [ne_eq,not_not]
  refine ac_Λ E (Measure.addHaar_affineSubspace _ wall ?_)
  intro h
  have he (k : E) : ⟪u,k⟫ = b := show k ∈ wall from by rw [h]; trivial
  exact hu (inner_self_eq_zero.mp (by rw [he,← he 0,inner_zero_right]))

lemma clean (s : Gates F) :
    ∀ᵐ k ∂Λ F.M, ∀ f ∈ s, ⟪f.u,k⟫ ≠ f.b :=
  (ae_ball_iff s.countable_toSet).mpr fun f _ => wall_null f.ne f.b

lemma escapes (f : Fence F) (x a : ℝ) {k : F.M} (hk : f.b < ⟪f.u,k⟫) :
    Tendsto (fun p : ℕ × F.M => (f.line x a p.1).profile p.2) (atTop ×ˢ 𝓝 k) atTop := by
  simp only [Fence.line_profile]
  have acont : Continuous fun k : F.M => a + x*k.fst := by fun_prop
  have bcont : Continuous fun k : F.M => ⟪f.u,k⟫ - f.b := by fun_prop
  exact ((acont.tendsto k).comp tendsto_snd).add_atTop
    ((tendsto_natCast_atTop_atTop.comp tendsto_fst).atTop_mul_pos (sub_pos.mpr hk)
      ((bcont.tendsto k).comp tendsto_snd))

abbrev Limits := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ)

def Witness (s : Gates F) (t : Finset (Pair F.M)) (p : Pair F.M) (k : F.M) (r : ℝ) :=
  (∃ q ∈ t, p.profile k - r < q.profile k) ∨ (∃ f ∈ s, f.b < ⟪f.u,k⟫)

def flat {X : Type} (q : Pair X) : Line X := fun _ => q

variable {s : Gates F} {t : Finset (Pair F.M)} {p : Pair F.M}

lemma Witness.eventually {k r} (w : Witness s t p k r)
    {A : ℕ → ℕ → Book F.M}
    (fixed : ∀ q ∈ t, ∀ m n k, q.profile k - 2*slack m ≤ (A m n).profile k)
    (steep : ∀ f ∈ s, ∃ x a, ∀ m n k,
      (f.line x a n).profile k - slack m ≤ (A m n).profile k) :
    ∀ᶠ j in Limits ×ˢ 𝓝 k, p.profile j.2 - (A j.1.1 j.1.2).profile j.2 < r := by
  let l := Limits ×ˢ 𝓝 k
  have e : Tendsto (fun j => slack j.1.1) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_fst.comp tendsto_fst)
  have g (u : Pair F.M) : Tendsto (fun j => u.profile j.2) l (𝓝 (u.profile k)) :=
    ((pair_cont u).tendsto k).comp tendsto_snd
  rcases w with ⟨q,hq,h⟩ | ⟨f,hf,h⟩
  · have ht := ((g p).sub (g q)).add (e.const_mul 2)
    exact (ht.eventually (gt_mem_nhds (a := r) (by linarith only [h]))).mono fun j hj => by
      change p.profile j.2 - q.profile j.2 + 2*slack j.1.1 < r at hj
      linarith only [hj,fixed q hq j.1.1 j.1.2 j.2]
  · obtain ⟨x,a,ha⟩ := steep f hf
    have inj : Tendsto (fun j => (j.1.2,j.2)) l (atTop ×ˢ 𝓝 k) :=
      (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
    have he := (escapes f x a h).comp inj
    have ht := he.atTop_add (((g p).add e).neg)
    exact (ht.eventually (eventually_gt_atTop (-r))).mono fun j hj => by
      dsimp at hj
      linarith only [hj,ha j.1.1 j.1.2 j.2]

lemma witness_limit {g : F.M → ℝ} (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (w : Witness s t p 0 0)
    (point : ∀ᵐ k ∂Λ F.M, ∀ r > g k, Witness s t p k r)
    {A : ℕ → ℕ → Book F.M}
    (fixed : ∀ q ∈ t, ∀ m n k, q.profile k - 2*slack m ≤ (A m n).profile k)
    (steep : ∀ f ∈ s, ∃ x a, ∀ m n k,
      (f.line x a n).profile k - slack m ≤ (A m n).profile k)
    (same : ∃ q ∈ t, q.site = p.site)
    {b} (hb : (∫ k, g k ∂Λ F.M) < b) :
    ∃ m, ∀ᶠ n in atTop,
      p.score < (A m n).row.score ∧ tapBill F (A m n) p ≤ b := by
  let f (i : ℕ × ℕ) k := p.profile k - (A i.1 i.2).profile k
  have zero := w.eventually fixed steep
  have at_fixed (k : F.M) : Tendsto (fun i => (i,k)) Limits (Limits ×ˢ 𝓝 k) :=
    tendsto_id.prodMk tendsto_const_nhds
  have price : ∀ᶠ i in Limits, tapBill F (A i.1 i.2) p ≤ b := by
    obtain ⟨q,hq,h⟩ := same
    refine upper_integral (f := f) hg g0 (fun i => (pair_cont p).sub (book_cont _))
      (C := p.score - q.score + 2) ?_ (zero.mono fun _ h => h.le) ?_ hb

    · refine Eventually.of_forall fun i k => ?_
      have e := fixed q hq i.1 i.2 k
      simp only [f,Pair.profile,h,slack] at e ⊢
      have u : 1 / ((i.1:ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
      linarith only [e,u]
    · exact point.mono fun k hk r hr => by
        have := (at_fixed k).eventually ((hk _ hr).eventually fixed steep)
        exact this
  have low := (at_fixed 0).eventually zero
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := eventually_prod_iff.mp (price.and low)
  obtain ⟨m,hm⟩ := h₂.exists
  refine ⟨m, h₄.mono fun n hn => ?_⟩
  obtain ⟨pr,lo⟩ := h₅ hm hn
  refine ⟨lt_of_lt_of_le (b := (A m n).profile 0) ?_ ?_, pr⟩
  · have : p.profile 0 < (A m n).profile 0 := sub_neg.mp lo
    rwa [Pair.profile,inner_zero_right,add_zero] at this
  · unfold Book.profile
    exact Finset.sup'_le _ _ fun _ h => by rw [Pair.profile,inner_zero_right,add_zero]; exact score_le h

namespace World

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
    {z : Sig S L α}

def Weak (W : World S v α) (z : Sig S L α) (x : S.Site) (a : ℝ) :=
  ∀ b < a, W.Tap z (rod x b)

lemma Tap.weak {x a} (h : W.Tap z (rod x a)) : W.Weak z x a :=
  fun _ hb => h.lower hb.le

lemma Eval.weak {x} (h : W.Eval x z) {a}
    (g : ‖W.val x z‖ ≤ exp (-a)) : W.Weak z (S.core x) a :=
  fun _ hb => h.tap (g.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg hb)))

lemma Guard.collect (h : W.Guard z s) :
    ∃ T : Lines F, W.Tapped F z T ∧ ∀ f ∈ s, ∃ x a, f.line x a ∈ T := by
  choose x a hx using h
  refine ⟨s.attach.image (fun f => f.val.line (x _ f.property) (a _ f.property)), ?_, ?_⟩
  · intro p hp; obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hp
    exact hx _ _
  · intro f hf; exact ⟨_,_, Finset.mem_image_of_mem _ (s.mem_attach ⟨f,hf⟩)⟩

lemma Guard.buy (h : W.Guard z s)
    (tap : ∀ q ∈ t, W.Weak z (F.site q.site) q.score)
    (same : ∃ q ∈ t, q.site = p.site)
    {g : F.M → ℝ} (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (w : Witness s t p 0 0)
    (point : ∀ᵐ k ∂Λ F.M, ∀ r > g k, Witness s t p k r) :
    W.Can (∫ k, g k ∂Λ F.M) (Lit z (plot F (flat p))) := by
  obtain ⟨T,hT,steep⟩ := h.collect
  let test (m) (q : Pair F.M) := flat (bump (-slack m) q)
  let V m := T ∪ t.image (test m)
  have vt {q} (hq : q ∈ t) m : test m q ∈ V m :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq)
  have tapped m : W.Tapped F z (V m) := by
    refine tapped_union.mpr ⟨hT,?_⟩
    intro p hp; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact tap q hq (q.score + -slack m) (by linarith only [slack_pos m])
  obtain ⟨o,ho,eq⟩ := same
  have ne m n : (level (V m) n).Nonempty := ⟨_,to_level (vt ho m) n⟩
  choose A hA using fun m n => round_book (ne m n) (neg_neg_of_pos (slack_pos m))

  refine can_close fun b hb => ?_
  obtain ⟨m,hm⟩ := witness_limit hg g0 w point (A := A) (by
      intro q hq m n k
      have e := (hA m n).below (to_level (vt hq m) n) k
      simp only [test,flat,bump_profile] at e
      linarith only [e])
    (fun f hf => by
      obtain ⟨x,a,ha⟩ := steep f hf
      refine ⟨x,a,fun m n k => ?_⟩
      rw [sub_eq_add_neg]
      exact (hA m n).below (to_level (Finset.mem_union_left _ ha) n) k)
    ⟨o,ho,eq⟩ hb
  refine (tapped m).buy (A m) _ ?_ (fun _ he => hm.mono fun _ hn =>
    hn.2.trans (le_add_of_nonneg_right he.le))
  filter_upwards [hm] with n hn
  refine ⟨⟨?_,hn.1⟩,fun _ => (hA m n).under⟩
  rw [(hA m n).sites]
  exact ⟨_,to_level (vt ho m) n,eq⟩

variable {x : ℝ}

lemma Guard.improve (h : W.Guard z s) (hx : W.Eval x z)
    {u v' : F.M} {a b : ℝ} (hu : W.Weak z (F.site u) a) (hv : W.Weak z (F.site v') b)
    (d : ℝ) (low : Away s ∨ d < a)
    (g : F.M → ℝ) (hg : Integrable g (Λ F.M)) (g0 : ∀ k, 0 ≤ g k)
    (ex : ∀ k ∈ region s, d+x*k.fst ≤ g k + max (a+⟪u,k⟫) (b+⟪v',k⟫)) :
    W.Can (∫ k, g k ∂Λ F.M) (Lit z (rod (S.core x) d)) := by
  obtain ⟨c,hc⟩ := hx
  rw [← site_core F x] at hc ⊢
  refine h.buy (p := ⟨_,d⟩)
    (t := {⟨u,a⟩,⟨v',b⟩,⟨x • F.H,c⟩}) ?_ ⟨⟨x • F.H,c⟩,by simp,rfl⟩ hg g0 ?_ ?_
  · simpa [hu,hv] using hc.weak
  · rcases low with ⟨f,hf,hb⟩|hb
    · exact .inr ⟨f,hf,by simpa using hb⟩
    · exact .inl ⟨⟨u,a⟩,by simp,by simpa only [Pair.profile,inner_zero_right,add_zero,sub_zero]⟩

  · filter_upwards [clean s] with k clean r hr
    by_cases hk : k ∈ region s
    · have := ex k hk
      left
      rcases le_total (a+⟪u,k⟫) (b+⟪v',k⟫) with g|g
      · exact ⟨⟨v',b⟩,by simp, by
          simp only [Pair.profile,real_inner_smul_left,Frame.inner_H]
          rw [max_eq_right g] at this; linarith only [this,hr]⟩
      · exact ⟨⟨u,a⟩,by simp, by
          simp only [Pair.profile,real_inner_smul_left,Frame.inner_H]
          rw [max_eq_left g] at this; linarith only [this,hr]⟩
    · simp only [region,mem_ofPred_eq,Fence.side,mem_half,not_forall,not_lt] at hk
      obtain ⟨f,hf,hb⟩ := hk
      exact .inr ⟨f,hf,hb.lt_of_ne (clean f hf).symm⟩

lemma Guard.transport (h : W.Guard z s) (hx : W.Eval x z)
    (ok : 0 ∈ region s ∨ Away s) {u : F.M} {a : ℝ} (hu : W.Weak z (F.site u) a)
    (d : ℝ) (hd : ∀ k ∈ region s, d+x*k.fst ≤ a+⟪u,k⟫) :
    ‖W.val x z‖ ≤ exp (-d) := by
  refine exp_test (Real.exp_pos _).le ?_
  intro b hb
  rw [Real.exp_lt_exp,neg_lt_neg_iff] at hb
  suffices tap : W.Tap z (rod (S.core x) b) from tap.norm_le

  have low : Away s ∨ b < a := ok.symm.imp_right fun hz =>
    hb.trans_le (by simpa using hd 0 hz)
  simpa only [Tap,integral_zero] using
    h.improve hx hu hu b low (fun _ => 0) (integrable_zero ..) (fun _ => le_rfl)
      (fun k hk => by rw [max_self]; linarith only [hd k hk,hb])

lemma Guard.zero (h : W.Guard z s) (hx : W.Eval x z) (ok : Away s)
    (empty : region s = ∅) : W.val x z = 0 := by
  refine norm_le_zero_iff.mp (exp_test le_rfl fun a _ => ?_)
  have g := hx
  obtain ⟨b,hb⟩ := g
  rw [← site_core F x] at hb
  exact h.transport hx (.inr ok) hb.weak a (by simp [empty])

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Burn.Cage -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

open Momentum MeasureTheory
open scoped RealInnerProductSpace

structure Cage (D : F.Slot → Set C.M) where
  gates : F.Slot → Gates C
  path (s) : Virtual.Path (D s) (gates s)
  r : ℝ
  pos : 0 < r
  warm (s) : west C r ∈ gates s

lemma Cage.nonempty {D : F.Slot → Set C.M} (h : ∀ s, C.Window (D s)) :
    Nonempty (Cage D) := by
  choose b hb using fun s => (h s).bounded
  obtain ⟨r,pos,low⟩ : ∃ r, 0 < r ∧ ∀ s, r ≤ (b s).a :=
    ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x).and
      (eventually_all.mpr fun s => eventually_nhdsWithin_of_eventually_nhds
        (ge_mem_nhds (b s).pos))).exists
  choose g hg using fun s => Virtual.path (h s).cell
  exact ⟨⟨fun s => insert (west C r) (g s),fun s => (hg s).append _
    (fun _ hk => (west_side ..).mpr ((low s).trans_lt (hb s hk).1)),
    r,pos,fun _ => Finset.mem_insert_self ..⟩⟩

namespace Cage
variable {D : F.Slot → Set C.M} (c : Cage D)

variable (C) in
def center (a : ℝ) : Pair C.M := ⟨0,a⟩

variable (n : ℕ)

def walls (s : F.Slot) :=
  insert (center C 0) ((c.gates s).image (fun f => f.line 0 0 n))

lemma higher : ∃ a : ℝ, (n:ℝ) < a ∧ ∀ s p, p ∈ c.walls n s → p.score < a :=
  ((eventually_gt_atTop _).and (eventually_all.mpr fun s =>
    (eventually_all_finset (c.walls n s)).mpr fun _ _ => eventually_gt_atTop _)).exists

def row : Pair C.M :=
  ⟨(-(c.higher n).choose / c.r) • C.H,(c.higher n).choose⟩

lemma high : (n:ℝ) < (c.row n).score := (c.higher n).choose_spec.1

variable (s : F.Slot)

def book : Book C.M where
  row := c.row n
  other := c.walls n s
  strict := (c.higher n).choose_spec.2 s

lemma center_mem : center C 0 ∈ (c.book n s).pairs :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self ..)

lemma wall_mem (f) (h : f ∈ c.gates s) :
    f.line 0 0 n ∈ (c.book n s).pairs :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h))

def cut : Split C.M where
  B := c.book n s
  lo := center C 0
  strict := (Nat.cast_nonneg n).trans_lt (c.high n)

lemma nonneg (k : C.M) : 0 ≤ (c.book n s).profile k := by
  change 0 ≤ (c.book n s).pairs.sup' _ (fun p => p.profile k)
  have h : 0 ≤ (center C 0).profile k := by simp [center, Pair.profile]
  exact h.trans (Finset.le_sup' (fun p => p.profile k) (c.center_mem n s))

lemma zero (k : C.M) (hk : k ∈ D s) : (c.book n s).profile k = 0 := by
  rw [←(c.path s).eq] at hk
  refine le_antisymm (Finset.sup'_le _ _ (fun p hp => ?_)) (c.nonneg n s k)
  rcases Finset.mem_insert.mp hp with rfl|h
  · have lo := (west_side ..).mp (hk _ (c.warm s))
    change (c.row n).profile k ≤ 0
    simp only [row,Pair.profile,real_inner_smul_left,Frame.inner_H]
    have ep := c.pos
    have hp : 0 < (c.higher n).choose := lt_of_le_of_lt (Nat.cast_nonneg _) (c.higher n).choose_spec.1
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left lo.le hp.le]
  · rcases Finset.mem_insert.mp h with rfl|h
    · simp [Pair.profile,center]
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    rw [Fence.line_profile]
    have : ⟪f.u,k⟫ < f.b := hk _ hf
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) (sub_nonpos.mpr this.le)]

lemma grow (k : C.M) (f) (hf : f ∈ c.gates s) (h : f.b < ⟪f.u,k⟫) :
    Tendsto (fun z => (c.book z.1 s).profile z.2) (atTop ×ˢ 𝓝 k) atTop :=
  tendsto_atTop_mono (fun z => Finset.le_sup' (fun p => p.profile z.2)
    (c.wall_mem z.1 s f hf)) (escapes _ _ _ h)

variable (a : ℝ)

lemma good (ha : a ≤ n) : TapGood C (c.book n s) (center C a) :=
  ⟨⟨_,c.center_mem n s,rfl⟩,ha.trans_lt (c.high n)⟩

lemma bill (ha : 0 ≤ a) :
    Tendsto (fun i => tapBill C (c.book i s) (center C a)) atTop (𝓝 (a*C.mass (D s))) := by

  have eq : a*C.mass (D s) = ∫ k, (D s).indicator (fun _ => a) k ∂Λ C.M := by
    rw [integral_indicator (c.path s).cell.isOpen.measurableSet,
      setIntegral_const,smul_eq_mul,mul_comm]
    rfl
  rw [eq]
  simp only [tapBill,Pair.profile,center,inner_zero_left,add_zero]
  have near := (c.grow s 0 _ (c.warm s) (by
    rw [inner_zero_right]
    exact neg_neg_of_pos c.pos)).eventually (eventually_ge_atTop a)
  obtain ⟨u,hu,v,hv,h⟩ := eventually_prod_iff.mp near
  obtain ⟨r,rp,ball⟩ := Metric.eventually_nhds_iff.mp hv
  let Tail := {k : C.M | r/2 < ‖k‖}
  refine tendsto_integral_filter_of_dominated_convergence
    (Tail.indicator (fun _ => a))
    (.of_forall fun _ => (continuous_const.max
      (continuous_const.sub (book_cont _))).aestronglyMeasurable) ?_ ?_ ?_
  · refine hu.mono fun i hi => .of_forall fun k => ?_
    by_cases hk : k ∈ Tail
    · rw [indicator_of_mem hk]; rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le ha (sub_le_self _ (c.nonneg i s k))
    · have hk' : dist k 0 < r := by rw [dist_zero_right]; exact (not_lt.mp hk).trans_lt (half_lt_self rp)
      have : a ≤ (c.book i s).profile k := h hi (ball hk')
      rw [indicator_of_notMem hk]; rw [max_eq_left (sub_nonpos.mpr this),norm_zero]
  · exact (integrable_indicator_iff
      (measurableSet_lt measurable_const measurable_norm)).mpr
      (integrableOn_const (Λ_tail_lt_top _ (half_pos rp)).ne)

  · filter_upwards [clean (c.gates s)] with k hk
    refine tendsto_const_nhds.congr' ?_
    by_cases hD : k ∈ D s
    · exact .of_forall fun i => by dsimp only; rw [indicator_of_mem hD,c.zero i s k hD,sub_zero,max_eq_right ha]
    obtain ⟨f,hf,ge⟩ : ∃ f ∈ c.gates s, f.b ≤ ⟪f.u,k⟫ := by
      by_contra! all
      apply hD
      rw [←(c.path s).eq]; exact all
    have high : ∀ᶠ i in atTop, a ≤ (c.book i s).profile k :=
      ((c.grow s k f hf (ge.lt_of_ne (hk f hf).symm)).comp
        (tendsto_id.prodMk tendsto_const_nhds)).eventually (eventually_ge_atTop a)
    filter_upwards [high] with i hi
    rw [indicator_of_notMem hD,max_eq_left (sub_nonpos.mpr hi)]

end Cage
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Burn.Hydro -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

def Fleet.emit (F : Fleet) {A : Type*} [CommRing A] (w : F.Slot → A) (e : F.Entry) :=
  ∑ i, w (F.x e.1 i e.2.2) * w (F.y e.1 e.2.1 i)

def rodTap (z : Sig S L α) (a : ℝ) : Tape S L α :=
  {Extra.tap z (rod (S.core 0) a)}

namespace Cage
variable (c : Cage D) (f : F.Slot → Row S L)

def starter (s : F.Slot) : Tape S L α :=
  {Extra.split (f s) 0 (fun n => (c.cut n s).map C.site)}

def ignite : Tape S L α := ∑ s, c.starter f s

def spawn (s : F.Slot) : Sig S L α :=
  -variableAt (f s)

def flash (a : ℝ) (h : F.I → ℝ) : Tape S L α :=
  (∑ s, rodTap (spawn f s) a) +
    ∑ j, rodTap (F.emit (spawn f) j) (2*a+h j.1)

end Cage

structure Hydro {v : K →+* L} (E : Engine S (Row S L) v) : Prop where
  blank {α : Type} [Finite α] [Nonempty α] (x : Config S K α) (t : Tape S L α)
    {r : Row S L} (fresh : r ∉ used t) (s : Shape S.Site) :
    E.cost x (t + {.split r 0 s}) = E.cost x t
  earn {F : Fleet} {C : Frame S} {D : F.Slot → Set C.M}
    {R : F.Slot → ℝ} {q : ℝ} (wet : F.Wet R q) (rate : ∀ s, R s < C.mass (D s))
    {a : ℝ} (ha : 1 ≤ a) {h : F.I → ℝ} (hn : ∀ i, 0 ≤ h i)
    {α : Type} [Finite α] [Nonempty α] (x : Config S K α) (t : Tape S L α)
    (c : Cage D) (f : F.Slot → Row S L) (inj : Function.Injective f)
    (fresh : ∀ s, f s ∉ used t) :
    E.cost x t + ↑((∑ s, a*C.mass (D s)) + F.payoff R q h) ≤
      E.cost x (t + c.ignite f + Cage.flash f a h)

end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Band -/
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

def BandAt (W : World S v α) (x : ℝ) (F : Frame S) (U : Set F.M) (a : W.A x) :=
  ∀ s : Gates F, U ⊆ region s →
    ∃ z, W.Eval x z ∧ W.val x z = a ∧ W.Keeps z x s

def band (W : World S v α) (x : ℝ) (F : Frame S) (U : Set F.M) : Submodule L (W.A x) :=
  { add_mem' := by
      intro a b ha hb s h
      obtain ⟨z,hz,rfl,gz⟩ := ha s h
      obtain ⟨w,hw,rfl,gw⟩ := hb s h
      exact ⟨z+w,hz.add hw,hz.val_add hw,gz.add gw⟩
    smul_mem' := by
      intro r a ha s h
      obtain ⟨z,hz,rfl,g⟩ := ha s h
      exact ⟨_,hz.smul r,hz.val_smul r,g.smul r⟩
    carrier := {a | W.BandAt x F U a}
    zero_mem' := fun _ _ => ⟨0,W.eval_zero x,W.val_zero x,W.keeps_zero _ _⟩ }

lemma wrong_zero (p : Path U s) (sub : U ⊆ f.side) (hz : W.Eval x z)
    (h : W.Guard z (insert f.flip s)) : W.val x z = 0 := by
  apply h.zero hz
  · rcases p.dichotomy with h0|ha
    · exact ⟨_,Finset.mem_insert_self ..,neg_neg_of_pos (f.zero_mem.mp (sub h0))⟩
    · exact ha.insert _
  · rw [region_insert,p.eq]
    exact ((fence_disjoint f).mono_left sub).inter_eq

lemma Keeps.band (h : W.Keeps z y s) (p : Path U s) (hz : W.Eval x z) :
    W.val x z ∈ W.band x F U := by
  intro t ht
  suffices ∃ w, W.Eval x w ∧ W.val x w = W.val x z ∧ W.Keeps w y s ∧ W.Keeps w x t from
    let ⟨w,hw,e,_,g⟩ := this
    ⟨w,hw,e,g⟩
  induction t using Finset.induction_on with
  | empty => exact ⟨z,hz,rfl,h,W.keeps_empty z _⟩
  | @insert f t _ ih =>
    rw [region_insert,subset_inter_iff] at ht
    obtain ⟨w,⟨a,ha⟩,e,h₁,h₂⟩ := ih ht.1
    obtain ⟨T,g₁,c₁⟩ := h₁.capture
    obtain ⟨V,g₂,c₂⟩ := h₂.capture
    have hc := Finset.mem_insert_self (axis F x a) (T∪V)
    obtain ⟨l,r,b⟩ := split ((tapped_union.mpr ⟨g₁,g₂⟩).with_axis ha) hc f

    obtain ⟨lr,ll⟩ := tapped_union.mp (tapped_insert.mp b.left).2
    have rr := (tapped_union.mp (tapped_insert.mp b.right).2).1
    have zero := wrong_zero p ht.2 (b.right.on_axis hc).eval ((c₁ rr).guard.insert b.right_steep)
    exact ⟨l,(b.left.on_axis hc).eval,
      by rw [← e, ← b.add hc, zero, add_zero], c₁ lr,(c₂ ll).insert b.left_steep⟩

lemma band_rep {a : W.A x} (ha : a ∈ W.band x F U) (p : Path U s) :
    ∃ z, W.Eval x z ∧ W.val x z = a ∧ W.Keeps z x s :=
  ha _ (by rw [p.eq])

lemma band_all (a : W.A x) : a ∈ W.band x F univ :=
  let ⟨z,hz,he⟩ := W.exists_eval x a
  he ▸ (W.keeps_empty z x).band .start hz

lemma band_empty {a : W.A x} (ha : a ∈ W.band x F ∅) : a = 0 := by
  obtain ⟨s,p⟩ := path (IsCell.empty (E := F.M))
  obtain ⟨z,hz,rfl,g⟩ := band_rep ha p
  exact g.guard.zero hz (p.dichotomy.resolve_left (by simp)) p.eq

lemma band_split (h : IsCut U f.u f.b) {a : W.A x} (ha : a ∈ W.band x F U) :
    ∃ b ∈ W.band x F (U ∩ f.side), ∃ c ∈ W.band x F (U ∩ f.flip.side), b+c = a := by
  obtain ⟨s,p⟩ := path h.cell
  obtain ⟨z,⟨b,hb⟩,rfl,g⟩ := band_rep ha p
  obtain ⟨T,tap,cap⟩ := g.capture
  have hc := Finset.mem_insert_self (axis F x b) T
  obtain ⟨l,r,b⟩ := split (tap.with_axis hb) hc f
  exact ⟨_,
    ((cap (tapped_insert.mp b.left).2).insert b.left_steep).band (p.cut f h)
      (b.left.on_axis hc).eval, _,
    ((cap (tapped_insert.mp b.right).2).insert b.right_steep).band (p.cut _ h.flip)
      (b.right.on_axis hc).eval,
    b.add hc⟩

lemma Keeps.prepare (h : W.Keeps z x s) (hz : W.Eval x z) (f : Fence F) :
    ∃ w, W.Eval x w ∧ W.val x w = W.val x z ∧ W.Keeps w x s ∧ W.Contact w x f := by
  obtain ⟨T,tap,cap⟩ := h.capture
  obtain ⟨a,ha⟩ := hz
  have hc := Finset.mem_insert_self (axis F x a) T
  obtain ⟨b,w,h⟩ := substitute (tap.with_axis ha) hc f
  obtain ⟨h₁,h₂⟩ := tapped_insert.mp h.tapped
  exact ⟨w,(h₂.on_axis hc).eval,h.val hc,cap (tapped_insert.mp h₂).2,b,h₁⟩

lemma band_disjoint (h : IsCut U f.u f.b) (hf : 0 ≤ f.b) {a : W.A x}
    (hl : a ∈ W.band x F (U ∩ f.side)) (hr : a ∈ W.band x F (U ∩ f.flip.side)) :
    a = 0 := by
  obtain ⟨s,p⟩ := path h.cell
  obtain ⟨l,el,rfl,gl⟩ := band_rep hl (p.cut _ h)
  obtain ⟨w,ew,eq,gw⟩ := band_rep hr (p.cut _ h.flip)
  obtain ⟨r,er,eq',gr,warm⟩ := gw.prepare ew f
  obtain ⟨sl,kl⟩ := keeps_insert.mp gl
  obtain ⟨sr,kr⟩ := keeps_insert.mp gr
  have high := (el.sub er).zero_iff.mp (by rw [el.val_sub er,eq',eq,sub_self])
  obtain ⟨b,hb⟩ := sl.contact.sub warm
  obtain ⟨T,tap,cap⟩ := (kl.sub kr).capture
  apply norm_le_zero_iff.mp
  refine exp_test le_rfl fun a _ => ?_
  have hc := Finset.mem_insert_self (axis F x a) (insert (spare f x b) T)
  obtain ⟨l',r',branch,e⟩ := split_exact ((tap.insert hb).with_axis (high a)) hc hf
    (.inl ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩)

  have ee : l-l' = r+r' := by rw [sub_eq_iff_eq_add, ← sub_add_cancel l r, e]; abel
  have kl' := (cap (tapped_insert.mp (tapped_insert.mp branch.left).2).2).insert branch.left_steep
  have steep : W.Steep (l-l') x f.flip := by rw [ee]; exact sr.add branch.right_steep
  have ht := branch.left.on_axis hc
  have zero := wrong_zero (p.cut f h) inter_subset_right (el.sub ht.eval)
    ((gl.sub kl').guard.insert steep)
  rw [el.val_sub ht.eval,sub_eq_zero] at zero
  exact zero.symm ▸ ht.norm_le

lemma grains (W : World S v α) (x) (F : Frame S) : Grains (W.band x F) where
  all := band_all
  hit_empty := band_empty
  mono := fun _ _ le _ ha s hs => ha s (le.trans hs)
  split {U u b} h := fun {_} => band_split (f := ⟨u,b,h.dir⟩) h
  disj {U u b} h a hl hr := by
    let f : Fence F := ⟨u,b,h.dir⟩
    rcases le_total 0 f.b with hb|hb
    · exact band_disjoint (f := f) h hb hl hr
    · exact band_disjoint (f := f.flip) h.flip (neg_nonneg.mpr hb) hr
        (by rw [Fence.flip_flip]; exact hl)

def e (W : World S v α) (x) (F : Frame S) (U) := (W.grains x F).e U

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Multiply -/
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open scoped Pointwise

section Separation
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U V : Set E}

lemma push_inner (hu : IsOpen U) {u : E} (h : u ≠ 0) (x : E) (hx : x ∈ U) :
    ∃ y ∈ U, ⟪u,x⟫ < ⟪u,y⟫ := by
  have e : ∀ᶠ t : ℝ in 𝓝[>] 0, x+t•u ∈ U :=
    (show Continuous fun t : ℝ => x+t•u by fun_prop).continuousWithinAt
      (hu.mem_nhds (by simpa))
  obtain ⟨t,he,ht⟩ := (e.and (eventually_mem_nhdsWithin)).exists
  exact ⟨_,he, by rw [inner_add_right,real_inner_smul_right]
                  exact lt_add_of_pos_right _ (mul_pos ht (real_inner_self_pos.mpr h))⟩

lemma split_threshold (hu : IsOpen U) (hv : IsOpen V) (nu : U.Nonempty) (nv : V.Nonempty)
    {u : E} (h : u ≠ 0) (b : ℝ) (g : U + V ⊆ half u b) :
    ∃ a : ℝ, U ⊆ half u a ∧ V ⊆ half u (b-a) := by
  have lt {x y} (hx : x ∈ U) (hy : y ∈ V) : ⟪u,x⟫ < b-⟪u,y⟫ :=
    lt_sub_iff_add_lt.mpr (by rw [← inner_add_right]; exact g (add_mem_add hx hy))
  let s := (fun x => ⟪u,x⟫) '' U
  have sn : s.Nonempty := nu.image _

  have ub {y} (hy : y ∈ V) : b-⟪u,y⟫ ∈ upperBounds s := by
    rintro _ ⟨x,hx,rfl⟩; exact (lt hx hy).le
  refine ⟨sSup s,fun x hx => ?_,fun y hy => ?_⟩
  · obtain ⟨w,hw,e⟩ := push_inner hu h x hx
    exact e.trans_le (le_csSup ⟨_,ub nv.some_mem⟩ ⟨_,hw,rfl⟩)
  · obtain ⟨w,hw,e⟩ := push_inner hv h y hy
    exact e.trans_le (le_sub_comm.mp (csSup_le sn (fun _ h => ub hw h)))

end Separation

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
  {z w : Sig S L α}

namespace World

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

lemma band_mul (hU : IsCell U) (hV : IsCell V) {D} (h : U + V ⊆ D) {a b : W.A x}
    (ha : a ∈ W.band x F U) (hb : b ∈ W.band x F V) :
    a*b ∈ W.band x F D := by
  rcases U.eq_empty_or_nonempty with rfl|nu
  · rw [band_empty ha,zero_mul]; exact Submodule.zero_mem _
  rcases V.eq_empty_or_nonempty with rfl|nv
  · rw [band_empty hb,mul_zero]; exact Submodule.zero_mem _
  intro s hs
  have thresholds (f : ↥s) := split_threshold hU.isOpen hV.isOpen nu nv f.val.ne f.val.b
    (fun _ hk => hs (h hk) _ f.property)
  choose c hc hd using thresholds
  let s₁ := s.attach.image fun f => fence f.val (c f)
  let s₂ := s.attach.image fun f => fence f.val (f.val.b - c f)

  obtain ⟨z,hz,rfl,gz⟩ := ha s₁ (by
    intro k hk f hf
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf; exact hc g hk)
  obtain ⟨w,hw,rfl,gw⟩ := hb s₂ (by
    intro k hk f hf
    obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hf; exact hd g hk)
  refine ⟨z*w,hz.mul hw,hz.val_mul hw,?_⟩
  intro f hf
  refine steep_mul (a := c ⟨f,hf⟩) (b := f.b - c ⟨f,hf⟩)
    (gz _ ?_) (gw _ ?_) (by linarith)
  all_goals exact Finset.mem_image.mpr ⟨⟨f,hf⟩,by simp,rfl⟩

variable {G : Frame S}

lemma Steep.cross {g : Fence G} (h : W.Steep z x f)
    (he : F.site f.u = G.site g.u) (hb : f.b = g.b) : W.Steep z x g := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,h.weaken (Eventually.of_forall fun n => ⟨?_,?_⟩)⟩
  · change G.site (g.loc x n) = F.site (f.loc x n)
    rw [Fence.loc_site,Fence.loc_site,he]
  · change a-n*g.b ≤ a-n*f.b
    rw [hb]

lemma band_cross {D} (h : Tandem false F G U D) :
    W.band x F U ≤ W.band x G D := by
  suffices ∃ s t, Path U s ∧ Path D t ∧ ∀ z, W.Keeps z x s → W.Keeps z x t by
    obtain ⟨s,t,p,q,k⟩ := this
    intro a ha
    obtain ⟨z,hz,rfl,g⟩ := band_rep ha p
    exact (k z g).band q hz
  induction h with
  | univ => exact ⟨_,_,.start,.start,fun z _ => W.keeps_empty z x⟩
  | @cut _ _ _ u w b h g e _ ih =>
    obtain ⟨s,t,p,q,k⟩ := ih
    refine ⟨_,_,p.cut ⟨u,b,h.dir⟩ h,q.cut ⟨w,b,g.dir⟩ g,fun z hz => ?_⟩
    obtain ⟨sz,kz⟩ := keeps_insert.mp hz
    exact (k z kz).insert (sz.cross e rfl)

lemma band_one (h : 0 ∈ U) : (1 : W.A x) ∈ W.band x F U := by
  intro s hs
  refine ⟨1,W.eval_one x,W.val_one x,fun f hf => ?_⟩
  simpa using W.steep_scalar x 1 ((f.zero_mem.mp (hs h _ hf)).le)

lemma e_fixed (h : IsCell U) {a : W.A x} : W.e x F U a = a ↔ a ∈ W.band x F U :=
  ⟨fun ha => ha ▸ (W.grains x F).supported h a, (W.grains x F).fixes h⟩

def action (W : World S v α) (x) : Action S L (W.A x) where
  e := W.e x
  univ F := (W.grains x F).e_all
  empty F := (W.grains x F).e_empty
  cut F _ _ _ h := (W.grains x F).e_cut h
  inter F _ _ h g := (W.grains x F).e_inter h g
  one _ _ h g := (e_fixed h).mpr (band_one g)
  one_zero F _ h g := (W.grains x F).kills_away (fun _ => band_one) h g
  mul _ _ _ _ h g i j _ _ ha hb :=
    (e_fixed i).mpr (band_mul h g j ((e_fixed h).mp ha) ((e_fixed g).mp hb))
  cross h _ ha := (e_fixed h.symm.cell).mpr (band_cross h ((e_fixed h.cell).mp ha))

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end

/- OAI.NumberTheory.RankCircuits.Virtual.Execute -/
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

def trail (T : Lines F) (x h : ℝ) (s : Gates F) : Lines F :=
  T ∪ s.image (fun f => f.line x (h-2))

variable {T : Lines F} {h a : ℝ}

lemma trail_mem {p} (hp : p ∈ T) : p ∈ trail T x h s :=
  Finset.mem_union_left _ hp

lemma trail_keeps (g : W.Tapped F z (trail T x h s)) :
    W.Keeps z x s :=
  fun _ hf => ⟨_,g _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))⟩

lemma trail_insert (f : Fence F) (s : Gates F) :
    trail T x h (insert f s) = insert (f.line x (h-2)) (trail T x h s) := by
  simp [trail]

structure Run (W : World S v α) (T : Lines F) (x h : ℝ) (z : Sig S L α)
    (U : Set F.M) (s : Gates F) (w : Sig S L α) : Prop where
  trail_ok : W.Tapped F w (trail T x h s)
  val {y a : ℝ} : axis F y a ∈ T → W.val y w = W.e y F U (W.val y z)

lemma Run.keeps (r : W.Run T x h z U s w) : W.Keeps w x s := trail_keeps r.trail_ok

lemma Run.tapped (r : W.Run T x h z U s w) : W.Tapped F w T :=
  fun _ hp => r.trail_ok _ (trail_mem hp)

lemma start_run (x h) (g : W.Tapped F z T) :
    W.Run T x h z univ ∅ z :=
  ⟨by simpa [trail],fun _ => ((W.grains _ _).e_all _).symm⟩

lemma Run.cut (r : W.Run T x h z U s w) (p : Path U s)
    (ok : IsCut U f.u f.b) {l r'}
    (b : W.Branch (trail T x h s) x h f w l r') :
    W.Run T x h z (U ∩ f.side) (insert f s) l := by
  refine ⟨?_,fun {y a} hy => ?_⟩
  · rw [trail_insert]; exact b.left.insert b.left_line
  · exact ((W.grains y F).left ok
      (((trail_keeps b.left).insert b.left_steep).band (p.cut f ok)
        (b.left.on_axis (trail_mem hy)).eval)
      (((trail_keeps b.right).insert b.right_steep).band (p.cut f.flip ok.flip)
        (b.right.on_axis (trail_mem hy)).eval)
      ((b.add (trail_mem hy)).trans (r.val hy))).symm

lemma execute (p : Path U s) (ax : axis F x h ∈ T) (g : W.Tapped F z T) :
    ∃ w, W.Run T x h z U s w := by
  induction p with
  | start => exact ⟨_,start_run x h g⟩
  | cut p f ok ih =>
    obtain ⟨w,r⟩ := ih
    obtain ⟨l,r',b⟩ := split r.trail_ok (trail_mem ax) f
    exact ⟨_,r.cut p ok b⟩

lemma contraction (W : World S v α) (x) (F : Frame S) {U}
    (hU : IsCell U) (a) : ‖W.e x F U a‖ ≤ ‖a‖ := by
  obtain ⟨z,hz,rfl⟩ := W.exists_eval x a
  refine exp_test (norm_nonneg _) fun b hb => ?_
  obtain ⟨s,p⟩ := path hU
  have ax := Finset.mem_singleton_self (axis F x b)
  obtain ⟨w,r⟩ := execute (W := W) (z := z) p ax
    (tapped_singleton.mpr (by rw [plot_axis]; exact hz.tap hb))
  rw [← r.val ax]
  exact (r.tapped.on_axis ax).norm_le

def room (W : World S v α) (x) : Room S L (W.A x) where
  act := W.action x
  contraction := W.contraction x
  unit := W.norm_unit x
  power := W.power x
  ultra := W.ultra x

lemma Tap.lower_bound (hU : IsCell U) (hz : W.Eval x z)
    {u : F.M} (tap : W.Tap z (rod (F.site u) a))
    (d : ℝ) (hd : ∀ k ∈ U, d+x*k.fst ≤ a+⟪u,k⟫) :
    ‖W.e x F U (W.val x z)‖ ≤ exp (-d) := by
  obtain ⟨b,hb⟩ := hz
  obtain ⟨s,p⟩ := path hU
  have g : W.Tapped F z {rod u a} := tapped_singleton.mpr tap
  have ax := Finset.mem_insert_self (axis F x b) ({rod u a} : Lines F)
  obtain ⟨w,r⟩ := execute p ax (g.with_axis hb)

  rw [← r.val ax]
  have tw : W.Tap w (rod (F.site u) a) := r.tapped (rod u a) (by simp)
  rw [← p.eq] at hd
  exact r.keeps.guard.transport (r.tapped.on_axis ax).eval (by rw [p.eq]; exact p.dichotomy)
    tw.weak d hd

lemma joint (p : Path U s) (hx : W.Eval x z) (hy : W.Eval y z) :
    ∃ w, W.Keeps w x s ∧
      W.Eval x w ∧ W.val x w = W.e x F U (W.val x z) ∧
      W.Eval y w ∧ W.val y w = W.e y F U (W.val y z) := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨b,hy⟩ := hy
  have g : W.Tapped F z {axis F y b} := tapped_singleton.mpr (by rwa [plot_axis])
  let T := ({axis F x a, axis F y b} : Lines F)
  have ax : axis F x a ∈ T := by simp [T]
  have ay : axis F y b ∈ T := by simp [T]
  obtain ⟨w,r⟩ := execute p ax (g.with_axis hx)
  exact ⟨w,r.keeps,(r.tapped.on_axis ax).eval,r.val ax,(r.tapped.on_axis ay).eval,r.val ay⟩

lemma transport_bound (hx : W.Eval x z) (hy : W.Eval y z) (hU : IsCell U)
    {a} (ha : ‖W.e x F U (W.val x z)‖ ≤ exp (-a))
    {b} (hb : ∀ k ∈ U, b+(y-x)*k.fst ≤ a) :
    ‖W.e y F U (W.val y z)‖ ≤ exp (-b) := by
  obtain ⟨s,p⟩ := path hU
  obtain ⟨w,g,ex,hx,ey,hy⟩ := joint p hx hy
  rw [← hx] at ha; rw [← hy]
  have h := ex.weak ha
  rw [← site_core F] at h
  refine g.guard.transport ey (by rw [p.eq]; exact p.dichotomy) h b ?_
  rw [p.eq]
  intro k hk
  rw [real_inner_smul_left,Frame.inner_H]
  linarith only [hb k hk]

lemma transport (hx : W.Eval x z) (hy : W.Eval y z) (hU : IsCell U)
    {d} (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
    ‖W.e y F U (W.val y z)‖ ≤ exp d * ‖W.e x F U (W.val x z)‖ := by
  refine exp_close (P := fun r => _ ≤ exp d * r) (norm_nonneg _)
    (isClosed_le continuous_const (continuous_const.mul continuous_id')) fun a ha => ?_
  rw [← Real.exp_add,show d + -a = -(a-d) by ring]
  exact transport_bound hx hy hU ha.le (fun k hk => by linarith only [hd k hk])

end World
end OAI.NumberTheory.RankCircuits.Virtual
end
end
