import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Glass
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Preadd

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C02.Window.Exact.Amplify -/
noncomputable section FromC02WindowExactAmplify

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02.Cell
open Conjectures.Bsd.SeedC03.HeckeWeil.G SlotsLA
open scoped Classical

variable {I J K L : Slots}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {P : Slots → Type 1} [∀ I, Lattice (P I)] [∀ I, BoundedOrder (P I)]

structure Port (I K : Slots) where
  rows : Slots
  here : rows
  place : rows.prod I ≃ K

namespace Port

def idx (p : Port I K) (i : I) : K := p.place (p.here, i)

def comp (q : Port J K) (p : Port I J) : Port I K where
  rows := q.rows.prod p.rows
  here := (q.here, p.here)
  place := (Equiv.prodAssoc ..).trans
    ((Equiv.prodCongr (.refl q.rows) p.place).trans q.place)

@[simp] lemma idx_comp (q : Port J K) (p : Port I J) (i : I) :
    (q.comp p).idx i = q.idx (p.idx i) := rfl

theorem diamond (p : Port I J) (q : Port I K) :
    ∃ (M : Slots) (a : Port J M) (b : Port K M),
      (a.comp p).idx = (b.comp q).idx := by
  refine ⟨(q.rows.prod p.rows).prod I,
    ⟨q.rows, q.here, (Equiv.prodCongr (.refl _) p.place.symm).trans
      (Equiv.prodAssoc ..).symm⟩,
    ⟨p.rows, p.here, (Equiv.prodCongr (.refl _) q.place.symm).trans
      ((Equiv.prodAssoc ..).symm.trans (Equiv.prodCongr (.prodComm ..) (.refl _)))⟩,
    ?_⟩
  funext i
  rw [idx_comp, idx_comp]
  simp [idx]

def put (p : Port I K) (c : Cell P) (x : P I) : P K :=
  c.perm _ _ p.place (c.pad _ _ p.here x)

variable (V) in
def inRow (J I : Slots) (j : J) : (I → V) →ₗ[ℚ] J × I → V where
  toFun x u := if u.1 = j then x u.2 else 0
  map_add' x y := by funext u; by_cases h : u.1 = j <;> simp [h]
  map_smul' r x := by funext u; by_cases h : u.1 = j <;> simp [h]

@[simp] lemma inRow_apply (j : J) (x : I → V) (a : J) (i : I) :
    inRow V J I j x (a,i) = if a = j then x i else 0 := rfl

lemma inRow_space (j : J) (B : Submodule ℚ (I → V)) :
    B.map (inRow V J I j) = striped V (J.only j B ⊥) := by
  ext y
  rw [mem_striped]
  constructor
  · rintro ⟨x,hx,rfl⟩ a
    by_cases h : a = j
    · simpa [Slots.only, h]
    · simp [Slots.only, h]; rfl
  · intro h
    refine ⟨fun i => y (j,i), by simpa [Slots.only] using h j, ?_⟩
    funext ⟨a,i⟩
    by_cases ha : a = j
    · simp [ha]
    have he : (fun i => y (a,i)) = 0 := by simpa [Slots.only,ha] using h a
    simpa [ha] using congrFun he.symm i

variable (p : Port I K)

variable (V) in

def inc : (I → V) →ₗ[ℚ] K → V :=
  (relabel V p.place).toLinearMap.comp (inRow V p.rows I p.here)

@[simp] lemma inc_idx (x : I → V) (i : I) : p.inc V x (p.idx i) = x i := by
  simp [idx, inc]

lemma inc_off (x : I → V) {k : K} (h : k ∉ Set.range p.idx) : p.inc V x k = 0 := by
  obtain ⟨⟨a,i⟩,rfl⟩ := p.place.surjective k
  have ha : a ≠ p.here := by rintro rfl; exact h ⟨i,rfl⟩
  simp [inc, ha]

lemma inc_inj : Function.Injective (p.inc V) := by
  intro _ _ h
  funext i
  simpa only [inc_idx] using congrFun h (p.idx i)

lemma inc_consistent (q : Port I K) (e : p.idx = q.idx) : p.inc V = q.inc V := by
  refine LinearMap.ext fun x => funext fun k => ?_
  by_cases h : k ∈ Set.range p.idx
  · obtain ⟨i,rfl⟩ := h
    rw [inc_idx, e, inc_idx]
  · rw [p.inc_off _ h, q.inc_off _ (e ▸ h)]

lemma inc_comp (q : Port K L) : (q.comp p).inc V = (q.inc V).comp (p.inc V) := by
  refine LinearMap.ext fun x => funext fun l => ?_
  rw [LinearMap.comp_apply]
  by_cases h : l ∈ Set.range (q.comp p).idx
  · obtain ⟨i,rfl⟩ := h
    rw [inc_idx, idx_comp, inc_idx, inc_idx]
  rw [(q.comp p).inc_off _ h]
  by_cases g : l ∈ Set.range q.idx
  · obtain ⟨k,rfl⟩ := g
    rw [inc_idx, inc_off]
    rintro ⟨i,rfl⟩
    exact h ⟨i,rfl⟩
  · rw [q.inc_off _ g]

end Port

namespace Cover

variable {c : Cell P} (w : c.Cover ⊥ ⊤ V)

lemma witness (x : P I) : ∃ B, w.rel x B := w.total x bot_le le_top

lemma put (p : Port I K) {x : P I} {B} (hx : w.rel x B) :
    w.rel (p.put c x) (B.map (p.inc V)) := by
  rw [Port.inc, Submodule.map_comp, Port.inRow_space]
  refine w.perm _ _ _ (w.stack _ _ fun i => ?_)
  unfold Slots.only
  split
  · exact hx
  · exact w.bot _

include w

lemma perm_symm (e : I ≃ J) (x : P I) :
    c.perm J I e.symm (c.perm I J e x) = x := by
  obtain ⟨B,b⟩ := w.witness x
  apply w.uniq _ b
  have h := w.perm J I e.symm (w.perm I J e b)
  have f : (relabel V e.symm).toLinearMap.comp (relabel V e).toLinearMap = LinearMap.id := by
    ext; simp
  rwa [← Submodule.map_comp, f, Submodule.map_id] at h

lemma perm_mono (e : I ≃ J) : Monotone (c.perm I J e) := by
  intro x y h
  obtain ⟨B,b⟩ := w.witness x
  obtain ⟨D,d⟩ := w.witness y
  have b' := w.inf b d
  rw [inf_eq_left.mpr h] at b'
  exact w.le (w.perm I J e b') (w.perm I J e d) (Submodule.map_mono inf_le_right)

lemma put_inj (g : c.Corner) (p : Port I K) : Function.Injective (p.put c) :=
  ((show Function.LeftInverse _ _ from w.perm_symm p.place).injective).comp
    (g.injective p.rows I p.here)

lemma put_fill (g : c.Corner) (p : Port I K) {y} (h : y ≤ p.put c ⊤) :
    ∃ x, p.put c x = y := by
  have h' := w.perm_mono p.place.symm h
  rw [Port.put, w.perm_symm] at h'
  obtain ⟨x,hx⟩ := g.fill _ _ _ h'
  exact ⟨x, by rw [Port.put,hx]; exact w.perm_symm p.place.symm y⟩

lemma put_consistent (p q : Port I K) (e : p.idx = q.idx) (x : P I) :
    p.put c x = q.put c x := by
  obtain ⟨B,b⟩ := w.witness x
  apply w.uniq (w.put p b)
  rw [p.inc_consistent q e]
  exact w.put q b

lemma put_comp (p : Port I J) (q : Port J K) (x : P I) :
    (q.comp p).put c x = q.put c (p.put c x) := by
  obtain ⟨B,b⟩ := w.witness x
  apply w.uniq (w.put _ b)
  rw [Port.inc_comp, Submodule.map_comp]
  exact w.put q (w.put p b)

lemma put_inf (p : Port I K) (x y : P I) :
    p.put c (x ⊓ y) = p.put c x ⊓ p.put c y := by
  obtain ⟨B,b⟩ := w.witness x
  obtain ⟨D,d⟩ := w.witness y
  apply w.uniq (w.put p (w.inf b d))
  rw [Submodule.map_inf _ p.inc_inj]
  exact w.inf (w.put p b) (w.put p d)

lemma put_sup (p : Port I K) (x y : P I) :
    p.put c (x ⊔ y) = p.put c x ⊔ p.put c y := by
  obtain ⟨B,b⟩ := w.witness x
  obtain ⟨D,d⟩ := w.witness y
  apply w.uniq (w.put p (w.sup b d))
  rw [Submodule.map_sup]
  exact w.sup (w.put p b) (w.put p d)

def Amp (x : P I) (B : Submodule ℚ (I → V)) : Prop :=
  ∃ (K : Slots) (p : Port I K), w.rel (p.put c x) (B.map (p.inc V))

lemma amp {x : P I} {B} (h : w.rel x B) : w.Amp x B :=
  ⟨Slots.two.prod I, ⟨.two,false,.refl _⟩, w.put _ h⟩

lemma bigger {x : P I} {B : Submodule ℚ (I → V)} {p : Port I J}
    (h : w.rel (p.put c x) (B.map (p.inc V))) (q : Port J K) :
    w.rel ((q.comp p).put c x) (B.map ((q.comp p).inc V)) := by
  rw [w.put_comp, Port.inc_comp, Submodule.map_comp]
  exact w.put q h

lemma common {x y : P I} {B D} (hx : w.Amp x B) (hy : w.Amp y D) :
    ∃ (K : Slots) (p : Port I K),
      w.rel (p.put c x) (B.map (p.inc V)) ∧ w.rel (p.put c y) (D.map (p.inc V)) := by
  obtain ⟨_,p,xp⟩ := hx
  obtain ⟨_,q,yq⟩ := hy
  obtain ⟨K,a,b,e⟩ := p.diamond q
  refine ⟨K,a.comp p,w.bigger xp _,?_⟩
  rw [w.put_consistent _ _ e, Port.inc_consistent _ _ e]
  exact w.bigger yq b

lemma amp_total (x : P I) : ∃ B, w.Amp x B :=
  (w.witness x).imp fun _ h => w.amp h

lemma amp_top (I) : w.Amp (⊤ : P I) ⊤ := w.amp (w.top _)
lemma amp_bot (I) : w.Amp (⊥ : P I) ⊥ := w.amp (w.bot _)

lemma amp_inf {x y : P I} {B D} (hx : w.Amp x B) (hy : w.Amp y D) :
    w.Amp (x ⊓ y) (B ⊓ D) := by
  obtain ⟨K,p,b,d⟩ := w.common hx hy
  refine ⟨K,p,?_⟩
  rw [w.put_inf, Submodule.map_inf _ p.inc_inj]
  exact w.inf b d

lemma amp_sup {x y : P I} {B D} (hx : w.Amp x B) (hy : w.Amp y D) :
    w.Amp (x ⊔ y) (B ⊔ D) := by
  obtain ⟨K,p,b,d⟩ := w.common hx hy
  refine ⟨K,p,?_⟩
  rw [w.put_sup, Submodule.map_sup]
  exact w.sup b d

lemma amp_uniq (g : c.Corner) {x y : P I} {B} (hx : w.Amp x B) (hy : w.Amp y B) : x = y := by
  obtain ⟨_,p,b,d⟩ := w.common hx hy
  exact w.put_inj g p (w.uniq b d)

end Cover
end Conjectures.Bsd.BookModel.C02.Cell

end
end
end FromC02WindowExactAmplify

/- C02.Window.Exact.Rectangular -/
noncomputable section FromC02WindowExactRectangular

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02.Cell
open Conjectures.Bsd.SeedC03.HeckeWeil.G SlotsLA
open scoped Classical

variable {I J K L : Slots}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {P : Slots → Type 1} [∀ I, Lattice (P I)] [∀ I, BoundedOrder (P I)]

namespace Port

def Apart (p : Port I K) (q : Port J K) : Prop :=
  ∀ i j, p.idx i ≠ q.idx j

lemma Apart.symm {p : Port I K} {q : Port J K} (h : p.Apart q) : q.Apart p :=
  fun _ _ => Ne.symm (h _ _)

lemma Apart.comp {p : Port I K} {q : Port J K} (h : p.Apart q) (a : Port L I) :
    (p.comp a).Apart q := fun _ _ => h _ _

lemma exists_apart (I J : Slots) : ∃ (K : Slots) (p : Port I K) (q : Port J K), p.Apart q := by
  obtain ⟨i⟩ := I.ne
  obtain ⟨j⟩ := J.ne
  refine ⟨Slots.two.prod (I.prod J),
    ⟨Slots.two.prod J,(false,j),
      (Equiv.prodAssoc ..).trans (Equiv.prodCongr (.refl _) (.prodComm ..))⟩,
    ⟨Slots.two.prod I,(true,i),Equiv.prodAssoc ..⟩, ?_⟩
  intro _ _ h
  exact Bool.false_ne_true (congrArg Prod.fst h)

variable (p : Port I K)

variable (V) in
def project : (K → V) →ₗ[ℚ] I → V where
  toFun y i := y (p.idx i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma project_inc (x : I → V) :
    p.project V (p.inc V x) = x := funext (p.inc_idx x)

lemma eval_inc (φ : V →ₗ[ℚ] ℚ) (x : I → V) (k : K) :
    φ (p.inc V x k) = p.inc ℚ (fun i => φ (x i)) k := by
  by_cases h : k ∈ Set.range p.idx
  · obtain ⟨_,rfl⟩ := h
    rw [inc_idx,inc_idx]
  · rw [p.inc_off _ h,p.inc_off _ h,map_zero]

variable {p} {q : Port J K}

lemma Apart.project_inc (h : p.Apart q) (x : J → V) :
    p.project V (q.inc V x) = 0 := by
  funext i
  refine q.inc_off x ?_
  rintro ⟨j,e⟩
  exact h i j e.symm

namespace Apart

variable (h : p.Apart q) (f : Route I J)

def shear (h : p.Apart q) (f : Route I J) : K.GLQ :=
  LinearEquiv.ofLinearMap
    (LinearMap.id + (q.inc ℚ).comp (f.comp (p.project ℚ)))
    (LinearMap.id - (q.inc ℚ).comp (f.comp (p.project ℚ)))
    (LinearMap.ext fun x => by simp [h.project_inc])
    (LinearMap.ext fun x => by simp [h.project_inc])

lemma expand_shear_inc (x : I → V) :
    expand V (h.shear f).toLinearMap (p.inc V x) =
      p.inc V x + q.inc V (expand V f x) := by
  funext k
  refine dual_ext fun φ => ?_
  simp only [eval_expand, Pi.add_apply, map_add, eval_inc]
  simp [shear]

lemma shear_map (B : Submodule ℚ (I → V)) :
    ((B.map (p.inc V)).map (expand V (h.shear f).toLinearMap) ⊔ Submodule.map (p.inc V) ⊤)
       ⊓ Submodule.map (q.inc V) ⊤ =
      (B.map (expand V f)).map (q.inc V) := by
  ext y
  rw [Submodule.mem_inf,Submodule.mem_sup]
  constructor
  · rintro ⟨⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨t,-,rfl⟩,e⟩,⟨u,-,rfl⟩⟩
    exact ⟨u,⟨x,hx,by
      simpa [h.expand_shear_inc, h.symm.project_inc] using congrArg (q.project V) e⟩,rfl⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,_,⟨-x,trivial,rfl⟩,?_⟩,⟨_,trivial,rfl⟩⟩
    rw [h.expand_shear_inc,map_neg,add_comm (p.inc V x),add_neg_cancel_right]

lemma shear_comap (B : Submodule ℚ (J → V)) :
    ((Submodule.map (p.inc V) ⊤ ⊔ B.map (q.inc V)).map
      (expand V (h.shear f).symm.toLinearMap) ⊓ Submodule.map (p.inc V) ⊤) =
      (B.comap (expand V f)).map (p.inc V) := by
  ext y
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨⟨z,hz,e⟩,⟨x,-,rfl⟩⟩
    obtain ⟨_,⟨t,-,rfl⟩,_,⟨u,hu,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨x,Submodule.mem_comap.mpr ?_,rfl⟩
    have : u = expand V f x := by
      have e' := congrArg (expand V (h.shear f).toLinearMap) e
      rw [expand_apply_symm, h.expand_shear_inc] at e'
      simpa [h.symm.project_inc] using congrArg (q.project V) e'
    exact this ▸ hu
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨_,?_,expand_symm_apply (h.shear f) _⟩,⟨_,trivial,rfl⟩⟩
    rw [h.expand_shear_inc]
    apply Submodule.mem_sup.mpr
    exact ⟨_,⟨_,trivial,rfl⟩,_,⟨_,hx,rfl⟩,rfl⟩

def forward (c : Cell P) (x : P I) : P K :=
  (c.mix K (h.shear f) (p.put c x) ⊔ p.put c ⊤) ⊓ q.put c ⊤

def backward (c : Cell P) (y : P J) : P K :=
  c.mix K (h.shear f).symm (p.put c ⊤ ⊔ q.put c y) ⊓ p.put c ⊤

end Port.Apart

variable {c : Cell P}

namespace Cover
variable (w : c.Cover ⊥ ⊤ V)
variable (g : c.Corner)
variable {p : Port I K} {q : Port J K} (h : p.Apart q) (f : Route I J)

lemma rel_forward {x : P I} {B : Submodule ℚ (I → V)}
    (hx : w.rel (p.put c x) (B.map (p.inc V))) :
    w.rel (h.forward f c x) ((B.map (expand V f)).map (q.inc V)) := by
  rw [← h.shear_map]
  exact w.inf (w.sup (w.mix _ _ hx) (w.put p (w.top _))) (w.put q (w.top _))

lemma rel_backward {y : P J} {B : Submodule ℚ (J → V)}
    (hy : w.rel (q.put c y) (B.map (q.inc V))) :
    w.rel (h.backward f c y) ((B.comap (expand V f)).map (p.inc V)) := by
  rw [← h.shear_comap]
  exact w.inf (w.mix _ _ (w.sup (w.put p (w.top _)) hy)) (w.put p (w.top _))

include g

lemma amp_map (x : P I) : ∃ y, ∀ ⦃B⦄, w.Amp x B → w.Amp y (B.map (expand V f)) := by
  obtain ⟨B,b⟩ := w.witness x
  obtain ⟨K,p,q,h⟩ := Port.exists_apart I J
  obtain ⟨y,hy⟩ := w.put_fill g q (y := h.forward f c x) inf_le_right
  have yb : w.Amp y (B.map (expand V f)) := ⟨_,q,by rw [hy]; exact w.rel_forward h f (w.put p b)⟩
  use y
  rintro D ⟨L,r,d⟩
  obtain ⟨K',p',q',h'⟩ := Port.exists_apart L J
  obtain ⟨z,hz⟩ := w.put_fill g q' (y := (h'.comp r).forward f c x) inf_le_right
  have ze : z = y :=
    w.amp_uniq g ⟨_,q',by rw [hz]; exact w.rel_forward _ f (w.put _ b)⟩ yb
  exact ⟨_,q',by rw [← ze,hz]; exact w.rel_forward _ f (w.bigger d p')⟩

lemma amp_comap (x : P J) : ∃ y, ∀ ⦃B⦄, w.Amp x B → w.Amp y (B.comap (expand V f)) := by
  obtain ⟨B,b⟩ := w.witness x
  obtain ⟨K,p,q,h⟩ := Port.exists_apart J I
  obtain ⟨y,hy⟩ := w.put_fill g q (y := h.symm.backward f c x) inf_le_right
  have yb : w.Amp y (B.comap (expand V f)) := ⟨_,q,by rw [hy]; exact w.rel_backward h.symm f (w.put p b)⟩
  use y
  rintro D ⟨L,r,d⟩
  obtain ⟨K',p',q',h'⟩ := Port.exists_apart L I
  obtain ⟨z,hz⟩ := w.put_fill g q' (y := (h'.comp r).symm.backward f c x) inf_le_right
  have ze : z = y :=
    w.amp_uniq g ⟨_,q',by rw [hz]; exact w.rel_backward _ f (w.put _ b)⟩ yb
  exact ⟨_,q',by rw [← ze,hz]; exact w.rel_backward _ f (w.bigger d p')⟩

end Cover

namespace Model

def exactCover (m : Model c) : c.Cover ⊥ ⊤ m.V where
  rel x B := m.read x = B
  total _ _ _ := ⟨_,rfl⟩
  uniq hx hy :=
    ((m.read_le _ _).mp (hx.trans hy.symm).le).antisymm
      ((m.read_le _ _).mp (hy.trans hx.symm).le)
  top := m.read_top
  bot := m.read_bot
  inf hx hy := by rw [m.read_inf,hx,hy]
  sup hx hy := by rw [m.read_sup,hx,hy]
  stack _ _ _ _ h := by rw [m.read_stack,funext h]
  perm _ _ _ _ _ h := by rw [m.read_perm,h]
  mix _ _ _ _ h := by rw [m.read_mix,h]

variable (m : Model c)
variable {p : Port I K} {q : Port J K} (h : p.Apart q) (f : Route I J)

lemma put_map (x : P I) :
    q.put c (m.map f x) = h.forward f c x :=
  m.exactCover.uniq (m.exactCover.put q (m.read_map f x))
    (m.exactCover.rel_forward h f (m.exactCover.put p rfl))

lemma put_comap (x : P J) :
    p.put c (m.comap f x) = h.backward f c x :=
  m.exactCover.uniq (m.exactCover.put p (m.read_comap f x))
    (m.exactCover.rel_backward h f (m.exactCover.put q rfl))

end Model

namespace Sync
variable {Q : Slots → Type 1} [∀ I, Lattice (Q I)] [∀ I, BoundedOrder (Q I)]
variable {d : Cell Q} {r : ∀ I, P I → Q I → Prop} (s : Sync c d r)
include s

lemma put (p : Port I K) {x y} (h : r I x y) :
    r K (p.put c x) (p.put d y) := by
  refine s.perm _ _ _ (s.stack _ _ fun i => ?_)
  unfold Slots.only
  split
  · exact h
  · exact s.bot _

lemma of_put (m : Model c) (n : Model d) (p : Port I K) {x y}
    (h : r K (p.put c x) (p.put d y)) : r I x y := by
  have ht := s.perm _ _ p.place.symm h
  rw [Port.put,Port.put,m.exactCover.perm_symm,n.exactCover.perm_symm] at ht
  exact s.reflect _ _ _ ht

theorem routes (m : Model c) (n : Model d) : SyncRoutes c d r m n where
  map {I J} f _ _ h := by
    obtain ⟨_,p,q,a⟩ := Port.exists_apart I J
    apply s.of_put m n q
    rw [m.put_map a,n.put_map a]
    exact s.inf (s.sup (s.mix _ _ (s.put p h)) (s.put p (s.top _))) (s.put q (s.top _))
  comap {I J} f _ _ h := by
    obtain ⟨_,p,q,a⟩ := Port.exists_apart I J
    apply s.of_put m n p
    rw [m.put_comap a,n.put_comap a]
    exact s.inf (s.mix _ _ (s.sup (s.put p (s.top _)) (s.put q h))) (s.put p (s.top _))

end Sync
end Conjectures.Bsd.BookModel.C02.Cell

end
end
end FromC02WindowExactRectangular

/- C02.Window.Exact.MatrixSeed -/
noncomputable section FromC02WindowExactMatrixSeed

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02.Cell
open Conjectures.Bsd.SeedC03.HeckeWeil.G SlotsLA
open scoped Classical

variable {I J K L : Slots}
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable {P : Slots → Type 1} [∀ I, Lattice (P I)] [∀ I, BoundedOrder (P I)]

open Builder

namespace MatrixSeed

abbrev pair (I J : Slots) := Slots.of (I ⊕ J)

def fst (I J : Slots) : Route (pair I J) I where
  toFun x i := x (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def snd (I J : Slots) : Route (pair I J) J where
  toFun x j := x (.inr j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inl (I J : Slots) : Route I (pair I J) where
  toFun x := Sum.elim x 0
  map_add' x y := by funext i; cases i <;> simp
  map_smul' r x := by funext i; cases i <;> simp

def inr (I J : Slots) : Route J (pair I J) where
  toFun x := Sum.elim 0 x
  map_add' x y := by funext i; cases i <;> simp
  map_smul' r x := by funext i; cases i <;> simp

def preadd : Preadd Slots Route :=
  { distributeAfter _ _ _ := rfl
    id _ := LinearMap.id
    comp := LinearMap.comp
    plus := pair
    inl := inl
    inr := inr
    fst := fst
    snd := snd
    id_comp _ := rfl
    comp_id _ := rfl
    comp_assoc _ _ _ := rfl
    comp_add _ _ _ := LinearMap.comp_add ..
    fst_inl _ _ := rfl
    fst_inr _ _ := rfl
    snd_inl _ _ := rfl
    snd_inr _ _ := rfl
    biprod _ _ := LinearMap.ext fun _ => funext fun
      | .inl _ => add_zero _
      | .inr _ => zero_add _ }

def scalar (I : Slots) (r : ℚ) : Route I I := r • LinearMap.id

lemma expand_scalar (r : ℚ) (x : I → V) : expand V (scalar I r) x = r • x := by
  funext i
  refine dual_ext fun φ => ?_
  simp [eval_expand,scalar]

def row (K I : Slots) (k : K) : Route (K.prod I) I where
  toFun x i := x (k,i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma expand_row (k : K) (x : K.prod I → V) (i : I) :
    expand V (row K I k) x i = x (k,i) := dual_ext fun φ => eval_expand φ _ x i

structure Fits (s : Seed preadd P) (c : Cell P) : Prop where
  stable (I : Slots) (r : ℚ) (x) : s.map (scalar I r) x ≤ x
  perm (I J : Slots) (e : I ≃ J) (x) :
    c.perm I J e x = s.map (relabel ℚ e).toLinearMap x
  mix (I : Slots) (g : I.GLQ) (x) : c.mix I g x = s.map g.toLinearMap x
  stack (K I : Slots) (x : K → P I) :
    c.stack K I x = Finset.univ.inf (fun k => s.comap (row K I k) (x k))

lemma striped_eq (K I : Slots) (B : K → Submodule ℚ (I → V)) :
    striped V B =
      Finset.univ.inf (fun k => (B k).comap (expand V (row K I k))) := by
  ext x
  have e (k : K) : expand V (row K I k) x = fun i => x (k,i) := funext (expand_row k x)
  simp [Finset.inf_eq_iInf, Submodule.mem_iInf, e]

end MatrixSeed

open MatrixSeed

private lemma expand_zero (x : I → V) :
    expand V (0 : Route I J) x = 0 := by
  ext; simp [expand_apply]

private lemma expand_sub (f g : Route I J) (x : I → V) :
    expand V (f - g) x = expand V f x - expand V g x := by
  ext; simp [expand_apply, sub_smul, Finset.sum_sub_distrib]

private lemma expand_fst (x : pair I J → V) (i : I) :
    expand V (fst I J) x i = x (.inl i) := dual_ext fun φ => eval_expand φ _ x i

private lemma expand_snd (x : pair I J → V) (j : J) :
    expand V (snd I J) x j = x (.inr j) := dual_ext fun φ => eval_expand φ _ x j

namespace Cover
variable {c : Cell P}
variable (w : c.Cover ⊥ ⊤ V) (h : c.Corner)

include h in
private lemma tr_le {x y : P I} {B D}
    (hx : w.Amp x B) (hy : w.Amp y D) (e : B ≤ D) : x ≤ y := by
  have z := w.amp_inf hx hy
  rw [inf_eq_left.mpr e] at z
  exact inf_eq_left.mp (w.amp_uniq h z hx)

include h in
private lemma tr_eq {x y : P I} {B D}
    (hx : w.Amp x B) (hy : w.Amp y D) (e : B = D) : x = y :=
  w.amp_uniq h hx (e ▸ hy)

private def send (h : c.Corner) (f : Route I J) (x : P I) : P J :=
  (w.amp_map h f x).choose

private def back (h : c.Corner) (f : Route I J) (x : P J) : P I :=
  (w.amp_comap h f x).choose

private lemma tr_send (f : Route I J) {x B} (hx : w.Amp x B) :
    w.Amp (w.send h f x) (B.map (expand V f)) :=
  (w.amp_map h f x).choose_spec hx

private lemma tr_back (f : Route I J) {x B} (hx : w.Amp x B) :
    w.Amp (w.back h f x) (B.comap (expand V f)) :=
  (w.amp_comap h f x).choose_spec hx

private lemma tr_gc (f : Route I J) (x : P I) (y : P J) :
    w.send h f x ≤ y ↔ x ≤ w.back h f y := by
  obtain ⟨B,b⟩ := w.amp_total x
  obtain ⟨D,d⟩ := w.amp_total y
  constructor
  · intro e
    have d' := w.amp_sup (w.tr_send h f b) d
    rw [sup_eq_right.mpr e] at d'
    exact w.tr_le h b (w.tr_back h f d') (Submodule.map_le_iff_le_comap.mp le_sup_left)
  · intro e
    have b' := w.amp_inf b (w.tr_back h f d)
    rw [inf_eq_left.mpr e] at b'
    exact w.tr_le h (w.tr_send h f b') d (Submodule.map_le_iff_le_comap.mpr inf_le_right)

private def seed (w : c.Cover ⊥ ⊤ V) (h : c.Corner) : Seed preadd P where
  map := w.send h
  comap := w.back h
  gc := w.tr_gc h
  map_id x := by
    obtain ⟨B,b⟩ := w.amp_total x
    refine w.tr_eq h (w.tr_send h LinearMap.id b) b ?_
    rw [expand_id,Submodule.map_id]
  map_comp f g x := by
    obtain ⟨B,b⟩ := w.amp_total x
    refine w.tr_eq h (w.tr_send h (f.comp g) b) (w.tr_send h f (w.tr_send h g b)) ?_
    rw [expand_comp,Submodule.map_comp]
  map_zero I J x := by
    obtain ⟨B,b⟩ := w.amp_total x
    refine w.tr_eq h (w.tr_send h 0 b) (w.amp_bot _) ?_
    have z : expand V (0 : Route I J) = 0 := LinearMap.ext expand_zero
    rw [z,Submodule.map_zero]
  map_sub f g x := by
    obtain ⟨B,b⟩ := w.amp_total x
    refine w.tr_le h (w.tr_send h (f-g) b)
      (w.amp_sup (w.tr_send h f b) (w.tr_send h g b)) ?_
    rintro _ ⟨t,ht,rfl⟩
    rw [expand_sub]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_,ht,rfl⟩)
      (Submodule.mem_sup_right ⟨_,ht,rfl⟩)

private lemma seed_pb : (w.seed h).WeakPB := by
  intro I J K f g x y cmp
  let p := fst I J
  let q := snd I J
  let test := f.comp p - g.comp q
  let z := w.back h p x ⊓ (w.back h q y ⊓ w.back h test ⊥)
  refine ⟨pair I J,p,q,z,le_antisymm ((w.tr_gc ..).mpr inf_le_left) ?_,
    (w.tr_gc ..).mpr (inf_le_right.trans inf_le_left),
    bot_unique ((w.tr_gc ..).mpr (inf_le_right.trans inf_le_right))⟩
  have e : x ⊓ w.back h f (w.send h g y) = x := inf_eq_left.mpr ((w.tr_gc ..).mp cmp)
  rw [← e]
  obtain ⟨B,b⟩ := w.amp_total x
  obtain ⟨D,d⟩ := w.amp_total y
  refine w.tr_le h (w.amp_inf b (w.tr_back h f (w.tr_send h g d)))
    (w.tr_send h p (w.amp_inf (w.tr_back h p b)
      (w.amp_inf (w.tr_back h q d) (w.tr_back h test (w.amp_bot _))))) ?_
  rintro u ⟨hu,v,hv,t⟩
  let a := Sum.elim u v
  have pa : expand V p a = u := funext (expand_fst a)
  have qa : expand V q a = v := funext (expand_snd a)
  refine ⟨a,⟨Submodule.mem_comap.mpr (pa ▸ hu),Submodule.mem_comap.mpr (qa ▸ hv),
    Submodule.mem_comap.mpr ?_⟩,pa⟩
  rw [Submodule.mem_bot]
  unfold test
  rw [expand_sub (I := pair I J)]
  simp [expand_comp,pa,qa,t]

private lemma tr_fin {α : Type} {x : α → P I} {B} (hx : ∀ a, w.Amp (x a) (B a)) (s : Finset α) :
    w.Amp (s.inf x) (s.inf B) := by
  induction s using Finset.induction_on with
  | empty => exact w.amp_top _
  | insert _ _ _ ih =>
    rw [Finset.inf_insert,Finset.inf_insert]
    exact w.amp_inf (hx _) ih

private lemma seed_fits : Fits (w.seed h) c where
  stable I r x := by
    obtain ⟨B,b⟩ := w.amp_total x
    refine w.tr_le h (w.tr_send h _ b) b ?_
    rintro _ ⟨u,hu,rfl⟩
    rw [expand_scalar]
    exact B.smul_mem r hu
  perm I J e x := by
    obtain ⟨B,b⟩ := w.witness x
    refine w.tr_eq h (w.amp (w.perm I J e b)) (w.tr_send h _ (w.amp b)) ?_
    rw [expand_relabel]
  mix I g x := by
    obtain ⟨B,b⟩ := w.witness x
    exact w.amp_uniq h (w.amp (w.mix I g b)) (w.tr_send h _ (w.amp b))
  stack K I x := by
    choose B b using fun k => w.witness (x k)
    exact w.tr_eq h (w.amp (w.stack K I b))
      (w.tr_fin (fun k => w.tr_back h _ (w.amp (b k))) _) (striped_eq K I B)

include w h in
theorem exists_seed : ∃ s : Seed preadd P, s.WeakPB ∧ Fits s c :=
  ⟨w.seed h,w.seed_pb h,w.seed_fits h⟩

end Cover
end Conjectures.Bsd.BookModel.C02.Cell

end
end
end FromC02WindowExactMatrixSeed

/- C02.Window.Exact.Representation -/
noncomputable section FromC02WindowExactRepresentation

noncomputable section
namespace Conjectures.Bsd.BookModel.C02.Cell
open Conjectures.Bsd.SeedC03.HeckeWeil.G SlotsLA
open scoped Classical

variable {I J K L : Slots}
variable {P : Slots → Type 1} [∀ I, Lattice (P I)] [∀ I, BoundedOrder (P I)]

open MatrixSeed Builder

namespace Coordinates

abbrev one := Slots.of Unit

variable {s : Seed preadd P} (m : Seed.Model.{1,0,1,1} s)

lemma act_act (f : Route J K) (g : Route I J) (x) :
    m.act f (m.act g x) = m.act (f.comp g) x := m.act_act f g x

lemma act_id (x : m.El I) : m.act (LinearMap.id : Route I I) x = x :=
  DFunLike.congr_fun (m.act_id _) x

local instance : Module ℚ (m.El one) :=
  { add_smul r t x := by
      change m.act (scalar _ (r+t)) x = _
      rw [scalar, add_smul, m.act_add]
      rfl
    smul r := m.act (scalar _ r)
    smul_add r := map_add (m.act _)
    smul_zero _ := map_zero (m.act _)
    one_smul x := by
      change m.act (scalar _ 1) x = x
      rw [scalar, one_smul, act_id]
    mul_smul r t x := by
      change m.act (scalar _ (r*t)) x = m.act (scalar _ r) (m.act (scalar _ t) x)
      have mul : scalar one (r*t) = (scalar one r).comp (scalar one t) :=
        LinearMap.ext fun y => mul_smul r t y
      rw [act_act, mul]
    zero_smul x := by
      change m.act (scalar _ 0) x = _
      rw [scalar, zero_smul, m.act_zero]
      rfl }

def single (i : I) : Route one I where
  toFun x := Pi.single i (x ())
  map_add' x y := by funext j; by_cases h : j = i <;> simp [h]
  map_smul' c x := by funext j; by_cases h : j = i <;> simp [h]

def proj (i : I) : Route I one where
  toFun x _ := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma single_proj (I : Slots) :
    ∑ i : I, (single i).comp (proj i) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply]
  exact Finset.univ_sum_single x

lemma proj_single (i j : I) :
    (proj i).comp (single j) = if i = j then LinearMap.id else 0 := by
  apply LinearMap.ext
  intro x
  funext t
  cases t
  by_cases h : i = j <;> simp [h, proj, single]

lemma act_sum (f : I → Route J K) (x : m.El J) :
    ∑ i, m.act (f i) x = m.act (∑ i, f i) x := by
  let e : Route J K →+ m.El K :=
    AddMonoidHom.mk' (fun f => m.act f x) fun f g => DFunLike.congr_fun (m.act_add f g) x
  exact (map_sum e f Finset.univ).symm

def coord (I : Slots) : m.El I ≃+ (I → m.El one) where
  toFun x i := m.act (proj i) x
  invFun y := ∑ i, m.act (single i) (y i)
  left_inv x := by
    simp only [act_act]
    rw [act_sum, single_proj, act_id]
  right_inv y := by
    funext i
    simp only [map_sum, act_act]
    rw [Finset.sum_eq_single i]
    · rw [proj_single, ite_eq_left rfl, act_id]
    · intro j _ h
      rw [proj_single, ite_eq_right (Ne.symm h), m.act_zero]
      rfl
    · simp
  map_add' x y := funext fun _ => map_add _ x y

lemma proj_comp (f : Route I J) (j : J) :
    (proj j).comp f = ∑ i, (scalar one (f (Pi.single i 1) j)).comp (proj i) := by
  refine LinearMap.ext fun x => funext fun _ => ?_
  rw [LinearMap.sum_apply,Finset.sum_apply]
  have e := expand_apply ℚ f x j
  rw [expand_rat] at e
  exact e

lemma coord_act (f : Route I J) (x : m.El I) :
    coord m J (m.act f x) = expand (m.El one) f (coord m I x) := by
  funext j
  rw [expand_apply]
  change m.act (proj j) (m.act f x) = _
  rw [act_act, proj_comp, ← act_sum]
  exact Finset.sum_congr rfl fun i _ => (act_act ..).symm

variable {c : Cell P} (h : Fits s c)

def space (h : Fits s c) (u : P I) : Submodule ℚ (I → m.El one) :=
  { add_mem' := AddSubgroup.add_mem _
    carrier := (m.sub u).map (coord m I).toAddMonoidHom
    zero_mem' := AddSubgroup.zero_mem _
    smul_mem' r := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨m.act (scalar I r) x, m.sub_mono (h.stable I r u) (m.act_mem_map _ hx),
        (coord_act m (scalar I r) x).trans (expand_scalar _ _)⟩ }
lemma mem_space (x : m.El I) (u : P I) :
    coord m I x ∈ space m h u ↔ x ∈ m.sub u := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact (coord m I).injective e ▸ hy
  · exact fun hx => ⟨_,hx,rfl⟩

lemma space_inf (u v : P I) :
    space m h (u ⊓ v) = space m h u ⊓ space m h v := by
  ext x
  obtain ⟨x,rfl⟩ := (coord m I).surjective x
  rw [Submodule.mem_inf,mem_space,mem_space,mem_space,m.sub_inf]
  rfl

lemma space_top (I) : space m h (⊤ : P I) = ⊤ := by
  ext x
  obtain ⟨x,rfl⟩ := (coord m I).surjective x
  simp [mem_space]

lemma space_le (u v : P I) : space m h u ≤ space m h v ↔ u ≤ v := by
  rw [← m.sub_le]
  refine ⟨fun a x hx => (mem_space m h x v).mp (a ((mem_space m h x u).mpr hx)), ?_⟩
  rintro a _ ⟨x,hx,rfl⟩
  exact ⟨x,a hx,rfl⟩

lemma space_comap (f : Route I J) (u) :
    space m h (s.comap f u) = (space m h u).comap (expand (m.El one) f) := by
  ext x
  obtain ⟨x,rfl⟩ := (coord m I).surjective x
  rw [Submodule.mem_comap,← coord_act,mem_space,mem_space,m.sub_comap]
  rfl

lemma space_map (f : Route I J) (u) :
    space m h (s.map f u) = (space m h u).map (expand (m.El one) f) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [m.sub_map] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨coord m I y, (mem_space ..).mpr hy,(coord_act ..).symm⟩
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨m.act f y,m.act_mem_map f hy,coord_act m f y⟩

lemma space_inf_fin {α : Type} (d : Finset α) (u : α → P I) :
    space m h (d.inf u) = d.inf (fun a => space m h (u a)) := by
  induction d using Finset.induction_on with
  | empty => exact space_top m h I
  | insert _ _ _ ih => rw [Finset.inf_insert,space_inf,ih,Finset.inf_insert]

def realize (m : Seed.Model.{1,0,1,1} s) (h : Fits s c) : Model c where
  V := m.El one
  read := space m h
  map := s.map
  comap := s.comap
  read_le := space_le m h
  read_bot I := by
    ext x
    obtain ⟨x,rfl⟩ := (coord m I).surjective x
    simp [mem_space]
  read_top := space_top m h
  read_inf := space_inf m h
  read_sup {I} u v := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      rw [m.sub_sup] at hx
      obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hx
      exact Submodule.mem_sup.mpr ⟨_, (mem_space ..).mpr ha,_, (mem_space ..).mpr hb,
        (map_add (coord m I) a b).symm⟩
    · exact sup_le ((space_le ..).mpr le_sup_left) ((space_le ..).mpr le_sup_right)
  read_map := space_map m h
  read_comap := space_comap m h
  read_perm I J e u := by rw [h.perm,space_map,expand_relabel]
  read_mix I g u := by rw [h.mix,space_map]
  read_stack K I u := by
    rw [h.stack,space_inf_fin,striped_eq]
    exact Finset.inf_congr rfl fun _ _ => space_comap ..

end Coordinates

theorem exactTheory : ExactTheory where
  model win g := by
    obtain ⟨_,_,_,⟨w⟩⟩ := win
    obtain ⟨_,pb,h⟩ := w.exists_seed g
    obtain ⟨m,_⟩ := pb.exists_model
    exact ⟨Coordinates.realize m h⟩
  sync m n s := s.routes m n

end Conjectures.Bsd.BookModel.C02.Cell

end
end FromC02WindowExactRepresentation
