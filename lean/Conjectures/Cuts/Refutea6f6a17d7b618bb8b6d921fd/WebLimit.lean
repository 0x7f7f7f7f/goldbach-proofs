import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.LimitSpace
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Registers
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.WebGeometry
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows2

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- HW.G.UP -/
noncomputable section FromHWGUP

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Filter

variable {ι : Type*}

structure Patch (U : Ultrafilter ι) where
  on : ι → Prop
  often : ∀ᶠ i in U, on i

variable {U : Ultrafilter ι}

instance : CoeFun (Patch U) (fun _ => ι → Prop) := ⟨Patch.on⟩

instance : Top (Patch U) := ⟨⟨fun _ => True, Eventually.of_forall fun _ => trivial⟩⟩

instance : Min (Patch U) :=
  ⟨fun p q => ⟨fun i => p i ∧ q i, p.often.and q.often⟩⟩

abbrev Patch.Sec (p : Patch U) (X : ι → Type*) := ∀ i, p i → X i

namespace UP

def rel (U : Ultrafilter ι) (X : ι → Type*) :
    Setoid (Σ p : Patch U, p.Sec X) where
  r a b := ∀ᶠ i in U, ∀ h k, a.2 i h = b.2 i k
  iseqv := {
    refl := fun _ => Eventually.of_forall fun _ _ _ => rfl
    symm := fun h => h.mono fun _ h _ _ => (h _ _).symm
    trans := fun {_ b _} h k =>
      (b.1.often.and (h.and k)).mono fun _ ⟨z, e, f⟩ _ _ => (e _ z).trans (f z _)
  }

end UP

def UP (U : Ultrafilter ι) (X : ι → Type*) := Quotient (UP.rel U X)

namespace UP

variable {X : ι → Type*} {Y : ι → Type*} {Z : ι → Type*}

def mk (p : Patch U) (x : p.Sec X) : UP U X :=
  Quotient.mk (rel U X) ⟨p, x⟩

def all (U : Ultrafilter ι) (x : ∀ i, X i) : UP U X :=
  mk ⊤ fun i _ => x i

instance [∀ i, Nonempty (X i)] : Nonempty (UP U X) :=
  ⟨all U (fun _ => Classical.choice inferInstance)⟩

variable {p q : Patch U}

lemma mk_eq {x : p.Sec X} {y : q.Sec X} :
    mk p x = mk q y ↔ ∀ᶠ i in U, ∀ h k, x i h = y i k :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

lemma all_mk (p : Patch U) (x : ∀ i, X i) :
    all U x = mk p (fun i _ => x i) :=
  mk_eq.mpr (Eventually.of_forall fun _ _ _ => rfl)

lemma all_eq {x y : ∀ i, X i} :
    all U x = all U y ↔ ∀ᶠ i in U, x i = y i :=
  ⟨fun h => (mk_eq.mp h).mono fun _ e => e trivial trivial,
    fun h => mk_eq.mpr (h.mono fun _ e _ _ => e)⟩

lemma cases {P : UP U X → Prop} (a : UP U X) (h : ∀ p x, P (mk p x)) : P a :=
  Quotient.inductionOn a (fun _ => h _ _)

lemma cases₂ {P : UP U X → UP U Y → Prop} (a : UP U X) (b : UP U Y)
    (h : ∀ p x y, P (mk p x) (mk p y)) : P a b := by
  cases a using UP.cases; cases b using UP.cases; rename_i p x q y
  have ea : mk p x = mk (p ⊓ q) (fun i h => x i h.1) :=
    mk_eq.mpr (Eventually.of_forall fun _ _ _ => rfl)
  have eb : mk q y = mk (p ⊓ q) (fun i h => y i h.2) :=
    mk_eq.mpr (Eventually.of_forall fun _ _ _ => rfl)
  rw [ea, eb]
  exact h ..

lemma all_surjective [∀ i, Nonempty (X i)] :
    Function.Surjective (all U : _ → UP U X) := by
  classical
  intro a; cases a using UP.cases; rename_i p x
  refine ⟨fun i => if h : p i then x i h else Classical.choice inferInstance, ?_⟩
  exact mk_eq.mpr (Eventually.of_forall fun _ _ h => dite_eq_left h)

lemma mk_surjective [∀ i, Nonempty (X i)] (p : Patch U) :
    Function.Surjective (mk p : _ → UP U X) := by
  intro a
  obtain ⟨x, rfl⟩ := all_surjective a
  exact ⟨_, (all_mk p x).symm⟩

instance [∀ i, Subsingleton (X i)] : Subsingleton (UP U X) where
  allEq a b := by
    cases a using UP.cases; cases b using UP.cases
    exact mk_eq.mpr (Eventually.of_forall fun _ _ _ => Subsingleton.elim ..)

def map (f : ∀ i, X i → Y i) : UP U X → UP U Y :=
  Quotient.lift
    (fun a => mk a.1 fun i h => f i (a.2 i h))
    (fun _ _ h => mk_eq.mpr ((show ∀ᶠ _ in (U : Filter ι), _ from h).mono
      (fun i e _ _ => congrArg (f i) (e ..))))

@[simp] lemma map_mk (f : ∀ i, X i → Y i) (p : Patch U) (x : p.Sec X) :
    map f (mk p x) = mk p (fun i h => f i (x i h)) := rfl

@[simp] lemma map_all (f : ∀ i, X i → Y i) (x : ∀ i, X i) :
    map f (all U x) = all U (fun i => f i (x i)) := rfl

def map₂ (f : ∀ i, X i → Y i → Z i) : UP U X → UP U Y → UP U Z :=
  Quotient.lift₂
    (fun a b => mk (a.1 ⊓ b.1) fun i h => f i (a.2 i h.1) (b.2 i h.2))
    (by
      intro a b a' b' h k
      refine mk_eq.mpr ?_
      change ∀ᶠ i in (U : Filter ι), _ at h k
      filter_upwards [h, k] with i hi ki
      intro s t
      rw [hi _ t.1, ki _ t.2])

@[simp] lemma map₂_mk (f : ∀ i, X i → Y i → Z i) (p : Patch U)
    (x : p.Sec X) (y : p.Sec Y) :
    map₂ f (mk p x) (mk p y) = mk p (fun i h => f i (x i h) (y i h)) := by
  change mk (p ⊓ p) _ = _
  exact mk_eq.mpr (Eventually.of_forall fun _ _ _ => rfl)

@[simp] lemma map₂_all (f : ∀ i, X i → Y i → Z i) (x : ∀ i, X i) (y : ∀ i, Y i) :
    map₂ f (all U x) (all U y) = all U (fun i => f i (x i) (y i)) :=
  map₂_mk ..

def project {J : Type*} (a : UP U (fun i => J → X i)) : J → UP U X :=
  fun j => map (fun _ x => x j) a

lemma project_mk {J : Type*} (p : Patch U) (x : ∀ i, p i → J → X i) :
    project (mk p x) = fun j => mk p (fun i h => x i h j) := rfl

variable {J : Type*} [Finite J]

lemma project_bijective :
    Function.Bijective (project : UP U (fun i => J → X i) → _) := by
  constructor
  · intro a b
    cases a using UP.cases; cases b using UP.cases
    rename_i p x q y
    rw [project_mk, project_mk, funext_iff]
    simp only [mk_eq]
    intro h
    filter_upwards [eventually_all.mpr h] with i hi
    intro s t
    funext j
    exact hi j s t
  · intro g
    have mkable (a : UP U X) : ∃ p x, mk p x = a := by cases a using UP.cases; exact ⟨_, _, rfl⟩
    choose p x h using fun j => mkable (g j)
    let q : Patch U := ⟨fun i => ∀ j, p j i, eventually_all.mpr fun j => (p j).often⟩
    refine ⟨mk q (fun i h j => x j i (h j)), ?_⟩
    rw [project_mk]
    funext j
    rw [← h j]
    exact mk_eq.mpr (Eventually.of_forall fun _ _ _ => rfl)

def collect : (J → UP U X) → UP U (fun i => J → X i) :=
  (Equiv.ofBijective project project_bijective).symm

@[simp] lemma collect_mk (p : Patch U) (x : J → p.Sec X) :
    collect (fun j => mk p (x j)) = mk p (fun i h j => x j i h) :=
  (Equiv.symm_apply_eq _).mpr rfl

lemma exists_batch (g : J → UP U X) :
    ∃ (p : Patch U) (x : J → p.Sec X), g = fun j => mk p (x j) := by
  obtain ⟨z, rfl⟩ := project_bijective.2 g
  cases z using UP.cases
  rename_i p x
  exact ⟨p, fun j i h => x i h j, rfl⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.G.UP

end
end
end FromHWGUP

/- HW.G.UFrame -/
noncomputable section FromHWGUFrame

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace Ultra

open Filter

variable {ι : Type 1} (U : Ultrafilter ι) (F : ι → Frame)

namespace Aux

abbrev Reg := ∀ i, (F i)
abbrev Ω := ∀ i, (F i).Ω

variable {F}

abbrev box (A B : Reg F) : Reg F := fun i => (Frame.box _ (A i) (B i))
abbrev Gs (A B : Reg F) := UP U fun i => (Frame.Gate _ (A i) (B i))
abbrev L (A : Reg F) (ω : Ω F) := UP U fun i => (F i).L (A i) (ω i)

variable {U} {A B C D : Reg F} {ω : Ω F}

def pack : L U A ω × L U B ω ≃ L U (box A B) ω where
  toFun ab := UP.map₂ (fun i a b => (F i).pack (a, b)) ab.1 ab.2
  invFun z := (UP.map (fun i z => ((F i).pack.symm z).1) z,
               UP.map (fun i z => ((F i).pack.symm z).2) z)
  left_inv := by
    rintro ⟨a, b⟩
    induction a, b using UP.cases₂
    simp
  right_inv z := by cases z using UP.cases; simp

lemma pack_mk (p : Patch U)
    (a : p.Sec (fun i => (F i).L (A i) (ω i)))
    (b : p.Sec (fun i => (F i).L (B i) (ω i))) :
    pack (UP.mk p a, UP.mk p b) =
      UP.mk p (fun i h => (F i).pack (a i h, b i h)) := by simp [pack]

def eval (g : Gs U A B) (ω : Ω F) : L U A ω ≃ L U B ω where
  toFun := UP.map₂ (fun i g x => (F i).eval g (ω i) x) g
  invFun := UP.map₂ (fun i g y => ((F i).eval g (ω i)).symm y) g
  left_inv x := by induction g, x using UP.cases₂; simp
  right_inv y := by induction g, y using UP.cases₂; simp

lemma eval_mk (p : Patch U) (g : p.Sec (fun i => (Frame.Gate _ (A i) (B i))))
    (x : p.Sec (fun i => (F i).L (A i) (ω i))) :
    eval (UP.mk p g) ω (UP.mk p x) =
      UP.mk p (fun i h => (F i).eval (g i h) (ω i) (x i h)) := by simp [eval]

lemma faithful (g k : Gs U A B)
    (eq : ∀ ω x, eval g ω x = eval k ω x) : g = k := by
  induction g, k using UP.cases₂
  rename_i p g k
  rw [UP.mk_eq]

  have h (i : ι) : ∃ (w : (F i).Ω) (x : (F i).L (A i) w),
      ∀ s : p i, (F i).eval (g i s) w x = (F i).eval (k i s) w x → g i s = k i s := by
    by_contra! bad
    have w : (F i).Ω := Classical.choice inferInstance
    obtain ⟨s, _, ne⟩ := bad w (Classical.choice inferInstance)
    apply ne
    exact (F i).faithful fun w a => (bad w a).choose_spec.1
  choose w x good using h
  specialize eq w (UP.mk p fun i _ => x i)
  rw [eval_mk, eval_mk, UP.mk_eq] at eq
  exact eq.mono fun i h s t => good i s (h s t)

lemma all_labels (p : Patch U) (P : L U A ω → Prop) :
    (∀ x, P x) ↔ ∀ y, P (UP.mk p y) :=
  (UP.mk_surjective p).forall

end Aux

open Aux

@[local simp] alias pack_mk_rule := pack_mk
@[local simp] alias eval_mk_rule := eval_mk

abbrev frame : Frame where
  Reg := Reg F
  box := box
  unit := fun i => (F i).unit
  Gate := Gs U
  Ω := Ω F
  L := L U
  pack := pack
  eval := eval
  faithful h := faithful _ _ h
  id A := UP.all U fun i => (F i).id (A i)
  inv := UP.map fun _ g => (Frame.inv _ g)
  seq := UP.map₂ fun _ g h => (Frame.seq _ g h)
  par := UP.map₂ fun _ g h => (Frame.par _ g h)
  swap A B := UP.all U fun i => (F i).swap (A i) (B i)
  assoc A B C := UP.all U fun i => (F i).assoc (A i) (B i) (C i)
  unitor A := UP.all U fun i => (F i).unitor (A i)
  eval_id := by
    intro A ω
    rw [all_labels ⊤]
    simp [UP.all]
  eval_inv := by
    intro A B g ω
    apply Equiv.ext
    intro x
    induction g, x using UP.cases₂
    simp [eval, Frame.eval_inv]
  eval_seq := by
    intro A B C g k ω
    induction g, k using UP.cases₂
    rename_i p g k
    rw [all_labels p]
    simp
  eval_par := by
    intro A B C D g k ω
    induction g, k using UP.cases₂
    rename_i p g k
    simp [all_labels p]
  eval_swap := by intro A B ω; simp [all_labels ⊤, UP.all]
  eval_assoc := by intro A B C ω; simp [all_labels ⊤, UP.all]
  eval_unitor := by intro A ω; simp [all_labels ⊤, UP.all]

variable {U F} {A B C D : frame U F}

abbrev Sections (p : Patch U) (A B : frame U F) :=
  p.Sec fun i => (Frame.Gate _ (A i) (B i))

def gate (p : Patch U) (g : Sections p A B) : (Frame.Gate _ A B) :=
  UP.mk p g

def total (U : Ultrafilter ι) {A B : frame U F} (g : ∀ i, (Frame.Gate _ (A i) (B i))) : (Frame.Gate _ A B) :=
  gate ⊤ fun i _ => g i

lemma gate_cases {P : ((Frame.Gate _ A B)) → Prop} (f : (Frame.Gate _ A B))
    (h : ∀ p g, P (gate p g)) : P f :=
  UP.cases f h

lemma gate_cases₂ {P : ((Frame.Gate _ A B)) → ((Frame.Gate _ C D)) → Prop}
    (f : (Frame.Gate _ A B)) (k : (Frame.Gate _ C D))
    (h : ∀ p g k, P (gate p g) (gate p k)) : P f k :=
  UP.cases₂ f k h

lemma gate_eq {p q : Patch U} {g : Sections p A B} {k : Sections q A B} :
    gate p g = gate q k ↔ ∀ᶠ i in U, ∀ s t, g i s = k i t :=
  UP.mk_eq

lemma total_gate (p : Patch U) (g : ∀ i, (Frame.Gate _ (A i) (B i))) :
    total U g = gate p (fun i _ => g i) :=
  UP.all_mk p g

lemma total_eq {g k : ∀ i, (Frame.Gate _ (A i) (B i))} :
    total U g = total U k ↔ ∀ᶠ i in U, g i = k i :=
  UP.all_eq

lemma id_total (A : frame U F) :
    (frame U F).id A = total U (fun i => (F i).id (A i)) := rfl

lemma swap_total (A B : frame U F) :
    (frame U F).swap A B = total U (fun i => (F i).swap (A i) (B i)) := rfl

lemma assoc_total (A B C : frame U F) :
    (frame U F).assoc A B C = total U (fun i => (F i).assoc (A i) (B i) (C i)) := rfl

lemma unitor_total (A : frame U F) :
    (frame U F).unitor A = total U (fun i => (F i).unitor (A i)) := rfl

lemma inv_gate (p : Patch U) (g : Sections p A B) :
    (Frame.inv _ (gate p g)) = gate p (fun i s => (Frame.inv _ (g i s))) := rfl

lemma seq_gate (p : Patch U) (g : Sections p A B) (h : Sections p B C) :
    (Frame.seq _ (gate p g) (gate p h)) = gate p (fun i s => (Frame.seq _ (g i s) (h i s))) :=
  UP.map₂_mk (fun _ x y => (Frame.seq _ x y)) p g h

lemma par_gate (p : Patch U) (g : Sections p A B) (h : Sections p C D) :
    (Frame.par _ (gate p g) (gate p h)) = gate p (fun i s => (Frame.par _ (g i s) (h i s))) :=
  UP.map₂_mk (fun _ x y => (Frame.par _ x y)) p g h

lemma inv_total (g : ∀ i, (Frame.Gate _ (A i) (B i))) :
    (Frame.inv _ (total U g)) = total U (fun i => (Frame.inv _ (g i))) := rfl

lemma seq_total (g : ∀ i, (Frame.Gate _ (A i) (B i))) (h : ∀ i, (Frame.Gate _ (B i) (C i))) :
    (Frame.seq _ (total U g) (total U h)) = total U (fun i => (Frame.seq _ (g i) (h i))) :=
  seq_gate ⊤ _ _

lemma par_total (g : ∀ i, (Frame.Gate _ (A i) (B i))) (h : ∀ i, (Frame.Gate _ (C i) (D i))) :
    (Frame.par _ (total U g) (total U h)) = total U (fun i => (Frame.par _ (g i) (h i))) :=
  par_gate ⊤ _ _

section

@[local simp] alias id_total_rule := id_total
@[local simp] alias swap_total_rule := swap_total
@[local simp] alias assoc_total_rule := assoc_total
@[local simp] alias unitor_total_rule := unitor_total
@[local simp] alias inv_total_rule := inv_total
@[local simp] alias seq_total_rule := seq_total
@[local simp] alias par_total_rule := par_total

lemma shuffle_total (A B C D : frame U F) :
    (frame U F).shuffle A B C D =
      total U (fun i => (F i).shuffle (A i) (B i) (C i) (D i)) := by
  simp [Frame.shuffle]
  rfl

abbrev into (U : Ultrafilter ι) {G : Frame}
    (r : ∀ i, Recode G (F i)) : Recode G (frame U F) where
  obj A i := r i A
  map g := total U fun i => (r i).map g
  zip A B := total U fun i => (r i).zip A B
  start := total U fun i => (r i).start
  map_id A := by rw [id_total]; exact total_eq.mpr (Eventually.of_forall fun i => (r i).map_id A)
  map_seq g h := by
    rw [seq_total]; exact total_eq.mpr (Eventually.of_forall fun i => (r i).map_seq g h)
  zip_par g h := by
    rw [par_total, seq_total, seq_total]
    exact total_eq.mpr (Eventually.of_forall fun i => (r i).zip_par g h)
  zip_swap A B := by
    rw [swap_total, seq_total, seq_total]
    exact total_eq.mpr (Eventually.of_forall fun i => (r i).zip_swap A B)
  zip_assoc A B C := by
    rw [assoc_total, id_total, id_total, par_total, par_total, seq_total, seq_total,
      seq_total, seq_total]
    exact total_eq.mpr (Eventually.of_forall fun i => (r i).zip_assoc A B C)
  zip_unitor A := by
    rw [unitor_total, id_total, par_total, seq_total, seq_total]
    exact total_eq.mpr (Eventually.of_forall fun i => (r i).zip_unitor A)

end

abbrev diag (U : Ultrafilter ι) (G : Frame) :
    Recode G (frame U fun _ => G) :=
  into U (fun _ => Recode.refl G)

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra

end
end
end FromHWGUFrame

/- HW.G.UWeb -/
noncomputable section FromHWGUWeb

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT UL
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter

lemma lim_eq_of_ae
    {ι : Type*} {U : Ultrafilter ι} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {o x y : ∀ i, X i} {a b : UL U o}
    (hx : Lim x a) (hy : Lim y b) (h : ∀ᶠ i in U, x i = y i) : a = b :=
  (hx.congr h).unique hy

end Conjectures.Bsd.SeedC03.HeckeWeil.G
alias Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.UL.Lim.eq_of_ae := Conjectures.Bsd.SeedC03.HeckeWeil.G.lim_eq_of_ae

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra
open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT UL Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter

variable {ι : Type 1} {U : Ultrafilter ι} {F : ι → Frame}
variable {W : ∀ i, Web (F i)} {A B : frame U F}

def move (p : Patch U) (g : Sections p A B) (i : ι) (x : W i (A i)) : W i (B i) := by
  classical
  exact if h : p i then (Web.act _ (g i h) x) else 0

lemma move_on {p : Patch U} (g : Sections p A B) {i} (hi : p i) (x : W i (A i)) :
    move p g i x = (Web.act _ (g i hi) x) := by simp [move, hi]

namespace Aux

abbrev Pt (W : ∀ i, Web (F i)) (A : frame U F) := AR.Ultra U fun i => W i (A i)

variable {x : ∀ i, W i (A i)} {a : Pt W A} {y : ∀ i, W i (B i)} {b : Pt W B}

lemma lim_move (hx : Lim x a) (p : Patch U) (g : Sections p A B) :
    Lim (fun i => move p g i (x i)) (UL.map 0 (move p g) a) := by
  refine hx.map_one _ ⟨0, p.often.mono fun i hi => ?_⟩ (p.often.mono fun i hi x y => ?_)
  · dsimp only [Pi.zero_apply]; rw [move_on g hi, (W i).act_zero, dist_self]
  · rw [move_on g hi, move_on g hi, Web.dist_act]

def act : ((Frame.Gate _ A B)) → Pt W A → Pt W B :=
  Quotient.lift (fun pg => UL.map 0 (move pg.1 pg.2)) (by
    rintro ⟨p, g⟩ ⟨q, k⟩ (h : ∀ᶠ i in U, ∀ s t, g i s = k i t)
    funext a
    refine (lim_move a.lim_rep p g).eq_of_ae (lim_move a.lim_rep q k) ?_
    filter_upwards [h, p.often, q.often] with i e s t
    rw [move_on g s, move_on k t, e s t])

lemma lm (hx : Lim x a) (p : Patch U) (g : Sections p A B) :
    Lim (fun i => move p g i (x i)) (act (gate p g) a) :=
  lim_move hx p g

lemma la (hx : Lim x a) (g : ∀ i, (Frame.Gate _ (A i) (B i))) :
    Lim (fun i => (Web.act _ (g i) (x i))) (act (total U g) a) :=
  (lm hx ⊤ (fun i _ => g i)).congr (Eventually.of_forall fun _ => move_on _ trivial _)

def ten : Pt W A → Pt W B → Pt W ((Frame.box _ A B)) :=
  UL.map₂ _ fun _ x y => (Web.ten _ x y)

lemma ltensor (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => (Web.ten _ (x i) (y i))) (ten a b) := by
  refine hx.map₂ hy _ ⟨0, Eventually.of_forall fun i => ?_⟩
    (Eventually.of_forall fun _ _ _ _ _ => Web.dist_ten_le ..)
  dsimp only [Pi.zero_apply]; erw [(W i).ten_zero, dist_self]

end Aux

open Aux

abbrev web (U : Ultrafilter ι) (W : ∀ i, Web (F i)) :
    Web (frame U F) where
  Pt := Pt W
  act := act
  ten := ten
  act_id {A} a := (la a.lim_rep (fun i => (F i).id (A i))).eq a.lim_rep
    fun _ => Web.act_id ..
  act_seq g k a := by
    induction g, k using gate_cases₂
    rename_i p g k
    rw [seq_gate]
    refine (lm a.lim_rep p _).eq_of_ae (lm (lm a.lim_rep p g) p k) ?_
    filter_upwards [p.often] with i hi
    rw [move_on _ hi, move_on _ hi, move_on _ hi, Web.act_seq]
  act_par g k a b := by
    induction g, k using gate_cases₂
    rename_i p g k
    rw [par_gate]
    refine (lm (ltensor a.lim_rep b.lim_rep) p _).eq_of_ae
      (ltensor (lm a.lim_rep p g) (lm b.lim_rep p k)) ?_
    filter_upwards [p.often] with i hi
    erw [move_on _ hi, move_on _ hi, move_on _ hi, Web.act_par]
  act_swap a b := by
    rw [swap_total]
    exact (la (ltensor a.lim_rep b.lim_rep) _).eq
      (ltensor b.lim_rep a.lim_rep) fun _ => Web.act_swap ..
  act_assoc a b c := by
    rw [assoc_total]
    exact (la (ltensor (ltensor a.lim_rep b.lim_rep) c.lim_rep) _).eq
      (ltensor a.lim_rep (ltensor b.lim_rep c.lim_rep)) fun _ => Web.act_assoc ..
  act_unitor a := by
    rw [unitor_total]
    refine (la (ltensor a.lim_rep lim_zero) _).eq a.lim_rep ?_
    exact fun _ => Web.act_unitor ..
  act_zero g := by
    cases g using gate_cases
    rename_i p g
    refine (lm lim_zero p g).eq_of_ae lim_zero ?_
    filter_upwards [p.often] with i hi
    rw [move_on _ hi]
    exact (W i).act_zero _
  dist_act g a b := by
    cases g using gate_cases
    rename_i p g
    refine tendsto_nhds_unique_of_eventuallyEq ((lm a.lim_rep p g).dist (lm b.lim_rep p g))
      (a.lim_rep.dist b.lim_rep) ?_
    filter_upwards [p.often] with i hi
    rw [move_on _ hi, move_on _ hi, Web.dist_act]
  ten_zero A B := (ltensor lim_zero lim_zero).eq lim_zero fun i => (W i).ten_zero (A i) (B i)
  dist_ten_r a b c := unique_real ((ltensor a.lim_rep c.lim_rep).dist
    (ltensor b.lim_rep c.lim_rep)) (a.lim_rep.dist b.lim_rep) fun _ => Web.dist_ten_r ..

variable {x : ∀ i, W i (A i)} {y : ∀ i, W i (B i)}

section
variable {a : web U W A} {c : web U W B}

lemma lim_gmove
    (hx : Lim x a) (p : Patch U) (g : Sections p A B) :
    Lim (fun i => move p g i (x i)) ((Web.act _ (gate p g) a)) :=
  lm hx p g

lemma lim_gact
    (hx : Lim x a) (g : ∀ i, (Frame.Gate _ (A i) (B i))) :
    Lim (fun i => (Web.act _ (g i) (x i))) ((Web.act _ (total U g) a)) :=
  la hx g

lemma lim_gten
    (hx : Lim x a) (hy : Lim y c) :
    Lim (fun i => (Web.ten _ (x i) (y i))) ((Web.ten _ a c)) :=
  ltensor hx hy
end

lemma lim_center
    {a : web U W A} (hx : Lim x a) (h : ∀ᶠ i in U, Center (x i)) :
    Center a :=
  tendsto_nhds_unique_of_eventuallyEq ((lim_gten hx hx).size.pow 2)
    ((hx.size.pow 2).const_mul 2) h

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra
alias Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.UL.Lim.gmove := Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra.lim_gmove
alias Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.UL.Lim.gact := Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra.lim_gact
alias Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.UL.Lim.gten := Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra.lim_gten
alias Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.UL.Lim.center := Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra.lim_center

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra
open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT UL Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Aux
variable {ι : Type 1} {U : Ultrafilter ι} {F : ι → Frame}
variable {W : ∀ i, Web (F i)} {A B : frame U F}
variable {x : ∀ i, W i (A i)} {y : ∀ i, W i (B i)}

instance [Free U] [∀ i, CompleteCat (W i)] : CompleteCat (web U W) where
  comparison A := inferInstanceAs (Space (Pt W A))
  complete A := inferInstanceAs (CompleteSpace (Pt W A))

instance [Free U] [∀ i, Curved (W i)] : Curved (web U W) where
  ambient A := by
    choose X c f h using fun i => Curved.ambient (W := W i) (A i)
    let o := fun i => f i 0
    refine ⟨UL U o, inferInstance, UL.map o f, Isometry.of_dist_eq ?_⟩
    have hf (a : Pt W A) : Lim (fun i => f i (a.rep i)) (UL.map o f a) :=
      a.lim_rep.map_one f (Near.refl _) (Eventually.of_forall fun i _ _ => ((h i).dist_eq ..).le)
    intro a b
    exact unique_real ((hf a).dist (hf b)) (a.lim_rep.dist b.lim_rep) fun i => (h i).dist_eq ..

variable [∀ i, Lat (W i)]

instance {A : ∀ i, F i} : RateBound U (fun i => W i (A i)) :=
  ⟨⟨1, tendsto_const_nhds.congr (fun i => (Lat.rate_one (A i)).symm)⟩⟩

variable [Free U]

instance : Lat (web U W) where
  kit A := LatKit.of (Pt W A)
  rate_one A := UL.rate_eq (o := (0 : ∀ i, W i (A i))) (fun i => Lat.rate_one (A i))
  act_inf g a b := by
    cases g using gate_cases
    rename_i p g
    refine ((a.lim_rep.inf b.lim_rep).gmove p g).eq_of_ae
      ((a.lim_rep.gmove p g).inf (b.lim_rep.gmove p g)) ?_
    filter_upwards [p.often] with i hi
    rw [move_on _ hi, move_on _ hi, move_on _ hi, Lat.act_inf]
  act_shift g a s := by
    cases g using gate_cases
    rename_i p g
    refine ((a.lim_rep.shiftConst s).gmove p g).eq_of_ae
      ((a.lim_rep.gmove p g).shiftConst s) ?_
    filter_upwards [p.often] with i hi
    rw [move_on _ hi, move_on _ hi, Lat.act_shift]
  inf_ten a b c := ((a.lim_rep.inf b.lim_rep).gten c.lim_rep).eq
    ((a.lim_rep.gten c.lim_rep).inf (b.lim_rep.gten c.lim_rep)) fun _ => Lat.inf_ten ..
  sup_ten a b c := ((a.lim_rep.sup b.lim_rep).gten c.lim_rep).eq
    ((a.lim_rep.gten c.lim_rep).sup (b.lim_rep.gten c.lim_rep)) fun _ => Lat.sup_ten ..
  shift_ten a s b := ((a.lim_rep.shiftConst s).gten b.lim_rep).eq
    ((a.lim_rep.gten b.lim_rep).shiftConst s) fun _ => Lat.shift_ten ..

instance [∀ i, Conic (W i)] : Conic (web U W) where
  cone A := ConeKit.of (AR.Ultra U fun i => W i (A i))

lemma lim_dev
    {a : web U W A} (hx : Lim x a) :
    Lim (fun i => dev (x i)) (dev a) :=
  hx.shift hx.len.neg

instance [∀ i, TrivialCenter (W i)] : TrivialCenter (web U W) where
  center {A} a ha := by
    have h : Center (dev a) := (lim_dev a.lim_rep).center (Eventually.of_forall fun _ => center_dev _)
    simpa [dev, ha] using h

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra
alias Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.UL.Lim.dev := Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra.lim_dev

end
end
end FromHWGUWeb

/- HW.G.UCopies -/
noncomputable section FromHWGUCopies

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace Ultra

open Filter Aux

variable {ι : Type 1} {U : Ultrafilter ι} {F : ι → Frame}
variable [∀ i, Copies (F i)]

namespace Aux

def write (I : Slots) (ω : Ω F) :
    I ≃ L U (fun i => (F i).copy I) ω :=
  Equiv.ofBijective
    (fun j => UP.all U fun i => (F i).write I (ω i) j) (by
      constructor
      · intro j k h
        obtain ⟨i, e⟩ := (UP.all_eq.mp h).exists
        exact ((F i).write I (ω i)).injective e
      · intro x
        obtain ⟨a, rfl⟩ := UP.all_surjective x
        choose f h using fun i => ((F i).write I (ω i)).surjective (a i)
        obtain ⟨j, e⟩ := (U.map f).eq_pure_of_finite
        have : ∀ᶠ i in U, f i = j := by
          change {k | k = j} ∈ U.map f
          rw [e]
          exact Ultrafilter.mem_pure.mpr rfl
        exact ⟨j, UP.all_eq.mpr (this.mono fun i hi => hi ▸ h i)⟩)

lemma write_mk (p : Patch U) (I : Slots) (ω : Ω F) (j : I) :
    write I ω j = UP.mk p (fun i _ => (F i).write I (ω i) j) :=
  UP.all_mk ..

variable {A B : Reg F}

def ctrl (I : Slots) (g : I → Gs U A B) :
    Gs U (box (fun i => (F i).copy I) A) (box (fun i => (F i).copy I) B) :=
  UP.map (fun i => (F i).ctrl I) (UP.collect g)

lemma ctrl_mk (p : Patch U) (I : Slots) (g : I → p.Sec (fun i => (Frame.Gate _ (A i) (B i)))) :
    ctrl I (fun j => UP.mk p (g j)) = UP.mk p
      (fun i h => (F i).ctrl I (fun j => g j i h)) := by simp [ctrl]

lemma eval_ctrl (I : Slots) (g : I → Gs U A B) (ω : Ω F) (j : I) (a : L U A ω) :
    eval (ctrl I g) ω (pack (write I ω j, a)) =
      pack (write I ω j, eval (g j) ω a) := by
  obtain ⟨p, g, rfl⟩ := UP.exists_batch g
  obtain ⟨a, rfl⟩ := UP.mk_surjective p a
  simp [ctrl_mk, write_mk p, pack_mk, eval_mk]

lemma eval_perm (I J : Slots) (e : I ≃ J) (ω : Ω F) (j : I) :
    eval (A := fun i => (F i).copy I) (B := fun i => (F i).copy J)
      (UP.all U fun i => (F i).perm I J e) ω (write I ω j) =
        write J ω (e j) := by
  simp [UP.all, write_mk (⊤ : Patch U), eval_mk]

lemma eval_fuse (I J : Slots) (ω : Ω F) (j : I) (k : J) :
    eval (A := box (fun i => (F i).copy I) (fun i => (F i).copy J))
      (B := fun i => (F i).copy (I.prod J))
      (UP.all U fun i => (F i).fuse I J) ω (pack (write I ω j, write J ω k)) =
        write (I.prod J) ω (j, k) := by
  simp [UP.all, write_mk (⊤ : Patch U), pack_mk, eval_mk]

end Aux

instance : Copies (frame U F) where
  copy I i := (F i).copy I
  write := write
  perm I J e := total U fun i => (F i).perm I J e
  fuse I J := total U fun i => (F i).fuse I J
  ctrl I _ _ := ctrl I
  eval_perm := Aux.eval_perm
  eval_fuse := Aux.eval_fuse
  eval_ctrl I _ _ := Aux.eval_ctrl I

lemma perm_total (I J : Slots) (e : I ≃ J) :
    (frame U F).perm I J e = total U (fun i => (F i).perm I J e) := rfl

lemma fuse_total (I J : Slots) :
    (frame U F).fuse I J = total U (fun i => (F i).fuse I J) := rfl

variable {A B : frame U F}

lemma ctrl_gate (p : Patch U) (I : Slots) (g : I → Sections p A B) :
    (frame U F).ctrl I (fun j => gate p (g j)) =
      gate p (fun i h => (F i).ctrl I (fun j => g j i h)) :=
  ctrl_mk p I g

lemma ctrl_total (I : Slots) (g : I → ∀ i, (Frame.Gate _ (A i) (B i))) :
    (frame U F).ctrl I (fun j => total U (g j)) =
      total U (fun i => (F i).ctrl I (fun j => g j i)) :=
  ctrl_gate ⊤ I (fun j i _ => g j i)

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra

end
end
end FromHWGUCopies

/- HW.G.UBlocks -/
noncomputable section FromHWGUBlocks

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT UL
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter
open scoped Topology BigOperators

namespace Ultra

open Aux

variable {ι : Type 1} {U : Ultrafilter ι} {F : ι → Frame}
variable [∀ i, Copies (F i)] {W : ∀ i, Web (F i)}
variable [∀ i, Lat (W i)] [∀ i, Blocks (W i)]
variable {A B : frame U F}

instance : BlockData (web U W) where
  stack I _ a := UL.point _ _ (fun i => stack I (fun j => (a j).rep i))
  mix I _ g := UL.map _ (fun _ => mix I g)

private lemma stack_dist (I : Slots)
    {x y : ∀ i, I → W i (A i)} {a b : I → web U W A}
    (hx : ∀ j, Lim (fun i => x i j) (a j)) (hy : ∀ j, Lim (fun i => y i j) (b j)) :
    Tendsto (fun i => dist (stack I (x i)) (stack I (y i))) U
      (𝓝 (√(𝔼 j, dist (a j) (b j) ^ 2))) := by
  simp_rw [dist_stack_eq]
  exact (tendsto_avg fun j => ((hx j).dist (hy j)).pow 2).sqrt

lemma lim_stack (I : Slots) {a : I → web U W A}
    {x : ∀ i, I → W i (A i)} (hx : ∀ j, Lim (fun i => x i j) (a j)) :
    Lim (fun i => stack I (x i)) (stack I a) := by
  let y := fun i j => (a j).rep i
  have hy : ∀ j, Lim (fun i => y i j) (a j) := fun j => (a j).lim_rep
  have h := Near.of_tendsto (stack_dist I hy (fun _ => lim_zero))
  simp_rw [Pi.zero_apply, stack_zero] at h
  refine h.lim_point.congr_dist ?_
  simpa using stack_dist I hy hx

lemma lim_gmix
    (I : Slots) (g : I.GLQ) {a : web U W ((Frame.box _ ((frame U F).copy I) A))}
    {x : ∀ i, W i ((Frame.box _ ((F i).copy I) (A i)))} (hx : Lim x a) :
    Lim (fun i => mix I g (x i)) (mix I g a) :=
  hx.map_one _ ⟨0, Eventually.of_forall fun i =>
    (dist_eq_zero.mpr (mix_zero I g (A := A i))).le⟩
    (Eventually.of_forall fun _ _ _ => (Blocks.dist_mix ..).le)

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra
alias Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.UL.Lim.gmix := Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra.lim_gmix
namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra
open Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT UL Conjectures.Bsd.SeedC03.HeckeWeil.AR Filter Aux
open scoped Topology BigOperators
variable {ι : Type 1} {U : Ultrafilter ι} {F : ι → Frame}
variable [∀ i, Copies (F i)] {W : ∀ i, Web (F i)}
variable [∀ i, Lat (W i)] [∀ i, Blocks (W i)]
variable {A B : frame U F}
namespace Aux

lemma st (I : Slots) (a : I → web U W A) :
    Lim (fun i => stack I (fun j => (a j).rep i)) (stack I a) :=
  lim_stack I (fun j => (a j).lim_rep)

section
variable {x y : ∀ i, W i (A i)} {a b : web U W A}

private lemma lo (hx : Lim x a) (hy : Lim y b) (I : Slots) (j : I) :
    Lim (fun i => stack I (I.only j (x i) (y i))) (stack I (I.only j a b)) := by
  apply lim_stack
  intro k
  unfold Slots.only
  by_cases h : k = j
  · simpa [h] using hx
  · simpa [h] using hy

private lemma lp (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => (pairStack (x i) (y i))) ((pairStack a b)) := by
  apply lim_stack
  intro k
  cases k
  · exact hx
  · exact hy

private lemma ls (hx : Lim x a) (hy : Lim y b) :
    Lim (fun i => shear (x i) (y i)) (shear a b) :=
  (lp hx hy).gmix _ _
end

lemma ctrl_web (I : Slots) (g : I → ((Frame.Gate _ A B))) (a : I → web U W A) :
    (Web.act _ ((frame U F).ctrl I g) (stack I a)) = stack I (fun j => (Web.act _ (g j) (a j))) := by
  obtain ⟨p, g, e⟩ := UP.exists_batch g
  change _ = (fun j => gate p (g j)) at e
  subst_vars
  rw [ctrl_gate]
  refine ((st I a).gmove p _).eq_of_ae
    (lim_stack I fun j => (a j).lim_rep.gmove p _) ?_
  filter_upwards [p.often] with i hi
  simp only [move_on _ hi, Blocks.ctrl_stack]

variable [Free U]

lemma elim_web (a b u v : web U W A)
    (h₁ : u ≤ a) (h₂ : u ≤ b) (h₃ : a ≤ v) (h₄ : b ≤ v) :
    shear a b ⊓ ((pairStack v u)) = ((pairStack (a ⊓ b) u)) ∧
    shear a b ⊔ ((pairStack v u)) = ((pairStack v (a ⊔ b))) := by
  let x := fun i => u.rep i ⊓ (a.rep i ⊓ b.rep i)
  let y := fun i => v.rep i ⊔ (a.rep i ⊔ b.rep i)
  have hx : Lim x u := by
    have e := u.lim_rep.inf (a.lim_rep.inf b.lim_rep)
    exact (inf_eq_left.mpr (le_inf h₁ h₂)) ▸ e
  have hy : Lim y v := by
    have e := v.lim_rep.sup (a.lim_rep.sup b.lim_rep)
    exact (sup_eq_left.mpr (sup_le h₃ h₄)) ▸ e
  have h := fun i => Blocks.shear_elim (a.rep i) (b.rep i) (x i) (y i)
    (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
    (le_sup_left.trans le_sup_right) (le_sup_right.trans le_sup_right)
  constructor
  · exact ((ls a.lim_rep b.lim_rep).inf (lp hy hx)).eq
      (lp (a.lim_rep.inf b.lim_rep) hx) fun i => (h i).1
  · exact ((ls a.lim_rep b.lim_rep).sup (lp hy hx)).eq
      (lp hy (a.lim_rep.sup b.lim_rep)) fun i => (h i).2

instance : Blocks (web U W) where
  stack_inf I _ a b := (lim_stack I fun j => (a j).lim_rep.inf (b j).lim_rep).eq
    ((st I a).inf (st I b)) fun _ => Blocks.stack_inf ..
  stack_sup I _ a b := (lim_stack I fun j => (a j).lim_rep.sup (b j).lim_rep).eq
    ((st I a).sup (st I b)) fun _ => Blocks.stack_sup ..
  stack_shift I _ a s := (lim_stack I fun j => (a j).lim_rep.shiftConst s).eq
    ((st I a).shiftConst s) fun _ => Blocks.stack_shift ..
  dist_stack I _ a b := by
    rw [← Fintype.expect_eq_sum_div_card]
    refine unique_real (((st I a).dist (st I b)).pow 2)
      (tendsto_avg (fun j => ((a j).lim_rep.dist (b j).lim_rep).pow 2)) ?_
    exact fun _ => dist_sq_stack ..
  stack_const I _ a := (lim_stack I fun _ => a.lim_rep).eq
    (lim_zero.gten a.lim_rep) fun _ => Blocks.stack_const ..
  stack_ten I _ _ a b := by
    rw [assoc_total]
    exact (((st I a).gten b.lim_rep).gact _).eq
      (lim_stack I fun j => (a j).lim_rep.gten b.lim_rep) fun _ => Blocks.stack_ten ..
  ctrl_stack I _ _ := ctrl_web I
  perm_stack I J _ e a := by
    rw [perm_total, id_total, par_total]
    exact ((st I a).gact _).eq
      (lim_stack J fun j => (a (e.symm j)).lim_rep) fun _ => Blocks.perm_stack ..
  fuse_stack I J _ a := by
    rw [assoc_total, inv_total, fuse_total, id_total, par_total, seq_total]
    exact ((lim_stack I fun j => st J (a j)).gact _).eq
      (lim_stack (I.prod J) fun jk => (a jk.1 jk.2).lim_rep) fun _ => Blocks.fuse_stack ..
  mix_id I _ a := (a.lim_rep.gmix I _).eq a.lim_rep fun _ => Blocks.mix_id ..
  mix_trans I _ g h a := (a.lim_rep.gmix I _).eq
    ((a.lim_rep.gmix I g).gmix I h) fun _ => Blocks.mix_trans ..
  mix_inf I _ g a b := ((a.lim_rep.inf b.lim_rep).gmix I g).eq
    ((a.lim_rep.gmix I g).inf (b.lim_rep.gmix I g)) fun _ => Blocks.mix_inf ..
  mix_shift I _ g a s := ((a.lim_rep.shiftConst s).gmix I g).eq
    ((a.lim_rep.gmix I g).shiftConst s) fun _ => Blocks.mix_shift ..
  dist_mix I _ g a b := unique_real
    ((a.lim_rep.gmix I g).dist (b.lim_rep.gmix I g))
    (a.lim_rep.dist b.lim_rep) fun _ => Blocks.dist_mix ..
  mix_act I _ _ g e a := by
    cases e using gate_cases
    rename_i p e
    rw [id_total, total_gate p, par_gate]
    refine ((a.lim_rep.gmove p _).gmix I g).eq_of_ae ((a.lim_rep.gmix I g).gmove p _) ?_
    filter_upwards [p.often] with i hi
    erw [move_on _ hi, move_on _ hi, Blocks.mix_act]
    rfl
  mix_ten I _ _ g a b := by
    rw [assoc_total]
    exact (((a.lim_rep.gten b.lim_rep).gact _).gmix I g).eq
      (((a.lim_rep.gmix I g).gten b.lim_rep).gact _) fun _ => Blocks.mix_ten ..
  mix_const I _ g a := ((st I fun _ => a).gmix I g).eq
    (st I fun _ => a) fun _ => Blocks.mix_const ..
  mix_only I _ g j k hg a b h := by
    obtain ⟨x, y, hx, hy, h⟩ := UL.exists_lim_le h
    exact ((lo hy hx I j).gmix I g).eq (lo hy hx I k) fun i =>
      Blocks.mix_only I g j k hg _ _ (h i)
  shear_elim := elim_web

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Ultra.Aux

end
end
end FromHWGUBlocks
