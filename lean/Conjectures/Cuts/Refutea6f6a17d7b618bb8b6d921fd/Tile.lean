import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.Wires

/- Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
HW denotes OAI/NumberTheory/HeckeWeil. The other modules are under
OAI/NumberTheory/BSD/RADCOM. Operations use the verified BSD signatures. -/

open Conjectures.Bsd.SeedC03

/- C02.Window.Row -/
noncomputable section FromC02WindowRow

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02

open Conjectures.Bsd.SeedC03.HeckeWeil AR G

variable {F : Frame} [Copies F] {A B C : F} {I J K L : Slots}

abbrev Row (W : Web F) (A : F) (I : Slots) := W ((Frame.box _ (F.copy I) A))

namespace Row

variable {W : Web F}

def layGate (A : F) (e : K × I ≃ J) :
    (Frame.Gate _ (Frame.box _ (F.copy K) (Frame.box _ (F.copy I) A)) (Frame.box _ (F.copy J) A)) :=
  (Frame.seq _ (F.rowsFuse A K I) (F.rowsPerm A (K.prod I) J e))

@[simp] lemma eval_layGate (e : K × I ≃ J) (ω k i a) :
    F.eval (layGate A e) ω (F.pack (F.write K ω k, F.pack (F.write I ω i, a))) =
      F.pack (F.write J ω (e (k,i)), a) := by
  rw [layGate, F.eval_seq, eval_rowsFuse, eval_rowsPerm]

def lay [BlockData W] (e : K × I ≃ J) (x : K → Row W A I) : Row W A J :=
  (Web.act _ (layGate A e) (stack K x))

section
variable [Lat W] [Blocks W] (e : K × I ≃ J)

lemma lay_le (x y : K → Row W A I) : lay e x ≤ lay e y ↔ ∀ k, x k ≤ y k := by
  rw [lay, lay, le_act_iff, stack_le_iff]

lemma lay_mono {x y : K → Row W A I} (h : ∀ k, x k ≤ y k) : lay e x ≤ lay e y :=
  (lay_le e x y).mpr h

@[simp] lemma lay_anchor (r : ℝ) :
    lay e (fun _ => (anchor r : Row W A I)) = anchor r := by simp [lay]

lemma lay_sup (x y : K → Row W A I) :
    lay e (fun k => x k ⊔ y k) = lay e x ⊔ lay e y := by
  simp only [lay, Blocks.stack_sup, Lat.act_sup]

lemma lay_inf (x y : K → Row W A I) :
    lay e (fun k => x k ⊓ y k) = lay e x ⊓ lay e y := by
  simp only [lay, Blocks.stack_inf, Lat.act_inf]

lemma lay_shift (x : K → Row W A I) (s : ℝ) :
    lay e (fun k => shift (x k) s) = shift (lay e x) s := by
  simp only [lay, Blocks.stack_shift, Lat.act_shift]

lemma inCap_lay (x : K → Row W A I) (a b : ℝ) :
    InCap a b (lay e x) ↔ ∀ k, InCap a b (x k) := by
  rw [InCap, ← lay_anchor (A := A) e, ← lay_anchor (A := A) e b, lay_le, lay_le]
  exact forall_and.symm

def layPane {d} (x : K → SlotPane W A d I) : SlotPane W A d J :=
  (bandCell W A d).perm (K.prod I) J e ((bandCell W A d).stack K I x)

@[simp] lemma val_layPane {d} (x : K → SlotPane W A d I) :
    (layPane e x).val = lay e (fun k => (x k).val) := by
  rw [lay, layGate, Web.act_seq]
  rfl

lemma mem_layPane {d} (m : Glass W A d) (x) (v : J → m.V) :
    v ∈ m.read (layPane e x) ↔ ∀ k, (fun i => v (e (k,i))) ∈ m.read (x k) := by
  rw [layPane, m.mem_perm, m.mem_stripe]

end

def deco (e : I ≃ J) (g : I → ((Frame.Gate _ A B))) :
    (Frame.Gate _ (Frame.box _ (F.copy I) A) (Frame.box _ (F.copy J) B)) :=
  (Frame.seq _ (F.ctrl I g) (F.rowsPerm B I J e))

@[simp] lemma eval_deco (e : I ≃ J) (g : I → ((Frame.Gate _ A B))) (ω i a) :
    F.eval (deco e g) ω (F.pack (F.write I ω i, a)) =
      F.pack (F.write J ω (e i), F.eval (g i) ω a) := by simp [deco]

lemma deco_id (e : I ≃ J) :
    deco e (fun _ => F.id A) = F.rowsPerm A I J e := by rw [deco, ctrl_id, F.id_seq]

lemma deco_seq (e : I ≃ J) (g : I → ((Frame.Gate _ A B))) (f : J ≃ K) (h : J → ((Frame.Gate _ B C))) :
    (Frame.seq _ (deco e g) (deco f h)) = deco (e.trans f) (fun i => (Frame.seq _ (g i) (h (e i)))) :=
  F.faithful (by simp [Frame.forall_pack, forall_write])

lemma deco_refl (I : Slots) (A : F) :
    deco (I := I) (J := I) (.refl _) (fun _ => F.id A) = F.id _ :=
  F.faithful (by simp [Frame.forall_pack, forall_write])

lemma stack_constant_ctrl [Lat W] [Blocks W] (K : Slots) (g : (Frame.Gate _ A B)) (x : K → W A) :
    stack K (fun k => (Web.act _ g (x k))) = (Web.act _ (((Frame.par _ (F.id _) g))) (stack K x)) := by
  rw [← Blocks.ctrl_stack K (fun _ => g)]
  congr 1
  exact F.faithful (by simp [Frame.forall_pack, forall_write])

variable (z : (Frame.Gate _ (Frame.box _ A B) C))

def zip (I J : Slots) :
    (Frame.Gate _ (Frame.box _ (((Frame.box _ (F.copy I) A))) (((Frame.box _ (F.copy J) B)))) (Frame.box _ (F.copy (I.prod J)) C)) :=
  (Frame.seq _ (F.shuffle _ _ _ _) (Frame.par _ (F.fuse I J) z))

def tensor (x : Row W A I) (y : Row W B J) : Row W C (I.prod J) :=
  (Web.act _ (zip z I J) (((Web.ten _ x y))))

@[simp] lemma eval_zip (I J : Slots) (ω i j a b) :
    F.eval (zip z I J) ω (F.pack (F.pack (F.write I ω i, a), F.pack (F.write J ω j, b))) =
      F.pack (F.write (I.prod J) ω (i,j), F.eval z ω (F.pack (a,b))) := by simp [zip]

lemma mono [Lat W] {x x' : Row W A I} {y y' : Row W B J}
    (hx : x ≤ x') (hy : y ≤ y') : tensor z x y ≤ tensor z x' y' :=
  act_mono W _ (ten_mono hx hy)

lemma tensor_deco (e : I ≃ K) (g : I → ((Frame.Gate _ A A))) (x : Row W A I)
    (f : J ≃ L) (h : J → ((Frame.Gate _ B B))) (y : Row W B J) :
    tensor z ((Web.act _ (deco e g) x)) ((Web.act _ (deco f h) y)) =
      (Web.act _ (deco (I := I.prod J) (J := K.prod L) (e.prodCongr f)
        (fun p => Wire.parallel z (g p.1) (h p.2))) (tensor z x y)) := by
  rw [tensor, tensor, ← Web.act_par, ← Web.act_seq, ← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write, Wire.parallel]
  intro ω i a j b
  rw [eval_deco]
  simp

lemma tensor_swap (z' : (Frame.Gate _ (Frame.box _ B A) C)) (x : Row W A I) (y : Row W B J) :
    (Web.act _ (deco (I := I.prod J) (J := J.prod I) (Equiv.prodComm ..)
        (fun _ => (Frame.seq _ (Frame.inv _ z) (Frame.seq _ (F.swap _ _) z')))) (tensor z x y)) = tensor z' y x := by
  rw [tensor, tensor, ← W.act_swap x y, ← Web.act_seq, ← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]
  intro ω i a j b
  rw [eval_deco]
  simp

def append (e : K × I ≃ L) (J : Slots) :
    K × (I.prod J) ≃ (L.prod J) :=
  (Equiv.prodAssoc ..).symm.trans (e.prodCongr (.refl _))

lemma tensor_lay [Lat W] [Blocks W] (e : K × I ≃ L)
    (x : K → Row W A I) (y : Row W B J) :
    tensor z (lay e x) y = lay (append e J) (fun k => tensor z (x k) y) := by
  simp only [tensor, lay]
  rw [stack_constant_ctrl, ← Blocks.stack_ten]
  have h := (W.act_par (layGate A e) (F.id _) (stack K x) y)
  rw [Web.act_id] at h
  simp only [← h, ← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]
  intro ω k i a j b
  rw [eval_layGate]
  rfl

def prepend (I : Slots) (e : K × J ≃ L) :
    K × (I.prod J) ≃ (I.prod L) :=
  ((Equiv.prodAssoc ..).symm.trans ((Equiv.prodComm ..).prodCongr (.refl _))).trans
    ((Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr e))

lemma tensor_lay_right [Lat W] [Blocks W] (x : Row W A I)
    (e : K × J ≃ L) (y : K → Row W B J) :
    tensor z x (lay e y) = lay (prepend I e) (fun k => tensor z x (y k)) := by
  simp only [tensor, lay]
  simp only [← fun k => W.act_swap (y k) x, ← Web.act_seq]
  rw [stack_constant_ctrl, ← Blocks.stack_ten, ← W.act_swap _ x]
  have h := (W.act_par (layGate B e) (F.id _) (stack K y) x)
  rw [Web.act_id] at h
  simp only [← h, ← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]
  intro ω k j b i a
  rw [eval_layGate]
  rfl

lemma tensor_assoc {D E T : F} (p : (Frame.Gate _ (Frame.box _ A B) D)) (q : (Frame.Gate _ (Frame.box _ D C) T))
    (r : (Frame.Gate _ (Frame.box _ B C) E)) (s : (Frame.Gate _ (Frame.box _ A E) T))
    (h : (Frame.seq _ (Frame.par _ p (F.id C)) q) = (Frame.seq _ (F.assoc A B C) (Frame.seq _ (Frame.par _ (F.id A) r) s)))
    (x : Row W A I) (y : Row W B J) (t : Row W C K) :
    (Web.act _ (F.rowsPerm T ((I.prod J).prod K) (I.prod (J.prod K)) (Equiv.prodAssoc ..))
      (tensor q (tensor p x y) t)) = tensor s x (tensor r y t) := by
  have hp := W.act_par (zip p I J) (F.id _) ((Web.ten _ x y)) t
  have hr := W.act_par (F.id _) (zip r J K) x ((Web.ten _ y t))
  rw [Web.act_id] at hp hr
  simp only [tensor, ← hp, ← hr, ← W.act_assoc x y t, ← Web.act_seq]
  congr 1
  apply F.faithful
  intro ω
  simp only [Frame.forall_pack, forall_write]
  intro i a j b k c
  have hh := congrArg (fun g => F.eval g ω (F.pack (F.pack (a,b),c))) h
  simp at hh
  simp
  rw [eval_zip, eval_zip, eval_rowsPerm, hh]
  rfl

def sideGate (I : Slots) : (Frame.Gate _ (Frame.box _ (((Frame.box _ (F.copy I) A))) B) (Frame.box _ (F.copy I) C)) :=
  (Frame.seq _ (F.assoc _ _ _) (Frame.par _ (F.id _) z))

@[simp] lemma eval_sideGate (I : Slots) (ω i a b) :
    F.eval (sideGate z I) ω (F.pack (F.pack (F.write I ω i, a), b)) =
      F.pack (F.write I ω i, F.eval z ω (F.pack (a,b))) := by simp [sideGate]

def side (x : Row W A I) (y : W B) : Row W C I :=
  (Web.act _ (sideGate z I) (((Web.ten _ x y))))

lemma tensor_stack [Lat W] [Blocks W] (x : Row W A I) (y : J → W B) :
    tensor z x (stack J y) =
      lay (J := I.prod J) (Equiv.prodComm J I) (fun j => side z x (y j)) := by
  simp only [tensor, lay, side]
  simp only [← fun j => W.act_swap (y j) x, ← Web.act_seq]
  rw [stack_constant_ctrl, ← Blocks.stack_ten, ← W.act_swap (stack J y) x]
  simp only [← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]

lemma tensor_zero_right [Lat W] [Blocks W] (x : Row W A I) (J : Slots) :
    tensor z x (0 : Row W B J) =
      lay (J := I.prod J) (Equiv.prodComm J I) (fun _ => side z x 0) := by
  simpa using tensor_stack z x (fun _ : J => 0)

lemma side_unit (u : (Frame.Gate _ F.unit B)) (p : (Frame.Gate _ (Frame.box _ A B) A))
    (h : (Frame.seq _ (Frame.par _ (F.id A) u) p) = F.unitor A) (x : Row W A I) :
    side p x 0 = x := by
  have g : (Frame.seq _ (Frame.par _ (F.id ((Frame.box _ (F.copy I) A))) u) (sideGate p I)) = F.unitor _ := by
    apply F.faithful
    simp [Frame.forall_pack, forall_write]
    intro ω a b
    simpa using congrArg (fun t => F.eval t ω (F.pack (a,b))) h
  simpa [side] using congrArg (fun t => (Web.act _ t (((Web.ten _ x (W.o F.unit)))))) g

lemma tensor_unit_right [Lat W] [Blocks W] (u : (Frame.Gate _ F.unit B)) (p : (Frame.Gate _ (Frame.box _ A B) A))
    (h : (Frame.seq _ (Frame.par _ (F.id A) u) p) = F.unitor A) (x : Row W A I) (J : Slots) :
    tensor p x (0 : Row W B J) =
      lay (J := I.prod J) (Equiv.prodComm J I) (fun _ => x) := by
  simp only [tensor_zero_right, side_unit u p h]

lemma tensor_unit_left [Lat W] [Blocks W] (u : (Frame.Gate _ F.unit A)) (p : (Frame.Gate _ (Frame.box _ A B) B))
    (h : (Frame.seq _ (Frame.par _ u (F.id B)) p) = (Frame.seq _ (F.swap _ _) (F.unitor B))) (x : Row W B J) (I : Slots) :
    tensor p (0 : Row W A I) x =
      lay (J := I.prod J) (Equiv.refl _) (fun _ : I => x) := by
  let q := (Frame.seq _ (F.swap B A) p)
  have hq : (Frame.seq _ (Frame.par _ (F.id B) u) q) = F.unitor B := by
    apply F.faithful
    simp [q, Frame.forall_pack]
    intro ω b a
    simpa using congrArg (fun t => F.eval t ω (F.pack (a,b))) h
  rw [← tensor_swap q p, tensor_unit_right u q hq, show (Frame.seq _ (Frame.inv _ q) (Frame.seq _ (F.swap B A) p)) = F.id _
    from F.inv_seq_self q, deco_id, lay, lay, ← Web.act_seq]
  congr 1
  apply F.faithful
  simp [Frame.forall_pack, forall_write]
  intro ω i j b; rw [eval_rowsPerm]; rfl

end Row
end Conjectures.Bsd.BookModel.C02

end
end
end FromC02WindowRow

/- C02.Window.Slice -/
noncomputable section FromC02WindowSlice

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02.Glass

open Conjectures.Bsd.SeedC03.HeckeWeil.G Wire

variable {F : Frame} [Copies F] {A : F} {W : Web F} [Lat W] [Blocks W] {d : Band}
variable (m : Glass W A d)
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ]

abbrev Space (ι : Type) := Submodule ℚ (ι → m.V)

structure Slice (e : ι → κ) (x : m.Space ι) (y : m.Space κ) : Prop where
  inj : Function.Injective e
  up : x.map (m.play (fwd A e)) ≤ y
  down : y.map (m.play (back A e)) ≤ x

namespace Slice

variable {m} {e : ι → κ} {x : m.Space ι} {y : m.Space κ}
  (h : m.Slice e x y) [Fintype τ] [Fintype υ]
include h

lemma extend {u} (hu : u ∈ x) : m.play (fwd A e) u ∈ y :=
  h.up ⟨_, hu, rfl⟩

lemma restrict {v} (hv : v ∈ y) : (fun i => v (e i)) ∈ x := by
  rw [← show m.play (back A e) v = _ from funext (m.play_back e v)]
  exact h.down ⟨_, hv, rfl⟩

lemma trans {f : κ → τ} {z} (k : m.Slice f y z) : m.Slice (fun i => f (e i)) x z where
  inj := k.inj.comp h.inj
  up := by
    rw [← fwd_comp e f, m.play_mul, Submodule.map_comp]
    exact (Submodule.map_mono h.up).trans k.up
  down := by
    rw [← back_comp e f, m.play_mul, Submodule.map_comp]
    exact (Submodule.map_mono k.down).trans h.down

lemma down_eq : y.map (m.play (back A e)) = x := by
  classical
  refine le_antisymm h.down ?_
  have k := Submodule.map_mono (f := m.play (back A e)) h.up
  rwa [← Submodule.map_comp, ← m.play_mul, back_fwd e h.inj, m.play_one, Submodule.map_id] at k

lemma eq_of {x'} (k : m.Slice e x' y) : x = x' := h.down_eq.symm.trans k.down_eq

lemma sup {x' y'} (k : m.Slice e x' y') : m.Slice e (x ⊔ x') (y ⊔ y') where
  inj := h.inj
  up := by rw [Submodule.map_sup]; exact sup_le_sup h.up k.up
  down := by rw [Submodule.map_sup]; exact sup_le_sup h.down k.down

lemma inf {x' y'} (k : m.Slice e x' y') : m.Slice e (x ⊓ x') (y ⊓ y') where
  inj := h.inj
  up := le_inf ((Submodule.map_mono inf_le_left).trans h.up)
    ((Submodule.map_mono inf_le_right).trans k.up)
  down := le_inf ((Submodule.map_mono inf_le_left).trans h.down)
    ((Submodule.map_mono inf_le_right).trans k.down)

lemma map {f : τ → υ} (hf : Function.Injective f)
    {a : Wire A ι τ} {b : Wire A κ υ} (s : Section e f a b) :
    m.Slice f (x.map (m.play a)) (y.map (m.play b)) where
  inj := hf
  up := by
    rw [← Submodule.map_comp, ← m.play_mul, ← s.col, m.play_mul, Submodule.map_comp]
    exact Submodule.map_mono h.up
  down := by
    rw [← Submodule.map_comp, ← m.play_mul, s.row, m.play_mul, Submodule.map_comp]
    exact Submodule.map_mono h.down

end Slice

lemma slice_bot (e : ι → κ) (he : Function.Injective e) : m.Slice e ⊥ ⊥ :=
  ⟨he, by simp, by simp⟩

lemma slice_top (e : ι → κ) (he : Function.Injective e) : m.Slice e ⊤ ⊤ :=
  ⟨he, le_top, le_top⟩

lemma slice_basic (e : ι → κ) (he : Function.Injective e) (x : m.Space ι) :
    m.Slice e x (x.map (m.play (fwd A e))) := by
  classical
  refine ⟨he, le_rfl, ?_⟩
  rw [← Submodule.map_comp, ← m.play_mul, back_fwd _ he, m.play_one, Submodule.map_id]

lemma slice_refl (x : m.Space ι) : m.Slice id x x := by
  classical
  simpa [fwd_id, m.play_one] using m.slice_basic id Function.injective_id x

lemma slice_empty [IsEmpty ι] (e : ι → κ) (x y) : m.Slice e x y where
  inj := Function.injective_of_subsingleton e
  up := by
    rintro _ ⟨u,_,rfl⟩
    rw [Subsingleton.elim u 0, map_zero]
    exact y.zero_mem
  down := by
    intro u _
    rw [Subsingleton.elim u 0]
    exact x.zero_mem

lemma slice_pack {P : Type*} {I : P → Type} [∀ p, Fintype (I p)]
    {e : ∀ p, I p → κ} (he : Divides e)
    (x : ∀ p, m.Space (I p)) (p) :
    m.Slice (e p) (x p) (he.live.sup fun q => (x q).map (m.play (fwd A (e q)))) := by
  cases isEmpty_or_nonempty (I p)
  · apply m.slice_empty
  refine ⟨he.inj p, Finset.le_sup (f := fun q => (x q).map (m.play (fwd A (e q))))
    ((he.mem_live p).mpr ‹_›), ?_⟩
  rw [Submodule.map_le_iff_le_comap]
  refine Finset.sup_le fun q _ => ?_
  rw [← Submodule.map_le_iff_le_comap]
  by_cases h : p = q
  · subst q
    exact (m.slice_basic _ (he.inj p) (x p)).down
  · rw [← Submodule.map_comp, ← m.play_mul,
      back_fwd_disjoint _ _ (fun _ _ w => h (he.eq w)), map_zero]
    simp

lemma test {y z : m.Space κ}
    (h : ∀ k, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x x' : m.Space ι),
      k ∈ Set.range e ∧ m.Slice e x y ∧ m.Slice e x' z ∧ x ≤ x') :
    y ≤ z := by
  classical
  suffices ∀ (s : Finset κ) (v : κ → m.V), v ∈ y → (∀ i, i ∉ s → v i = 0) → v ∈ z from
    fun _ hv => this Finset.univ _ hv (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro v _ hs
    rw [show v = 0 from funext fun i => hs i (by simp)]
    exact z.zero_mem
  | @insert k s _ ih =>
    intro v hv hs
    obtain ⟨ι, _, e, x, _, hk, a, b, le⟩ := h k
    let w := m.play (fwd A e) (fun i => v (e i))
    have hw : w ∈ y := a.extend (a.restrict hv)
    have hw' : w ∈ z := b.extend (le (a.restrict hv))
    rw [← sub_add_cancel v w]
    refine z.add_mem (ih _ (y.sub_mem hv hw) ?_) hw'
    intro j hj
    rw [Pi.sub_apply, sub_eq_zero]
    by_cases t : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := t
      exact (m.play_fwd e a.inj (fun i => v (e i)) i).symm
    · rw [hs j (by simp [show j ≠ k by rintro rfl; exact t hk, hj])]
      exact (m.play_fwd_off e _ _ t).symm

lemma slice_cancel [Fintype τ] {e : ι → κ} {f : κ → τ} {x y z}
    (k : m.Slice f y z) :
    m.Slice (fun i => f (e i)) x z ↔ m.Slice e x y := by
  classical
  refine ⟨fun h => ⟨fun _ _ hij => h.inj (congrArg f hij), ?_, ?_⟩, fun h => h.trans k⟩
  · have t := (Submodule.map_mono h.up).trans k.down
    rwa [← Submodule.map_comp, ← m.play_mul, ← fwd_comp e f,
      ← Matrix.mul_assoc, back_fwd _ k.inj, Matrix.one_mul] at t
  · rw [← k.down_eq, ← Submodule.map_comp, ← m.play_mul, back_comp]
    exact h.down

lemma slice_sandwich {e : ι → κ} {x y z w}
    (h : m.Slice e x y) (k : m.Slice e x z) (a : y ≤ w) (b : w ≤ z) : m.Slice e x w :=
  ⟨h.inj, h.up.trans a, (Submodule.map_mono b).trans k.down⟩

variable {I J K : Slots} (e : K × I ≃ J)
open Row

private lemma inj_row (k : K) : Function.Injective (fun i => e (k,i)) :=
  fun _ _ h => congrArg Prod.snd (e.injective h)

private lemma off_row {k j : K} (h : j ≠ k) (i) :
    e (j,i) ∉ Set.range (fun i => e (k,i)) := by
  rintro ⟨_,hi⟩
  exact h (congrArg Prod.fst (e.injective hi.symm))

lemma slice_lay (x : K → SlotPane W A d I) (k : K) :
    m.Slice (fun i => e (k,i)) (m.read (x k)) (m.read (layPane e x)) where
  inj := inj_row e k
  up := by
    intro _ hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    rw [mem_layPane]
    intro j
    by_cases h : j = k
    · subst j
      simpa only [m.play_fwd _ (inj_row e k)] using hu
    · simp only [m.play_fwd_off _ u _ (off_row e h _)]
      exact (m.read (x j)).zero_mem
  down := by
    intro _ hu
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    rw [mem_layPane] at hv
    rw [show m.play (back A (fun i => e (k,i))) v = (fun i => v (e (k,i))) from
      funext (m.play_back _ v)]
    exact hv k

lemma lay_sandwich (k : K) (x : SlotPane W A d I) {y : SlotPane W A d J}
    (h : m.Slice (fun i => e (k,i)) (m.read x) (m.read y)) :
    layPane e (K.only k x ⊥) ≤ y ∧ y ≤ layPane e (K.only k x ⊤) := by
  classical
  rw [← m.read_le, ← m.read_le]
  constructor
  · intro v hv
    rw [mem_layPane] at hv
    apply h.up
    rw [Submodule.mem_map]
    refine ⟨fun i => v (e (k,i)), by simpa [Slots.only] using hv k, ?_⟩
    funext l
    obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective l
    by_cases hj : j = k
    · subst j
      exact m.play_fwd _ h.inj (fun i => v (e (k,i))) i
    · specialize hv j
      rw [Slots.only, ite_eq_right hj, m.read_bot, Submodule.mem_bot] at hv
      rw [m.play_fwd_off _ _ _ (off_row e hj _)]
      exact (congrFun hv i).symm
  · intro v hv
    rw [mem_layPane]
    intro j
    rw [Slots.only]
    split
    · subst j; exact h.restrict hv
    · rw [m.read_top]; trivial

end Conjectures.Bsd.BookModel.C02.Glass

end
end
end FromC02WindowSlice

/- C02.Window.Piece -/
noncomputable section FromC02WindowPiece

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C02

open Conjectures.Bsd.SeedC03.HeckeWeil AR G

variable {F : Frame} [Copies F] {A B C : F} {W : Web F} [Lat W] [Blocks W]
  {I J K : Slots}

namespace Row

def Piece (e : I → J) (x : Row W A I) (y : Row W A J) : Prop :=
  ∃ (K L M : Slots) (f : K × I ≃ M) (g : L × J ≃ M) (k : K) (l : L),
    (∀ i, f (k,i) = g (l,e i)) ∧
    ∃ a b : K → Row W A I, a k = x ∧ b k = x ∧
      lay f a ≤ lay g (fun _ => y) ∧ lay g (fun _ => y) ≤ lay f b

namespace Piece
variable {e : I → J} {x : Row W A I} {y : Row W A J}

lemma inj (p : Piece e x y) : Function.Injective e := by
  obtain ⟨_,_,_,f,_,k,_,h,_⟩ := p
  intro i j w
  exact congrArg Prod.snd (f.injective (show f (k,i) = f (k,j) by rw [h, h, w]))

lemma cap (p : Piece e x y) {r s} (h : InCap r s y) : InCap r s x := by
  obtain ⟨_,_,_,f,g,k,_,_,a,b,ea,eb,u,v⟩ := p
  have w := (inCap_lay g _ _ _).mpr (fun _ => h)
  have wa := u.trans w.2
  have wb := w.1.trans v
  rw [← lay_anchor (A := A) f, lay_le] at wa wb
  exact ⟨eb ▸ wb k, ea ▸ wa k⟩

lemma shift_by (p : Piece e x y) (s : ℝ) : Piece e (shift x s) (shift y s) := by
  obtain ⟨_,_,_,f,g,k,l,h,a,b,ea,eb,u,v⟩ := p
  refine ⟨_,_,_, f,g,k,l,h, fun i => shift (a i) s, fun i => shift (b i) s,
    by simp only [ea], by simp only [eb], ?_, ?_⟩ <;>
    rwa [lay_shift, lay_shift, shift_le_shift_iff]

lemma tensor_right (p : Piece e x y) (z : (Frame.Gate _ (Frame.box _ A B) C)) (t : Row W B K) :
    Piece (Prod.map e id) (tensor z x t) (tensor z y t) := by
  obtain ⟨_,_,M,f,g,k,l,h,a,b,ea,eb,u,v⟩ := p
  refine ⟨_,_, M.prod K, append f K, append g K,k,l,
    fun ⟨i,j⟩ => Prod.ext (h i) rfl,
    fun i => tensor z (a i) t, fun i => tensor z (b i) t,
    by simp only [ea], by simp only [eb], ?_, ?_⟩ <;>
    rw [← tensor_lay, ← tensor_lay]
  · exact mono z u le_rfl
  · exact mono z v le_rfl

lemma tensor_left (p : Piece e x y) (z : (Frame.Gate _ (Frame.box _ B A) C)) (t : Row W B K) :
    Piece (Prod.map id e) (tensor z t x) (tensor z t y) := by
  obtain ⟨_,_,M,f,g,k,l,h,a,b,ea,eb,u,v⟩ := p
  refine ⟨_,_, K.prod M, prepend K f, prepend K g,k,l,
    fun ⟨i,j⟩ => Prod.ext rfl (h j),
    fun i => tensor z t (a i), fun i => tensor z t (b i),
    by simp only [ea], by simp only [eb], ?_, ?_⟩ <;>
    rw [← tensor_lay_right, ← tensor_lay_right]
  · exact mono z le_rfl u
  · exact mono z le_rfl v

end Piece

variable {d : Band}

def clamp (d : Band) (x : W A) : Pane (W A) d :=
  ⟨anchor d.lo ⊔ (x ⊓ anchor d.hi), le_sup_left,
    sup_le (anchor_mono d.le) inf_le_right⟩

omit [Copies F] [Blocks W] in
lemma clamp_mono : Monotone (clamp d (A := A) (W := W)) :=
  fun _ _ h => sup_le_sup le_rfl (inf_le_inf h le_rfl)

omit [Copies F] [Blocks W] in
lemma clamp_val (x : Pane (W A) d) : clamp d x.val = x :=
  Pane.ext (show anchor d.lo ⊔ (x.val ⊓ anchor d.hi) = _ by
    rw [inf_eq_left.mpr x.cap.2, sup_eq_right.mpr x.cap.1])

lemma clamp_lay (d : Band) (e : K × I ≃ J) (x : K → Row W A I) :
    clamp d (lay e x) = layPane e (fun k => clamp d (x k)) := by
  apply Pane.ext
  rw [val_layPane]
  simp only [clamp, lay_sup, lay_inf, lay_anchor]

lemma slice_of_piece (m : Glass W A d) {e : I → J}
    {x : SlotPane W A d I} {y : SlotPane W A d J}
    (p : Piece e x.val y.val) :
    m.Slice e (m.read x) (m.read y) := by
  obtain ⟨_,_,_,f,g,k,l,h,a,b,ea,eb,u,v⟩ := p
  replace u := clamp_mono (d := d) u
  replace v := clamp_mono (d := d) v
  rw [clamp_lay, clamp_lay, clamp_val] at u v
  have ha := m.slice_lay f (fun i => clamp d (a i)) k
  have hb := m.slice_lay f (fun i => clamp d (b i)) k
  rw [ea, clamp_val] at ha
  rw [eb, clamp_val] at hb
  apply (m.slice_cancel (m.slice_lay g (fun _ => y) l)).mp
  rw [← funext h]
  exact m.slice_sandwich ha hb ((m.read_le ..).mpr u) ((m.read_le ..).mpr v)

lemma piece_of_slice (m : Glass W A d) {e : I → J}
    {x : SlotPane W A d I} {y : SlotPane W A d J}
    (h : m.Slice e (m.read x) (m.read y)) :
    Piece e x.val y.val := by
  obtain ⟨k⟩ := J.ne
  obtain ⟨l⟩ := I.ne
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair
    (fun i : I => (k,i)) (fun i => (e i, l))
    (fun _ _ w => congrArg Prod.snd w) (fun _ _ w => h.inj (congrArg Prod.fst w))
  refine ⟨J,I,J.prod I,f,Equiv.prodComm ..,k,l,hf,
    fun i => (J.only k x ⊥ i).val, fun i => (J.only k x ⊤ i).val,
    by simp [Slots.only], by simp [Slots.only], ?_⟩
  have s := h.trans (m.slice_lay (J := J.prod I) (Equiv.prodComm I J) (fun _ => y) l)
  change m.Slice (fun i => (e i,l)) _ _ at s
  rw [← funext hf] at s
  obtain ⟨a,b⟩ := m.lay_sandwich (J := J.prod I) f k x s
  rw [← Pane.val_le, val_layPane, val_layPane] at a b
  exact ⟨a,b⟩

lemma piece_iff (m : Glass W A d) (e : I → J) (x : SlotPane W A d I)
    (y : SlotPane W A d J) :
    Piece e x.val y.val ↔ m.Slice e (m.read x) (m.read y) :=
  ⟨slice_of_piece m, piece_of_slice m⟩

end Row

class Polished (W : Web F) [Lat W] [Blocks W] : Prop where
  has (A : F) (d : Band) : Nonempty (Glass W A d)

theorem polished_of [Cell.ExactTheory] (w : W.Windows) (k : W.Corner) :
    Polished W := ⟨has_glass w k⟩

def mirror (W : Web F) [Lat W] [Blocks W] [Polished W]
    (A : F) (d : Band) : Glass W A d := (Polished.has A d).some

namespace Band

abbrev Holds (d : Band) {X : Type*} [ShiftLat X] (x : X) := InCap d.lo d.hi x

lemma common {P : Type*} [Finite P] {X : P → Type*} [∀ p, ShiftLat (X p)]
    (x : ∀ p, X p) (h : ∀ p, Capped (x p)) :
    ∃ d : Band, ∀ p, d.Holds (x p) := by
  choose a b h₁ h₂ using h
  obtain ⟨s, hs⟩ := (Set.finite_range a).bddBelow
  obtain ⟨t, ht⟩ := (Set.finite_range b).bddAbove
  exact ⟨⟨s, max s t, le_max_left ..⟩, fun p =>
    ⟨(anchor_mono (hs (Set.mem_range_self p))).trans (h₁ p),
      (h₂ p).trans (anchor_mono (le_max_of_le_right (ht (Set.mem_range_self p))))⟩⟩

variable {X : Type*} [ShiftLat X] {x y : X}

lemma common_pair (h : Capped x) (k : Capped y) : ∃ d : Band, d.Holds x ∧ d.Holds y := by
  obtain ⟨d,t⟩ := common (fun b => cond b y x)
    (by rintro (_|_); exact h; exact k)
  exact ⟨d, t false, t true⟩

lemma exists_holds (h : Capped x) : ∃ d : Band, d.Holds x := by
  obtain ⟨d,t,_⟩ := common_pair h h
  exact ⟨d,t⟩

def bind (d : Band) (x : X) (h : d.Holds x) : Pane X d := ⟨x,h⟩

end Band

namespace Row

variable [Polished W]

lemma Piece.trans {e : I → J} {f : J → K}
    {x : Row W A I} {y z} (h : Piece e x y) (k : Piece f y z)
    (hz : Capped z) : Piece (fun i => f (e i)) x z := by
  obtain ⟨d,u⟩ := Band.exists_holds hz
  let m := mirror W A d
  have s := (piece_iff m e (d.bind x (h.cap (k.cap u))) (d.bind y (k.cap u))).mp h
  have t := (piece_iff m f (d.bind y (k.cap u)) (d.bind z u)).mp k
  exact piece_of_slice m (s.trans t)

lemma piece_refl (x : Row W A I) (hx : Capped x) : Piece id x x := by
  obtain ⟨d,u⟩ := Band.exists_holds hx
  let m := mirror W A d
  exact piece_of_slice m (m.slice_refl (m.read (d.bind x u)))

lemma piece_anchor (e : I → J) (he : Function.Injective e) (r : ℝ) :
    Piece e (anchor r : Row W A I) (anchor r) := by
  let m := mirror W A ⟨r,r,le_rfl⟩
  apply (piece_iff m e ⊥ ⊥).mpr
  rw [m.read_bot, m.read_bot]
  exact m.slice_bot e he

lemma piece_lay (e : K × I ≃ J) (x : K → Row W A I)
    (h : ∀ k, Capped (x k)) (k : K) :
    Piece (fun i => e (k,i)) (x k) (lay e x) := by
  obtain ⟨d,u⟩ := Band.common x h
  let m := mirror W A d
  have p := piece_of_slice m (m.slice_lay e (fun k => d.bind _ (u k)) k)
  rw [val_layPane] at p
  exact p

lemma piece_perm (e : I ≃ J) (x : Row W A I) (hx : Capped x) :
    Piece e x ((Web.act _ (F.rowsPerm A I J e) x)) := by
  obtain ⟨d,u⟩ := Band.exists_holds hx
  let m := mirror W A d
  apply (piece_iff m e (d.bind x u)
    ((bandCell W A d).perm I J e (d.bind x u))).mpr
  rw [m.read_perm, ← m.play_relabel]
  exact m.slice_basic _ e.injective _

omit [Polished W] in
lemma push_line_val {d} (m : Glass W A d) (σ : I ≃ J)
    (g : I → ((Frame.Gate _ A A))) (x) :
    (m.push (Wire.line σ g) x).val = (Web.act _ (deco σ g) x.val) := by
  rw [Wire.line_eq, m.push_mul, m.push_beads, m.push_relabel, deco, Web.act_seq]
  rfl

lemma Piece.act {L : Slots} {e : I → J} {x : Row W A I} {y}
    (p : Piece e x y) (hy : Capped y)
    (σ : I ≃ K) (τ : J ≃ L) (g : I → ((Frame.Gate _ A A))) (h : J → ((Frame.Gate _ A A)))
    (f : K → L) (hf : Function.Injective f)
    (ht : ∀ i, τ (e i) = f (σ i)) (hg : ∀ i, h (e i) = g i) :
    Piece f ((Web.act _ (deco σ g) x)) ((Web.act _ (deco τ h) y)) := by
  obtain ⟨d,u⟩ := Band.exists_holds hy
  let m := mirror W A d
  have r := ((piece_iff m e (d.bind x (p.cap u)) (d.bind y u)).mp p).map hf
    (Wire.section_line σ τ g h ht hg)
  rw [← m.read_push, ← m.read_push] at r
  replace r := piece_of_slice m r
  rw [push_line_val, push_line_val] at r
  exact r

lemma test {y z : Row W A J} (hy : Capped y) (hz : Capped z)
    (h : ∀ j, ∃ (I : Slots) (e : I → J) (x x' : Row W A I),
      j ∈ Set.range e ∧ Piece e x y ∧ Piece e x' z ∧ x ≤ x') :
    y ≤ z := by
  obtain ⟨d,u,v⟩ := Band.common_pair hy hz
  let m := mirror W A d
  apply (m.read_le (d.bind y u) (d.bind z v)).mp
  apply m.test
  intro j
  obtain ⟨I,e,x,x',hj,p,q,le⟩ := h j
  exact ⟨I, inferInstance, e, _, _, hj,
    (piece_iff m e (d.bind x (p.cap u)) (d.bind y u)).mp p,
    (piece_iff m e (d.bind x' (q.cap v)) (d.bind z v)).mp q, (m.read_le ..).mpr le⟩

lemma test_eq {y z : Row W A J} (hy : Capped y) (hz : Capped z)
    (h : ∀ j, ∃ (I : Slots) (e : I → J) (x : Row W A I),
      j ∈ Set.range e ∧ Piece e x y ∧ Piece e x z) :
    y = z := by
  apply le_antisymm
  · refine test hy hz (fun j => ?_)
    obtain ⟨_,_,_,hj,p,q⟩ := h j
    exact ⟨_,_,_,_,hj,p,q,le_rfl⟩
  · refine test hz hy (fun j => ?_)
    obtain ⟨_,_,_,hj,p,q⟩ := h j
    exact ⟨_,_,_,_,hj,q,p,le_rfl⟩

lemma exists_pack {P : Type*} [Finite P] {T : P → Slots} {e : ∀ p, T p → J}
    (he : Divides e) (x : ∀ p, Row W A (T p)) (hx : ∀ p, Capped (x p)) :
    ∃ y, Capped y ∧ ∀ p, Piece (e p) (x p) y := by
  obtain ⟨d,u⟩ := Band.common x hx
  let m := mirror W A d
  let x' := fun p => d.bind _ (u p)
  let y := he.live.sup (fun p => m.push (Wire.fwd A (e p)) (x' p))
  refine ⟨y.val, ⟨_,_,y.cap⟩, fun p => (piece_iff m (e p) (x' p) y).mpr ?_⟩
  have hread (s : Finset P) :
      m.read (s.sup fun p => m.push (Wire.fwd A (e p)) (x' p)) =
        s.sup (fun p => (m.read (x' p)).map (m.play (Wire.fwd A (e p)))) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [m.read_bot]
    | insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, m.read_sup, m.read_push, ih]
  rw [show m.read y = _ from hread _]
  exact m.slice_pack he (fun p => m.read (x' p)) p

end Row
end Conjectures.Bsd.BookModel.C02

end
end
end FromC02WindowPiece

/- C03.Casting.Tile -/
noncomputable section FromC03CastingTile

section
noncomputable section
namespace Conjectures.Bsd.BookModel.C03.Casting
open Conjectures.Bsd.SeedC03.HeckeWeil AR G C02

variable {F : Frame} [Copies F] {A B C : F}

abbrev tray (ι : Type) [Fintype ι] (h : Nonempty ι) : Slots := ⟨ι⟩

structure Tile (W : Web F) [Lat W] (A : F) (ι : Type) [Fintype ι] where
  row (h : Nonempty ι) : Row W A (tray ι h)
  cap (h) : Capped (row h)

namespace Tile

variable {W : Web F} [Lat W]
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]

lemma ext {x y : Tile W A ι} (e : x.row = y.row) : x = y := by
  cases x
  cases y
  simp only [Tile.mk.injEq]
  exact e

instance [IsEmpty ι] : Subsingleton (Tile W A ι) :=
  ⟨fun _ _ => Tile.ext (funext fun h => isEmptyElim h.some)⟩

lemma ext_row (h : Nonempty ι) {x y : Tile W A ι} (e : x.row h = y.row h) : x = y :=
  Tile.ext (funext fun _ => e)

instance : Lattice (Tile W A ι) where
  le x y := ∀ h, x.row h ≤ y.row h
  le_refl _ _ := le_rfl
  le_trans _ _ _ a b h := (a h).trans (b h)
  le_antisymm _ _ a b := Tile.ext (funext fun h => (a h).antisymm (b h))
  inf x y := ⟨_, fun h => (x.cap h).inf (y.cap h)⟩
  sup x y := ⟨_, fun h => (x.cap h).sup (y.cap h)⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  le_inf _ _ _ a b h := le_inf (a h) (b h)
  sup_le _ _ _ a b h := sup_le (a h) (b h)

instance : Zero (Tile W A ι) := ⟨⟨fun _ => 0, fun _ => capped_zero⟩⟩

@[simp] lemma row_zero (h) : (0 : Tile W A ι).row h = 0 := rfl
@[simp] lemma row_inf (x y : Tile W A ι) (h) :
    (x ⊓ y).row h = x.row h ⊓ y.row h := rfl
@[simp] lemma row_sup (x y : Tile W A ι) (h) :
    (x ⊔ y).row h = x.row h ⊔ y.row h := rfl

lemma le_def (x y : Tile W A ι) : x ≤ y ↔ ∀ h, x.row h ≤ y.row h := Iff.rfl

def flat (r : ℝ) : Tile W A ι := ⟨fun _ => anchor r, fun _ => ⟨_,_,le_rfl,le_rfl⟩⟩

@[simp] lemma row_flat (r : ℝ) (h) : (flat r : Tile W A ι).row h = anchor r := rfl

@[simp] lemma flat_zero : (flat 0 : Tile W A ι) = 0 := by apply Tile.ext; funext; simp

def slide (x : Tile W A ι) (r : ℝ) : Tile W A ι :=
  ⟨_, fun h => (x.cap h).shift r⟩

@[simp] lemma row_slide (x : Tile W A ι) (r : ℝ) (h) :
    (x.slide r).row h = shift (x.row h) r := rfl

lemma bounded (x : Tile W A ι) : ∃ a b : ℝ, flat a ≤ x ∧ x ≤ flat b := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨0,0,(Subsingleton.elim ..).le,(Subsingleton.elim ..).le⟩
  | inr h =>
    obtain ⟨a,b,l,u⟩ := x.cap h
    exact ⟨a,b,fun _ => l,fun _ => u⟩

def act (σ : ι ≃ κ) (g : ι → ((Frame.Gate _ A B))) (x : Tile W A ι) : Tile W B κ :=
  ⟨_, fun h =>
    (x.cap (h.map σ.symm)).gact (Row.deco (J := tray _ h) σ g)⟩

@[simp] lemma row_act (σ : ι ≃ κ) (g : ι → ((Frame.Gate _ A B))) (x : Tile W A ι) (h) :
    (act σ g x).row h =
      (Web.act _ (Row.deco (J := tray _ h) σ g) (x.row (h.map σ.symm))) := rfl

@[simp] lemma act_zero (σ : ι ≃ κ) (g : ι → ((Frame.Gate _ A B))) :
    act σ g (0 : Tile W A ι) = 0 := by apply Tile.ext; funext; simp

lemma act_seq (σ : ι ≃ κ) (g : ι → ((Frame.Gate _ A B))) (e : κ ≃ τ) (f : κ → ((Frame.Gate _ B C)))
    (x : Tile W A ι) :
    act e f (act σ g x) = act (σ.trans e) (fun i => (Frame.seq _ (g i) (f (σ i)))) x := by
  apply Tile.ext
  funext
  rw [row_act, row_act, row_act, ← Web.act_seq, Row.deco_seq]

def perm (σ : ι ≃ κ) (x : Tile W A ι) : Tile W A κ :=
  act σ (fun _ => F.id A) x

lemma row_perm (σ : ι ≃ κ) (x : Tile W A ι) (h) :
    (perm σ x).row h =
      (Web.act _ (F.rowsPerm A _ _ σ) (x.row (h.map σ.symm))) := by rw [perm, row_act, Row.deco_id]

lemma perm_refl (x : Tile W A ι) : perm (.refl _) x = x := by
  apply Tile.ext; funext; rw [perm, row_act, Row.deco_refl, Web.act_id]

variable (z : (Frame.Gate _ (Frame.box _ A B) C))

def tensor (x : Tile W A ι) (y : Tile W B κ) : Tile W C (ι × κ) :=
  ⟨fun h => Row.tensor z (x.row (h.map Prod.fst)) (y.row (h.map Prod.snd)),
    fun _ => ((x.cap _).gten (y.cap _)).gact _⟩

lemma row_tensor (x : Tile W A ι) (y : Tile W B κ) (h) :
    (tensor z x y).row h =
      Row.tensor z (x.row (h.map Prod.fst)) (y.row (h.map Prod.snd)) := rfl

@[simp] lemma tensor_zero :
    tensor z (0 : Tile W A ι) (0 : Tile W B κ) = 0 := by
  apply Tile.ext; funext; simp [row_tensor, Row.tensor]

lemma tensor_flat (s t : ℝ) :
    tensor z (flat s : Tile W A ι) (flat t : Tile W B κ) = flat (s+t) := by
  apply Tile.ext; funext; simp [row_tensor, Row.tensor]

lemma tensor_mono {x x' : Tile W A ι} {y y' : Tile W B κ} (hx : x ≤ x') (hy : y ≤ y') :
    tensor z x y ≤ tensor z x' y' := fun _ => Row.mono z (hx _) (hy _)

lemma tensor_slide (x : Tile W A ι) (y : Tile W B κ) (s : ℝ) :
    tensor z x (y.slide s) = (tensor z x y).slide s := by
  apply Tile.ext; funext; simp [row_tensor, Row.tensor, ten_shift, Lat.act_shift]

lemma tensor_act (e : ι ≃ τ) (g : ι → ((Frame.Gate _ A A))) (x : Tile W A ι)
    (f : κ ≃ υ) (h : κ → ((Frame.Gate _ B B))) (y : Tile W B κ) :
    tensor z (act e g x) (act f h y) =
      act (e.prodCongr f) (fun p => Wire.parallel z (g p.1) (h p.2)) (tensor z x y) := by
  apply Tile.ext
  funext
  rw [row_tensor, row_act, row_act, row_act, row_tensor]
  exact Row.tensor_deco ..

lemma tensor_swap (z' : (Frame.Gate _ (Frame.box _ B A) C)) (x : Tile W A ι) (y : Tile W B κ) :
    act (Equiv.prodComm ..) (fun _ => (Frame.seq _ (Frame.inv _ z) (Frame.seq _ (F.swap _ _) z'))) (tensor z x y) =
      tensor z' y x := by
  apply Tile.ext
  funext h
  rw [row_act, row_tensor, row_tensor]
  exact Row.tensor_swap z z' (x.row (h.map Prod.snd)) (y.row (h.map Prod.fst))

lemma tensor_assoc {D E T : F} (p : (Frame.Gate _ (Frame.box _ A B) D)) (q : (Frame.Gate _ (Frame.box _ D C) T))
    (r : (Frame.Gate _ (Frame.box _ B C) E)) (s : (Frame.Gate _ (Frame.box _ A E) T))
    (h : (Frame.seq _ (Frame.par _ p (F.id C)) q) = (Frame.seq _ (F.assoc A B C) (Frame.seq _ (Frame.par _ (F.id A) r) s)))
    (x : Tile W A ι) (y : Tile W B κ) (t : Tile W C τ) :
    perm (Equiv.prodAssoc ..) (tensor q (tensor p x y) t) =
      tensor s x (tensor r y t) := by
  apply Tile.ext
  funext k
  rw [row_perm]
  simp only [row_tensor]
  exact Row.tensor_assoc p q r s h (x.row (k.map Prod.fst))
    (y.row ((k.map Prod.snd).map Prod.fst)) (t.row ((k.map Prod.snd).map Prod.snd))

variable [Blocks W]

def Part (e : ι → κ) (x : Tile W A ι) (y : Tile W A κ) : Prop :=
  ∀ h, Row.Piece e (x.row h) (y.row (h.map e))

variable {e : ι → κ} {x : Tile W A ι} {y : Tile W A κ}

lemma Part.inj (p : Part e x y) : Function.Injective e :=
  fun i _ w => (p ⟨i⟩).inj w

lemma Part.slide_by (p : Part e x y) (s : ℝ) :
    Part e (x.slide s) (y.slide s) := fun h => (p h).shift_by _

variable [Polished W]

lemma Part.trans (p : Part e x y) {f : κ → τ} {t}
    (q : Part f y t) : Part (fun i => f (e i)) x t :=
  fun h => (p h).trans (q _) (t.cap _)

lemma part_refl (x : Tile W A ι) : Part id x x :=
  fun _ => Row.piece_refl _ (x.cap _)

lemma part_flat (i : ι → κ) (hi : Function.Injective i) (r : ℝ) :
    Part i (flat r : Tile W A ι) (flat r) :=
  fun _ => Row.piece_anchor _ hi _

lemma part_zero (i : ι → κ) (hi : Function.Injective i) :
    Part i (0 : Tile W A ι) 0 := by simpa using (part_flat (W := W) (A := A) i hi 0)

lemma part_perm (σ : ι ≃ κ) (x : Tile W A ι) : Part σ x (perm σ x) := by
  intro h
  rw [row_perm]
  exact Row.piece_perm _ _ (x.cap h)

lemma Part.act (p : Part e x y)
    (σ : ι ≃ τ) (f : κ ≃ υ) (g : ι → ((Frame.Gate _ A A))) (h : κ → ((Frame.Gate _ A A)))
    (d : τ → υ)
    (ht : ∀ i, f (e i) = d (σ i)) (hg : ∀ i, h (e i) = g i) :
    Part d (act σ g x) (act f h y) := by
  have hd : Function.Injective d := by
    intro i j k
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    rw [← ht, ← ht] at k
    exact congrArg σ (p.inj (f.injective k))
  intro ht'
  exact (p (ht'.map σ.symm)).act (K := tray _ ht') (L := tray _ (ht'.map d))
    (y.cap _) σ f g h d hd ht hg

lemma Part.tensor (p : Part e x y) {f : τ → υ}
    {x' : Tile W B τ} {y'} (q : Part f x' y') :
    Part (Prod.map e f) (tensor z x x') (tensor z y y') := by
  have a : Part (Prod.map e id) (Tile.tensor z x x') (Tile.tensor z y x') :=
    fun h => (p (h.map Prod.fst)).tensor_right z (x'.row (h.map Prod.snd))
  have b : Part (Prod.map id f) (Tile.tensor z y x') (Tile.tensor z y y') :=
    fun h => (q (h.map Prod.snd)).tensor_left z (y.row (h.map Prod.fst))
  exact a.trans b

lemma part_unit_right (u : (Frame.Gate _ F.unit B)) (p : (Frame.Gate _ (Frame.box _ A B) A))
    (h : (Frame.seq _ (Frame.par _ (F.id A) u) p) = F.unitor A) (x : Tile W A ι) (j : κ) :
    Part (fun i => (i,j)) x (tensor p x 0) := by
  intro k
  rw [row_tensor, row_zero, Row.tensor_unit_right u p h]
  exact Row.piece_lay (J := (tray _ k).prod (tray κ ⟨j⟩))
    (Equiv.prodComm ..) _ (fun _ => x.cap k) j

lemma part_unit_left (u : (Frame.Gate _ F.unit B)) (p : (Frame.Gate _ (Frame.box _ B A) A))
    (h : (Frame.seq _ (Frame.par _ u (F.id A)) p) = (Frame.seq _ (F.swap _ _) (F.unitor A))) (x : Tile W A ι) (j : κ) :
    Part (fun i => (j,i)) x (tensor p 0 x) := by
  intro k
  rw [row_tensor, row_zero, Row.tensor_unit_left u p h]
  exact Row.piece_lay (J := (tray κ ⟨j⟩).prod (tray _ k))
    (.refl _) _ (fun _ => x.cap k) j

lemma test {y t : Tile W A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x x' : Tile W A ι),
      j ∈ Set.range e ∧ Part e x y ∧ Part e x' t ∧ x ≤ x') :
    y ≤ t := by
  refine fun _ => Row.test (y.cap _) (t.cap _) ?_
  intro j
  obtain ⟨ι,_,e,x,x',⟨i,w⟩,p,q,le⟩ := h j
  exact ⟨tray ι ⟨i⟩,e,_,_,⟨i,w⟩,p ⟨i⟩,q ⟨i⟩,le ⟨i⟩⟩

lemma test_eq {y t : Tile W A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x : Tile W A ι),
      j ∈ Set.range e ∧ Part e x y ∧ Part e x t) :
    y = t := by
  apply Tile.ext
  funext
  refine Row.test_eq (y.cap _) (t.cap _) ?_
  intro j
  obtain ⟨ι,_,e,x,⟨i,w⟩,p,q⟩ := h j
  exact ⟨tray ι ⟨i⟩,e,_,⟨i,w⟩,p ⟨i⟩,q ⟨i⟩⟩

variable {P : Type*} {I : P → Type} [∀ p, Fintype (I p)]
  {d : ∀ p, I p → κ}

lemma exists_pack (hd : Divides d) (x : ∀ p, Tile W A (I p)) :
    ∃ y, ∀ p, Part (d p) (x p) y := by
  have ne (p : hd.live) : Nonempty (I p) := (hd.mem_live _).mp p.2
  have h : Divides (fun p : hd.live => d p) :=
    hd.restrict _ (fun p => (hd.mem_live p).mpr)
  cases isEmpty_or_nonempty κ with
  | inl h =>
    exact ⟨0, fun p hi => isEmptyElim (d p hi.some)⟩
  | inr k =>
    obtain ⟨y,hy,r⟩ := Row.exists_pack (J := tray _ k) (T := fun p => tray _ (ne p)) h
      (fun p => (x p).row (ne p)) (fun p => (x p).cap (ne p))
    exact ⟨⟨fun _ => y, fun _ => hy⟩, fun p hi => r ⟨p,(hd.mem_live p).mpr hi⟩⟩

def pack (hd : Divides d) (x : ∀ p, Tile W A (I p)) : Tile W A κ :=
  (exists_pack hd x).choose

lemma part_pack (hd : Divides d) (x : ∀ p, Tile W A (I p)) (p) :
    Part (d p) (x p) (pack hd x) := (exists_pack hd x).choose_spec p

lemma zero_of_parts {y : Tile W A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ),
      j ∈ Set.range e ∧ Part e 0 y) :
    y = 0 := by
  apply test_eq
  intro j
  obtain ⟨ι,_,e,hj,p⟩ := h j
  exact ⟨ι,_,e,0,hj,p,part_zero e p.inj⟩

end Tile
end Conjectures.Bsd.BookModel.C03.Casting

end
end
end FromC03CastingTile
