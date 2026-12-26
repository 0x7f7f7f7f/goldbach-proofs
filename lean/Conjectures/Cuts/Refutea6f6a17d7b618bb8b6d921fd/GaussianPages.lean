import Mathlib
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.StrictPages
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.RareEvents
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Horizon2
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.PairLimit

/- The page model and its tensor realization. Adapted from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedC03

/- Extra.PositiveGeoTags -/
noncomputable section FromExtraPositiveGeoTags

section

noncomputable section

namespace Conjectures.Bsd.BookModel.PositiveGeo

open Conjectures.Bsd.SeedC03.HeckeWeil Ent AR G Information Conjectures.Bsd.SeedC02.BookData

namespace PowerGate

open G.Frame

variable {F G : G.Frame} (r : Recode F G) (A : F)

def act {n} (g : (Frame.Gate _ (powReg A n) (powReg A n))) :
    (Frame.Gate _ (powReg (r A) n) (powReg (r A) n)) :=
  (Frame.seq _ (r.powerZip A n) (Frame.seq _ (r.map g) (Frame.inv _ (r.powerZip A n))))

lemma refl (n) : act r A (F.id (powReg A n)) = G.id _ := by
  rw [act, Recode.map_id, id_seq, seq_inv]

lemma seq {n} (g g' : (Frame.Gate _ (powReg A n) (powReg A n))) :
    act r A ((Frame.seq _ g g')) = (Frame.seq _ (act r A g) (act r A g')) := by
  unfold act
  rw [Recode.map_seq]
  (apply Frame.faithful <;> simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start, Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap, Recode.map_seq, Recode.map_id, Recode.map_inv])

variable {n m k : ℕ}

lemma par (h : n + m = k) (g : (Frame.Gate _ (powReg A n) (powReg A n))) (f : (Frame.Gate _ (powReg A m) (powReg A m))) :
    act r A ((Frame.seq _ (Frame.inv _ (powGlue A _ _ _ h)) (Frame.seq _ (Frame.par _ g f) (powGlue A _ _ _ h)))) =
      (Frame.seq _ (Frame.inv _ ((powGlue (r A) _ _ _ h))) (Frame.seq _ (Frame.par _ (act r A g) (act r A f)) (powGlue (r A) _ _ _ h))) := by
  unfold act
  apply (seq_cancel_left (powGlue (r A) _ _ _ h) _ _).mp
  (apply Frame.faithful <;> simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start, Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap, Recode.map_seq, Recode.map_id, Recode.map_inv, Recode.map_powGlue])

lemma swap (h : n + m = k) (h' : m + n = k) :
    act r A ((Frame.seq _ (Frame.inv _ (powGlue A _ _ _ h)) (Frame.seq _ (F.swap _ _) (powGlue A _ _ _ h')))) =
      (Frame.seq _ (Frame.inv _ ((powGlue (r A) _ _ _ h))) (Frame.seq _ (G.swap _ _) (powGlue (r A) _ _ _ h'))) := by
  unfold act
  apply (seq_cancel_left (powGlue (r A) _ _ _ h) _ _).mp
  (apply Frame.faithful <;> simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start, Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap, Recode.map_seq, Recode.map_id, Recode.map_inv, Recode.map_powGlue])

end PowerGate

abbrev src : Ent.frame .single := Reg.make (Wire 1)
abbrev deck (n : ℕ) : Reg .single := powReg src n

variable {n m k : ℕ}

def label : (n : ℕ) → deck n () ≃ Wire n
  | 0 => Equiv.ofUnique Unit (Wire 0)
  | n+1 => ((Equiv.refl (Wire 1)).prodCongr (label n)).trans
      (Wire.zip (Nat.add_comm 1 n))

lemma label_glue (h : n + m = k) (x : deck n ()) (y : deck m ()) :
    label k ((powGlue src _ _ _ h).down () (x,y)) =
      Wire.zip h (label n x,label m y) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = m := by omega
    rw [Wire.zip_left]
    rfl
  | succ n ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have h' : n + m = k := by omega
    change Wire.zip (Nat.add_comm 1 k) (x.1,
      label k ((powGlue src _ _ _ h').down () (x.2,y))) = _
    rw [ih]
    exact (Wire.zip_assoc (Nat.add_comm 1 n) h' h (Nat.add_comm 1 k)
      x.1 (label n x.2) (label m y)).symm

def localGate (g : Equiv.Perm (Wire n)) : (Frame.Gate _ (powReg src n) (powReg src n)) :=
  ⟨fun _ => (label n).trans (g.trans (label n).symm)⟩

lemma label_localGate (g : Equiv.Perm (Wire n)) (x : deck n ()) :
    label n ((localGate g).down () x) = g (label n x) :=
  (label n).apply_symm_apply _

lemma label_ext {A : Ent.frame .single} {p q : (Frame.Gate _ A (powReg src n))}
    (h : ∀ x, label n (p.down () x) = label n (q.down () x)) : p = q := by
  apply ULift.ext
  apply Gate.ext
  rintro ⟨⟩ x
  exact (label n).injective (h x)

lemma local_refl :
    localGate (Equiv.refl (Wire n)) = (Ent.frame .single).id (powReg src n) :=
  label_ext fun x => label_localGate (Equiv.refl (Wire n)) x

lemma local_seq (g f : Equiv.Perm (Wire n)) :
    localGate (g.trans f) = (Frame.seq _ (localGate g) (localGate f)) := by
  refine label_ext fun x => ?_
  change _ = label n ((localGate f).down () ((localGate g).down () x))
  rw [label_localGate, label_localGate, label_localGate]
  rfl

lemma local_par (h : n + m = k) (g : Equiv.Perm (Wire n)) (f : Equiv.Perm (Wire m)) :
    localGate (Wire.par h g f) =
      (Frame.seq _ (Frame.inv _ (powGlue src _ _ _ h)) (Frame.seq _ (Frame.par _ (localGate g) (localGate f)) (powGlue src _ _ _ h))) := by
  apply (G.Frame.seq_eq_iff_inv ..).mp
  apply label_ext
  rintro ⟨x,y⟩
  change label k ((localGate _).down () ((powGlue src _ _ _ h).down () (x,y))) =
    label k ((powGlue src _ _ _ h).down ()
      ((localGate g).down () x,(localGate f).down () y))
  rw [label_localGate, label_glue, Wire.par_zip, label_glue,
    label_localGate, label_localGate]

lemma local_swap (h : n + m = k) (h' : m + n = k) :
    localGate (Wire.swap h h') =
      (Frame.seq _ (Frame.inv _ (powGlue src _ _ _ h)) (Frame.seq _ ((Ent.frame .single).swap _ _) (powGlue src _ _ _ h'))) := by
  apply (G.Frame.seq_eq_iff_inv ..).mp
  apply label_ext
  rintro ⟨x,y⟩
  change label k ((localGate _).down () ((powGlue src _ _ _ h).down () (x,y))) =
    label k ((powGlue src _ _ _ h').down () (y,x))
  rw [label_localGate, label_glue, Wire.swap_zip, label_glue]

section
variable (E : Geo .single)

lemma pad_tag (h : n + m = k) {α : Type} {f : Wire n → α} (hf : Uniform f) :
    tag E (deck k) (Wire.pad h f ∘ label k) =
    (powGlue src _ _ _ h).down.act ((tensor (tag E (deck n) (f ∘ label n)) 0)) := by
  have hu : Uniform (f ∘ label n) := hf.comp (uniform_equiv _)
  rw [← tag_left E hu]
  symm
  refine tag_push E (hu.comp (uniform_fst _ _)) _ _ ?_
  rintro ⟨x,y⟩
  rw [Function.comp_apply, label_glue, Wire.pad_zip]
  rfl

lemma perm_tag (g : Equiv.Perm (Wire n)) {α : Type} {f : Wire n → α} (hf : Uniform f) :
    (localGate g).down.act (tag E (deck n) ((f ∘ g) ∘ label n)) =
      tag E (deck n) (f ∘ label n) := by
  refine tag_push E ((hf.comp (uniform_equiv g)).comp (uniform_equiv _)) _ _ ?_
  intro a
  rw [Function.comp_apply, label_localGate]

lemma tag_opp [Conical E] {A : Reg .single} {α : Type} {f : A () → α} (hf : Uniform f) :
    ∃ y : E A, size y ^ 2 = Real.log (Nat.card α) ∧ cadd (tag E A f) y = 0 := by
  obtain ⟨C, g, hg⟩ := coords hf
  have hx := act_tag E g hg
  let y := g.symm.act ((tensor (anch E (regOf hf) (-1)) (0 : E C)))
  have hy : g.act y = (tensor (anchor (-1)) 0) := g.act_symm_act _
  refine ⟨y, ?_, ?_⟩
  · rw [← g.size_act, hy, size_sq_tensor, size_sq_anchor, E.rate_eq,
      Reg.rate_single, size_zero]
    change Real.log (Nat.card α) * _ + _ = _
    ring
  · apply g.act_injective
    rw [g.act_cadd, g.act_zero, hx, hy, cadd_tensor, cadd_anchor, shift_anchor, add_neg_cancel, anchor_zero, cadd_zero, tensor_zero]

end

variable {F : G.Frame} {V : Web F} {E : Geo .single}
variable {r : Recode (Ent.frame .single) F} (i : Site E V r)

lemma site_tag_pull {A B : Reg .single} {α : Type} {f : A () → α}
    (hf : Uniform f) (g : Gate B A) :
    (Web.act _ (r.map g.up) (i (tag E B (f ∘ g ())))) = i (tag E A f) := by
  rw [← i.act]
  exact congrArg (fun x : E A => i x) (tag_pull E hf g)

lemma site_tag_coords {A B C : Reg .single} {f : A () → B ()}
    (g : Gate A ((Reg.prod B C))) (hg : ∀ a, (g () a).1 = f a) :
    (Web.act _ (r.map g.up) (i (tag E A f))) =
      (Web.act _ (r.zip B C) (((Web.ten _ (i (anch E B 1)) ((0 : V (r C))))))) := by
  rw [← i.act, act_tag E g hg, i.tensor, i.zero]

def perm (r : Recode (Ent.frame .single) F) (g : Equiv.Perm (Wire n)) :
    (Frame.Gate _ (powReg (r src) n) (powReg (r src) n)) :=
  PowerGate.act r src (localGate g)

section
variable (r)

lemma perm_refl (n : ℕ) : perm r (Equiv.refl (Wire n)) = F.id _ := by
  rw [perm, local_refl, PowerGate.refl]

lemma perm_trans (g f : Equiv.Perm (Wire n)) :
    perm r (g.trans f) = (Frame.seq _ (perm r g) (perm r f)) := by
  unfold perm
  rw [local_seq, PowerGate.seq]

lemma perm_par (h : n + m = k) (g : Equiv.Perm (Wire n)) (f : Equiv.Perm (Wire m)) :
    perm r (Wire.par h g f) =
      (Frame.seq _ (Frame.inv _ ((powGlue (r src) n m k h))) (Frame.seq _ (Frame.par _ (perm r g) (perm r f)) (powGlue (r src) n m k h))) := by
  unfold perm
  rw [local_par, PowerGate.par]

lemma perm_swap (h : n + m = k) (h' : m + n = k) :
    perm r (Wire.swap h h') =
      (Frame.seq _ (Frame.inv _ ((powGlue (r src) n m k h))) (Frame.seq _ (F.swap _ _) (powGlue (r src) m n k h'))) := by
  rw [perm, local_swap, PowerGate.swap]

end

def send (n : ℕ) (x : E (deck n)) : V (powReg (r src) n) :=
  (Web.act _ (Frame.inv _ (r.powerZip src n)) (i x))

lemma send_zero : send i n 0 = 0 := by rw [send, i.zero, Web.act_zero]

lemma send_dist (x y : E (deck n)) : dist (send i n x) (send i n y) = dist x y := by
  rw [send, send, Web.dist_act, i.dist]

lemma send_isometry (n : ℕ) : Isometry (send i n) := Isometry.of_dist_eq (send_dist i)

lemma send_size (x : E (deck n)) : size (send i n x) = size x := by
  change dist (send i n x) 0 = dist x 0
  rw [← send_zero i (n := n), send_dist]

lemma send_refl {W : Web (Ent.frame .single)}
    (j : Site E W (Recode.refl (Ent.frame .single))) (x : E (deck n)) :
    send j n x = j x := by
  rw [send, Recode.refl_powerZip, G.Frame.inv_id, Web.act_id]

lemma send_gate (p : (Frame.Gate _ (powReg src n) (powReg src n))) (x : E (deck n)) :
    send i n (p.down.act x) = (Web.act _ (PowerGate.act r src p) (send i n x)) := by
  rw [send, send, i.act, PowerGate.act, Web.act_seq, Web.act_seq, Web.act_inv]

lemma send_tensor (h : n + m = k) (x : E (deck n)) (y : E (deck m)) :
    send i k ((powGlue src _ _ _ h).down.act ((tensor x y))) =
      (Web.act _ (powGlue (r src) n m k h) (((Web.ten _ (send i n x) (send i m y))))) := by
  rw [send, send, send, i.act, i.tensor]
  have e : (powGlue src _ _ _ h).down.up = powGlue src _ _ _ h := rfl
  rw [e, Recode.map_powGlue, Web.act_seq, Web.inv_act, Web.act_seq,
    Web.act_seq, Web.inv_act]
  simp

def read (n : ℕ) {α : Type} (f : Wire n → α) : V (powReg (r src) n) :=
  send i n (tag E (deck n) (f ∘ label n))

lemma perm_read {α : Type} (g : Equiv.Perm (Wire n)) {f : Wire n → α} (hf : Uniform f) :
    (Web.act _ (perm r g) (read i n (f ∘ g))) = read i n f := by
  unfold perm read
  rw [← send_gate, perm_tag E g hf]

lemma read_pad {α : Type} (h : n + m = k) {f : Wire n → α} (hf : Uniform f) :
    read i k (Wire.pad h f) =
      (Web.act _ (powGlue (r src) n m k h) (((Web.ten _ (read i n f) ((0 : V (powReg (r src) m))))))) := by
  unfold read
  rw [pad_tag E h hf, send_tensor, send_zero]

lemma read_map {α β : Type} {f : Wire n → α} (hf : Uniform f) (e : α ≃ β) :
    read i n (fun a => e (f a)) = read i n f :=
  congrArg (send i n) (tag_map E (A := deck n) (hf.comp (uniform_equiv (label n))) e)

lemma read_size_sq {α : Type} {f : Wire n → α} (hf : Uniform f) :
    size (read i n f) ^ 2 = Real.log (Nat.card α) := by
  rw [read, send_size]
  exact size_sq_tag E (A := deck n) (hf.comp (uniform_equiv (label n)))

lemma read_dist_le_info [Conical E] {α : Type} [AddCommGroup α] {f g : Wire n → α}
    (hf : Uniform f) (hg : Uniform g) :
    dist (read i n f) (read i n g) ≤ 8 * Real.sqrt (info (fun a => f a - g a)) := by
  have hu := uniform_equiv (label n)
  rw [read, read, send_dist, ← hu.info_comp (fun a => f a - g a)]
  exact Conjectures.Bsd.BookModel.BookData.tag_close E (deck n) (hf.comp hu) (hg.comp hu)

variable [Lat V] [Conic V] [Conical E]

lemma send_cadd (x y : E (deck n)) :
    send i n (cadd x y) = cadd (send i n x) (send i n y) :=
  similarity_cadd (f := send i n) (c := 1) (send_zero i)
    (fun a b => by rw [send_dist, one_mul]) x y

lemma read_joint {α β : Type} {f : Wire n → α} {g : Wire n → β}
    (h : Uniform (fun a => (f a, g a))) :
    read i n (fun a => (f a, g a)) = cadd (read i n f) (read i n g) := by
  unfold read
  rw [← send_cadd]
  exact congrArg (send i n) (cadd_tag_pair (A := deck n) (f := f ∘ label n) (w := g ∘ label n)
    E (h.comp (uniform_equiv (label n)))).symm

lemma read_opp {α : Type} {f : Wire n → α} (hf : Uniform f) :
    ∃ y : E (deck n), size (send i n y) ^ 2 = Real.log (Nat.card α) ∧
      cadd (read i n f) (send i n y) = 0 := by
  obtain ⟨y, hy, he⟩ := tag_opp E (A := deck n) (f := f ∘ label n)
    (hf.comp (uniform_equiv (label n)))
  refine ⟨y, by rw [send_size, hy], ?_⟩
  rw [read, ← send_cadd, he, send_zero]

end Conjectures.Bsd.BookModel.PositiveGeo

end
end
end FromExtraPositiveGeoTags

/- Extra.GlobalPages -/
noncomputable section FromExtraGlobalPages

section

noncomputable section

namespace Conjectures.Bsd.BookModel.PositiveGeo

open Conjectures.Bsd.SeedC03.HeckeWeil Ent AR G Information Conjectures.Bsd.SeedC02.BookData

section

variable {F : G.Frame} {V : Web F} [Lat V] {E : Geo .single}
  {r : Recode (Ent.frame .single) F} (j : Site E V r)
  (law : ∀ {A : Reg .single} (x y : E A), displ (j x) (j y) = gauss (dist x y))
  {n : ℕ}

include law

lemma send_displ (x y : E (deck n)) :
    displ (send j n x) (send j n y) = gauss (dist x y) := by
  rw [send, send, ← law x y]
  simp only [displ, call, gap, ← Lat.act_shift, ← Lat.act_inf, len_act]

lemma send_law {α : Type} (x : E (deck n))
    (h : size (send j n x) ^ 2 = Real.log (Nat.card α)) :
    displ 0 (send j n x) = readLaw α := by
  rw [send_size] at h
  rw [← send_zero j (n := n), send_displ j law, dist_comm]
  change gauss (size x) = readLaw α
  rw [gauss, readLaw, h]

end

variable {P : Type} {ν : P → ℝ}

def pages (S : Stage ν) {E : Geo .single} [Conical E]
    (r : Recode (Ent.frame .single) S.F) (j : Site E S.X r)
    (height : ∀ {A : S.F} (x : S.X A), S.h x = 0)
    (law : ∀ {A : Reg .single} (x y : E A), displ (j x) (j y) = gauss (dist x y)) :
    S.Pages where
  bit := r src
  perm g := perm r g
  perm_refl n := perm_refl r n
  perm_trans g f := perm_trans r g f
  perm_par h g f := perm_par r h g f
  perm_swap h h' := perm_swap r h h'
  page n := {
    read f := read j n f
    read_map hf e := read_map j hf e
    read_joint h := read_joint j h
    read_ok _ := height _
    displ_zero {α f} hf :=
      send_law j law (tag E (deck n) (f ∘ label n)) (read_size_sq j hf)
    opp hf := by
      obtain ⟨y, hy, hxy⟩ := read_opp j hf
      exact ⟨send j n y, height _, send_law j law y hy, hxy⟩
    displ_read _ _ := by
      simp only [read, send_displ j law, send_dist, gauss]
    dist_le_info hf hg := read_dist_le_info j hf hg
  }
  perm_read {n α} g {f} hf := perm_read j g hf
  read_pad {n m k α} h {f} hf := read_pad j h hf

end Conjectures.Bsd.BookModel.PositiveGeo

end
end
end FromExtraGlobalPages
