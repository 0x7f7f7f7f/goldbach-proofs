import Conjectures.Bsd.PortNeutralUnitary.A19

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Loc.Reduction.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Place.Killed
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob
variable {W : Coh} [W.Strict] (v : W.Place)
variable (h : ℝ) {A B : W.C.Ob} {f g : W.C.Arr}

theorem tape_eq :
    v.tape h = (1 : W.C.Ob).quot (v.power h 1) := by
  rw [Place.power, incoming_one]; rfl

theorem tapeProj_eq :
    v.tapeProj h = (1 : W.C.Ob).proj (v.power h 1) := by
  rw [Place.power, incoming_one]; rfl

theorem tapeProj_on : (Sheet.Arr.On (v.tapeProj h) 1 (v.tape h)) := Ob.proj_on ..

@[simp] theorem src_tapeProj : (v.tapeProj h).src = 1 := (tapeProj_on ..).src

@[simp] theorem tgt_tapeProj : (v.tapeProj h).tgt = v.tape h := (tapeProj_on ..).tgt

theorem epi_tapeProj : (v.tapeProj h).Epi := Ob.epi_proj ..

theorem ker_tapeProj : (v.tapeProj h).ker = v.power h 1 := by
  (focus (rewrite [tapeProj_eq, ker_proj]; rotate_left; exact power_le v h 1; try with_reducible rfl))

theorem exact_tapeProj : Exact (v.incoming h 1) (v.tapeProj h) :=
  ⟨by exact Eq.trans (tgt_incoming v h 1) (Eq.symm (src_tapeProj v h)), (ker_tapeProj ..).symm⟩

theorem killed_tape {h} (p : 0 ≤ h) : v.Killed h (v.tape h) := by
  rw [tape_eq]
  exact (v.killed_quot_iff p (by exact power_le v h 1)).mpr le_rfl

theorem tor_tape {h} (p : 0 ≤ h) : W.Tor (v.tape h) :=
  (v.killed_tape p).tor

@[simp] theorem tape_zero : v.tape 0 = 0 := by
  rw [tape_eq, power_zero, quot_full]

theorem tape_of_neg {h} (n : h < 0) : v.tape h = 1 := by
  rw [tape_eq, v.power_of_neg n, quot_bot]

theorem tapeProj_of_neg {h} (n : h < 0) : v.tapeProj h = 1 := by
  rw [tapeProj_eq, v.power_of_neg n, proj_bot, id_one]

@[simp] theorem src_reduce (A) : (v.reduce h A).src = A := by
  rw [reduce, src_mul, src_tapeProj, src_id, one_mul]

@[simp] theorem tgt_reduce (A) : (v.reduce h A).tgt = v.red h A := by
  rw [reduce, tgt_mul, tgt_tapeProj, tgt_id, red]

theorem reduce_on (A) : (Sheet.Arr.On (v.reduce h A) A (v.red h A)) := by exact on_iff.mpr ⟨src_reduce v h A, tgt_reduce v h A⟩

theorem epi_reduce (A) : (v.reduce h A).Epi :=
  (v.epi_tapeProj h).mul_id _

theorem red_one : v.red h 1 = v.tape h := mul_one _

theorem reduce_one : v.reduce h 1 = v.tapeProj h := by
  rw [reduce, id_one, mul_one]

theorem exact_reduce (A) : Exact (v.incoming h A) (v.reduce h A) := by
  have ex := (v.exact_tapeProj h).mul_id_of_epi (v.epi_tapeProj h) A
  rw [incoming_one] at ex
  exact ex

theorem ker_reduce (A) : (v.reduce h A).ker = v.power h A :=
  (v.exact_reduce h A).eq.symm

theorem shortExact_reduce {h} (p : 0 ≤ h) (a : W.Bundle A) :
    ShortExact (v.incoming h A) (v.reduce h A) :=
  ⟨v.exact_reduce h A, v.mono_incoming p a, v.epi_reduce ..⟩

theorem killed_red {h} (p : 0 ≤ h) (A) : v.Killed h (v.red h A) :=
  (v.killed_tape p).mul_right _

theorem tor_red {h} (p : 0 ≤ h) (A) : W.Tor (v.red h A) :=
  (v.killed_red p A).tor

theorem local_red {h} (p : 0 ≤ h) (A) : v.Local (v.red h A) :=
  (v.killed_red p A).isLocal

@[simp] theorem red_zero (A) : v.red 0 A = 0 := by
  rw [red, tape_zero, zero_mul]

@[simp] theorem red_zero_ob : v.red h 0 = 0 := mul_zero _

theorem red_of_neg {h} (n : h < 0) (A) : v.red h A = A := by
  rw [red, v.tape_of_neg n, one_mul]

theorem reduce_of_neg {h} (n : h < 0) (A) : v.reduce h A = A.id := by
  rw [reduce, v.tapeProj_of_neg n, one_mul]

theorem d_red {h} (p : 0 ≤ h) (a : W.Bundle A) :
    W.d (v.red h A) = v.weight * h * W.r A := by
  have e := W.d_shortExact (v.shortExact_reduce p a)
  rw [tgt_incoming, src_incoming, tgt_reduce, d_shift, mul_neg,
    neg_mul, add_assoc] at e
  exact (neg_add_eq_zero.mp (add_left_cancel ((add_zero _).trans e)).symm).symm

theorem d_tape {h} (p : 0 ≤ h) :
    W.d (v.tape h) = v.weight * h := by
  rw [← red_one, v.d_red p W.bundle_one, W.r_one, mul_one]

theorem red_ne_zero {h} (p : 0 < h) (a : W.Bundle A) (n : A ≠ 0) :
    v.red h A ≠ 0 := by
  intro z
  have t : 0 < W.d (v.red h A) := by
    rw [v.d_red p.le a]
    exact mul_pos (mul_pos v.pos p) (a.r_pos n)
  rw [z, W.d_zero] at t
  exact t.false

theorem red_not_bundle {h} (p : 0 ≤ h) (n : v.red h A ≠ 0) :
    ¬ W.Bundle (v.red h A) :=
  fun b => n (b.eq_zero (v.tor_red p A))

theorem tape_not_bundle {h} (p : 0 < h) : ¬ W.Bundle (v.tape h) := by
  intro b
  have t := v.d_tape p.le
  rw [b.eq_zero (v.tor_tape p.le), W.d_zero] at t
  exact (mul_pos v.pos p).ne t

theorem roof_tape {h} (p : 0 < h) :
    W.roof (v.tape h) = v.tapeProj h := by
  have n := v.tape_not_bundle p
  rw [tape_eq] at n ⊢
  (focus (rewrite [W.roof_quot (by exact power_le v h 1) n, W.roof_id W.bundle_one, comp_id, tapeProj_eq]; rotate_left; exact Ob.src_proj 1 (v.power h 1); try with_reducible rfl))

theorem central_tape : (v.tape h).Central := by
  rcases lt_trichotomy h 0 with n|rfl|p
  · rw [v.tape_of_neg n]
    exact central_one
  · rw [tape_zero]
    exact central_zero
  intro X
  apply apart_of_roof_apart
  · rw [(v.tor_tape p.le).eta]
    exact zero_apart _
  · rw [v.roof_tape p, src_tapeProj]
    exact one_apart _

theorem reduce_eq_proj (A) :
    v.reduce h A = A.proj (v.power h A) := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.reduce_of_neg n, v.power_of_neg n, proj_bot]
  refine W.force_proj_tor (by exact on_iff.mpr ⟨src_reduce v h A, tgt_reduce v h A⟩) (v.epi_reduce ..) (v.ker_reduce ..) (v.tor_red p A) ?_
  intro b
  have pos : 0 < h := p.lt_of_ne (by rintro rfl; simp at b)
  rw [red] at b ⊢
  rw [W.roof_mul b, v.roof_tape pos, reduce,
    mul_eq_comp (v.tapeProj h) (W.roof A), W.roof_tgt,
    src_tapeProj, id_one, one_mul]

theorem red_eq_quot (A) :
    v.red h A = A.quot (v.power h A) := by
  rw [← tgt_reduce, reduce_eq_proj, Ob.tgt_proj]

theorem roof_red (n : ¬ W.Bundle (v.red h A)) :
    W.roof (v.red h A) = (Sheet.Arr.comp (v.reduce h A) (W.roof A)) := by
  rw [red_eq_quot] at n ⊢
  rw [reduce_eq_proj]
  exact W.roof_quot (v.power_le ..) n

theorem roof_red_bundle {h} (p : h ≠ 0) (a : W.Bundle A) :
    W.roof (v.red h A) = v.reduce h A := by
  rcases p.lt_or_gt with n|p
  · rw [v.red_of_neg n, W.roof_id a, v.reduce_of_neg n]
  by_cases z : A = 0
  · rw [z, red_zero_ob, W.roof_id W.bundle_zero]
    have k := v.killed_zero p.le
    rw [reduce_eq_proj, k.power, proj_bot]
  (focus (rewrite [v.roof_red h (v.red_not_bundle p.le (v.red_ne_zero p a z)), W.roof_id a, comp_id]; rotate_left; exact src_reduce v h A; try with_reducible rfl))
namespace Killed
variable {v h}

theorem red_eq (k : v.Killed h A) : v.red h A = A := by
  rw [red_eq_quot, k.power, quot_bot]

theorem reduce_eq (k : v.Killed h A) : v.reduce h A = A.id := by
  rw [reduce_eq_proj, k.power, proj_bot]
end Killed

theorem red_eq_band {h} (p : 0 ≤ h) (a : W.Bundle A) :
    v.red h A = W.band (v.shift (-h) A) A := by
  rw [red_eq_quot, Place.power, v.incoming_eq_incl p a, band]

theorem reduce_eq_bandProj {h} (p : 0 ≤ h) (a : W.Bundle A) :
    v.reduce h A = W.bandProj (v.shift (-h) A) A := by
  rw [reduce_eq_proj, Place.power, v.incoming_eq_incl p a, bandProj]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
end
end

-- Cat.Tensor.EpiKernel.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Arr.Epi
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Arr.Epi
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.RightExact] [C.Reg] {f g : C.Arr}

theorem ker_mul_id_rect (ef : f.Epi) (Y : C.Ob) :
    (f * Y.id).ker = f.ker * Y.full := by
  exact ef.ker_mul_id Y

theorem ker_id_mul_rect (eg : g.Epi) (X : C.Ob) :
    (X.id * g).ker = X.full * g.ker := by
  exact eg.ker_id_mul X

theorem ker_mul_rect (ef : f.Epi) (eg : g.Epi) :
    (f*g).ker = f.ker * g.src.full ⊔ f.src.full * g.ker := by
  exact ef.ker_mul eg
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Arr.Epi
end
end
end

-- C03.Limit.FractionProof.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
section
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable [L.BundleLaws] [∀ i, (W i).Core] [V.Core]
open BLink.FullCut

private theorem ker_mul (x y : L.TLink) :
    (x.num * y.num).FullCut (fun i => (x.p i * y.p i).ker) (x.q * y.q).ker := by
  refine ((x.frac.ker.mul (full y.num)).sup ((full x.num).mul y.frac.ker)
    (x.frac.ker.mul y.frac.ker)
    (y.frac.ker.host.mono fun _ e => mul_le_mul_right e _)
    (x.frac.ker.host.mono fun _ e => mul_le_mul_left e _)).congr₂ ?_ ?_
  · filter_upwards [x.frac.host, y.frac.host] with i a b
    rw [a.2.2.ker_mul_rect b.2.2, a.2.1.src, b.2.1.src]
    rfl
  · rw [x.frac.epi.ker_mul_rect y.frac.epi, x.frac.on.src, y.frac.on.src]

private theorem sub {x : L.TLink} {F G} (h : x.Cut F G) :
    L.Fraction h.numerator
      (fun i => (x.src i).sub (F i)) (x.tgt.sub G)
      (fun i => (x.p i).subMap ((x.p i).comap (F i)) (F i))
      (x.q.subMap (x.q.comap G) G) where
  host := by
    filter_upwards [x.frac.host, h.host] with i a b
    exact ⟨a.1.sub _, a.2.1.subMap .., Arr.epi_subMap (a.2.2.map_comap (by rwa [a.2.1.tgt]))⟩
  tor := x.tor_tgt.sub _
  on := x.frac.on.subMap ..
  epi := Arr.epi_subMap (x.frac.epi.map_comap (x.frac.on.tgt.symm ▸ h.le))
  ker := by
    refine (x.frac.ker.comap_incl h.lift (.of_forall fun i => Arr.ker_le_comap ..)).congr₂ ?_ ?_
    · filter_upwards [x.frac.host, h.host] with i a b
      rw [Arr.ker_subMap (a.2.2.map_comap (a.2.1.tgt.symm ▸ b)).le, a.2.1.src]
    · rw [Arr.ker_subMap (x.frac.epi.map_comap (x.frac.on.tgt.symm ▸ h.le)).le, x.frac.on.src]

private theorem red {v w} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) :
    L.Fraction a
      (fun i => (v i).red h (a.src i)) (w.red h a.tgt)
      (fun i => (v i).reduce h (a.src i)) (w.reduce h a.tgt) where
  host := .of_forall fun i => ⟨(v i).tor_red hh _, by exact Arr.on_iff.mpr ⟨Place.src_reduce (v i) h (a.src i), Place.tgt_reduce (v i) h (a.src i)⟩, (v i).epi_reduce ..⟩
  tor := w.tor_red hh _
  on := by exact Arr.on_iff.mpr ⟨Place.src_reduce w h a.tgt, Place.tgt_reduce w h a.tgt⟩
  epi := w.epi_reduce ..
  ker := by
    refine (of_below (b := p.shift (-h) a) (a := a) (one_mul a.g)
      (a.bundle_src.mono fun i b => (v i).below_incoming hh b)).congr₂ ?_ ?_
    · filter_upwards [a.bundle_src] with i b
      rw [Place.ker_reduce, Place.power, (v i).incoming_eq_incl hh b]; rfl
    · rw [Place.ker_reduce, Place.power, w.incoming_eq_incl hh a.bundle_tgt]; rfl

private theorem fracs : L.FractionLaws where
  zero := {
    host := .of_forall fun i => ⟨(W i).tor_zero, ⟨rfl, rfl⟩, Ob.epi_id _⟩
    tor := V.tor_zero
    on := ⟨rfl, rfl⟩
    epi := Ob.epi_id _
    ker := (full 0).congr₂ (.of_forall fun i => by simp) (by simp)
  }
  plus x y := {
    host := (x.frac.host.and y.frac.host).mono fun _ ⟨⟨a, h, e⟩, b, k, d⟩ =>
      ⟨a.plus b, h.plus k, e.plus d⟩
    tor := x.tor_tgt.plus y.tor_tgt
    on := x.frac.on.plus y.frac.on
    epi := x.frac.epi.plus y.frac.epi
    ker := by
      refine (x.frac.ker.box y.frac.ker).congr₂ ?_ ?_
      · filter_upwards [x.frac.host, y.frac.host] with i a b
        rw [Arr.ker_plusP, a.2.1.src, b.2.1.src]
      · rw [Arr.ker_plusP, x.frac.on.src, y.frac.on.src]
  }
  mul x y := {
    host := (x.frac.host.and y.frac.host).mono fun _ ⟨⟨a, h, e⟩, _, k, d⟩ =>
      ⟨a.mul_right _, h.mul k, e.mul d⟩
    tor := x.tor_tgt.mul_right _
    on := x.frac.on.mul y.frac.on
    epi := x.frac.epi.mul y.frac.epi
    ker := ker_mul x y
  }
  mul_left a x := {
    host := x.frac.host.mono fun _ ⟨b, h, e⟩ =>
      ⟨b.mul_left _, Arr.On.mul ⟨rfl, rfl⟩ h, (Ob.epi_id _).mul e⟩
    tor := x.tor_tgt.mul_left _
    on := Arr.On.mul ⟨rfl, rfl⟩ x.frac.on
    epi := (Ob.epi_id _).mul x.frac.epi
    ker := ((full a).mul x.frac.ker).congr₂
      (x.frac.host.mono fun _ h => (h.2.2.ker_id_mul_rect _).symm)
      (x.frac.epi.ker_id_mul_rect _).symm
  }
  mul_right x a := {
    host := x.frac.host.mono fun _ ⟨b, h, e⟩ =>
      ⟨b.mul_right _, h.mul ⟨rfl, rfl⟩, e.mul (Ob.epi_id _)⟩
    tor := x.tor_tgt.mul_right _
    on := x.frac.on.mul ⟨rfl, rfl⟩
    epi := x.frac.epi.mul (Ob.epi_id _)
    ker := (x.frac.ker.mul (full a)).congr₂
      (x.frac.host.mono fun _ h => (h.2.2.ker_mul_id_rect _).symm)
      (x.frac.epi.ker_mul_id_rect _).symm
  }
  sub := Ultra.sub
  quot {x F G} h := {
    host := x.frac.host.mono fun _ ⟨a, h, e⟩ =>
      ⟨a.quot _, Arr.On.comp (by (expose_names; exact Arr.on_iff.mpr ⟨Ob.src_proj (x.src x_1) (F x_1), Ob.tgt_proj (x.src x_1) (F x_1)⟩)) h, (Ob.epi_proj ..).comp e (by (expose_names; exact Eq.trans (Arr.on_iff.mp h).right (Eq.symm (Ob.src_proj (x.src x_1) (F x_1)))))⟩
    tor := x.tor_tgt.quot _
    on := Arr.On.comp (by exact Arr.on_iff.mpr ⟨Ob.src_proj x.tgt G, Ob.tgt_proj x.tgt G⟩) x.frac.on
    epi := (Ob.epi_proj ..).comp x.frac.epi (by rw [x.frac.on.tgt]; exact Eq.symm (Ob.src_proj x.tgt G))
    ker := by
      refine h.lift.congr₂ ?_ ?_
      · filter_upwards [x.frac.host, h.host] with i hi l
        rw [Arr.ker_comp (by rw [hi.2.1.tgt]; exact Eq.symm (Ob.src_proj (x.src i) (F i))), Ob.ker_proj l]
      · rw [Arr.ker_comp (by rw [x.frac.on.tgt]; exact Eq.symm (Ob.src_proj x.tgt G)), Ob.ker_proj h.le]
  }
  red := Ultra.red
end

theorem fractionTheory : FractionTheory := by
  intro _ _ _ _ _ _ _ _ _ _ _
  exact fracs
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end

-- Cat.Tensor.EnoughFlat.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut
variable {C : Sheet} [C.Tensor] [C.Reg] [C.RightExact]
  {X Y Z : C.Ob} {U V : C.Cut} {f g p : C.Arr}
section
variable [C.Rectangle]

theorem Arr.Epi.mono_mul_tgt_iff (e : p.Epi)
    (m : (f * p.src.id).Mono) :
    (f * p.tgt.id).Mono ↔
      f.im * p.src.full ⊓ f.tgt.full * p.ker = f.im * p.ker := by
  (focus (rewrite [Mono,
       ← (e.id_mul f.src).comap_inj,
       ← ker_comp, cylinder_comm, ker_comp, comap_bot,
       e.ker_id_mul, e.ker_id_mul,
       ← m.map_inj, Arr.map_comap, im_mul, im_id, map_mul_id_full]; rotate_left; exact ker_le_full p; exact comap_le_full (f * p.src.id) (f.tgt.full * p.ker); exact Eq.mpr (congrArg (fun x => f.src.full * p.ker ≤ x.full) (Eq.trans (src_mul f p.src.id) (congrArg (fun x => f.src * x) (src_id p.src)))) (mul_le_full (le_refl f.src.full) (ker_le_full p)); exact Eq.trans (Eq.trans (tgt_mul f p.src.id) (congrArg (fun x => f.tgt * x) (tgt_id p.src))) (Eq.symm (Eq.trans (src_mul f.tgt.id p) (congrArg (fun x => x * p.src) (src_id f.tgt)))); exact Eq.trans (Eq.trans (tgt_mul f.src.id p) (congrArg (fun x => x * p.tgt) (tgt_id f.src))) (Eq.symm (Eq.trans (src_mul f p.tgt.id) (congrArg (fun x => f.src * x) (src_id p.tgt)))); exact le_trans (ker_le_full (f * p.tgt.id)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (f.src.id * p).tgt.full) (Eq.trans (src_mul f p.tgt.id) (congrArg (fun x => f.src * x) (src_id p.tgt)))) (congrArg (fun x => (f.src * p.tgt).full ≤ x.full) (Eq.trans (tgt_mul f.src.id p) (congrArg (fun x => x * p.tgt) (tgt_id f.src))))) (le_refl (f.src * p.tgt).full)); exact wt_bot_le (f.src.id * p).tgt.full; try with_reducible rfl))

theorem Arr.Epi.mono_tgt_mul_iff (e : p.Epi)
    (m : (p.src.id * f).Mono) :
    (p.tgt.id * f).Mono ↔
      p.ker * f.tgt.full ⊓ p.src.full * f.im = p.ker * f.im := by
  (focus (rewrite [Mono,
       ← (e.mul_id f.src).comap_inj,
       ← ker_comp, ← cylinder_comm, ker_comp, comap_bot,
       e.ker_mul_id, e.ker_mul_id,
       ← m.map_inj, Arr.map_comap, im_mul, im_id, map_id_mul_full, inf_comm]; rotate_left; exact ker_le_full p; exact comap_le_full (p.src.id * f) (p.ker * f.tgt.full); exact Eq.mpr (congrArg (fun x => p.ker * f.src.full ≤ x.full) (Eq.trans (src_mul p.src.id f) (congrArg (fun x => x * f.src) (src_id p.src)))) (mul_le_full (ker_le_full p) (le_refl f.src.full)); exact Eq.trans (Eq.trans (tgt_mul p.src.id f) (congrArg (fun x => x * f.tgt) (tgt_id p.src))) (Eq.symm (Eq.trans (src_mul p f.tgt.id) (congrArg (fun x => p.src * x) (src_id f.tgt)))); exact Eq.trans (Eq.trans (tgt_mul p f.src.id) (congrArg (fun x => p.tgt * x) (tgt_id f.src))) (Eq.symm (Eq.trans (src_mul p.tgt.id f) (congrArg (fun x => x * f.src) (src_id p.tgt)))); exact le_trans (ker_le_full (p.tgt.id * f)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (p * f.src.id).tgt.full) (Eq.trans (src_mul p.tgt.id f) (congrArg (fun x => x * f.src) (src_id p.tgt)))) (congrArg (fun x => (p.tgt * f.src).full ≤ x.full) (Eq.trans (tgt_mul p f.src.id) (congrArg (fun x => p.tgt * x) (tgt_id f.src))))) (le_refl (p.tgt * f.src).full)); exact wt_bot_le (p * f.src.id).tgt.full; try with_reducible rfl))

theorem Arr.Epi.exchange_ker (e : g.Epi) (s : g.tgt.Flat) (hv : V ≤ Y.full) :
    g.ker * Y.full ⊓ g.src.full * V = g.ker * V := by
  obtain ⟨i,m,t,rfl⟩ : ∃ i : C.Arr, i.Mono ∧ i.tgt = Y ∧ i.im = V :=
    ⟨_, mono_incl Y V, tgt_incl .., im_incl hv⟩
  have h : g.src.full * i.im = (g.src.id * i).im := by rw [im_mul, im_id]
  (focus (rewrite [← t, ← e.ker_mul_id, h, inf_comm, ← Arr.map_comap, ← ker_comp,
       cylinder_comm, (s.mono_id_mul m).ker_comp, e.ker_mul_id,
       map_id_mul_full]; rotate_left; exact ker_le_full g; exact Eq.trans (Eq.trans (tgt_mul g i.src.id) (congrArg (fun x => g.tgt * x) (tgt_id i.src))) (Eq.symm (Eq.trans (src_mul g.tgt.id i) (congrArg (fun x => x * i.src) (src_id g.tgt)))); exact Eq.trans (Eq.trans (tgt_mul g.src.id i) (Eq.trans (congrArg (fun x => x * i.tgt) (tgt_id g.src)) (congrArg (fun x => g.src * x) t))) (Eq.symm (Eq.trans (src_mul g i.tgt.id) (congrArg (fun x => g.src * x) (Eq.trans (src_id i.tgt) t)))); try with_reducible rfl))

theorem ShortExact.comap_tensor_cylinder (h : ShortExact f g) (s : g.tgt.Flat)
    (hv : V ≤ Y.full) (m : (f * Y.id).Mono) :
    (f * Y.id).comap (f.tgt.full * V) = f.src.full * V := by
  apply (m.map_inj (by exact comap_le_full (f * Y.id) (f.tgt.full * V)) (by exact Eq.mpr (congrArg (fun x => f.src.full * V ≤ x.full) (Eq.trans (src_mul f Y.id) (congrArg (fun x => f.src * x) (src_id Y)))) (mul_le_full (le_refl f.src.full) hv))).mp
  (focus (rewrite [map_comap, im_mul, im_id, map_mul_id_full, h.eq, h.mid,
       h.epi.exchange_ker s hv]; rotate_left; exact hv; try with_reducible rfl))
end

theorem ShortExact.mono_tensor_descend (h : ShortExact f g) (s : g.tgt.Flat)
    (e : p.Epi) (m : (f * p.src.id).Mono) :
    (f * p.tgt.id).Mono := by
  let := regRectangle C
  rw [e.mono_mul_tgt_iff m, h.eq, h.mid]
  exact h.epi.exchange_ker s (by exact ker_le_full p)

theorem ShortExact.mul_id_of_cover (h : ShortExact f g) (s : g.tgt.Flat)
    (e : p.Epi) (r : p.src.Flat) :
    ShortExact (f * p.tgt.id) (g * p.tgt.id) :=
  ⟨h.toExact.mul_id_of_epi h.epi _,
   h.mono_tensor_descend s e (r.mono_mul_id h.mono), h.epi.mul_id _⟩

theorem ShortExact.mul_id_of_flat_tgt [C.EnoughFlat]
    (h : ShortExact f g) (s : g.tgt.Flat) (Y : C.Ob) :
    ShortExact (f * Y.id) (g * Y.id) := by
  obtain ⟨p,rfl,e,r⟩ := EnoughFlat.cover Y
  exact h.mul_id_of_cover s e r

theorem ShortExact.id_mul_of_flat_tgt [C.EnoughFlat]
    (h : ShortExact f g) (s : g.tgt.Flat) (Y : C.Ob) :
    ShortExact (Y.id * f) (Y.id * g) :=
  ⟨h.toExact.id_mul_of_epi h.epi Y, (h.mul_id_of_flat_tgt s Y).mono.mul_flip,
   h.epi.id_mul _⟩

theorem Ob.Flat.of_tensor_mono (r : f.tgt.Flat)
    (m : ∀ Y : C.Ob, (f * Y.id).Mono) :
    f.src.Flat := by
  rw [flat_iff_mono]
  intro i mi
  apply Mono.mul_flip
  have h := (r.mono_id_mul mi).comp (m i.src) (by exact Eq.trans (Eq.trans (tgt_mul f i.src.id) (congrArg (fun x => f.tgt * x) (tgt_id i.src))) (Eq.symm (Eq.trans (src_mul f.tgt.id i) (congrArg (fun x => x * i.src) (src_id f.tgt)))))
  rw [← cylinder_comm] at h
  exact h.of_comp

theorem ShortExact.flat_left [C.EnoughFlat]
    (h : ShortExact f g) (r : f.tgt.Flat) (s : g.tgt.Flat) :
    f.src.Flat :=
  r.of_tensor_mono fun Y => (h.mul_id_of_flat_tgt s Y).mono

omit [C.Tensor] [C.Reg] [C.RightExact] in
theorem Exact.mono_of_pair (h : Exact f g)
    {v w k : C.Arr} (t : f.tgt = v.src)
    (m : ((Sheet.Arr.comp v f)).Mono) (e : (Sheet.Arr.comp k v) = (Sheet.Arr.comp w g))
    (u : g.tgt = w.src) (n : w.Mono) :
    v.Mono := by
  have a : v.ker ≤ f.im := by
    rw [h.eq, ← n.ker_comp u, ← e]
    exact ker_le_ker_comp ..
  rw [Mono, ← inf_of_le_right a, ← map_comap, ← ker_comp t, m.ker, map_bot]

theorem ShortExact.flat_middle [C.EnoughFlat]
    (h : ShortExact f g) (r : f.src.Flat) (s : g.tgt.Flat) :
    f.tgt.Flat := by
  rw [flat_iff_mono]
  intro i mi
  apply Mono.mul_flip
  have m := (h.mul_id_of_flat_tgt s i.tgt).mono.comp (r.mono_id_mul mi) (by exact Eq.trans (Eq.trans (tgt_mul f.src.id i) (congrArg (fun x => x * i.tgt) (tgt_id f.src))) (Eq.symm (Eq.trans (src_mul f i.tgt.id) (congrArg (fun x => f.src * x) (src_id i.tgt)))))
  rw [cylinder_comm] at m
  apply (h.toExact.mul_id_of_epi h.epi i.src).mono_of_pair (by exact Eq.trans (Eq.trans (tgt_mul f i.src.id) (congrArg (fun x => f.tgt * x) (tgt_id i.src))) (Eq.symm (Eq.trans (src_mul f.tgt.id i) (congrArg (fun x => x * i.src) (src_id f.tgt))))) m
    (k := g * i.tgt.id) _ (by exact Eq.trans (Eq.trans (tgt_mul g i.src.id) (congrArg (fun x => g.tgt * x) (tgt_id i.src))) (Eq.symm (Eq.trans (src_mul g.tgt.id i) (congrArg (fun x => x * i.src) (src_id g.tgt))))) (s.mono_id_mul mi)
  rw [h.mid, cylinder_comm]
section
variable [C.Coker]

theorem ShortExact.flat_right_of_forall_mono (h : ShortExact f g) (r : g.src.Flat)
    (m : ∀ Y : C.Ob, (f * Y.id).Mono) :
    g.tgt.Flat := by
  rw [flat_iff_mono]
  intro i mi
  apply Mono.mul_flip
  let := regRectangle C
  rw [h.epi.mono_tgt_mul_iff (r.mono_id_mul mi)]
  have a := ((epi_proj i.tgt i.im).mono_mul_tgt_iff (m _)).mp (m _)
  rwa [ker_proj (by exact im_le_full i), src_proj, h.eq, h.mid] at a

theorem ShortExact.flat_right_iff [C.EnoughFlat] (h : ShortExact f g) (r : g.src.Flat) :
    g.tgt.Flat ↔ ∀ Y : C.Ob, (f * Y.id).Mono :=
  ⟨fun s Y => (h.mul_id_of_flat_tgt s Y).mono,
   h.flat_right_of_forall_mono r⟩
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C03.Loc.Red.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Place.Killed
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob
variable {W : Coh} [W.Strict] (v : W.Place)
variable (h : ℝ) {A B : W.C.Ob} {f g : W.C.Arr}

@[simp] theorem src_redArr (f) : (v.redArr h f).src = v.red h f.src :=
  src_mul ..

@[simp] theorem tgt_redArr (f) : (v.redArr h f).tgt = v.red h f.tgt :=
  tgt_mul ..

theorem redArr_on (hf : (Sheet.Arr.On f A B)) :
    (Sheet.Arr.On (v.redArr h f) (v.red h A) (v.red h B)) := by exact on_iff.mpr ⟨Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left), Eq.trans (tgt_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).right)⟩

@[simp] theorem redArr_id (A : W.C.Ob) :
    v.redArr h A.id = (v.red h A).id :=
  (id_mul ..).symm

@[simp] theorem redArr_zero_arr (A B : W.C.Ob) :
    v.redArr h (A.zero B) = (v.red h A).zero (v.red h B) :=
  mul_zero_arr ..

theorem redArr_add (e : f.Par g) :
    v.redArr h (f + g) = v.redArr h f + v.redArr h g :=
  mul_add_arr _ e

@[simp] theorem redArr_neg (f) :
    v.redArr h (-f) = -v.redArr h f :=
  mul_neg_arr ..

theorem redArr_sub (e : f.Par g) :
    v.redArr h (f - g) = v.redArr h f - v.redArr h g :=
  mul_sub_arr _ e

theorem redArr_comp (mid : f.tgt = g.src) :
    v.redArr h ((Sheet.Arr.comp g f)) = (Sheet.Arr.comp (v.redArr h g) (v.redArr h f)) :=
  id_mul_comp _ mid

theorem redArr_of_neg {h} (n : h < 0) (f) :
    v.redArr h f = f := by
  rw [redArr, v.tape_of_neg n, id_one, one_mul]

theorem iso_redArr (i : f.Iso) : (v.redArr h f).Iso :=
  (iso_id _).mul i

theorem epi_redArr (e : f.Epi) : (v.redArr h f).Epi :=
  e.id_mul _

theorem exact_redArr (ex : Exact f g) (e : g.Epi) :
    Exact (v.redArr h f) (v.redArr h g) :=
  ex.id_mul_of_epi e _

theorem shortExact_redArr (ex : ShortExact f g) (b : W.Bundle g.tgt) :
    ShortExact (v.redArr h f) (v.redArr h g) :=
  ex.id_mul_of_flat_tgt b.flat _

theorem redArr_reduce (hf : (Sheet.Arr.On f A B)) :
    (Sheet.Arr.comp (v.redArr h f) (v.reduce h A)) = (Sheet.Arr.comp (v.reduce h B) f) := by
  (focus (rewrite [redArr, reduce, reduce, ← comp_mul_comp, id_comp, comp_id,
    mul_eq_comp (v.tapeProj h) f, src_tapeProj, id_one, one_mul, hf.tgt]; rotate_left; exact (on_iff.mp hf).left; exact tgt_tapeProj v h; exact Eq.trans (tgt_tapeProj v h) (Eq.symm (src_id (v.tape h))); exact Eq.trans (tgt_id A) (Eq.symm (on_iff.mp hf).left); try with_reducible rfl))

theorem redArr_eq_of_reduce (hf : (Sheet.Arr.On f A B))
    (s : g.src = v.red h A)
    (e : (Sheet.Arr.comp g (v.reduce h A)) = (Sheet.Arr.comp (v.reduce h B) f)) :
    v.redArr h f = g := by
  apply (v.epi_reduce h A).cancel (by exact Eq.trans (tgt_reduce v h A) (Eq.symm (Eq.trans (src_redArr v h f) (congrArg (fun x => v.red h x) (on_iff.mp hf).left)))) (by exact Eq.trans (tgt_reduce v h A) (Eq.symm s))
  rw [v.redArr_reduce h hf, e]

theorem map_redArr_reduce (hf : (Sheet.Arr.On f A B)) (U) :
    (v.redArr h f).map ((v.reduce h A).map U) = (v.reduce h B).map (f.map U) := by
  rw [← map_comp, v.redArr_reduce h hf, map_comp]

theorem map_reduce {U} (u : U ≤ A.full) :
    (v.reduce h A).map U = (v.tape h).full * U := by
  calc
    _ = (v.tapeProj h * A.id).map ((1 : W.C.Ob).full * U) := by
      rw [reduce, full_one, one_mul]
    _ = _ := by
      (focus (rewrite [map_mul_id _ u, map_full, (v.epi_tapeProj h).im, tgt_tapeProj]; rotate_left; exact src_tapeProj v h; exact Eq.mpr (congrArg (fun x => full 1 ≤ x.full) (src_tapeProj v h)) (le_refl (full 1)); try with_reducible rfl))

theorem im_redArr (t : f.tgt = B) :
    (v.redArr h f).im = (v.reduce h B).map f.im := by
  (focus (rewrite [map_reduce, redArr, im_mul, im_id]; rotate_left; exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) t) (le_refl B.full)); try with_reducible rfl))
namespace Killed
variable {v h}

theorem redArr_eq (a : v.Killed h A) (b : v.Killed h B) (hf : (Sheet.Arr.On f A B)) :
    v.redArr h f = f := by
  apply v.redArr_eq_of_reduce h hf (hf.src.trans a.red_eq.symm)
  (focus (rewrite [a.reduce_eq, b.reduce_eq, comp_id, id_comp]; rotate_left; exact (on_iff.mp hf).right; exact (on_iff.mp hf).left; try with_reducible rfl))

theorem redArr_reduce (b : v.Killed h B) (hf : (Sheet.Arr.On f A B)) :
    (Sheet.Arr.comp (v.redArr h f) (v.reduce h A)) = f := by
  rw [v.redArr_reduce h hf, b.reduce_eq, id_comp hf.tgt]

theorem tape_mul (a : v.Killed h A) {U} (u : U ≤ A.full) :
    (v.tape h).full * U = U := by
  rw [← v.map_reduce _ u, a.reduce_eq, map_id, inf_of_le_left u]
end Killed

theorem red_mul (A B : W.C.Ob) :
    v.red h (A * B) = v.red h A * B :=
  (mul_assoc ..).symm

theorem redArr_mul (f g : W.C.Arr) :
    v.redArr h (f * g) = v.redArr h f * g :=
  (mul_assoc ..).symm

theorem reduce_mul (A B : W.C.Ob) :
    v.reduce h (A * B) = v.reduce h A * B.id := by
  rw [reduce, id_mul, ← mul_assoc]
  rfl

theorem red_eq_right (A) :
    v.red h A = A * v.tape h :=
  (v.central_tape h).mul_comm _

theorem redArr_eq_right (f) :
    v.redArr h f = f * (v.tape h).id :=
  (v.central_tape h).id_comm _

theorem reduce_eq_right (A) :
    v.reduce h A = A.id * v.tapeProj h :=
  (v.tapeProj_on h).mul_comm central_one (v.central_tape h) _

theorem mul_red (A B : W.C.Ob) :
    v.red h (A * B) = A * v.red h B := by
  rw [red_eq_right, red_eq_right, mul_assoc]

theorem mul_redArr (f g : W.C.Arr) :
    v.redArr h (f * g) = f * v.redArr h g := by
  rw [redArr_eq_right, redArr_eq_right, mul_assoc]

theorem mul_reduce (A B : W.C.Ob) :
    v.reduce h (A * B) = A.id * v.reduce h B := by
  rw [reduce_eq_right, reduce_eq_right, id_mul, mul_assoc]

theorem swap_red_left (A B) :
    (v.red h A).swap B = v.redArr h (A.swap B) :=
  (v.central_tape h).swap_mul_left ..

theorem swap_red_right (A B : W.C.Ob) :
    A.swap (v.red h B) = v.redArr h (A.swap B) :=
  (v.central_tape h).swap_mul_right ..

theorem red_shift (w : W.Place) (t) (A) :
    v.red h (w.shift t A) = w.shift t (v.red h A) :=
  v.mul_red h _ _

theorem redArr_shiftArr (w : W.Place) (t) (f) :
    v.redArr h (w.shiftArr t f) = w.shiftArr t (v.redArr h f) :=
  v.mul_redArr h _ _

theorem reduce_shift (w : W.Place) (t) (A) :
    v.reduce h (w.shift t A) = w.shiftArr t (v.reduce h A) :=
  v.mul_reduce h _ _

theorem redArr_step (w : W.Place) (s t) (A) :
    v.redArr h (w.step s t A) = w.step s t (v.red h A) := by
  rw [step, mul_redArr, redArr_id, step]

theorem redArr_incoming (w : W.Place) (t) (A) :
    v.redArr h (w.incoming t A) = w.incoming t (v.red h A) := by
  rw [incoming_eq, redArr_step, incoming_eq]

theorem redArr_outgoing (w : W.Place) (t) (A) :
    v.redArr h (w.outgoing t A) = w.outgoing t (v.red h A) := by
  rw [outgoing_eq, redArr_step, outgoing_eq]

theorem red_comm (w : W.Place) (k) (A) :
    v.red h (w.red k A) = w.red k (v.red h A) :=
  v.mul_red h _ _

theorem redArr_comm (w : W.Place) (k) (f) :
    v.redArr h (w.redArr k f) = w.redArr k (v.redArr h f) :=
  v.mul_redArr h _ _

theorem redArr_on_reduce (w : W.Place) (k) (A) :
    v.redArr h (w.reduce k A) = w.reduce k (v.red h A) := by
  rw [reduce, mul_redArr, redArr_id, reduce]

theorem reduce_comm (w : W.Place) (k) (A) :
    (Sheet.Arr.comp (v.reduce h (w.red k A)) (w.reduce k A)) = (Sheet.Arr.comp (w.reduce k (v.red h A)) (v.reduce h A)) := by
  rw [← redArr_on_reduce, w.redArr_reduce k (v.reduce_on h A)]

theorem red_red_of_ge {h k} (p : 0 ≤ h) (le : h ≤ k) (A) :
    v.red k (v.red h A) = v.red h A :=
  ((v.killed_red p A).of_le le).red_eq

theorem red_red_of_le {h k} (p : 0 ≤ k) (le : k ≤ h) (A) :
    v.red k (v.red h A) = v.red k A := by
  rw [red_comm, v.red_red_of_ge p le]

theorem red_red {h k} (p : 0 ≤ h) (q : 0 ≤ k) (A) :
    v.red h (v.red k A) = v.red (min h k) A := by
  rcases le_total h k with r|r
  · rw [min_eq_left r, v.red_red_of_le p r]
  · rw [min_eq_right r, v.red_red_of_ge q r]

theorem redArr_redArr_of_ge {h k} (p : 0 ≤ h) (le : h ≤ k) (f : W.C.Arr) :
    v.redArr k (v.redArr h f) = v.redArr h f :=
  ((v.killed_red p f.src).of_le le).redArr_eq
    ((v.killed_red p f.tgt).of_le le) (by exact on_iff.mpr ⟨src_redArr v h f, tgt_redArr v h f⟩)

theorem redArr_redArr_of_le {h k} (p : 0 ≤ k) (le : k ≤ h) (f) :
    v.redArr k (v.redArr h f) = v.redArr k f := by
  rw [redArr_comm, v.redArr_redArr_of_ge p le]

theorem redArr_redArr {h k} (p : 0 ≤ h) (q : 0 ≤ k) (f) :
    v.redArr h (v.redArr k f) = v.redArr (min h k) f := by
  rcases le_total h k with r|r
  · rw [min_eq_left r, v.redArr_redArr_of_le p r]
  · rw [min_eq_right r, v.redArr_redArr_of_ge q r]

theorem reduce_red_of_ge {h k} (p : 0 ≤ h) (le : h ≤ k) (A) :
    v.reduce k (v.red h A) = (v.red h A).id :=
  ((v.killed_red p A).of_le le).reduce_eq

theorem reduce_reduce_of_ge {h k} (p : 0 ≤ h) (le : h ≤ k) (A) :
    (Sheet.Arr.comp (v.reduce k (v.red h A)) (v.reduce h A)) = v.reduce h A := by
  (focus (rewrite [v.reduce_red_of_ge p le, id_comp]; rotate_left; exact tgt_reduce v h A; try with_reducible rfl))

theorem reduce_reduce_of_le {h k} (p : 0 ≤ k) (le : k ≤ h) (A) :
    (Sheet.Arr.comp (v.reduce k (v.red h A)) (v.reduce h A)) = v.reduce k A := by
  rw [reduce_comm, v.reduce_reduce_of_ge p le]

theorem reduce_reduce {h k} (p : 0 ≤ h) (q : 0 ≤ k) (A) :
    (Sheet.Arr.comp (v.reduce h (v.red k A)) (v.reduce k A)) = v.reduce (min h k) A := by
  rcases le_total h k with r|r
  · rw [min_eq_left r, v.reduce_reduce_of_le p r]
  · rw [min_eq_right r, v.reduce_reduce_of_ge q r]

@[simp] theorem red_red_self (A) : v.red h (v.red h A) = v.red h A := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.red_of_neg n]
  · exact v.red_red_of_le p le_rfl A

@[simp] theorem redArr_redArr_self (f) : v.redArr h (v.redArr h f) = v.redArr h f := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.redArr_of_neg n]
  · exact v.redArr_redArr_of_le p le_rfl f

@[simp] theorem reduce_red_self (A) :
    v.reduce h (v.red h A) = (v.red h A).id := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.reduce_of_neg n]
  · exact v.reduce_red_of_ge p le_rfl A

theorem red_mul_red (A B) :
    v.red h A * v.red h B = v.red h (A * B) := by
  rw [← red_mul, ← mul_red, red_red_self]

theorem redArr_mul_redArr (f g) :
    v.redArr h f * v.redArr h g = v.redArr h (f * g) := by
  rw [← redArr_mul, ← mul_redArr, redArr_redArr_self]

theorem reduce_mul_reduce (A B) :
    v.reduce h A * v.reduce h B = v.reduce h (A * B) := by
  rw [mul_eq_comp, tgt_reduce, src_reduce, ← reduce_mul,
      ← mul_reduce, ← mul_red, reduce_red_self, id_comp (tgt_reduce ..)]

theorem redArr_swap (A B : W.C.Ob) :
    v.redArr h (A.swap B) = (v.red h A).swap (v.red h B) := by
  rw [swap_red_left, swap_red_right, redArr_redArr_self]

theorem red_mul_red_min {h k} (p : 0 ≤ h) (q : 0 ≤ k) (A B) :
    v.red h A * v.red k B = v.red (min h k) (A * B) := by
  rw [← red_mul, ← mul_red, v.red_red p q]

theorem redArr_mul_redArr_min {h k} (p : 0 ≤ h) (q : 0 ≤ k) (f g) :
    v.redArr h f * v.redArr k g = v.redArr (min h k) (f * g) := by
  rw [← redArr_mul, ← mul_redArr, v.redArr_redArr p q]

theorem reduce_mul_reduce_min {h k} (p : 0 ≤ h) (q : 0 ≤ k) (A B) :
    v.reduce h A * v.reduce k B = v.reduce (min h k) (A * B) := by
  rw [mul_eq_comp, tgt_reduce, src_reduce, ← reduce_mul,
      ← mul_reduce, ← mul_red, v.reduce_reduce p q]
namespace Killed
variable {v h}

theorem red_mul_eq (a : v.Killed h A) (B) : v.red h B * A = B * A := by
  rw [← red_mul, mul_red, a.red_eq]

theorem mul_red_eq (a : v.Killed h A) (B) : A * v.red h B = A * B := by
  rw [← mul_red, red_mul, a.red_eq]

theorem redArr_mul_eq (a : v.Killed h A) (b : v.Killed h B) (hf : (Sheet.Arr.On f A B)) (g) :
    v.redArr h g * f = g * f := by
  rw [← redArr_mul, mul_redArr, a.redArr_eq b hf]

theorem mul_redArr_eq (a : v.Killed h A) (b : v.Killed h B) (hf : (Sheet.Arr.On f A B)) (g) :
    f * v.redArr h g = f * g := by
  rw [← mul_redArr, redArr_mul, a.redArr_eq b hf]

theorem reduce_mul_id (a : v.Killed h A) (B) :
    v.reduce h B * A.id = (B * A).id := by
  rw [← reduce_mul, (a.mul_left _).reduce_eq]

theorem id_mul_reduce (a : v.Killed h A) (B) :
    A.id * v.reduce h B = (A * B).id := by
  rw [← mul_reduce, (a.mul_right _).reduce_eq]

theorem reduce_mul_eq (a : v.Killed h A) (t : f.tgt = A) (B) :
    v.reduce h B * f = B.id * f := by
  (focus (rewrite [mul_eq_comp, t, a.reduce_mul_id, src_reduce, id_comp]; rotate_left; exact Eq.trans (tgt_mul B.id f) (Eq.trans (congrArg (fun x => x * f.tgt) (tgt_id B)) (congrArg (fun x => B * x) t)); try with_reducible rfl))

theorem mul_reduce_eq (a : v.Killed h A) (t : f.tgt = A) (B) :
    f * v.reduce h B = f * B.id := by
  (focus (rewrite [mul_eq_comp', t, a.id_mul_reduce, src_reduce, id_comp]; rotate_left; exact Eq.trans (tgt_mul f B.id) (Eq.trans (congrArg (fun x => x * B.id.tgt) t) (congrArg (fun x => A * x) (tgt_id B))); try with_reducible rfl))
end Killed
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
end
end

-- C03.Loc.Coprime.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob Cut
variable {W : Coh} [W.Strict] {v w : W.Place}
  {A B : W.C.Ob} {U : W.C.Cut} {h k : ℝ}
namespace Coprime

theorem symm (c : v.Coprime w) : w.Coprime v := by
  intro _ _ p q
  rw [sup_comm, c q p]

theorem sup_mul (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (U : W.C.Cut) :
    v.power h 1 * U ⊔ w.power k 1 * U = U := by
  rw [← sup_mul_cut, c p q, full_one, one_mul]

theorem sup (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (A : W.C.Ob) :
    v.power h A ⊔ w.power k A = A.full := by
  rw [← power_one_mul, ← power_one_mul w, c.sup_mul p q]

theorem crt (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (u : U ≤ A.full) :
    U ⊓ (v.reduce h A).ker ⊔ U ⊓ (w.reduce k A).ker = U := by
  rw [ker_reduce, ker_reduce, ← power_one_mul, ← power_one_mul w]
  refine le_antisymm (sup_le inf_le_left inf_le_left) ((c.sup_mul p q U).symm.trans_le ?_)
  exact sup_le_sup
    (le_inf (v.power_one_mul_le ..) (mul_le_mul_right u _))
    (le_inf (w.power_one_mul_le ..) (mul_le_mul_right u _))

theorem eq_zero (c : v.Coprime w) (a : v.Local A) (b : w.Local A) : A = 0 := by
  obtain ⟨h, a⟩ := a
  obtain ⟨k, b⟩ := b
  rw [← full_eq_bot, ← c.sup a.nonneg b.nonneg, a.power, b.power, sup_idem]

theorem iso_incoming (c : v.Coprime w) (p : 0 ≤ h) (a : w.Local A) :
    (v.incoming h A).Iso := by
  apply W.iso_of_epi (v.incoming_on h A)
  · obtain ⟨k, b⟩ := a
    rw [Epi, tgt_incoming, ← c.sup p b.nonneg, b.power, sup_bot_eq]
    rfl
  · rw [v.eta_incoming p]; exact Iso.mono (iso_id (W.η.ob A))
  · rw [d_shift, a.tor.r_eq, mul_zero, add_zero]

theorem iso_step (c : v.Coprime w) (le : h ≤ k) (a : w.Local A) :
    (v.step h k A).Iso := by
  rw [step_eq_incoming]
  exact c.iso_incoming (sub_nonneg.mpr le) (a.shift _ _)

theorem iso_outgoing (c : v.Coprime w) (p : 0 ≤ h) (a : w.Local A) :
    (v.outgoing h A).Iso := by
  rw [outgoing_eq]; exact c.iso_step p a

theorem iso_redArr_step (c : v.Coprime w) (p : 0 ≤ h) {s t} (le : s ≤ t) (A) :
    (v.redArr h (w.step s t A)).Iso := by
  rw [redArr_step]
  exact c.symm.iso_step le (v.local_red p A)

theorem mul_eq_zero (c : v.Coprime w) (a : v.Local A) (b : w.Local B) : A * B = 0 :=
  c.eq_zero (a.mul_right B) (b.mul_left A)

theorem red_eq_zero (c : v.Coprime w) (p : 0 ≤ h) (a : w.Local A) : v.red h A = 0 :=
  c.eq_zero (v.local_red p A) (a.mul_left _)

theorem ne (c : v.Coprime w) : v ≠ w := by
  rintro rfl
  have a := v.local_red (show (0:ℝ) ≤ 1 by norm_num) 1
  have d := v.d_red (h := 1) (by norm_num) W.bundle_one
  rw [c.eq_zero a a, W.d_zero, W.r_one, mul_one, mul_one] at d
  exact v.pos.ne d
end Coprime

theorem coprime_of_disjoint (d : ∀ A, v.Local A → w.Local A → A = 0) : v.Coprime w := by
  intro h k p q
  let U := v.power h 1 ⊔ w.power k 1
  let X : W.C.Ob := 1
  have u : U ≤ X.full := sup_le (v.power_le ..) (w.power_le ..)
  have vz := ((v.killed_quot_iff p u).mpr le_sup_left).isLocal
  have wz := ((w.killed_quot_iff q u).mpr le_sup_right).isLocal
  exact (quot_eq_zero u).mp (d _ vz wz)

private theorem sup_full_any (p : 0 < h) (u : U ≤ (1 : W.C.Ob).full)
    (e : v.power h 1 ⊔ U = (1 : W.C.Ob).full) (q : 0 ≤ k) :
    v.power k 1 ⊔ U = (1 : W.C.Ob).full := by
  have en (n : ℕ) : v.power (n * h) 1 ⊔ U = (1 : W.C.Ob).full := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, power_zero, sup_of_le_left u]
    | succ n ih =>
      apply le_antisymm (sup_le (v.power_le ..) u)
      rw [Nat.cast_succ, add_mul, one_mul, v.power_add (by positivity) p.le]
      refine ih.symm.trans_le ?_
      refine sup_le ?_ le_sup_right
      calc
        v.power (n * h) 1 = v.power (n * h) 1 * (v.power h 1 ⊔ U) := by rw [e, full_one, mul_one]
        _ ≤ _ := by
          rw [mul_sup_cut]
          exact sup_le_sup le_rfl (v.power_one_mul_le ..)
  obtain ⟨n, hn⟩ := exists_nat_gt (k/h)
  exact le_antisymm (sup_le (v.power_le ..) u)
    ((en n).symm.trans_le (sup_le_sup (v.power_anti q ((div_lt_iff₀ p).mp hn).le _) le_rfl))

theorem coprime_of_pos (p : 0 < h) (q : 0 < k)
    (e : v.power h 1 ⊔ w.power k 1 = (1 : W.C.Ob).full) : v.Coprime w := by
  intro h' k' p' q'
  refine sup_full_any p (w.power_le ..) ?_ p'
  rw [sup_comm]
  exact sup_full_any q (v.power_le ..) ((sup_comm ..).trans e) q'
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
end
end

-- Cat.Tensor.Functors.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
open Arr Cut
variable {C : Sheet} [C.Tensor]

def tensorLeft (X : C.Ob) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob Y := X*Y
  arr f := X.id * f
  src_arr _ := src_mul ..
  tgt_arr _ := tgt_mul ..
  arr_id' _ _ := (id_mul ..).symm
  arr_add' _ _ p _ _ := mul_add_arr _ p
  arr_comp' _ _ t _ _ _ := id_mul_comp _ t

def tensorRight (X : C.Ob) : C.Map C where
  Dom _ := True
  dom_zero := trivial
  dom_plus _ _ := trivial
  dom_iso _ _ := trivial
  ob Y := Y*X
  arr f := f * X.id
  src_arr _ := src_mul ..
  tgt_arr _ := tgt_mul ..
  arr_id' _ _ := (id_mul ..).symm
  arr_add' _ _ p _ _ := add_mul_arr p _
  arr_comp' _ _ t _ _ _ := comp_mul_id t _

instance (X : C.Ob) : X.tensorLeft.Total := ⟨fun _ => trivial⟩

instance (X : C.Ob) : X.tensorRight.Total := ⟨fun _ => trivial⟩

@[simp] theorem tensorLeft_ob (X Y : C.Ob) : X.tensorLeft.ob Y = X*Y := rfl

@[simp] theorem tensorRight_ob (X Y : C.Ob) : X.tensorRight.ob Y = Y*X := rfl

@[simp] theorem tensorLeft_arr (X : C.Ob) (f : C.Arr) :
    X.tensorLeft.arr f = X.id * f := rfl

@[simp] theorem tensorRight_arr (X : C.Ob) (f : C.Arr) :
    X.tensorRight.arr f = f * X.id := rfl

instance [C.Biexact] (X : C.Ob) : Fact X.Flat := ⟨X.flat⟩

instance (X : C.Ob) [h : Fact X.Flat] : X.tensorLeft.MidExact where
  mid p _ _ _ := h.out.exact_id_mul p

instance (X : C.Ob) [h : Fact X.Flat] : X.tensorRight.MidExact where
  mid p _ _ _ := h.out p
variable [C.Rectangle]

class FlatCylinder (X : C.Ob) : Prop where
  inf_mul {Y : C.Ob} {U V : C.Cut} :
    U ≤ Y.full → V ≤ Y.full → (U ⊓ V)*X.full = U*X.full ⊓ V*X.full
  mul_inf {Y : C.Ob} {U V : C.Cut} :
    U ≤ Y.full → V ≤ Y.full → X.full*(U ⊓ V) = X.full*U ⊓ X.full*V
  comap_mul_id {f : C.Arr} {U : C.Cut} :
    U ≤ f.tgt.full → (f * X.id).comap (U*X.full) = f.comap U * X.full
  comap_id_mul {f : C.Arr} {U : C.Cut} :
    U ≤ f.tgt.full → (X.id * f).comap (X.full*U) = X.full * f.comap U

instance [C.FlatRects] (X : C.Ob) : X.FlatCylinder where
  inf_mul hu hv := inf_mul_cut hu hv le_rfl
  mul_inf hu hv := mul_inf_cut le_rfl hu hv
  comap_mul_id hu := Arr.comap_mul_id hu X
  comap_id_mul hu := Arr.comap_id_mul X hu

theorem Flat.flatCylinder [C.Reg] {X : C.Ob} (h : X.Flat) : X.FlatCylinder where
  inf_mul hu hv := h.inf_mul_full hu hv
  mul_inf hu hv := h.full_mul_inf hu hv
  comap_mul_id hu := h.comap_mul_id hu
  comap_id_mul hu := h.comap_id_mul hu

instance [C.Reg] (X : C.Ob) [h : Fact X.Flat] : X.FlatCylinder :=
  h.out.flatCylinder

instance (X : C.Ob) [X.FlatCylinder] : X.tensorLeft.PP where
  cut U := X.full * U
  bot := mul_bot_cut _
  sup := mul_sup_cut _
  full Y _ := (full_mul X Y).symm
  inf _ _ _ _ hu hv := FlatCylinder.mul_inf hu hv
  map _ _ _ _ hu := (map_id_mul le_rfl hu).symm
  comap _ _ _ _ hu := (FlatCylinder.comap_id_mul hu).symm

instance (X : C.Ob) [X.FlatCylinder] : X.tensorRight.PP where
  cut U := U * X.full
  bot := bot_mul_cut _
  sup _ _ := sup_mul_cut ..
  full Y _ := (full_mul Y X).symm
  inf _ _ _ _ hu hv := FlatCylinder.inf_mul hu hv
  map _ _ _ _ hu := (map_mul_id hu le_rfl).symm
  comap _ _ _ _ hu := (FlatCylinder.comap_mul_id hu).symm

@[simp] theorem tensorLeft_cut (X : C.Ob) [X.FlatCylinder] (U : C.Cut) :
    X.tensorLeft.cut U = X.full * U := rfl

@[simp] theorem tensorRight_cut (X : C.Ob) [X.FlatCylinder] (U : C.Cut) :
    X.tensorRight.cut U = U * X.full := rfl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
end
end
end

-- C03.Coh.LineStrict.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Line
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob
variable (W : Coh) [W.Strict] {A B : W.C.Ob} {r : ℝ}

theorem force_enter {f} (p : (Sheet.Arr.On f A B)) (i : f.Iso)
    (g : W.η.arr f = (W.η.ob A).enter r)
    (s : ¬ W.Bundle A →
      (W.roof B).src = (W.roof A).src.tag r ∧
      (Sheet.Arr.comp (W.roof B) ((W.roof A).src.enter r)) = (Sheet.Arr.comp f (W.roof A))) :
    f = A.enter r := by
  have t : (Sheet.Arr.On ((Sheet.Arr.comp f ((A.enter r).inv))) (A.tag r) B) := by exact on_iff.mpr ⟨Eq.trans (src_comp f (A.enter r).inv) (Eq.trans (src_inv (A.enter r)) (tgt_enter A r)), Eq.trans (tgt_comp f (A.enter r).inv) (on_iff.mp p).right⟩
  have sq : (Sheet.Arr.comp (((Sheet.Arr.comp f ((A.enter r).inv)))) (A.enter r)) = f := by
    (focus (rewrite [comp_assoc, Iso.inv_comp, comp_id]; rotate_left; exact Eq.trans (on_iff.mp p).left (Eq.symm (src_enter A r)); exact iso_enter A r; try with_reducible rfl))
  rw [W.compare t (by exact Iso.comp i (Iso.inv (iso_enter A r)) (Eq.trans (Eq.trans (tgt_inv (A.enter r)) (src_enter A r)) (Eq.symm (on_iff.mp p).left))), id_comp (tgt_enter ..)] at sq
  · exact sq.symm
  · (focus (rewrite [W.η.arr_compT, W.η.arr_invT, g, W.η.arr_enterT,
      Iso.comp_inv, tgt_enter, W.η.ob_tagT]; rotate_left; exact iso_enter (W.η.ob A) r; exact iso_enter A r; exact Eq.trans (Eq.trans (tgt_inv (A.enter r)) (src_enter A r)) (Eq.symm (on_iff.mp p).left); try with_reducible rfl))
  · rw [bundle_tag]
    intro h
    obtain ⟨sB, eq⟩ := s h
    obtain ⟨sA, eqA⟩ := W.roof_tag A r
    apply (epi_enter (W.roof A).src r).cancel (by exact Eq.trans (tgt_enter (W.roof A).src r) (Eq.symm (Eq.trans (src_comp (f.comp (A.enter r).inv) (W.roof (A.tag r))) sA))) (by exact Eq.trans (tgt_enter (W.roof A).src r) (Eq.symm sB))
    rw [comp_assoc, eqA, ← comp_assoc, sq, eq]
namespace Line
variable {W} {L : W.C.Ob} (l : W.Line L)
include l

private theorem eta_enter (A) (r) :
    W.η.arr (L.id * A.enter r) = (W.η.ob (L * A)).enter r := by
  rw [l.eta_arr, W.η.arr_enterT, l.eta_ob]

private theorem mul_enter_bundle (a : W.Bundle A) (r) :
    L.id * A.enter r = (L * A).enter r :=
  W.force_enter (B := L * A.tag r) (by exact on_iff.mpr ⟨Eq.trans (src_mul L.id (A.enter r)) (Eq.trans (congrArg (fun x => x * (A.enter r).src) (src_id L)) (congrArg (fun x => L * x) (src_enter A r))), Eq.trans (tgt_mul L.id (A.enter r)) (Eq.trans (congrArg (fun x => x * (A.enter r).tgt) (tgt_id L)) (congrArg (fun x => L * x) (tgt_enter A r)))⟩) (by exact Iso.mul (iso_id L) (iso_enter A r)) (l.eta_enter A r)
    (fun n => (n (l.bundle_mul.mpr a)).elim)

theorem mul_enter (A) (r) :
    L.id * A.enter r = (L * A).enter r := by
  apply W.force_enter (B := L * A.tag r) (by exact on_iff.mpr ⟨Eq.trans (src_mul L.id (A.enter r)) (Eq.trans (congrArg (fun x => x * (A.enter r).src) (src_id L)) (congrArg (fun x => L * x) (src_enter A r))), Eq.trans (tgt_mul L.id (A.enter r)) (Eq.trans (congrArg (fun x => x * (A.enter r).tgt) (tgt_id L)) (congrArg (fun x => L * x) (tgt_enter A r)))⟩) (by exact Iso.mul (iso_id L) (iso_enter A r)) (l.eta_enter A r)
  intro _
  obtain ⟨s, eq⟩ := W.roof_tag A r
  rw [l.roof_mul, l.roof_mul, src_mul, src_mul, src_id, s]
  have h := l.mul_enter_bundle (W.roof_src A) r
  constructor
  · simpa only [tgt_mul, tgt_id, tgt_enter] using congrArg Arr.tgt h
  (focus (rewrite [← h, ← id_mul_comp, ← id_mul_comp, eq]; rotate_left; exact Eq.trans (roof_tgt W A) (Eq.symm (src_enter A r)); exact Eq.trans (tgt_enter (W.roof A).src r) (Eq.symm s); try with_reducible rfl))

theorem strictTag : L.tensorLeft.StrictTag where
  enter _ _ _ := l.mul_enter ..

theorem mul_tag (A) (r) : L * A.tag r = (L * A).tag r :=
  have := l.strictTag
  L.tensorLeft.ob_tagT A r

private theorem eta_mulPlus (A B) :
    W.η.arr (L.mulPlus A B) = (W.η.ob ((Sheet.HasPlus.plus (L * A) (L * B)))).id := by
  (focus (rewrite [mulPlus, W.η.arr_pairT, l.eta_arr, l.eta_arr,
    ← W.η.arr_pairT, pair_fst_snd_id, W.η.arr_idT,
    W.η.ob_plusT, W.η.ob_plusT, l.eta_ob, l.eta_ob]; rotate_left; exact Eq.trans (src_fstP A B) (Eq.symm (src_sndP A B)); exact Eq.trans (Eq.trans (src_mul L.id (A.fst B)) (Eq.trans (congrArg (fun x => x * (A.fst B).src) (src_id L)) (congrArg (fun x => L * x) (src_fstP A B)))) (Eq.symm (Eq.trans (src_mul L.id (A.snd B)) (Eq.trans (congrArg (fun x => x * (A.snd B).src) (src_id L)) (congrArg (fun x => L * x) (src_sndP A B))))); try with_reducible rfl))

private theorem mulPlus_bundle (a : W.Bundle A) (b : W.Bundle B) :
    L.mulPlus A B = ((Sheet.HasPlus.plus (L * A) (L * B))).id :=
  W.compare_tgt (mulPlus_on ..) (iso_mulPlus ..) (l.eta_mulPlus A B)
    (fun n => (n (l.bundle.mul (a.plus b))).elim)

theorem mulPlus_id (A B) :
    L.mulPlus A B = ((Sheet.HasPlus.plus (L * A) (L * B))).id := by
  apply W.compare_tgt (mulPlus_on ..) (iso_mulPlus ..) (l.eta_mulPlus A B)
  intro _
  (focus (rewrite [l.roof_mul, W.roof_plus,
    mulPlus_nat_on (Z := L) (W.roof_on A) (W.roof_on B),
    l.mulPlus_bundle, comp_id, W.roof_plus, l.roof_mul, l.roof_mul]; rotate_left; exact Eq.trans (src_plusP (L.id * W.roof A) (L.id * W.roof B)) (Eq.trans (congrArg (fun x => HasPlus.plus x (L.id * W.roof B).src) (Eq.trans (src_mul L.id (W.roof A)) (congrArg (fun x => x * (W.roof A).src) (src_id L)))) (congrArg (fun x => HasPlus.plus (L * (W.roof A).src) x) (Eq.trans (src_mul L.id (W.roof B)) (congrArg (fun x => x * (W.roof B).src) (src_id L))))); exact roof_src W A; exact roof_src W B; exact on_iff.mpr ⟨src_id L, tgt_id L⟩; try with_reducible rfl))

theorem mul_fst (A B) :
    L.id * A.fst B = (L * A).fst (L * B) := by
  (focus (rewrite [← fst_mulPlus, l.mulPlus_id, comp_id]; rotate_left; exact src_fstP (L * A) (L * B); try with_reducible rfl))

theorem mul_snd (A B) :
    L.id * A.snd B = (L * A).snd (L * B) := by
  (focus (rewrite [← snd_mulPlus, l.mulPlus_id, comp_id]; rotate_left; exact src_sndP (L * A) (L * B); try with_reducible rfl))

theorem strictAdd : L.tensorLeft.StrictAdd where
  zero := mul_zero L
  fst _ _ _ _ := l.mul_fst ..
  snd _ _ _ _ := l.mul_snd ..

theorem mul_plus (A B) :
    L * ((Sheet.HasPlus.plus A B)) = (Sheet.HasPlus.plus (L * A) (L * B)) :=
  have := l.strictAdd
  L.tensorLeft.ob_plusT A B

theorem mul_plus_arr (f g) :
    L.id * ((Sheet.HasPlus.plus f g)) = (Sheet.HasPlus.plus (L.id * f) (L.id * g)) :=
  have := l.strictAdd
  L.tensorLeft.arr_plusT f g
variable {U : W.C.Cut}

theorem mul_proj (u : U ≤ A.full) :
    L.id * A.proj U = (L * A).proj (L.full * U) := by
  apply W.force_proj (B := L * A.quot U) (by exact on_iff.mpr ⟨Eq.trans (src_mul L.id (A.proj U)) (Eq.trans (congrArg (fun x => x * (A.proj U).src) (src_id L)) (congrArg (fun x => L * x) (Ob.src_proj A U))), Eq.trans (tgt_mul L.id (A.proj U)) (Eq.trans (congrArg (fun x => x * (A.proj U).tgt) (tgt_id L)) (congrArg (fun x => L * x) (Ob.tgt_proj A U)))⟩) (by exact Epi.mul (Iso.epi (iso_id L)) (Ob.epi_proj A U))
  · (focus (rewrite [l.bundle.flat.ker_id_mul, ker_proj]; rotate_left; exact u; try with_reducible rfl))
  · (focus (rewrite [l.eta_arr, l.eta_ob, l.eta_cut, W.η.arr_projT]; rotate_left; exact u; try with_reducible rfl))
  · rw [l.bundle_mul]
    intro n
    (focus (rewrite [l.roof_mul, l.roof_mul, W.roof_quot u n, id_mul_comp]; rotate_left; exact Eq.trans (roof_tgt W A) (Eq.symm (Ob.src_proj A U)); try with_reducible rfl))

theorem mul_quot (u : U ≤ A.full) :
    L * A.quot U = (L * A).quot (L.full * U) := by
  simpa using congrArg Arr.tgt (l.mul_proj u)

theorem strictQuot [L.FlatCylinder] : L.tensorLeft.StrictQuot where
  proj _ _ _ _ u := l.mul_proj u

private theorem mul_incl_of (u : U ≤ A.full)
    (r : ¬ W.Bundle (A.sub U) →
      L.id * (W.roof A).src.incl ((W.roof A).comap U) =
        (L * (W.roof A).src).incl (L.full * (W.roof A).comap U)) :
    L.id * A.incl U = (L * A).incl (L.full * U) := by
  apply W.force_incl (A := L * A.sub U) (by exact on_iff.mpr ⟨Eq.trans (src_mul L.id (A.incl U)) (Eq.trans (congrArg (fun x => x * (A.incl U).src) (src_id L)) (congrArg (fun x => L * x) (src_incl A U))), Eq.trans (tgt_mul L.id (A.incl U)) (Eq.trans (congrArg (fun x => x * (A.incl U).tgt) (tgt_id L)) (congrArg (fun x => L * x) (tgt_incl A U)))⟩)
    (l.bundle.flat.mono_id_mul (mono_incl ..))
  · (focus (rewrite [im_mul, im_incl, im_id]; rotate_left; exact u; try with_reducible rfl))
  · (focus (rewrite [l.eta_arr, l.eta_ob, l.eta_cut, W.η.arr_inclT]; rotate_left; exact u; try with_reducible rfl))
  · rw [l.bundle_mul]
    intro n
    (focus (rewrite [l.roof_mul, l.roof_mul, ← id_mul_comp, W.roof_sub u n,
      id_mul_comp, src_mul, src_id, l.bundle.flat.comap_id_mul, r n]; rotate_left; exact le_trans u (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (roof_tgt W A)) (le_refl A.full)); exact tgt_incl (W.roof A).src ((W.roof A).comap U); exact Eq.trans (roof_tgt W (A.sub U)) (Eq.symm (src_incl A U)); try with_reducible rfl))

theorem mul_incl (u : U ≤ A.full) :
    L.id * A.incl U = (L * A).incl (L.full * U) := by
  apply l.mul_incl_of u
  intro _
  apply l.mul_incl_of (by exact comap_le_full (W.roof A) U)
  intro n
  exact (n (by exact Bundle.sub (roof_src W A) ((W.roof A).comap U))).elim

theorem mul_sub (u : U ≤ A.full) :
    L * A.sub U = (L * A).sub (L.full * U) := by
  simpa using congrArg Arr.src (l.mul_incl u)

theorem strictSub [L.FlatCylinder] : L.tensorLeft.StrictSub where
  incl _ _ _ _ u := l.mul_incl u
end Line
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Coh.Tensor.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Saturated
open Conjectures.Bsd.SeedC03.Coh.Host
open Conjectures.Bsd.SeedC03.Coh.Reg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}
namespace Saturated
variable {W}

theorem shortExact_mul (h : W.Saturated A U) (B : W.C.Ob) :
    ShortExact (A.incl U * B.id) (A.proj U * B.id) :=
  (A.shortExact U).mul_id_of_flat_tgt (by rw [Ob.tgt_proj]; exact h.bundle.flat) B

theorem shortExact_mul' (h : W.Saturated B V) (A : W.C.Ob) :
    ShortExact (A.id * B.incl V) (A.id * B.proj V) :=
  (B.shortExact V).id_mul_of_flat_tgt (by rw [Ob.tgt_proj]; exact h.bundle.flat) A

theorem exchange (h : W.Saturated A U) (v : V ≤ B.full) :
    U * B.full ⊓ A.full * V = U * V := by
  have e := (A.epi_proj U).exchange_ker (by rw [Ob.tgt_proj]; exact h.bundle.flat) v
  rwa [Ob.ker_proj h.le, Ob.src_proj] at e

theorem exchange' (h : W.Saturated B V) (u : U ≤ A.full) :
    U * B.full ⊓ A.full * V = U * V := by
  have v := h.le
  have eq := congrArg (B.swap A).map (h.exchange u)
  (focus (rewrite [(B.mono_swap A).map_inf, Ob.map_swap_mul, Ob.map_swap_mul, Ob.map_swap_mul] at eq; rotate_left; exact v; exact u; exact le_refl B.full; exact u; exact v; exact le_refl A.full; try with_reducible rfl))
  rwa [inf_comm]

theorem mul_full (h : W.Saturated A U) (b : W.Bundle B) :
    W.Saturated (A * B) (U * B.full) := by
  have k := (h.bundle.mul b).saturated_ker
    (show (Sheet.Arr.On (A.proj U * B.id) (A * B) (A.quot U * B)) by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_mul (A.proj U) B.id) (Eq.trans (congrArg (fun x => x * B.id.src) (Ob.src_proj A U)) (congrArg (fun x => A * x) (Ob.src_id B))), Eq.trans (Arr.tgt_mul (A.proj U) B.id) (Eq.trans (congrArg (fun x => x * B.id.tgt) (Ob.tgt_proj A U)) (congrArg (fun x => A.quot U * x) (Ob.tgt_id B)))⟩)
  rwa [(A.epi_proj U).ker_mul_id, Ob.ker_proj h.le] at k

theorem full_mul (h : W.Saturated B V) (a : W.Bundle A) :
    W.Saturated (A * B) (A.full * V) := by
  have k := (a.mul h.bundle).saturated_ker
    (show (Sheet.Arr.On (A.id * B.proj V) (A * B) (A * B.quot V)) by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_mul A.id (B.proj V)) (Eq.trans (congrArg (fun x => x * (B.proj V).src) (Ob.src_id A)) (congrArg (fun x => A * x) (Ob.src_proj B V))), Eq.trans (Arr.tgt_mul A.id (B.proj V)) (Eq.trans (congrArg (fun x => x * (B.proj V).tgt) (Ob.tgt_id A)) (congrArg (fun x => A * x) (Ob.tgt_proj B V)))⟩)
  rwa [(B.epi_proj V).ker_id_mul, Ob.ker_proj h.le] at k

theorem mul (h : W.Saturated A U) (k : W.Saturated B V)
    (a : W.Bundle A) (b : W.Bundle B) :
    W.Saturated (A * B) (U * V) := by
  rw [← h.exchange k.le]
  exact (h.mul_full b).inf (k.full_mul a)
end Saturated

private theorem charge_mul_aux (u : U ≤ A.full) (v : V ≤ B.full)
    (a : W.Bundle (A.sub U)) (m : (A.incl U * B.id).Mono) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) := by
  have eq := W.charge.map_mono_arr m
    (show (A.sub U).full * V ≤ _ by exact Eq.mpr (congrArg (fun x => (A.sub U).full * V ≤ x.full) (Eq.trans (Arr.src_mul (A.incl U) B.id) (Eq.trans (congrArg (fun x => x * B.id.src) (Ob.src_incl A U)) (congrArg (fun x => A.sub U * x) (Ob.src_id B))))) (Cut.mul_le_full (le_refl (A.sub U).full) v))
  (focus (rewrite [Arr.map_mul_id, Arr.map_full, Ob.im_incl] at eq; rotate_left; exact u; exact Ob.src_incl A U; exact Eq.mpr (congrArg (fun x => (A.sub U).full ≤ x.full) (Ob.src_incl A U)) (le_refl (A.sub U).full); exact v; try with_reducible rfl))
  rw [eq, W.charge_full_mul a v, W.r_sub u, W.d_sub u]

theorem charge_mul (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ A.full) (v : V ≤ B.full) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) :=
  W.charge_mul_aux u v (a.sub _) (b.flat.mono_mul_id (A.mono_incl _))

theorem charge_mul_comm (u : U ≤ A.full) (v : V ≤ B.full) :
    W.charge (U * V) = W.charge (V * U) := by
  (focus (rewrite [← Ob.map_swap_mul u v, W.charge.map_mono_arr]; rotate_left; exact Arr.Iso.mono (Ob.iso_swap A B); exact Eq.mpr (congrArg (fun x => U * V ≤ x.full) (Ob.src_swap A B)) (Cut.mul_le_full u v); try with_reducible rfl))
namespace Saturated
variable {W}

theorem charge_mul (h : W.Saturated A U) (a : W.Bundle A) (v : V ≤ B.full) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) :=
  W.charge_mul_aux h.le v (a.sub _) (h.shortExact_mul B).mono

theorem charge_mul' (h : W.Saturated B V) (b : W.Bundle B) (u : U ≤ A.full) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) := by
  rw [W.charge_mul_comm u h.le, h.charge_mul b u, add_comm]
  exact congrArg₂ _ (mul_comm ..) (mul_comm ..)
end Saturated

private theorem inf_mul_aux {U' : W.C.Cut}
    (u : U ≤ A.full) (u' : U' ≤ A.full) (v : V ≤ B.full)
    (b : W.Bundle B) (m : (A.id * B.incl V).Mono) :
    (U ⊓ U') * V = U * V ⊓ U' * V := by
  have h := Arr.inf_mul_im (by rw [Ob.src_incl]; exact (b.sub _).flat) m u u'
  rwa [Ob.im_incl v] at h

private theorem mul_inf_aux {V' : W.C.Cut}
    (u : U ≤ A.full) (v : V ≤ B.full) (v' : V' ≤ B.full)
    (a : W.Bundle A) (m : (B.id * A.incl U).Mono) :
    U * (V ⊓ V') = U * V ⊓ U * V' := by
  have h := congrArg (B.swap A).map (W.inf_mul_aux v v' u a m)
  (focus (rewrite [Ob.map_swap_mul, (B.mono_swap A).map_inf, Ob.map_swap_mul, Ob.map_swap_mul] at h; rotate_left; exact v'; exact u; exact v; exact u; exact le_trans inf_le_left v; exact u; try with_reducible rfl))
  exact h
variable {U' V' : W.C.Cut}

theorem inf_mul (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ A.full) (u' : U' ≤ A.full) (v : V ≤ B.full) :
    (U ⊓ U') * V = U * V ⊓ U' * V :=
  W.inf_mul_aux u u' v b (a.flat.mono_id_mul (B.mono_incl _))

theorem mul_inf (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ A.full) (v : V ≤ B.full) (v' : V' ≤ B.full) :
    U * (V ⊓ V') = U * V ⊓ U * V' :=
  W.mul_inf_aux u v v' a (b.flat.mono_id_mul (A.mono_incl _))
namespace Saturated
variable {W}

theorem inf_mul (h : W.Saturated B V) (b : W.Bundle B)
    (u : U ≤ A.full) (u' : U' ≤ A.full) :
    (U ⊓ U') * V = U * V ⊓ U' * V :=
  W.inf_mul_aux u u' h.le b (h.shortExact_mul' A).mono

theorem mul_inf (h : W.Saturated A U) (a : W.Bundle A)
    (v : V ≤ B.full) (v' : V' ≤ B.full) :
    U * (V ⊓ V') = U * V ⊓ U * V' :=
  W.mul_inf_aux h.le v v' a (h.shortExact_mul' B).mono
end Saturated
variable [W.Strict]
namespace Host
variable {W}

theorem mul (h : W.Host A X) (k : W.Host B Y) : W.Host (A * B) (X * Y) := by
  refine ⟨h.bundle.mul k.bundle, ?_⟩
  rw [W.η.ob_mulT]
  exact Cut.mul_le_full h.le k.le
end Host
namespace Reg
variable {W}

theorem eta_mul_sat (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (W.sat A X * W.sat B Y) = X * Y := by
  rw [W.η.cut_mul, h.eta_sat, k.eta_sat]

theorem mul (h : W.Reg A X) (k : W.Reg B Y) :
    W.Reg (A * B) (X * Y) :=
  (h.bundle.mul k.bundle).reg_of_eq (by exact Cut.mul_le_full (sat_le h) (sat_le k)) (h.eta_mul_sat k)

theorem sat_mul (h : W.Reg A X) (k : W.Reg B Y) :
    W.sat (A * B) (X * Y) = W.sat A X * W.sat B Y :=
  (h.saturated.mul k.saturated h.bundle k.bundle).sat_eq (h.eta_mul_sat k)

theorem deg_mul (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg (A * B) (X * Y) = len X * W.deg B Y + W.deg A X * len Y := by
  (focus (rewrite [deg, h.sat_mul k, W.charge_mul h.bundle k.bundle, h.eta_sat, k.eta_sat,
    W.charge_sat, W.charge_sat]; rotate_left; exact sat_le h; exact sat_le k; try with_reducible rfl))

theorem sat_mul_full (h : W.Reg A X) (b : W.Bundle B) :
    W.sat (A * B) (X * (W.η.ob B).full) = W.sat A X * B.full := by
  rw [h.sat_mul b.reg_full, W.sat_full]

theorem sat_full_mul (h : W.Reg B Y) (a : W.Bundle A) :
    W.sat (A * B) ((W.η.ob A).full * Y) = A.full * W.sat B Y := by
  rw [a.reg_full.sat_mul h, W.sat_full]

theorem deg_mul_full (h : W.Reg A X) (b : W.Bundle B) :
    W.deg (A * B) (X * (W.η.ob B).full) = len X * W.d B + W.deg A X * W.r B := by
  rw [h.deg_mul b.reg_full, W.deg_full, Ob.len_full, W.rk_eta]

theorem deg_full_mul (h : W.Reg B Y) (a : W.Bundle A) :
    W.deg (A * B) ((W.η.ob A).full * Y) = W.r A * W.deg B Y + W.d A * len Y := by
  rw [a.reg_full.deg_mul h, W.deg_full, Ob.len_full, W.rk_eta]
end Reg
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Coh.LineSat.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Line
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Line
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Strict] {A B L : W.C.Ob} {X : W.G.Cut}
  {g : W.G.Arr} (l : W.Line L)
include l

theorem host_mul : W.Host (L * A) X ↔ W.Host A X := by
  constructor
  · rintro ⟨a,x⟩
    rw [l.eta_ob] at x
    exact ⟨l.bundle_mul.mp a, x⟩
  · rintro ⟨a,x⟩
    exact ⟨l.bundle_mul.mpr a, by rwa [l.eta_ob]⟩

theorem reg (x : W.Reg A X) : W.Reg (L * A) X := by
  have h := l.bundle.reg_full.mul x
  rwa [l.eta, full_one, one_mul] at h

theorem sat_mul (x : W.Reg A X) :
    W.sat (L * A) X = L.full * W.sat A X := by
  have h := x.sat_full_mul l.bundle
  rwa [l.eta, full_one, one_mul] at h

theorem deg_mul (x : W.Reg A X) :
    W.deg (L * A) X = W.deg A X + W.d L * len X := by
  have h := x.deg_full_mul l.bundle
  rwa [l.eta, full_one, one_mul, l.r, one_mul] at h

theorem pre_mul (x : W.Reg A X) :
    W.pre (L * A) X = L * W.pre A X := by
  rw [Coh.pre, Coh.pre, l.sat_mul x, l.mul_sub x.sat_le]

theorem post_mul (x : W.Reg A X) :
    W.post (L * A) X = L * W.post A X := by
  rw [Coh.post, Coh.post, l.sat_mul x, l.mul_quot x.sat_le]

theorem inc_mul (x : W.Reg A X) :
    W.inc (L * A) X = L.id * W.inc A X := by
  rw [Coh.inc, Coh.inc, l.sat_mul x, l.mul_incl x.sat_le]

theorem proj_mul (x : W.Reg A X) :
    W.proj (L * A) X = L.id * W.proj A X := by
  rw [Coh.proj, Coh.proj, l.sat_mul x, l.mul_proj x.sat_le]

theorem visible (x : W.Visible A X) : W.Visible (L * A) X :=
  ⟨l.host_mul.mpr x.toHost, closure_mono (fun _ h => l.reg h) x.mem_closure⟩

theorem rational (h : W.Rational A B g) : W.Rational (L * A) (L * B) g where
  left := l.bundle_mul.mpr h.left
  right := l.bundle_mul.mpr h.right
  on := by rw [l.eta_ob, l.eta_ob]; exact h.on
  graph := by rw [← l.mul_plus]; exact l.reg h.graph

theorem pole_mul (h : W.Rational A B g) :
    W.pole (L * A) (L * B) g = W.pole A B g := by
  rw [pole, pole, ← l.mul_plus, l.d_mul, l.deg_mul h.graph,
    len_graph, h.on.src, W.rk_eta, add_sub_add_right_eq_sub]

theorem comm (h : W.Comm A B) : W.Comm (L * A) (L * B) := by
  constructor
  rw [l.eta_ob]
  exact l.rational h.toRational

theorem formGap_mul (h : W.Comm A B) :
    W.formGap (L * A) (L * B) = W.formGap A B := by
  rw [formGap, formGap, l.eta_ob, l.pole_mul h.toRational]

theorem domain_mul (h : W.Rational A B g) :
    W.domain (L * A) (L * B) g = L * W.domain A B g := by
  have := h.graph.sat_le
  (focus (rewrite [domain, domain, ← l.mul_plus, l.sat_mul h.graph, ← l.mul_fst,
    map_id_mul, l.mul_sub]; rotate_left; exact le_trans (map_le_full (A.fst B) (W.sat (HasPlus.plus A B) g.graph)) (Eq.mpr (congrArg (fun x => x.full ≤ A.full) (tgt_fst A B)) (le_refl A.full)); exact le_refl L.full; exact le_trans this (Eq.mpr (congrArg (fun x => (HasPlus.plus A B).full ≤ x.full) (src_fstP A B)) (le_refl (HasPlus.plus A B).full)); try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Line
end
end

-- C03.Loc.Strict.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Place
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
open Sheet Arr Ob
variable {W : Coh} [W.Strict] (v : W.Place) (t : ℝ)
  {A B : W.C.Ob} {U V : W.C.Cut} {f g : W.C.Arr}

instance : (v.shiftMap t).StrictAdd := (v.isLine t).strictAdd

instance : (v.shiftMap t).StrictTag := (v.isLine t).strictTag

instance : (v.shiftMap t).StrictSub := by
  have := (v.bundle_line t).flat.flatCylinder
  exact (v.isLine t).strictSub

instance : (v.shiftMap t).StrictQuot := by
  have := (v.bundle_line t).flat.flatCylinder
  exact (v.isLine t).strictQuot

theorem shift_plus (A B : W.C.Ob) :
    v.shift t ((Sheet.HasPlus.plus A B)) = (Sheet.HasPlus.plus (v.shift t A) (v.shift t B)) :=
  (v.shiftMap t).ob_plusT A B

theorem shiftArr_plus (f g : W.C.Arr) :
    v.shiftArr t ((Sheet.HasPlus.plus f g)) = (Sheet.HasPlus.plus (v.shiftArr t f) (v.shiftArr t g)) :=
  (v.shiftMap t).arr_plusT f g

theorem shiftArr_fst (A B : W.C.Ob) :
    v.shiftArr t (A.fst B) = (v.shift t A).fst (v.shift t B) :=
  (v.shiftMap t).arr_fstT A B

theorem shiftArr_snd (A B : W.C.Ob) :
    v.shiftArr t (A.snd B) = (v.shift t A).snd (v.shift t B) :=
  (v.shiftMap t).arr_sndT A B

theorem shiftArr_inl (A B : W.C.Ob) :
    v.shiftArr t (A.inl B) = (v.shift t A).inl (v.shift t B) :=
  (v.shiftMap t).arr_inlT A B

theorem shiftArr_inr (A B : W.C.Ob) :
    v.shiftArr t (A.inr B) = (v.shift t A).inr (v.shift t B) :=
  (v.shiftMap t).arr_inrT A B

theorem shiftArr_pair (s : f.src = g.src) :
    v.shiftArr t (f.pair g) = (v.shiftArr t f).pair (v.shiftArr t g) :=
  (v.shiftMap t).arr_pairT s

theorem shiftArr_copair (s : f.tgt = g.tgt) :
    v.shiftArr t (f.copair g) = (v.shiftArr t f).copair (v.shiftArr t g) :=
  (v.shiftMap t).arr_copairT s

theorem shift_sub (u : U ≤ A.full) :
    v.shift t (A.sub U) = (v.shift t A).sub (v.shiftCut t U) :=
  (v.shiftMap t).ob_subT u

theorem shiftArr_incl (u : U ≤ A.full) :
    v.shiftArr t (A.incl U) = (v.shift t A).incl (v.shiftCut t U) :=
  (v.shiftMap t).arr_inclT u

theorem shift_quot (u : U ≤ A.full) :
    v.shift t (A.quot U) = (v.shift t A).quot (v.shiftCut t U) :=
  (v.shiftMap t).ob_quotT u

theorem shiftArr_proj (u : U ≤ A.full) :
    v.shiftArr t (A.proj U) = (v.shift t A).proj (v.shiftCut t U) :=
  (v.shiftMap t).arr_projT u

theorem shiftCut_graph (f : W.C.Arr) :
    v.shiftCut t f.graph = (v.shiftArr t f).graph :=
  (v.shiftMap t).cut_graphT f

theorem shiftCut_box (u : U ≤ A.full) (w : V ≤ B.full) :
    v.shiftCut t (A.box B U V) =
      (v.shift t A).box (v.shift t B) (v.shiftCut t U) (v.shiftCut t V) :=
  (v.shiftMap t).cut_boxT u w

theorem shift_tag (A : W.C.Ob) (r) :
    v.shift t (A.tag r) = (v.shift t A).tag r :=
  (v.shiftMap t).ob_tagT A r

theorem shiftArr_enter (A : W.C.Ob) (r) :
    v.shiftArr t (A.enter r) = (v.shift t A).enter r :=
  (v.shiftMap t).arr_enterT A r

theorem redArr_enter (h) (A : W.C.Ob) (r) :
    v.redArr h (A.enter r) = (v.red h A).enter r := by
  rcases lt_or_ge h 0 with n|p
  · rw [v.redArr_of_neg n, v.red_of_neg n]
  have on := v.redArr_on h (enter_on A r)
  have i := v.iso_redArr h (iso_enter A r)
  apply W.force_enter on i
  · have k : W.Tor ((v.red h A).tag r) :=
      (v.tor_red p A).of_epi (enter_on ..) (epi_enter ..)
    rw [← W.η.arr_enterT, k.eta_arr_zero (tgt_enter ..),
      (v.tor_red p _).eta_arr_zero on.tgt, on.src, src_enter]
  · intro n
    rw [v.roof_red h n, v.roof_red h ((W.bundle_iso on i).not.mp n),
      src_comp, src_comp]
    obtain ⟨s, eq⟩ := W.roof_tag A r
    refine ⟨s, ?_⟩
    rw [comp_assoc, eq, ← comp_assoc (v.redArr h _),
      v.redArr_reduce h (enter_on ..), comp_assoc]

theorem red_tag (h) (A : W.C.Ob) (r) :
    v.red h (A.tag r) = (v.red h A).tag r := by
  simpa using congrArg Arr.tgt (v.redArr_enter h A r)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Place
end
end

-- C03.Loc.ShiftSat.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Place
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} [W.Strict] (v : W.Place) (t : ℝ)
  {A B : W.C.Ob} {U : W.C.Cut} {X : W.G.Cut} {g : W.G.Arr}

theorem Host.shift (h : W.Host A X) :
    W.Host (v.shift t A) X :=
  (v.isLine t).host_mul.mpr h

theorem Place.host_shift :
    W.Host (v.shift t A) X ↔ W.Host A X :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem Reg.shift (h : W.Reg A X) :
    W.Reg (v.shift t A) X :=
  (v.isLine t).reg h

theorem Place.reg_shift :
    W.Reg (v.shift t A) X ↔ W.Reg A X :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem Visible.shift (h : W.Visible A X) :
    W.Visible (v.shift t A) X :=
  (v.isLine t).visible h

theorem Place.visible_shift :
    W.Visible (v.shift t A) X ↔ W.Visible A X :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem Rational.shift (h : W.Rational A B g) :
    W.Rational (v.shift t A) (v.shift t B) g :=
  (v.isLine t).rational h

theorem Place.rational_shift :
    W.Rational (v.shift t A) (v.shift t B) g ↔ W.Rational A B g :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem Comm.shift (h : W.Comm A B) :
    W.Comm (v.shift t A) (v.shift t B) :=
  (v.isLine t).comm h

theorem Place.comm_shift :
    W.Comm (v.shift t A) (v.shift t B) ↔ W.Comm A B :=
  ⟨fun h => by simpa only [shift_neg_shift] using h.shift v (-t), fun h => h.shift v t⟩

theorem Saturated.shift (h : W.Saturated A U) :
    W.Saturated (v.shift t A) (v.shiftCut t U) where
  le := v.shiftCut_le_full t h.le
  bundle := by rw [← v.shift_quot t h.le, v.bundle_shift]; exact h.bundle
namespace Place

theorem saturated_shift :
    W.Saturated (v.shift t A) (v.shiftCut t U) ↔ W.Saturated A U :=
  ⟨fun h => by simpa using h.shift v (-t), fun h => h.shift v t⟩

theorem sat_shift (x : W.Reg A X) :
    W.sat (v.shift t A) X = v.shiftCut t (W.sat A X) :=
  (v.isLine t).sat_mul x

theorem pre_shift (x : W.Reg A X) :
    W.pre (v.shift t A) X = v.shift t (W.pre A X) :=
  (v.isLine t).pre_mul x

theorem post_shift (x : W.Reg A X) :
    W.post (v.shift t A) X = v.shift t (W.post A X) :=
  (v.isLine t).post_mul x

theorem inc_shift (x : W.Reg A X) :
    W.inc (v.shift t A) X = v.shiftArr t (W.inc A X) :=
  (v.isLine t).inc_mul x

theorem proj_shift (x : W.Reg A X) :
    W.proj (v.shift t A) X = v.shiftArr t (W.proj A X) :=
  (v.isLine t).proj_mul x

theorem deg_shift (x : W.Reg A X) :
    W.deg (v.shift t A) X = W.deg A X + v.weight * t * len X := by
  rw [Place.shift, (v.isLine t).deg_mul x, v.d_line]

theorem pole_shift (h : W.Rational A B g) :
    W.pole (v.shift t A) (v.shift t B) g = W.pole A B g :=
  (v.isLine t).pole_mul h

theorem domain_shift (h : W.Rational A B g) :
    W.domain (v.shift t A) (v.shift t B) g = v.shift t (W.domain A B g) :=
  (v.isLine t).domain_mul h

theorem formGap_shift (h : W.Comm A B) :
    W.formGap (v.shift t A) (v.shift t B) = W.formGap A B :=
  (v.isLine t).formGap_mul h

theorem band_shift (A B) :
    W.band (v.shift t A) (v.shift t B) = v.shift t (W.band A B) := by
  (focus (rewrite [band, band, incl_shift, shift_quot, shiftCut_im]; rotate_left; exact le_trans (im_le_full (W.incl A B)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (tgt_incl_bundle W A B)) (le_refl B.full)); try with_reducible rfl))

theorem bandProj_shift (A B) :
    W.bandProj (v.shift t A) (v.shift t B) = v.shiftArr t (W.bandProj A B) := by
  (focus (rewrite [bandProj, bandProj, incl_shift, shiftArr_proj, shiftCut_im]; rotate_left; exact le_trans (im_le_full (W.incl A B)) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (tgt_incl_bundle W A B)) (le_refl B.full)); try with_reducible rfl))

theorem bandCut_shift (A B C) :
    W.bandCut (v.shift t A) (v.shift t B) (v.shift t C) =
      v.shiftCut t (W.bandCut A B C) := by
  rw [bandCut, bandCut, bandProj_shift, incl_shift, shiftCut_map, shiftCut_im]

theorem bandForm_shift (A B U) :
    W.bandForm (v.shift t A) (v.shift t B) (v.shiftCut t U) =
      v.shift t (W.bandForm A B U) := by
  have : (W.bandProj A B).src = B := Ob.src_proj ..
  (focus (rewrite [bandForm, bandForm, bandProj_shift, shift_sub, shiftCut_comap]; rotate_left; exact le_trans (comap_le_full (W.bandProj A B) U) (Eq.mpr (congrArg (fun x => x.full ≤ B.full) (src_bandProj W A B)) (le_refl B.full)); try with_reducible rfl))
end Place
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Loc.ShiftSlope.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Place
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace Coh.Place
variable {W : Coh} [W.Strict] (v : W.Place) {A : W.C.Ob}

theorem D_shift (t : ℝ) (A : W.C.Ob) :
    (W.D (v.shift t A)).Same ((W.D A).shift (v.weight * t)) where
  iff _ := v.reg_shift t
  eq hx := v.deg_shift t ((v.reg_shift t).mp hx)

theorem slope_shift [W.Metric] (t : ℝ) (ha : W.Bundle A) :
    W.slope (v.shift t A) = (W.slope A).shift (v.weight * t) := by
  refine SLaw.call_ext fun x => ?_
  rw [((v.bundle_shift t).mpr ha).slope_call, (v.D_shift _ _).H, Deg.H_shift,
    SLaw.call_shift, ha.slope_call]
end Coh.Place
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03
end
end

-- C03.Limit.LineProof.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra.PlaceProofs
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable {v : ∀ i, (W i).Place} {w : V.Place}
variable [∀ i, (W i).Core]

theorem getLines (L : Ultra U W V) [L.BundleLaws] (v : ∀ i, (W i).Place)
    (r : ℝ) (hr : ∀ᶠ i in U, (v i).weight = r) :
    ∃ w, L.Lines v w := by
  have adm (t : ℝ) : Adm U W (fun i => (v i).line t) := by
    refine ⟨.of_forall fun i => ((v i).isLine t).bundle, ?_⟩
    refine (SLaw.UI.of_tendsto
      ((1 : L.BLink).slope.slShift (tendsto_const_nhds (x := r*t)))).congr ?_
    filter_upwards [hr, (1 : L.BLink).bundle_src] with i hi b
    rw [← hi, ← (v i).slope_shift t b]
    simp [Place.shift]
  let a (t : ℝ) := L.mkBLink (adm t) 1 (.of_forall fun i => ((v i).isLine t).eta)
  refine ⟨Place.basic r (fun t => (a t).tgt) ?_ ?_ ?_ ?_ ?_ ?_, hr, fun t => (a t).pass⟩
  · obtain ⟨i, h⟩ := hr.exists
    exact h ▸ (v i).pos
  · exact BLink.tgt_eq (a := a 0) (b := 1) (.of_forall fun i => (v i).zero) rfl
  · exact fun s t => BLink.tgt_eq (a := a (s+t)) (b := a s * a t)
      (.of_forall fun i => (v i).add s t) (one_mul 1).symm
  · exact fun t => ⟨(a t).bundle_tgt, (a t).eta_tgt⟩
  · exact fun {s t} e => (a s).below (a t) rfl (.of_forall fun i => (v i).mono e)
  · intro t
    exact tendsto_nhds_unique (a t).d
      (tendsto_const_nhds.congr' (hr.mono fun i hi =>
        (show r*t = (W i).d ((v i).line t) by rw [(v i).d_line, hi])))
variable [V.Strict] [L.FractionLaws] [L.CutLaws]

theorem coprime {v' w'} (p : L.Lines v w) (p' : L.Lines v' w')
    (h : ∀ᶠ i in U, (v i).Coprime (v' i)) :
    w.Coprime w' := by
  apply Place.coprime_of_disjoint
  rintro A ⟨s, b⟩ ⟨t, c⟩
  let x := p.red b.nonneg 1 * p'.red c.nonneg 1
  have z : w.red s 1 * w'.red t 1 = 0 := by
    apply x.tor_tgt.eq_zero
    apply le_of_tendsto x.d
    filter_upwards [h] with i hi
    change (W i).d ((v i).red s 1 * (v' i).red t 1) ≤ 0
    rw [hi.mul_eq_zero ⟨_, (v i).killed_red b.nonneg 1⟩ ⟨_, (v' i).killed_red c.nonneg 1⟩, d_zero]
  have e := congrArg (· * A) z
  rw [mul_assoc, c.red_mul_eq, one_mul, b.red_mul_eq, one_mul, zero_mul] at e
  exact e
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra.PlaceProofs
end
end
