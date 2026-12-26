import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Entropy2
import Conjectures.Cuts.Refutea6f6a17d7b618bb8b6d921fd.PowerZip

/- The page model and its tensor realization. Adapted from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

open Conjectures.Bsd.SeedC03

/- C02.Book.Stage -/
noncomputable section FromC02BookStage

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G.Stage

open Conjectures.Bsd.SeedC02.BookData Information

variable {P : Type} {ν : P → ℝ} (T : Stage ν)

structure Pages where
  bit : T.F
  perm {n} : Equiv.Perm (Wire n) → ((Frame.Gate _ (powReg bit n) (powReg bit n)))
  perm_refl (n) :
    perm (Equiv.refl (Wire n)) = T.F.id _
  perm_trans {n} (g f : Equiv.Perm (Wire n)) :
    perm (g.trans f) = (Frame.seq _ (perm g) (perm f))
  perm_par {n m k} (h : n + m = k) (g : Equiv.Perm (Wire n)) (f : Equiv.Perm (Wire m)) :
    perm (Wire.par h g f) =
      (Frame.seq _ (Frame.inv _ (powGlue bit n m k h)) (Frame.seq _ (Frame.par _ (perm g) (perm f)) (powGlue bit n m k h)))
  perm_swap {n m k} (h : n + m = k) (h' : m + n = k) :
    perm (Wire.swap h h') =
      (Frame.seq _ (Frame.inv _ (powGlue bit n m k h)) (Frame.seq _ (T.F.swap _ _) (powGlue bit m n k h')))
  page (n) : Page (Wire n) (T.X (powReg bit n)) (fun x => T.h x = 0)
  perm_read {n} {α : Type} (g : Equiv.Perm (Wire n)) {f : Wire n → α} (hf : Uniform f) :
    (Web.act _ (perm g) ((page n).read (f ∘ g))) = (page n).read f
  read_pad {n m k} {α : Type} (h : n + m = k) {f : Wire n → α} (hf : Uniform f) :
    (page k).read (Wire.pad h f) = (Web.act _ (powGlue bit n m k h) (((Web.ten _ ((page n).read f) 0))))

def Paged : Prop := Nonempty T.Pages

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Stage

end
end
end FromC02BookStage

/- C02.Book.Wire -/
noncomputable section FromC02BookWire

section
noncomputable section

namespace Conjectures.Bsd.SeedC02.BookData.Wire

variable {n m k : ℕ}

lemma zip_apply (h : n + m = k) (x : Wire n) (y : Wire m) :
    zip h (x,y) = Fin.append x y ∘ Fin.cast h.symm := by subst k; rfl

lemma zip_left (x : Wire 0) (y : Wire n) : zip (Nat.zero_add _) (x,y) = y := by
  rw [zip_apply]
  rw [Fin.append_left_nil _ _ rfl]
  rfl

lemma zip_right (x : Wire n) (y : Wire 0) : zip rfl (x,y) = x := by
  rw [zip_apply]
  rw [Fin.append_right_nil _ _ rfl]
  rfl

lemma zip_assoc {nm mk p : ℕ} (h₁ : n + m = nm) (h₂ : m + k = mk)
    (h₃ : nm + k = p) (h₄ : n + mk = p)
    (x : Wire n) (y : Wire m) (z : Wire k) :
    zip h₃ (zip h₁ (x,y),z) = zip h₄ (x,zip h₂ (y,z)) := by
  subst nm mk p
  rw [zip_apply h₄]
  exact Fin.append_assoc x y z

lemma cast_zip (x : Wire n) (y : Wire m) (h : n + m = k) :
    cast (congrArg Wire h) (zip rfl (x,y)) = zip h (x,y) := by
  subst k; rfl

lemma par_zip (h : n + m = k) (g : Equiv.Perm (Wire n)) (f : Equiv.Perm (Wire m))
    (x : Wire n) (y : Wire m) :
    par h g f (zip h (x,y)) = zip h (g x,f y) := by
  simp [par]

lemma swap_zip (h : n + m = k) (h' : m + n = k) (x : Wire n) (y : Wire m) :
    swap h h' (zip h (x,y)) = zip h' (y,x) := by
  simp [swap]

lemma pad_zip {α : Type} (h : n + m = k) (f : Wire n → α) (x : Wire n) (y : Wire m) :
    pad h f (zip h (x,y)) = f x := by
  simp [pad]

open Conjectures.Bsd.SeedC03.HeckeWeil.Information

lemma uniform_pad {α : Type} (h : n + m = k) {f : Wire n → α} (hf : Uniform f) :
    Uniform (pad h f) :=
  hf.comp ((uniform_fst _ _).comp (uniform_equiv (zip h).symm))

end Conjectures.Bsd.SeedC02.BookData.Wire

end
end
end FromC02BookWire

/- C02.Book.Transport -/
noncomputable section FromC02BookTransport

noncomputable section
namespace Conjectures.Bsd.SeedC02.BookData.Page
open Conjectures.Bsd.SeedC03.HeckeWeil AR Information ProbabilityTheory

variable {A : Type} {X Y : Type*} [BTCone X] [BTCone Y]
  {p : X → Prop} {q : Y → Prop}

def map (P : Page A X p) (f : X → Y) (hz : f 0 = 0)
    (hd : ∀ x y, dist (f x) (f y) = dist x y)
    (law : ∀ x y v, displ x y = gaussianReal 0 v →
      displ (f x) (f y) = gaussianReal 0 v)
    (ok : ∀ x, p x → q (f x)) :
    Page A Y q where
  read r := f (P.read r)
  read_map hr e := congrArg _ (P.read_map hr e)
  read_joint h := by
    rw [P.read_joint h]
    exact similarity_cadd (c := 1) hz (fun _ _ => by rw [hd, one_mul]) ..
  read_ok hr := ok _ (P.read_ok hr)
  displ_zero hr := hz ▸ law _ _ _ (P.displ_zero hr)
  opp hr := by
    obtain ⟨y,hy,hl,ha⟩ := P.opp hr
    refine ⟨f y, ok y hy, hz ▸ law _ _ _ hl, ?_⟩
    rw [← similarity_cadd (c := 1) hz (fun _ _ => by rw [hd, one_mul]), ha, hz]
  displ_read hr hs := by
    rw [hd]
    exact law _ _ _ (P.displ_read hr hs)
  dist_le_info hr hs := by
    rw [hd]
    exact P.dist_le_info hr hs
end Conjectures.Bsd.SeedC02.BookData.Page

end
end FromC02BookTransport
