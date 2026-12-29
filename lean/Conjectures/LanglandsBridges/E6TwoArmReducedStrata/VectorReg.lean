import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Arms
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.PolyReg

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k I : Type} [Field k] {S : Set (I → k)}
variable {A B C D' P Q : (I → k) → Pol k} {V R W : (I → k) → Vec k}

theorem vreg.coX (S : Set (Coord k)) (len : D → ℕ) :
    vreg S (fun x => ETS.coX len x) :=
  fun i => Preg.jet S len (xR i)

theorem vreg.coW (S : Set (Coord k)) (len : D → ℕ) :
    vreg S (fun x => ETS.coW len x) :=
  fun i => Preg.jet S len (wR i)

theorem vreg.coZ (S : Set (Coord k)) (len : D → ℕ) :
    vreg S (fun x => ETS.coZ len x) :=
  fun i => Preg.jet S len (zR i)

theorem vreg.add (hx : vreg S V) (hr : vreg S R) : vreg S (fun x => V x + R x) :=
  fun i => (hx i).add (hr i)

theorem vreg.sub (hx : vreg S V) (hr : vreg S R) : vreg S (fun x => V x - R x) :=
  fun i => (hx i).sub (hr i)

theorem vreg.vtr (a : ℕ) (hx : vreg S V) : vreg S (fun x => ETS.vtr a (V x)) :=
  fun i => (hx i).trunc a

theorem vreg.vshift (a : ℕ) (hx : vreg S V) : vreg S (fun x => ETS.vshift a (V x)) :=
  fun i => (hx i).shift a

theorem vreg.vs (a : ℕ) (hx : vreg S V) : vreg S (fun x => ETS.vs a (V x)) :=
  fun i => (Preg.const S (X ^ a)).mul (hx i)

theorem Preg.numer (hu : Preg S A) (hy : Preg S B) :
    Preg S (fun x => ETS.numer (A x) (B x)) := by
  have hm := hy.mix hu
  have he := hu.expand (n := 2) (by decide)
  exact ((hm.pow 3).add ((he.pow 4).mul (hm.pow 2))).add (he.pow 12)

theorem vreg.tx (hu : Preg S A) (hy : Preg S B) :
    vreg S (fun x => ETS.tx (A x) (B x)) := by
  intro i
  fin_cases i
  · exact hu
  · exact hu.pow 2
  · exact hu.pow 3
  · exact (hu.pow 4).add hy
  · exact hy
  · exact hu.mul hy
  · exact (hu.pow 6).add ((hu.pow 2).mul hy)
  · exact ((Preg.const S X).mul hu).add ((hu.pow 3).mul hy)

theorem vreg.tw (hu : Preg S A) (hy : Preg S B) :
    vreg S (fun x => ETS.tw (A x) (B x)) := by
  have hX := Preg.const S X
  intro i
  fin_cases i
  · exact hu.pow 5
  · exact hu.pow 6
  · exact hu.pow 7
  · exact ((hX.mul (hu.pow 2)).add ((hu.pow 4).mul hy)).add (hy.pow 2)
  · exact (((hX.mul (hu.pow 2)).add (hu.pow 8)).add ((hu.pow 4).mul hy)).add (hy.pow 2)
  · exact ((hX.mul (hu.pow 3)).add ((hu.pow 5).mul hy)).add (hu.mul (hy.pow 2))
  · exact (((hX.mul (hu.pow 4)).add (hu.pow 10)).add ((hu.pow 6).mul hy)).add
      ((hu.pow 2).mul (hy.pow 2))
  · exact ((hu.pow 7).mul hy).add ((hu.pow 3).mul (hy.pow 2))

theorem vreg.br (hx : vreg S V) (hr : vreg S R) :
    vreg S (fun x => ETS.br (V x) (R x)) := by
  have h (i j : Fin 8) := (hx i).mul (hr j)
  have sum4 (i j a b c d e f : Fin 8) :=
    (((h i j).add (h a b)).add (h c d)).add (h e f)
  intro i
  fin_cases i
  · exact sum4 0 3 1 2 2 1 3 0
  · exact sum4 0 5 1 4 4 1 5 0
  · exact sum4 0 6 2 4 4 2 6 0
  · exact sum4 0 7 3 4 5 2 6 1
  · exact sum4 1 6 2 5 4 3 7 0
  · exact sum4 1 7 3 5 5 3 7 1
  · exact sum4 2 7 3 6 6 3 7 2
  · exact sum4 4 7 5 6 6 5 7 4

theorem vreg.pivot (hu : Preg S A) (hy : Preg S B) (hv : Preg S C) (hz : Preg S D')
    (hp : Preg S P) (hq : Preg S Q) :
    vreg S (fun x => ETS.pivot (A x) (B x) (C x) (D' x) (P x) (Q x)) := by
  have h₁ := (hu.add hv).mul hp
  have h₂ := (hu.add hv).mul h₁
  have h₄ := ((hu.add hv).mul h₂).add hq
  have hmid := ((hz.add (hu.pow 4)).add (hv.pow 4)).add hy
  have htop := ((((hz.mul (hv.pow 2)).add (Preg.const S X)).add (hu.pow 6)).add
    ((hu.pow 2).mul hy)).add (hv.pow 6)
  intro i
  fin_cases i
  · exact hp
  · exact h₁
  · exact h₂
  · exact hq
  · exact h₄
  · exact (((hz.mul hp).add (hu.mul hq)).add ((hv.pow 3).mul h₁)).add ((hv.pow 2).mul h₂)
  · exact (((((hz.mul hv).add (hu.mul hy)).mul hp).add (hmid.mul h₁)).add
      ((hu.pow 2).mul hq)).add ((hv.pow 2).mul h₄)
  · exact (((htop.mul hp).add (hmid.mul h₂)).add ((hu.pow 3).mul hq)).add ((hv.pow 3).mul h₄)

theorem vreg.coordC (a b : ℕ) (hu : Preg S A) (hy : Preg S B) (hv : Preg S C)
    (hz : Preg S D') (hw : vreg S W) :
    vreg S (fun x => ETS.coordC a b (A x) (B x) (C x) (D' x) (W x)) := by
  have h₁ := vreg.tx hu hy
  have h₂ := vreg.vtr b (vreg.tx hv hz)
  have hbr := vreg.br ((vreg.vtr a h₁).sub h₁) h₂
  exact vreg.vtr b (vreg.vshift a ((hw.add hbr).sub (vreg.tw hu hy)))

theorem vreg.makeW (a b : ℕ) (hu : Preg S A) (hy : Preg S B) (hv : Preg S C)
    (hz : Preg S D') (hc : vreg S W) :
    vreg S (fun x => ETS.makeW a b (A x) (B x) (C x) (D' x) (W x)) := by
  have h₁ := vreg.tx hu hy
  have h₂ := vreg.vtr b (vreg.tx hv hz)
  have hbr := vreg.br (h₁.sub (vreg.vtr a h₁)) h₂
  exact vreg.vtr (a + b) (((vreg.tw hu hy).add (vreg.vs a hc)).add hbr)

end ETS
