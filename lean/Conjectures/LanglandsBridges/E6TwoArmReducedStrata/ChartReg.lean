import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Reconstruction
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.VectorReg

noncomputable section
open scoped Classical
namespace ETS

variable {k I : Type} [Field k] {S : Set (I → k)} {G : (I → k) → Pol k}

private theorem preg_even (hG : Preg S G) (n : ℕ) :
    Preg S (fun x => splitEven n (G x)) :=
  Preg.pack n (fun x j => (G x).coeff (2 * j)) fun j _ => hG (2 * j)

private theorem preg_odd (hG : Preg S G) (n : ℕ) :
    Preg S (fun x => splitOdd n (G x)) :=
  Preg.pack n (fun x j => (G x).coeff (2 * j + 1)) fun j _ => hG (2 * j + 1)

theorem forward_regular (a b s : ℕ) : regular (stratum (k := k) a b s) (forward a b s) := by
  let T := stratum (k := k) a b s
  intro j
  have hu : reg T (fun x => U x j.2) := by
    unfold U read
    exact reg.coord T _
  by_cases hj : j.1 = 0
  · simpa only [forward, ite_eq_left hj] using hu
  by_cases hj' : j.1 = 1
  · simp only [forward, ite_eq_right hj, ite_eq_left hj']
    by_cases hlt : j.2 < 2 * b
    · have hv : reg T (fun x => V x j.2) := by
        unfold V read
        exact reg.coord T _
      simpa only [P, ite_eq_left hlt] using hu.add hv
    · simpa only [P, ite_eq_right hlt] using reg.const T 0
  simp only [forward, ite_eq_right hj, ite_eq_right hj']
  have hx := vreg.coX T (short a b)
  have hz := vreg.coZ T (short a b)
  have hw := vreg.coW T (short a b)
  have hc : vreg T (outC a b) := vreg.coordC a b (hx 0) (hx 4) (hz 0) (hz 4) hw
  have hb : Preg T (outB a b) := (hc 3).mix (hc 0)
  exact hb.shift (2 * b - s) j.2

theorem back_regular {a b s : ℕ} (_ha : b ≤ a) (_hl : lo b ≤ s) (hs : s ≤ 2 * b) :
    regular (target (k := k) a b s) (back a b s) := by
  let T := target (k := k) a b s
  have hU : Preg T (inU a) :=
    Preg.pack (2 * a) (fun p j => p (0, j)) fun j _ => reg.coord T (0, j)
  have hP : Preg T (inP b) :=
    Preg.pack (2 * b) (fun p j => p (1, j)) fun j _ => reg.coord T (1, j)
  have hH : Preg T (inH s) :=
    Preg.pack s (fun p j => p (2, j)) fun j _ => reg.coord T (2, j)
  have hV : Preg T (inV a b) := (hU.add hP).trunc (2 * b)
  have hu : Preg T (inX a) := preg_odd hU a
  have hy : Preg T (inY a) := preg_even hU a
  have hv : Preg T (inR a b) := preg_odd hV b
  have hz : Preg T (inZ a b) := preg_even hV b
  have hB : Preg T (inB a b s) := by
    refine sol_reg hs hP ((Preg.numer hu hy).shift (2 * a)) hH ?_
    intro p hp hlt
    rw [inP, coeff_pack, ite_eq_left hlt]
    exact hp.2.2.1 hlt
  have hC : vreg T (inC a b s) :=
    vreg.vtr b (vreg.pivot hu hy hv hz (preg_odd hB b) (preg_even hB b))
  exact encode_regular (vreg.vtr a (vreg.tx hu hy)) (vreg.makeW a b hu hy hv hz hC)
    (vreg.vtr b (vreg.tx hv hz))

end ETS
