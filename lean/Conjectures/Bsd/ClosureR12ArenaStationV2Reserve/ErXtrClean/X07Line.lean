import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.InitialSpecs.IS01HxSysFixed
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01XtrDepsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Flags
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2
open W2.HX (Obs Knobs Sig)

open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
open W3.XTR (Packet Tape Lane Menu Preserves Pure hpermApply Temp htail accuracy certRadius lanes)

namespace Conjectures.Bsd.ErXtrClean

open ScaleExt HXSysFixed.Obj
variable {H : Scale} {κ : Sig H} {E : HXSysFixed H κ} {V : E.Obj}

namespace Mesh

/-- Equal mass on the half-open grid used by the line measure. -/
def ticks (e a b : ℝ) := Finset.Ioc ⌊a/e⌋ ⌊b/e⌋

def integralAt (e b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ ticks e (-b) b, e * f (i * e)

abbrev mesh : Hy ℝ := W1.horizonH⁻¹

/-- Internal integrand on the real grid, with mesh and both endpoints
    lifted to its stage. -/
def lineSum (b : Hy ℝ) (f : Arr (fixed ℝ) (fixed ℝ)) : Hy ℝ := by
  let st := hy_pair_germ mesh b
  let j := st.choose
  let es := st.choose_spec.choose
  let bs := st.choose_spec.choose_spec.choose
  have h := fixedTok ℝ j
  let t := exists_pay ((tok_payload f).trans (arrTok h h))
  let r := t.choose
  let fs := t.choose_spec.choose
  exact germ r.stage (fun k => integralAt (es (r k)) (bs (r k)) (fs k))

def tick (i : Hy ℤ) : Hy ℝ := hyMap (fun n : ℤ => (n : ℝ)) i * mesh

def Represents (b : Hy ℝ) (f : Hy ℝ → H.R) (u : Arr (fixed ℝ) (fixed ℝ)) :=
  ∀ i, -b < tick i → tick i ≤ b → H.EqMod (ieval u (tick i)) (f (tick i)).val

def Supported (f : Hy ℝ → H.R) (b : Hy ℝ) :=
  H.Mod b ∧ ∀ t, ¬(-b < t ∧ t ≤ b) → f t = 0

/-- Residue integral of a compactly supported piece. The integration
    interval is chosen from the support and the lifting condition is
    restricted to the actual grid, as in the finite-measure definition. -/
def integral (f : Hy ℝ → H.R) : H.R := by
  classical
  exact if h : ∃ b, Supported f b then
      if l : ∃ u, Represents h.choose f u then res H (lineSum h.choose l.choose)
      else 0
    else 0

end Mesh

namespace Flag

abbrev Cuts (V : E.Obj) := Hy ℝ → V.Sub

def liftCuts (X : Cuts V) (h : V.Sub → H.R) : H.R :=
  Mesh.integral (fun t => h (X t) - h (zeroCut V t))

def pairCuts (X Y : Cuts V) : H.R :=
  liftCuts X (fun a => liftCuts Y (fun b => (a ⊓ b).dim))

def distCuts (X Y : Cuts V) : H.R :=
  res H (hsqrt (pairCuts X X + pairCuts Y Y - 2 * pairCuts X Y).val)

def d (X Y : Flag V) : H.R := distCuts X.cut Y.cut

/-- The cut of the shifted first flag joined with the second. -/
def shiftedSup (X Y : Flag V) (a : H.R) : Cuts V :=
  fun t => X.cut (t - a.val) ⊔ Y.cut t

def tail (X Y : Flag V) (a : H.R) : H.R := distCuts (X.shiftedSup Y a) Y.cut

end Flag
end Conjectures.Bsd.ErXtrClean
end
