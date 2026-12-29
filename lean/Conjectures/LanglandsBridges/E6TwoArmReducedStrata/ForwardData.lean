import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.ChartDefs
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Indices
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Congruence
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Parameters

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] {a b s : ℕ} {p : Par k} {f : Coord k}

private lemma pack_of_coeff {n : ℕ} {q : Pol k} {v : ℕ → k}
    (hq : Small n q) (hv : ∀ j, q.coeff j = v j) : pack n v = q := by
  rw [← funext hv]
  exact hq.trunc_eq

private lemma forward_high (hs : s ≤ 2*b) (hc : vsmall b (outC a b f)) :
    inH s (forward a b s f) = shift (2*b-s) (outB a b f) := by
  have h : Small (2*b-s+s) (outB a b f) := by
    rw [Nat.sub_add_cancel hs]
    exact (small_mix b _ _).mpr ⟨hc 3, hc 0⟩
  exact h.shift.trunc_eq

variable [CharP k 2]

-- The sum defining the second parameter determines the second arm at precision 2*b.
private lemma trunc_cancel_left {n : ℕ} (q r : Pol k) (hr : Small n r) :
    trunc n (q + trunc n (q + r)) = r := by
  have h := (Cong.refl n q).add (cong_trunc n (q + r))
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h
  exact ((congr_trunc_iff _ _ _).mp h).trans hr.trunc_eq

theorem forward_spec (hs : s ≤ 2*b) (hf : f ∈ stratum a b s) (hc : vsmall b (outC a b f))
    (hd : X^(cut a b s) ∣ mix (coX (short a b) f 4) (coX (short a b) f 0)) :
    let p := forward a b s f
    p ∈ target a b s ∧ inX a p = coX (short a b) f 0 ∧ inY a p = coX (short a b) f 4 ∧
      inR a b p = coZ (short a b) f 0 ∧ inZ a b p = coZ (short a b) f 4 ∧
      shift (2*b-s) (outB a b f) = inH s p := by
  intro p
  let x := coX (short a b) f
  let z := coZ (short a b) f
  have hsup : supp (short a b) f := hf.1.1
  have hx : Small (2*a) (mix (x 4) (x 0)) :=
    (small_mix a _ _).mpr ⟨hsup.valid.1.1 4, hsup.valid.1.1 0⟩
  have hz : Small (2*b) (mix (z 4) (z 0)) :=
    (small_mix b _ _).mpr ⟨hsup.valid.2.2.1 4, hsup.valid.2.2.1 0⟩
  have hU : inU a p = mix (x 4) (x 0) := pack_of_coeff hx (coeff_inU hsup)
  have hP : inP b p = trunc (2*b) (mix (x 4) (x 0) + mix (z 4) (z 0)) :=
    pack_of_coeff (small_trunc _ _) (packP hsup)
  have hV : inV a b p = mix (z 4) (z 0) := by
    rw [inV, hU, hP]
    exact trunc_cancel_left _ _ hz
  have hH : inH s p = shift (2*b-s) (outB a b f) := forward_high hs hc
  have hu := (mix_eq_iff _ _ _ _).mp ((inU_eq a p).trans hU)
  have hv := (mix_eq_iff _ _ _ _).mp ((inV_eq a b p).trans hV)
  refine ⟨(par_iff a b s p).mpr ?_, hu.2, hu.1, hv.2, hv.1, hH.symm⟩
  unfold parOk
  rw [hU, hP, hH]
  refine ⟨coeff_inU hsup, packP hsup, fun _ => rfl, hd, ?_⟩
  exact (lead_congr hs (cong_trunc _ _)).mpr ((stratum_iff hs f).mp hf).2

theorem forward_eq (hs : s ≤ 2*b) (hp : p ∈ target a b s)
    (hf : f ∈ locus (short a b))
    (hu : coX (short a b) f 0 = inX a p) (hy : coX (short a b) f 4 = inY a p)
    (hv : coZ (short a b) f 0 = inR a b p) (hz : coZ (short a b) f 4 = inZ a b p)
    (hb : shift (2*b-s) (outB a b f) = inH s p) :
    f ∈ stratum a b s ∧ forward a b s f = p := by
  obtain ⟨hU, hP, hH, _, hlead⟩ := (par_iff a b s p).mp hp
  have h1 : mix (coX (short a b) f 4) (coX (short a b) f 0) = inU a p := by
    rw [hu, hy, inU_eq]
  have h2 : Cong (2*b) (mix (coX (short a b) f 4) (coX (short a b) f 0) +
      mix (coZ (short a b) f 4) (coZ (short a b) f 0)) (inP b p) := by
    rw [hy, hu, hz, hv]
    exact inP_eq a b p
  refine ⟨(stratum_iff hs f).mpr ⟨hf, (lead_congr hs h2).mpr hlead⟩, ?_⟩
  have hsm : Small (2*b) (inP b p) := small_pack _ _
  have h3 := ((congr_trunc_iff _ _ _).mp h2).trans hsm.trunc_eq
  funext ⟨j,i⟩
  fin_cases j
  · change U f i = p (0,i)
    rw [← coeff_inU hf.1, h1, hU]
  · change P b f i = p (1,i)
    rw [← packP hf.1, h3, hP]
  · change (shift (2*b-s) (outB a b f)).coeff i = p (2,i)
    rw [hb, hH]

end ETS
