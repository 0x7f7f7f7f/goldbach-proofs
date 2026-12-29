import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Parameters
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Consequences

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] {a b s : ℕ} {p : Par k} {c : Vec k}

private theorem pivot_split (u y v z r : Pol k) (hr : Small (2*b) r) :
    let d := vtr b (pivot u y v z (splitOdd b r) (splitEven b r))
    vsmall b d ∧ vcong b d (pivot u y v z (d 0) (d 3)) ∧ mix (d 3) (d 0) = r := by
  intro d
  have h0 : d 0 = splitOdd b r := by
    change trunc b (splitOdd b r) = _
    exact (small_pack b _).trunc_eq
  have h3 : d 3 = splitEven b r := by
    change trunc b (splitEven b r) = _
    exact (small_pack b _).trunc_eq
  rw [h0, h3, mix_split, hr.trunc_eq]
  exact ⟨vsmall_vtr _ _, vcong_vtr _ _, rfl⟩

variable [CharP k 2]

theorem inC_spec (ha : b ≤ a) (hl : lo b ≤ s) (hs : s ≤ 2*b) (hp : p ∈ target a b s) :
    let u := inX a p
    let y := inY a p
    let v := inR a b p
    let z := inZ a b p
    let c := inC a b s p
    ordOk a u y ∧ ordOk b v z ∧ compat b u y v z ∧ vsmall b c ∧
    vcong b c (pivot u y v z (c 0) (c 3)) ∧ eqn a b u y v z (mix (c 3) (c 0)) ∧
    shift (2*b-s) (mix (c 3) (c 0)) = inH s p := by
  intro u y v z c
  obtain ⟨_, _, _, hd, hP⟩ := (par_iff a b s p).mp hp
  have hcut : X ^ (cut a b s) ∣ mix y u := by
    rw [inU_eq a p]
    exact hd
  have hsum : X ^ s ∣ mix y u + mix z v := ((inP_eq a b p).mono hs).dvd_iff.mpr hP.1
  obtain ⟨hu, hv, hc, hn⟩ := ord_enough ha hl hs (inX_small a p) (inY_small a p)
    (inR_small a b p) (inZ_small a b p) hcut hsum
  obtain ⟨hB, he, hhi⟩ := sol_spec hs hP.1 hP.2 (shift_numer_dvd hn)
    (show Small s (inH s p) from small_pack s _)
  obtain ⟨hsm, hpi, hm⟩ := pivot_split u y v z (inB a b s p) hB
  have hm' : mix (c 3) (c 0) = inB a b s p := hm
  refine ⟨hu, hv, hc, hsm, hpi, ?_, ?_⟩
  · rw [hm', eqn_iff hu]
    exact ((inP_eq a b p).mul_right _).trans he
  · rw [hm']
    exact hhi

theorem inC_unique (hs : s ≤ 2*b) (hp : p ∈ target a b s)
    (hu : ordOk a (inX a p) (inY a p)) (hsm : vsmall b c)
    (hpi : vcong b c (pivot (inX a p) (inY a p) (inR a b p) (inZ a b p) (c 0) (c 3)))
    (he : eqn a b (inX a p) (inY a p) (inR a b p) (inZ a b p) (mix (c 3) (c 0)))
    (hhi : shift (2*b-s) (mix (c 3) (c 0)) = inH s p) :
    inC a b s p = c := by
  obtain ⟨_, _, _, _, hP⟩ := (par_iff a b s p).mp hp
  have hmix := (small_mix b _ _).mpr ⟨hsm 3, hsm 0⟩
  have hc := ((inP_eq a b p).symm.mul_right _).trans ((eqn_iff hu b _ _ _).mp he)
  have hB : inB a b s p = mix (c 3) (c 0) := by
    rw [inB, ← hhi]
    exact sol_unique hs hP.1 hP.2 _ hmix hc
  rw [inC, hB, splitOdd_mix, splitEven_mix, (hsm 0).trunc_eq, (hsm 3).trunc_eq]
  exact ((vcong_trunc_iff _ _ _).mp hpi).symm.trans hsm.vtr_eq

end ETS
