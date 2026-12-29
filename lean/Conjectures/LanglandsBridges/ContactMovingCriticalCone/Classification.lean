import Mathlib
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.TestsSeven
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.TestsEight
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.Reconstruction
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.LinearSeven
import Conjectures.LanglandsBridges.ContactMovingCriticalCone.LinearEight

/- Recover both rank cases from the centralizer equations. -/

noncomputable section
namespace MovingContact.XCalc

variable {k : Type} [Field k]

variable [CharP k 2] [IsAlgClosed k]

lemma final7 (j r : k) (hj : j ≠ 0) (v : Fin 24 → k)
    (hc : criticalQ (full7 v)) (hjet : jet false j r (full7 v) = 0) :
    ∃ p q x b a : k, p*a+q*b=0 ∧ full7 v = cone false p q x b a := by
  have h4 := cut7_4 v hc
  have h11 := cut7_11 v hc
  have h10 := cut7_10 v hc h11
  have h9 := cut7_9 v hc h10
  have h12 := cut7_12 v hc
  have h15 := cut7_15 v hc
  have h16 := cut7_16 v hc
  have h20 := cut7_20 v hc
  have h78 := cut7_78 v hc h10 h12
  have h7 := cut7_7 v hc h10 h78
  rw [jet, cf_full_get7] at hjet
  change j * (v 7 + v 8) + 0 = 0 at hjet
  have h8 : v 8 = 0 := by simpa [h7, hj] using hjet
  have h3 := cut7_3 v hc h8
  have h6 := cut7_6 v hc h7 h8
  have h19 := cut7_19 v hc h8
  have h14 := (square_eq (cut7_hh v hc)).symm
  obtain ⟨p,q,x,hp,hq,hx,hm,hn,hd,hab⟩ :=
    scalars (v 0) (v 21) (v 5) (v 2) (v 18) (v 13) (v 17) (v 1)
      (cut7_lp v hc) (cut7_rp v hc) (cut7_cp v hc)
      (cut7_la v hc h8 h11) (cut7_ra v hc h8 h11)
  refine ⟨p,q,x,v 1,v 17,hab,?_⟩
  rw [cone, hp, hq, hx, hm, hn, hd]
  exact short7 v h3 h4 h6 h7 h8 h9 h10 h11 h12 h15 h16 h19 h20 h14

lemma final8 (j r : k) (hj : j ≠ 0) (v : Fin 24 → k)
    (hc : criticalQ (full8 v)) (hjet : jet true j r (full8 v) = 0) :
    ∃ p q x b a : k, p*a+q*b=0 ∧ full8 v = cone true p q x b a := by
  have h4 := cut8_4 v hc
  have h9 := cut8_9 v hc
  have h10 := cut8_10 v hc
  have h11 := cut8_11 v hc
  rw [jet, cf_full_get8, cf_full_get8] at hjet
  change j * v 8 + r * v 11 = 0 at hjet
  have h8 : v 8 = 0 := by simpa [h11, hj] using hjet
  have h3 := cut8_3 v hc h8
  have h6 := cut8_6 v hc h8
  have h7 := cut8_7 v hc h11
  have h12 := cut8_12 v hc
  have h13 := cut8_13 v hc
  have h14 := cut8_14 v hc
  have h16 := cut8_16 v hc
  have h17 := cut8_17 v hc
  have h18 := cut8_18 v hc
  have h21 := cut8_21 v hc h8
  have h22 := cut8_22 v hc
  obtain ⟨p,q,x,hp,hq,hx,hm,hn,hd,hab⟩ :=
    scalars (v 0) (v 23) (v 5) (v 2) (v 20) (v 15) (v 19) (v 1)
      (cut8_lp v hc) (cut8_rp v hc) (cut8_cp v hc)
      (cut8_la v hc h8) (cut8_ra v hc h8)
  refine ⟨p,q,x,v 1,v 19,hab,?_⟩
  rw [cone, hp, hq, hx, hm, hn, hd]
  exact short8 v h3 h4 h6 h7 h8 h9 h10 h11 h12 h13 h14 h16 h17 h18 h21 h22

end MovingContact.XCalc
end

noncomputable section
namespace MovingContact

open XCalc

variable {k : Type} [Field k] [CharP k 2]

private lemma lin7 (Y : M k) (h0 : Y.1 7 = 0)
    (hs : ∀ s : D, root s → s 7 ≠ 0 → cf s Y = 0)
    (hf : br (f false k) Y = 0) : ∃ w, Y = full7 w := by
  obtain ⟨hz,hr,ht⟩ := cart7 Y hf h0
  have he (i : Fin 8) (hi : i ≠ 3) (hi' : i ≠ 7) : cm Y (pack (e i)) = 0 := by
    rw [cm, id_pack _ (root_e i), hz _ hi hi']
  have hrow (s : D) (hs : root s) : row7 (cm Y) s = 0 := by
    simpa only [row7, ← cf_get] using hr s hs
  have hc (s : D) (h : root s) (hi : s 7 ≠ 0) : cm Y (pack s) = 0 := by
    rw [cm, id_pack _ h, hs s h hi]
  obtain ⟨w,hu,hv,hw⟩ := solve7 (cm Y) (Y.1 2) (Y.1 4) hrow hc
    (he 0 (by decide) (by decide)) (he 1 (by decide) (by decide))
    (he 2 (by decide) (by decide)) (he 4 (by decide) (by decide))
    (he 5 (by decide) (by decide)) (he 6 (by decide) (by decide))
  refine ⟨w,M_ext ?_ (fun s h => ?_)⟩
  · rw [full7, Prod.fst_add, fst_rootsPart, zero_add, hu, hv]
    exact ht
  · rw [cf_full7 _ _ h, ← hw _ h, cm, id_pack _ h]

private lemma lin8 (Y : M k) (hf : br (f true k) Y = 0) : ∃ w, Y = full8 w := by
  obtain ⟨hz,hr,ht⟩ := cart8 Y hf
  have he (i : Fin 8) (hi : i ≠ 7) : cm Y (pack (e i)) = 0 := by
    rw [cm, id_pack _ (root_e i), hz _ hi]
  have hrow (s : D) (hs : root s) : row8 (cm Y) s = 0 := by
    simpa only [row8, ← cf_get] using hr s hs
  obtain ⟨w,hu,hw⟩ := solve8 (cm Y) (Y.1 1) hrow
    (he 0 (by decide)) (he 1 (by decide)) (he 2 (by decide)) (he 3 (by decide))
    (he 4 (by decide)) (he 5 (by decide)) (he 6 (by decide))
  refine ⟨w,M_ext ?_ (fun s h => ?_)⟩
  · rw [full8, Prod.fst_add, fst_rootsPart, zero_add, hu]
    exact ht
  · rw [cf_full8 _ _ h, ← hw _ h, cm, id_pack _ h]

theorem extract [IsAlgClosed k] (eight : Bool) (j r : k) (hj : j ≠ 0)
    (Y : M k) (hs : eight = false → Y.1 7 = 0 ∧ ∀ s : D, root s → s 7 ≠ 0 → cf s Y = 0)
    (hf : br (f eight k) Y = 0) (hj0 : jet eight j r Y = 0)
    (L : M k →ₗ[k] k) (hl : ∀ s, root s → L (E s) = cf (-s) Y)
    (hx : ∀ x y : M k, br (br Y x) (br Y y) =
       L x • br Y y + L y • br Y x + L (br x y) • Y) :
    ∃ p q x b a : k, p*a+q*b=0 ∧ Y=cone eight p q x b a := by
  have hc := critOf Y L hl hx
  cases eight with
  | false =>
    obtain ⟨w,rfl⟩ := lin7 Y (hs rfl).1 (hs rfl).2 hf
    exact final7 j r hj w hc hj0
  | true =>
    obtain ⟨w,rfl⟩ := lin8 Y hf
    exact final8 j r hj w hc hj0

end MovingContact
end
