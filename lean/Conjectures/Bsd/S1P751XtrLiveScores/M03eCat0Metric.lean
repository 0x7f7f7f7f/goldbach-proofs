import Conjectures.Bsd.S1P751XtrLiveScores.M03dFrameCore

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Joint Rectangle Apartment and CAT(0) Flag metric theory. -/

noncomputable section

namespace Conjectures.Bsd.S1P751XtrLiveScores_aux

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.ErXtrClean.XTR
open Conjectures.Bsd.ErXtrClean.XTR.Player
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift
open Filter GermKit W2 ScaleExt
open W1 (Scale)
open W2.HX (Obs Knobs Sig)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FlagCombine
open scoped Classical

namespace FrameMetric

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem base_reidx_ev {j : Stage} (r : Reidx j) {p : Sample → Prop}
    (hp : ∀ᶠ k in base j, p k) : ∀ᶠ k in base r.stage, p (r k) := by
  have h1 : germ j p = germ j (fun _ => True) := germ_eq.mpr (hp.mono fun _ hk => eq_true hk)
  have h2 : germ r.stage (fun k => p (r k)) = germ r.stage (fun _ => True) :=
    (reindexGerm rfl r).symm.trans (h1.trans (reindexGerm rfl r))
  exact (germ_eq.mp h2).mono fun _ hk => of_eq_true hk

private theorem abs_germ (j : Stage) (f : Sample → ℝ) :
    |germ j f| = germ j (fun k => |f k|) := by
  change hyMap₂ max (germ j f) (hyMap Neg.neg (germ j f)) = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)

private theorem truth_germ (j : Stage) (f : Sample → Prop) :
    Truth (germ j f) ↔ ∀ᶠ k in base j, f k := by
  unfold Truth
  have h1 : (germEquiv Prop (germ j f)).val = (gc Prop True).val ↔
      germ j f = germ j (fun _ => True) := by
    rw [show germ j (fun _ => True) = (germEquiv Prop).symm (gc Prop True) from rfl]
    refine ⟨fun h => (germEquiv Prop).injective (Subtype.ext (by simpa using h)),
      fun h => congrArg Subtype.val ((congrArg (germEquiv Prop) h).trans ((germEquiv Prop).apply_symm_apply _))⟩
  rw [h1, germ_eq]
  exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩

private theorem patch_le {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}
    {P : Probe} {a b : P → Hy ℝ} (ha : IsInternal (A := P.obj) (B := fixed ℝ) a)
    (hb : IsInternal (A := P.obj) (B := fixed ℝ) b)
    {u v : P → V.Sub}
    (hu : C.zoneSpace.plot (I := P) (fun p => Law.code (u p).zone))
    (hv : C.zoneSpace.plot (I := P) (fun p => Law.code (v p).zone)) :
    C.zoneSpace.plot (I := P) (fun p => Law.code (if a p ≤ b p then u p else v p).zone) := by
  obtain ⟨q, hq⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x ≤ y) ha hb
  have htr : ∀ x y : Hy ℝ, Truth (hyMap₂ (· ≤ ·) x y) ↔ x ≤ y := fun x y => by
    obtain ⟨j, fx, fy, rfl, rfl⟩ := hy_pair_germ x y
    rw [hyMap₂_germ, truth_germ]
    exact (hyPred₂_iff (· ≤ ·)).symm
  refine C.zoneSpace.patch q hu hv ?_ ?_
  · intro p hp
    have hle : a p ≤ b p := (htr (a p) (b p)).mp (by rwa [← congrFun hq p] at hp)
    rw [ite_eq_left hle]
  · intro p hp
    have hnle : ¬ a p ≤ b p := mt (htr (a p) (b p)).mpr (by rwa [← congrFun hq p] at hp)
    rw [ite_eq_right hnle]

private theorem approx_sub {G : Scale} {I : Obj.{0}} {f g : I → G.R} {a b : Arr I (fixed ℝ)}
    (ha : Approx f a) (hb : Approx g b) :
    ∃ w : Arr I (fixed ℝ), Approx (fun i => f i - g i) w := by
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x - y) ⟨a, rfl⟩ ⟨b, rfl⟩
  refine ⟨w, fun i => ?_⟩
  change G.Tiny (ieval w i - ((f i).val - (g i).val))
  have hwi : (ieval w i : Hy ℝ) = (ieval a i : Hy ℝ) - (ieval b i : Hy ℝ) := (congrFun hw i).symm
  rw [hwi, show (ieval a i : Hy ℝ) - ieval b i - ((f i).val - (g i).val) =
    (ieval a i - (f i).val) + -(ieval b i - (g i).val) by ring]
  exact tiny_add (ha i) (tiny_neg (hb i))

private theorem approx_add {G : Scale} {I : Obj.{0}} {f g : I → G.R} {a b : Arr I (fixed ℝ)}
    (ha : Approx f a) (hb : Approx g b) :
    ∃ w : Arr I (fixed ℝ), Approx (fun i => f i + g i) w := by
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) ⟨a, rfl⟩ ⟨b, rfl⟩
  refine ⟨w, fun i => ?_⟩
  change G.Tiny (ieval w i - ((f i).val + (g i).val))
  have hwi : (ieval w i : Hy ℝ) = (ieval a i : Hy ℝ) + (ieval b i : Hy ℝ) := (congrFun hw i).symm
  rw [hwi, show (ieval a i : Hy ℝ) + ieval b i - ((f i).val + (g i).val) =
    (ieval a i - (f i).val) + (ieval b i - (g i).val) by ring]
  exact tiny_add (ha i) (hb i)

private theorem mod_pow {G : Scale} {x : Hy ℝ} (hx : G.Mod x) : ∀ n : ℕ, G.Mod (x ^ n)
  | 0 => by rw [pow_zero]; exact mod_one G
  | n + 1 => by rw [pow_succ]; exact mod_mul (mod_pow hx n) hx

private theorem res_min_of_mod {G : Scale} {a b : Hy ℝ} (ma : G.Mod a) (mb : G.Mod b) :
    res G (min a b) = min (res G a) (res G b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (res_mono ma mb h)]
  · rw [min_eq_right h, min_eq_right (res_mono mb ma h)]

private theorem res_max_of_mod {G : Scale} {a b : Hy ℝ} (ma : G.Mod a) (mb : G.Mod b) :
    res G (max a b) = max (res G a) (res G b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (res_mono ma mb h)]
  · rw [max_eq_left h, max_eq_left (res_mono mb ma h)]

private theorem hval_real_internal {n : Hy ℕ} (Q : Probe) (u : Arr Q.obj (HFin n)) :
    IsInternal (A := Q.obj) (B := fixed ℝ) (fun q => hnatToReal (hval (ieval u q))) := by
  obtain ⟨j1, β, hQ⟩ := obj_single_tok Q.obj
  obtain ⟨j2, fn, hfn⟩ := hy_single_germ n
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have hQ0 := atStage hQ r1
  have hn0 : n = germ (j1.joint j2) (fun k => fn (r2 k)) := reindexNat hfn.symm r2
  obtain ⟨q1, us, hus⟩ := exists_pay ((tok_payload u).trans (arrTok hQ0 (fin_token hn0)))
  let fn_arr : Arr Q.obj (fixed ℝ) :=
    pack (arrTok (atStage hQ0 q1) (fixedTok ℝ q1.stage)) (fun k x => ((us k x).val : ℝ))
  have hfn_pay : payload fn_arr = pay q1.stage (fun k x => ((us k x).val : ℝ)) := payPack _ _
  refine ⟨fn_arr, funext fun q => ?_⟩
  obtain ⟨p, qs, hqs⟩ := exists_pay ((tok_payload q).trans (atStage hQ0 q1))
  have e1 := fixedPay (evalPay (fixedTok ℝ p.stage) (payAt hfn_pay p) hqs.symm)
  have e2 := evalPay (atStage (atStage (fin_token hn0) q1) p) (payAt hus.symm p) hqs.symm
  have hv := valPay (reindexNat (reindexNat hn0 q1) p) e2
  rw [e1, hv, hnatToReal, hyMap_germ]

/-! ## 3. Joint Rectangle Apartment (`flagFrame`, `flagOrderedFrame`) -/

section Apartment
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}

private theorem corner_sub {a b u v : V.Sub} (l : u ≤ a) (k : v ≤ b) :
    (a ⊓ b) ⊓ (u ⊔ v) = (u ⊓ b) ⊔ (a ⊓ v) := by
  apply le_antisymm
  · apply sub_le_iff_top.mpr
    intro x hx
    have h1 := Sub.mem_inf.mp hx
    obtain ⟨ha, hb⟩ := Sub.mem_inf.mp h1.1
    have huv := h1.2
    obtain ⟨p, hp, q, hq, rfl⟩ := sub_mem_sup.mp huv
    have hpa : a.contains p := l hp
    have hqb : b.contains q := k hq
    have hqa : a.contains q := by
      obtain ⟨pp, hpp, rfl⟩ := hpa
      obtain ⟨pq, hpq, rfl⟩ := view_exists q
      obtain ⟨px, hpx, he⟩ := ha
      have hd : pp + pq - px ∈ C.repr ⊤ V.den := view_eq_iff.mp he
      have hqeq : pq = (px - pp) + (pp + pq - px) := by abel
      exact ⟨pq, hqeq ▸ (C.repr ⊤ a.zone).add_mem ((C.repr ⊤ a.zone).sub_mem hpx hpp) (a.lo ⊤ hd), rfl⟩
    have hpb : b.contains p := by
      obtain ⟨pq, hpq, rfl⟩ := hqb
      obtain ⟨pp, hpp, rfl⟩ := view_exists p
      obtain ⟨px, hpx, he⟩ := hb
      have hd : pp + pq - px ∈ C.repr ⊤ V.den := view_eq_iff.mp he
      have hpeq : pp = (px - pq) + (pp + pq - px) := by abel
      exact ⟨pp, hpeq ▸ (C.repr ⊤ b.zone).add_mem ((C.repr ⊤ b.zone).sub_mem hpx hpq) (b.lo ⊤ hd), rfl⟩
    exact sub_mem_sup.mpr ⟨p, Sub.mem_inf.mpr ⟨hp, hpb⟩, q, Sub.mem_inf.mpr ⟨hqa, hq⟩, rfl⟩
  · exact sup_le (le_inf (inf_le_inf_right b l) (inf_le_left.trans le_sup_left))
      (le_inf (inf_le_inf_left a k) (inf_le_right.trans le_sup_right))

set_option maxHeartbeats 800000 in
/-- Lexicographic order key `(x + y, x)` (descending) on `s.points × r.points`,
    yielding a hyperfinite chain `HFin n` with exact `pre`/`post` telescoping. -/
theorem flagFrame (X Y : Flag V) :
    ∃ (F : Frame V) (x : F.Code X) (y : F.Code Y), (x.add y).Ordered := by
  obtain ⟨s, hx⟩ := X.support
  obtain ⟨r, hy⟩ := Y.support
  -- Lift `s.points` and `r.points` to a common stage `j` where both are nonempty `Finset ℝ`!
  obtain ⟨j1, s0, hs0⟩ := exists_pay ((tok_payload s.points).trans (finsetTok (fixedTok ℝ Stage.first)))
  obtain ⟨j2, r0, hr0⟩ := exists_pay ((tok_payload r.points).trans (finsetTok (fixedTok ℝ j1.stage)))
  obtain ⟨x0, hx0⟩ := s.nonempty
  obtain ⟨y0, hy0⟩ := r.nonempty
  obtain ⟨q1, x0s, hx0s⟩ := exists_pay ((tok_payload (I := fixed ℝ) x0).trans (fixedTok ℝ j2.stage))
  obtain ⟨q2, y0s, hy0s⟩ := exists_pay ((tok_payload (I := fixed ℝ) y0).trans (fixedTok ℝ q1.stage))
  let j := q2.stage
  let ss : Sample → Finset ℝ := fun k => s0 (j2 (q1 (q2 k)))
  let rs : Sample → Finset ℝ := fun k => r0 (q1 (q2 k))
  have hsp : payload s.points = pay j ss := payAt (payAt (payAt hs0.symm j2) q1) q2
  have hrp : payload r.points = pay j rs := payAt (payAt hr0.symm q1) q2
  have hs_ne : ∀ᶠ k in base j, (ss k).Nonempty := by
    have hm := (memPay (x := (x0 : fixed ℝ)) (payAt hx0s.symm q2) hsp).mp hx0
    exact hm.mono fun k hk => ⟨x0s (q2 k), hk⟩
  have hr_ne : ∀ᶠ k in base j, (rs k).Nonempty := by
    have hm := (memPay (x := (y0 : fixed ℝ)) hy0s.symm hrp).mp hy0
    exact hm.mono fun k hk => ⟨y0s k, hk⟩
  let n : Hy ℕ := HFinset.card s.points * HFinset.card r.points
  have mn : G.Mod (hnatToReal n) := by
    dsimp only [n]
    rw [real_mul_nat]
    exact mod_mul s.light.1 r.light.1
  have hn_eq : n = germ j (fun k => max ((ss k ×ˢ rs k).card) 1) := by
    have hcs : HFinset.card s.points = germ j (fun k => (ss k).card) := cardPay (fixedTok ℝ j) hsp
    have hcr : HFinset.card r.points = germ j (fun k => (rs k).card) := cardPay (fixedTok ℝ j) hrp
    dsimp only [n]
    rw [hcs, hcr]
    change hyMap₂ (fun a b : ℕ => a * b) _ _ = _
    rw [hyMap₂_germ (fun a b : ℕ => a * b)]
    apply germ_eq.mpr
    filter_upwards [hs_ne, hr_ne] with k hsk hrk
    rw [← Finset.card_product]
    have hpos : 1 ≤ (ss k ×ˢ rs k).card := Finset.card_pos.mpr (hsk.product hrk)
    exact (Nat.max_eq_left hpos).symm
  let cmp : ℝ × ℝ → ℝ × ℝ → Bool := fun a b =>
    decide (b.1 + b.2 < a.1 + a.2 ∨ (b.1 + b.2 = a.1 + a.2 ∧ b.1 ≤ a.1))
  let sortList : Sample → List (ℝ × ℝ) := fun k =>
    (ss k ×ˢ rs k).toList.mergeSort cmp
  let sortPair : ∀ k, Fin (max (ss k ×ˢ rs k).card 1) → ℝ × ℝ := fun k i =>
    if h : 1 ≤ (ss k ×ˢ rs k).card then
      (sortList k).get (i.cast (by
        simp only [sortList, List.length_mergeSort, Finset.length_toList, Nat.max_eq_left h]))
    else (0, 0)
  let ordX : Arr (HFin n) (fixed ℝ) := pack (arrTok (fin_token hn_eq) (fixedTok ℝ j))
    (fun k i => (sortPair k i).1)
  let ordY : Arr (HFin n) (fixed ℝ) := pack (arrTok (fin_token hn_eq) (fixedTok ℝ j))
    (fun k i => (sortPair k i).2)
  have hordX_pay : payload ordX = pay j (fun k i => (sortPair k i).1) := payPack _ _
  have hordY_pay : payload ordY = pay j (fun k i => (sortPair k i).2) := payPack _ _
  have hmem_s (i : HFin n) : HFinset.mem (ieval ordX i) s.points := by
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (fin_token hn_eq))
    have hev := evalPay (fixedTok ℝ q.stage) (payAt hordX_pay q) his.symm
    rw [memPay (x := (ieval ordX i : fixed ℝ)) hev (payAt hsp q)]
    filter_upwards [base_reidx_ev q hs_ne, base_reidx_ev q hr_ne] with k hsk hrk
    have hpos : 1 ≤ (ss (q k) ×ˢ rs (q k)).card := Finset.card_pos.mpr (hsk.product hrk)
    dsimp only [sortPair]; rw [dite_eq_left hpos]
    have hmemL := List.get_mem (sortList (q k)) ((is k).cast (by
      simp only [sortList, List.length_mergeSort, Finset.length_toList, Nat.max_eq_left hpos]))
    have hperm : (sortList (q k)).Perm (ss (q k) ×ˢ rs (q k)).toList := List.mergeSort_perm _ _
    have hmemP := Finset.mem_toList.mp (hperm.mem_iff.mp hmemL)
    exact (Finset.mem_product.mp hmemP).1
  have hmem_r (i : HFin n) : HFinset.mem (ieval ordY i) r.points := by
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (fin_token hn_eq))
    have hev := evalPay (fixedTok ℝ q.stage) (payAt hordY_pay q) his.symm
    rw [memPay (x := (ieval ordY i : fixed ℝ)) hev (payAt hrp q)]
    filter_upwards [base_reidx_ev q hs_ne, base_reidx_ev q hr_ne] with k hsk hrk
    have hpos : 1 ≤ (ss (q k) ×ˢ rs (q k)).card := Finset.card_pos.mpr (hsk.product hrk)
    dsimp only [sortPair]; rw [dite_eq_left hpos]
    have hmemL := List.get_mem (sortList (q k)) ((is k).cast (by
      simp only [sortList, List.length_mergeSort, Finset.length_toList, Nat.max_eq_left hpos]))
    have hperm : (sortList (q k)).Perm (ss (q k) ×ˢ rs (q k)).toList := List.mergeSort_perm _ _
    have hmemP := Finset.mem_toList.mp (hperm.mem_iff.mp hmemL)
    exact (Finset.mem_product.mp hmemP).2
  have hord_strict : ∀ (i1 i2 : HFin n), hval i1 < hval i2 →
      (ieval ordX i2 : Hy ℝ) < ieval ordX i1 ∨ (ieval ordY i2 : Hy ℝ) < ieval ordY i1 := by
    intro i1 i2 hlt
    have ⟨q, s1, s2, hs1, hs2⟩ : ∃ (q : Reidx j)
        (s1 s2 : ∀ k, Fin (max (ss (q k) ×ˢ rs (q k)).card 1)),
        payload i1 = pay q.stage s1 ∧ payload i2 = pay q.stage s2 := by
      obtain ⟨q1', s1, hs1⟩ := exists_pay ((tok_payload i1).trans (fin_token hn_eq))
      obtain ⟨q2', s2, hs2⟩ := exists_pay ((tok_payload i2).trans (atStage (fin_token hn_eq) q1'))
      exact ⟨q1'.comp q2', fun k => s1 (q2' k), s2, payAt hs1.symm q2', hs2.symm⟩
    have hv1 := valPay (reindexNat hn_eq q) hs1
    have hv2 := valPay (reindexNat hn_eq q) hs2
    have hlt' : ∀ᶠ k in base q.stage, (s1 k).val < (s2 k).val := by
      rw [hv1, hv2] at hlt; exact (hyPred₂_iff (· < ·)).mp hlt
    have hx1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hordX_pay q) hs1)
    have hy1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hordY_pay q) hs1)
    have hx2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hordX_pay q) hs2)
    have hy2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hordY_pay q) hs2)
    have hpw : ∀ᶠ k in base q.stage,
        (sortPair (q k) (s2 k)).1 < (sortPair (q k) (s1 k)).1 ∨
        (sortPair (q k) (s2 k)).2 < (sortPair (q k) (s1 k)).2 := by
      filter_upwards [base_reidx_ev q hs_ne, base_reidx_ev q hr_ne, hlt'] with k hsk hrk hlk
      have hpos : 1 ≤ (ss (q k) ×ˢ rs (q k)).card := Finset.card_pos.mpr (hsk.product hrk)
      dsimp only [sortPair]; rw [dite_eq_left hpos, dite_eq_left hpos]
      have htrans : ∀ a b c : ℝ × ℝ, cmp a b = true → cmp b c = true → cmp a c = true := by
        intro a b c hab hbc
        simp only [cmp, decide_eq_true_eq] at hab hbc ⊢
        rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
        · exact Or.inl (h3.trans h1)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, h4.trans h2⟩
      have htot : ∀ a b : ℝ × ℝ, cmp a b = true ∨ cmp b a = true := by
        intro a b
        simp only [cmp, decide_eq_true_eq]
        rcases lt_trichotomy (b.1 + b.2) (a.1 + a.2) with h1 | h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_total b.1 a.1 with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
        · exact Or.inr (Or.inl h1)
      have hpair := List.pairwise_mergeSort htrans (fun a b => Bool.or_eq_true_iff.mpr (htot a b)) (ss (q k) ×ˢ rs (q k)).toList
      have hrel := List.pairwise_iff_get.mp hpair
        ((s1 k).cast (by simp only [List.length_mergeSort, Finset.length_toList, Nat.max_eq_left hpos]))
        ((s2 k).cast (by simp only [List.length_mergeSort, Finset.length_toList, Nat.max_eq_left hpos]))
        (by simpa using hlk)
      have hperm : (sortList (q k)).Perm (ss (q k) ×ˢ rs (q k)).toList := List.mergeSort_perm _ _
      have hnd : (sortList (q k)).Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
      have hne : (sortList (q k)).get ((s1 k).cast (by
            simp only [sortList, List.length_mergeSort, Finset.length_toList, Nat.max_eq_left hpos])) ≠
          (sortList (q k)).get ((s2 k).cast (by
            simp only [sortList, List.length_mergeSort, Finset.length_toList, Nat.max_eq_left hpos])) := by
        intro heq
        have hidx := (List.Nodup.get_inj_iff hnd).mp heq
        have hval_eq := congrArg Fin.val hidx
        dsimp only [Fin.cast] at hval_eq
        omega
      rcases (decide_eq_true_eq).mp hrel with hsum | ⟨hsum, hxle⟩
      · by_contra hnot; push Not at hnot; linarith
      · rcases hxle.lt_or_eq with hxlt | hxeq
        · exact Or.inl hxlt
        · exfalso; apply hne
          ext
          · exact hxeq.symm
          · linarith
    rw [hx1, hy1, hx2, hy2]
    rcases (Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp hpw with h1 | h2
    · exact Or.inl ((hyPred₂_iff (· < ·)).mpr h1)
    · exact Or.inr ((hyPred₂_iff (· < ·)).mpr h2)
  have hord_sum_mono : ∀ (i1 i2 : HFin n), hval i1 < hval i2 →
      (ieval ordX i2 : Hy ℝ) + ieval ordY i2 ≤ (ieval ordX i1 : Hy ℝ) + ieval ordY i1 := by
    intro i1 i2 hlt
    have ⟨q, s1, s2, hs1, hs2⟩ : ∃ (q : Reidx j)
        (s1 s2 : ∀ k, Fin (max (ss (q k) ×ˢ rs (q k)).card 1)),
        payload i1 = pay q.stage s1 ∧ payload i2 = pay q.stage s2 := by
      obtain ⟨q1', s1, hs1⟩ := exists_pay ((tok_payload i1).trans (fin_token hn_eq))
      obtain ⟨q2', s2, hs2⟩ := exists_pay ((tok_payload i2).trans (atStage (fin_token hn_eq) q1'))
      exact ⟨q1'.comp q2', fun k => s1 (q2' k), s2, payAt hs1.symm q2', hs2.symm⟩
    have hlt' : ∀ᶠ k in base q.stage, (s1 k).val < (s2 k).val := by
      rw [valPay (reindexNat hn_eq q) hs1, valPay (reindexNat hn_eq q) hs2] at hlt
      exact (hyPred₂_iff (· < ·)).mp hlt
    have hx1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hordX_pay q) hs1)
    have hy1 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hordY_pay q) hs1)
    have hx2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hordX_pay q) hs2)
    have hy2 := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hordY_pay q) hs2)
    rw [hx1, hy1, hx2, hy2]
    change hyPred₂ (· ≤ ·) (hyMap₂ (fun a b : ℝ => a + b) _ _) (hyMap₂ (fun a b : ℝ => a + b) _ _)
    rw [hyMap₂_germ (fun a b : ℝ => a + b), hyMap₂_germ (fun a b : ℝ => a + b)]
    refine (hyPred₂_iff (· ≤ ·)).mpr ?_
    filter_upwards [base_reidx_ev q hs_ne, base_reidx_ev q hr_ne, hlt'] with k hsk hrk hlk
    have hpos : 1 ≤ (ss (q k) ×ˢ rs (q k)).card := Finset.card_pos.mpr (hsk.product hrk)
    dsimp only [sortPair]; rw [dite_eq_left hpos, dite_eq_left hpos]
    have htrans : ∀ a b c : ℝ × ℝ, cmp a b = true → cmp b c = true → cmp a c = true := by
      intro a b c hab hbc
      simp only [cmp, decide_eq_true_eq] at hab hbc ⊢
      rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
      · exact Or.inl (h3.trans h1)
      · exact Or.inl (by linarith)
      · exact Or.inl (by linarith)
      · exact Or.inr ⟨by linarith, h4.trans h2⟩
    have htot : ∀ a b : ℝ × ℝ, cmp a b = true ∨ cmp b a = true := by
      intro a b
      simp only [cmp, decide_eq_true_eq]
      rcases lt_trichotomy (b.1 + b.2) (a.1 + a.2) with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_total b.1 a.1 with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
      · exact Or.inr (Or.inl h1)
    have hpair := List.pairwise_mergeSort htrans (fun a b => Bool.or_eq_true_iff.mpr (htot a b)) (ss (q k) ×ˢ rs (q k)).toList
    have hrel := List.pairwise_iff_get.mp hpair
      ((s1 k).cast (by simp only [List.length_mergeSort, Finset.length_toList, Nat.max_eq_left hpos]))
      ((s2 k).cast (by simp only [List.length_mergeSort, Finset.length_toList, Nat.max_eq_left hpos]))
      (by simpa using hlk)
    rcases (decide_eq_true_eq).mp hrel with hsum | ⟨hsum, _⟩ <;> linarith
  have hord_surj : ∀ {a b : Hy ℝ}, HFinset.mem a s.points → HFinset.mem b r.points →
      ∃ i : HFin n, (ieval ordX i : Hy ℝ) = a ∧ (ieval ordY i : Hy ℝ) = b := by
    intro a b ha hb
    obtain ⟨q1', as, has⟩ := exists_pay ((tok_payload (I := fixed ℝ) a).trans (fixedTok ℝ j))
    obtain ⟨q2', bs, hbs⟩ := exists_pay ((tok_payload (I := fixed ℝ) b).trans (fixedTok ℝ q1'.stage))
    let q := q1'.comp q2'
    let asq := fun k => as (q2' k)
    have ha_pay : payload (I := fixed ℝ) a = pay q.stage asq := payAt has.symm q2'
    have hb_pay : payload (I := fixed ℝ) b = pay q.stage bs := hbs.symm
    have hma : ∀ᶠ k in base q.stage, asq k ∈ ss (q k) := (memPay (x := (a : fixed ℝ)) ha_pay (payAt hsp q)).mp ha
    have hmb : ∀ᶠ k in base q.stage, bs k ∈ rs (q k) := (memPay (x := (b : fixed ℝ)) hb_pay (payAt hrp q)).mp hb
    let pick : ∀ k, Fin (max (ss (q k) ×ˢ rs (q k)).card 1) := fun k =>
      if h : ∃ idx : Fin (max (ss (q k) ×ˢ rs (q k)).card 1), sortPair (q k) idx = (asq k, bs k) then
        h.choose
      else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩
    let i : HFin n := pack (atStage (fin_token hn_eq) q) pick
    have hi_pay : payload i = pay q.stage pick := payPack _ _
    have hex : ∀ᶠ k in base q.stage, sortPair (q k) (pick k) = (asq k, bs k) := by
      filter_upwards [hma, hmb] with k hka hkb
      have hmemP : (asq k, bs k) ∈ (ss (q k) ×ˢ rs (q k)) := Finset.mem_product.mpr ⟨hka, hkb⟩
      have hpos : 1 ≤ (ss (q k) ×ˢ rs (q k)).card := Finset.card_pos.mpr ⟨_, hmemP⟩
      have hperm : (sortList (q k)).Perm (ss (q k) ×ˢ rs (q k)).toList := List.mergeSort_perm _ _
      have hmemL : (asq k, bs k) ∈ sortList (q k) := hperm.mem_iff.mpr (Finset.mem_toList.mpr hmemP)
      obtain ⟨idx0, hidx0⟩ := List.mem_iff_get.mp hmemL
      have hlen : (sortList (q k)).length = max (ss (q k) ×ˢ rs (q k)).card 1 := by
        simp only [sortList, List.length_mergeSort, Finset.length_toList, Nat.max_eq_left hpos]
      have hex' : ∃ idx : Fin (max (ss (q k) ×ˢ rs (q k)).card 1), sortPair (q k) idx = (asq k, bs k) := by
        refine ⟨idx0.cast hlen, ?_⟩
        dsimp only [sortPair]; rw [dite_eq_left hpos]
        exact (congrArg (sortList (q k)).get (Fin.ext rfl)).trans hidx0
      dsimp only [pick]; rw [dite_eq_left hex']
      exact hex'.choose_spec
    refine ⟨i, ?_, ?_⟩
    · rw [fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hordX_pay q) hi_pay), fixedPay ha_pay]
      exact germ_eq.mpr (hex.mono fun _ hk => congrArg Prod.fst hk)
    · rw [fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hordY_pay q) hi_pay), fixedPay hb_pay]
      exact germ_eq.mpr (hex.mono fun _ hk => congrArg Prod.snd hk)
  have smN : G.Small (HFin n) := ⟨(finite_fin n).out, by change G.Mod (hnatToReal (hcard _)); rw [card_fin]; exact mn⟩
  let loN : HFin n → V.Sub := fun i => X.cut (ieval ordX i) ⊓ Y.cut (ieval ordY i)
  have hloN_leg : LegalFam (fun i : HFin n => (loN i).zone) := fun Q u => by
    obtain ⟨ax, hax⟩ := internalComp ⟨ordX, rfl⟩ ⟨u, rfl⟩
    obtain ⟨ay, hay⟩ := internalComp ⟨ordY, rfl⟩ ⟨u, rfl⟩
    have hX : C.zoneSpace.plot (I := Q) (fun q => Law.code (X.cut (ieval ordX (ieval u q))).zone) := by
      have hp := ErXtrClean.legal_iff.mp X.legal Q ax
      convert hp using 1; funext q; exact congrArg (fun z => Law.code (X.cut z).zone) (congrFun hax q)
    have hY : C.zoneSpace.plot (I := Q) (fun q => Law.code (Y.cut (ieval ordY (ieval u q))).zone) := by
      have hp := ErXtrClean.legal_iff.mp Y.legal Q ay
      convert hp using 1; funext q; exact congrArg (fun z => Law.code (Y.cut z).zone) (congrFun hay q)
    have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hX hY
    have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
      ((κ.allArr _ _).legal_all _ Q)
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
      ((κ.allArr _ _).legal_all _ Q)
  let spanAt : Hy ℕ → V.Sub := fun m =>
    subJoin smN (fun i : HFin n => if hval i < m then loN i else ⊥) (by
      intro Q u
      have h1 := hval_real_internal Q u
      have h2 : IsInternal (A := Q.obj) (B := fixed ℝ) (fun _ => hnatToReal m) :=
        internalConst Q.obj (B := fixed ℝ) (hnatToReal m)
      have hp := patch_le h2 h1 ((C.zoneAll _).legal_all (⊥ : V.Sub).zone Q) (hloN_leg Q u)
      convert hp using 1; funext q; dsimp only
      by_cases hlt : hval (ieval u q) < m
      · have hnot : ¬ (hnatToReal m ≤ hnatToReal (hval (ieval u q))) := by
          intro hle
          obtain ⟨j2', fa, fb, ha, hb⟩ := hy_pair_germ (hval (ieval u q)) m
          rw [← ha, ← hb] at hlt hle
          have h1' := (hyPred₂_iff (· < ·)).mp hlt
          simp only [hnatToReal, hyMap_germ] at hle
          have h2' := (hyPred₂_iff (· ≤ ·)).mp hle
          have hbot : ∀ᶠ k in base j2', False := (h1'.and h2').mono fun k ⟨a, b⟩ => by
            have : fb k ≤ fa k := by exact_mod_cast b
            omega
          exact (Eventually.exists hbot).choose_spec
        rw [ite_eq_left hlt, ite_eq_right hnot]
      · have hle : hnatToReal m ≤ hnatToReal (hval (ieval u q)) := by
          have hmle : m ≤ hval (ieval u q) := le_of_not_gt hlt
          obtain ⟨j2', fa, fb, ha, hb⟩ := hy_pair_germ m (hval (ieval u q))
          rw [← ha, ← hb] at hmle ⊢
          simp only [hnatToReal, hyMap_germ]
          exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hmle).mono fun k hk => by exact_mod_cast hk)
        rw [ite_eq_right hlt, ite_eq_left hle])
  have hspan_le (m : Hy ℕ) (U : V.Sub) : spanAt m ≤ U ↔ ∀ i : HFin n, hval i < m → loN i ≤ U := by
    unfold spanAt
    constructor
    · intro h i hi; have h1 := (le_subJoin smN _ _ i).trans h; rwa [ite_eq_left hi] at h1
    · intro h; apply subJoin_le smN; intro i; split_ifs with hi
      · exact h i hi
      · exact bot_le
  have hspan_step (i : HFin n) : spanAt (hval i) ⊔ loN i = spanAt (hval i + 1) := by
    apply le_antisymm
    · refine sup_le ((hspan_le _ _).mpr fun k hk => (hspan_le _ _).mp le_rfl k (hk.trans ?_))
        ((hspan_le _ _).mp le_rfl i ?_)
      · obtain ⟨j1', fk, hfk⟩ := hy_single_germ (hval i)
        rw [← hfk, show (1 : Hy ℕ) = germ j1' (fun _ => 1) from (germ_const _ _).symm]
        change hyPred₂ (· < ·) _ (hyMap₂ (fun a b : ℕ => a + b) _ _)
        rw [hyMap₂_germ (fun a b : ℕ => a + b)]
        exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun k => Nat.lt_succ_self (fk k))
      · obtain ⟨j1', fk, hfk⟩ := hy_single_germ (hval i)
        rw [← hfk, show (1 : Hy ℕ) = germ j1' (fun _ => 1) from (germ_const _ _).symm]
        change hyPred₂ (· < ·) _ (hyMap₂ (fun a b : ℕ => a + b) _ _)
        rw [hyMap₂_germ (fun a b : ℕ => a + b)]
        exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun k => Nat.lt_succ_self (fk k))
    · apply (hspan_le _ _).mpr
      intro k hk
      have hle : hval k ≤ hval i := by
        obtain ⟨j1', fk, fi, hfk, hfi⟩ := hy_pair_germ (hval k) (hval i)
        rw [← hfk, ← hfi] at hk ⊢
        rw [show (1 : Hy ℕ) = germ j1' (fun _ => 1) from (germ_const _ _).symm] at hk
        change hyPred₂ (· < ·) _ (hyMap₂ (fun a b : ℕ => a + b) _ _) at hk
        rw [hyMap₂_germ (fun a b : ℕ => a + b)] at hk
        exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp hk).mono fun _ h => Nat.le_of_lt_succ h)
      rcases hle.lt_or_eq with hlt | heq
      · exact ((hspan_le _ _).mp le_rfl k hlt).trans le_sup_left
      · have hki : k = i := by
          have ⟨q, s1, s2, hs1, hs2⟩ : ∃ (q : Reidx j)
              (s1 s2 : ∀ m, Fin (max (ss (q m) ×ˢ rs (q m)).card 1)),
              payload k = pay q.stage s1 ∧ payload i = pay q.stage s2 := by
            obtain ⟨q1', s1, hs1⟩ := exists_pay ((tok_payload k).trans (fin_token hn_eq))
            obtain ⟨q2', s2, hs2⟩ := exists_pay ((tok_payload i).trans (atStage (fin_token hn_eq) q1'))
            exact ⟨q1'.comp q2', fun m => s1 (q2' m), s2, payAt hs1.symm q2', hs2.symm⟩
          rw [valPay (reindexNat hn_eq q) hs1, valPay (reindexNat hn_eq q) hs2] at heq
          apply payload_inj; rw [hs1, hs2]
          exact pay_eq.mpr ((germ_eq.mp heq).mono fun _ hm => Fin.ext hm)
        rw [hki]; exact le_sup_right
  have hspan_zero : spanAt 0 = ⊥ := by
    apply bot_unique; apply (hspan_le _ _).mpr; intro i hi
    obtain ⟨j1', fi, hfi⟩ := hy_single_germ (hval i)
    rw [← hfi, show (0 : Hy ℕ) = germ j1' (fun _ => 0) from (germ_const _ _).symm] at hi
    have hbot : ∀ᶠ k in base j1', False := ((hyPred₂_iff (· < ·)).mp hi).mono fun _ h => Nat.not_lt_zero _ h
    exact (Eventually.exists hbot).choose_spec.elim
  have hspan_n : spanAt n = ⊤ := by
    apply top_unique
    obtain ⟨i, hix, hiy⟩ := hord_surj (grainLo_mem s) (grainLo_mem r)
    have hlt : hval i < n := by
      obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (fin_token hn_eq))
      rw [valPay (reindexNat hn_eq q) his.symm, reindexNat hn_eq q]
      exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun k => (is k).isLt)
    have htop : loN i = ⊤ := by
      dsimp only [loN]
      rw [hix, hiy, hx.full (fun _ h => grainLo_le h), hy.full (fun _ h => grainLo_le h), top_inf_eq]
    rw [← htop]
    exact (hspan_le n _).mp le_rfl i hlt
  let highN : HFin n → V.Sub := fun i =>
    flagAfter X (ieval ordX i) ⊔ flagAfter Y (ieval ordY i)
  have hpre_le_high (i : HFin n) : spanAt (hval i) ≤ highN i := by
    apply (hspan_le _ _).mpr
    intro k hk
    rcases hord_strict k i hk with hx' | hy'
    · exact inf_le_left.trans ((le_flagAfter hx').trans le_sup_left)
    · exact inf_le_right.trans ((le_flagAfter hy').trans le_sup_right)
  have hlt_le_pre (i : HFin n) {a b : Hy ℝ}
      (h : (ieval ordX i : Hy ℝ) + ieval ordY i < a + b) :
      X.cut a ⊓ Y.cut b ≤ spanAt (hval i) := by
    rcases le_or_gt a (grainHi s) with e | e
    · rcases le_or_gt b (grainHi r) with d | d
      · rw [← grained_ceil hx e, ← grained_ceil hy d]
        obtain ⟨ha_mem, ha_le, _⟩ := grainCeil_spec s e
        obtain ⟨hb_mem, hb_le, _⟩ := grainCeil_spec r d
        obtain ⟨k, mp, np⟩ := hord_surj ha_mem hb_mem
        rw [← mp, ← np]
        have hsum_lt : (ieval ordX i : Hy ℝ) + ieval ordY i <
            (ieval ordX k : Hy ℝ) + ieval ordY k := by
          rw [mp, np]; exact h.trans_le (add_le_add ha_le hb_le)
        have hki : hval k < hval i := by
          by_contra hnot
          have hik : hval i ≤ hval k := le_of_not_gt hnot
          rcases hik.lt_or_eq with hlt | heq
          · linarith [hord_sum_mono i k hlt]
          · have hk_eq : k = i := by
              have ⟨q, s1, s2, hs1, hs2⟩ : ∃ (q : Reidx j)
                  (s1 s2 : ∀ m, Fin (max (ss (q m) ×ˢ rs (q m)).card 1)),
                  payload i = pay q.stage s1 ∧ payload k = pay q.stage s2 := by
                obtain ⟨q1', s1, hs1⟩ := exists_pay ((tok_payload i).trans (fin_token hn_eq))
                obtain ⟨q2', s2, hs2⟩ := exists_pay ((tok_payload k).trans (atStage (fin_token hn_eq) q1'))
                exact ⟨q1'.comp q2', fun m => s1 (q2' m), s2, payAt hs1.symm q2', hs2.symm⟩
              rw [valPay (reindexNat hn_eq q) hs1, valPay (reindexNat hn_eq q) hs2] at heq
              apply payload_inj; rw [hs2, hs1]
              exact pay_eq.mpr ((germ_eq.mp heq).mono fun _ hm => Fin.ext hm.symm)
            rw [hk_eq] at hsum_lt; exact lt_irrefl _ hsum_lt
        exact (hspan_le _ _).mp le_rfl k hki
      · rw [hy.empty (fun _ hy' => (le_grainHi hy').trans_lt d), inf_bot_eq]; exact bot_le
    · rw [hx.empty (fun _ hx' => (le_grainHi hx').trans_lt e), bot_inf_eq]; exact bot_le
  have hmeet (i : HFin n) : spanAt (hval i + 1) ⊓ highN i = spanAt (hval i) := by
    rw [← hspan_step i]
    have hmod : (spanAt (hval i) ⊔ loN i) ⊓ highN i = spanAt (hval i) ⊔ (loN i ⊓ highN i) := by
      apply le_antisymm
      · apply sub_le_iff_top.mpr
        intro z hz
        obtain ⟨hsup, hhi⟩ := Sub.mem_inf.mp hz
        obtain ⟨u, hu, v, hv, rfl⟩ := sub_mem_sup.mp hsup
        have hu_hi : (highN i).contains u := hpre_le_high i hu
        have hv_hi : (highN i).contains v := by
          obtain ⟨pu, hpu, rfl⟩ := hu_hi
          obtain ⟨pv, hpv, rfl⟩ := view_exists v
          obtain ⟨pz, hpz, he⟩ := hhi
          have hd : pu + pv - pz ∈ C.repr ⊤ V.den := view_eq_iff.mp he
          have hveq : pv = (pz - pu) + (pu + pv - pz) := by abel
          exact ⟨pv, hveq ▸ (C.repr ⊤ (highN i).zone).add_mem
            ((C.repr ⊤ (highN i).zone).sub_mem hpz hpu) ((highN i).lo ⊤ hd), rfl⟩
        exact sub_mem_sup.mpr ⟨u, hu, v, Sub.mem_inf.mpr ⟨hv, hv_hi⟩, rfl⟩
      · exact sup_le (le_inf le_sup_left (hpre_le_high i)) (inf_le_inf_right _ le_sup_right)
    rw [hmod, sup_eq_left]
    change (X.cut _ ⊓ Y.cut _) ⊓ (flagAfter X _ ⊔ flagAfter Y _) ≤ spanAt (hval i)
    rw [corner_sub (flagAfter_le_cut X _) (flagAfter_le_cut Y _)]
    obtain ⟨a, ha, ea⟩ := flagAfter_is_cut X (ieval ordX i)
    obtain ⟨b, hb, eb⟩ := flagAfter_is_cut Y (ieval ordY i)
    rw [ea, eb]
    exact sup_le (hlt_le_pre i (add_lt_add_of_lt_of_le ha le_rfl))
      (hlt_le_pre i (add_lt_add_of_le_of_lt le_rfl hb))
  have hspanAt_leg : LegalFam (fun m : HFin (n + 1) => (spanAt (hval m)).zone) := by
    intro Q u
    have hpi : C.zoneSpace.plot (I := Q) (fun q => Law.code
        (C.piZone smN (A := fun _ : HFin n => V.wire)
          (fun i => (if hval i < hval (ieval u q) then loN i else (⊥ : V.Sub)).zone))) := by
      apply EngineHxLaws.legalPiZoneU (indexPlot_const Q (HFin n)) (fun _ => smN)
      · intro P _ _ _; exact κ.allWire.legal_all V.wire P
      · intro P v k hk
        by_cases hne : Nonempty P
        · obtain ⟨p0⟩ := hne
          obtain ⟨ka, hka⟩ := hk.2 p0 (fun _ => rfl)
          have hkeq : ∀ p : P, k p = ieval ka p := fun p => payload_inj (hka p)
          have hloP : C.zoneSpace.plot (I := P) (fun p => Law.code (loN (k p)).zone) := by
            have : (fun p : P => Law.code (loN (k p)).zone) = fun p => Law.code (loN (ieval ka p)).zone :=
              funext fun p => by rw [hkeq p]
            rw [this]; exact hloN_leg P ka
          have ha : IsInternal (A := P.obj) (B := fixed ℝ) (fun p => hnatToReal (hval (ieval u (ieval v p)))) := by
            obtain ⟨w, hw⟩ := internalComp ⟨u, rfl⟩ ⟨v, rfl⟩
            have h0 := hval_real_internal P w
            convert h0 using 1; funext p; rw [congrFun hw p]
          have hb : IsInternal (A := P.obj) (B := fixed ℝ) (fun p => hnatToReal (hval (k p))) := by
            have h0 := hval_real_internal P ka
            convert h0 using 1; funext p; rw [hkeq p]
          have hp := patch_le ha hb ((C.zoneAll _).legal_all (⊥ : V.Sub).zone P) hloP
          change C.zoneSpace.plot (I := P) _
          convert hp using 1; funext p; dsimp only
          by_cases hlt : hval (k p) < hval (ieval u (ieval v p))
          · have hnot : ¬ (hnatToReal (hval (ieval u (ieval v p))) ≤ hnatToReal (hval (k p))) := by
              intro hle
              obtain ⟨j2', fa, fb, ha2, hb2⟩ := hy_pair_germ (hval (k p)) (hval (ieval u (ieval v p)))
              rw [← ha2, ← hb2] at hlt hle
              have h1' := (hyPred₂_iff (· < ·)).mp hlt
              simp only [hnatToReal, hyMap_germ] at hle
              have h2' := (hyPred₂_iff (· ≤ ·)).mp hle
              have hbot : ∀ᶠ m in base j2', False := (h1'.and h2').mono fun m ⟨a, b⟩ => by
                have : fb m ≤ fa m := by exact_mod_cast b
                omega
              exact (Eventually.exists hbot).choose_spec
            rw [ite_eq_left hlt, ite_eq_right hnot]
          · have hle : hnatToReal (hval (ieval u (ieval v p))) ≤ hnatToReal (hval (k p)) := by
              have hmle : hval (ieval u (ieval v p)) ≤ hval (k p) := le_of_not_gt hlt
              obtain ⟨j2', fa, fb, ha2, hb2⟩ := hy_pair_germ (hval (ieval u (ieval v p))) (hval (k p))
              rw [← ha2, ← hb2] at hmle ⊢
              simp only [hnatToReal, hyMap_germ]
              exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp hmle).mono fun m hm => by exact_mod_cast hm)
            rw [ite_eq_right hlt, ite_eq_left hle]
        · exact C.zoneSpace.empty hne _
    have hprod := C.legal_prodZone (fun _ => Knobs.pi (fun _ : HFin n => V.wire)) (fun _ => V.wire)
      _ (fun _ => V.num)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hpi ((C.zoneAll _).legal_all _ Q)
    have hinfProd := C.legal_prodZone
      (fun _ => Knobs.prod (Knobs.pi (fun _ : HFin n => V.wire)) V.wire)
      (fun _ => Knobs.prod (Knobs.pi (fun _ : HFin n => V.wire)) V.wire)
      (fun _ => (codiagHom smN V).graph.zone) _
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q)
      ((C.zoneAll _).legal_all _ Q) hprod
    have hcut := C.legal_cutZone _ _ _ (fun _ => Knobs.sub (Knobs.prod (Knobs.pi (fun _ : HFin n => V.wire)) V.wire))
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hinfProd ((κ.allArr _ _).legal_all _ Q)
    have hleft := C.legal_imageZone _ _ _ (fun _ => Knobs.fst _ _)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hcut ((κ.allArr _ _).legal_all _ Q)
    have him := C.legal_imageZone _ _ _ (fun _ => Knobs.snd (Knobs.pi (fun _ : HFin n => V.wire)) V.wire)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hleft ((κ.allArr _ _).legal_all _ Q)
    convert him using 1; funext q; exact congrArg Law.code (Hom.image_zone (codiagHom smN V) _)
  have hn1 : n + 1 = germ j (fun k => max (ss k ×ˢ rs k).card 1 + 1) := by
    rw [hn_eq, show (1 : Hy ℕ) = germ j (fun _ => 1) from (germ_const _ _).symm]
    change hyMap₂ (fun a b : ℕ => a + b) _ _ = _
    exact hyMap₂_germ (fun a b : ℕ => a + b) _ _ _
  let castArr : Arr (HFin n) (HFin (n + 1)) :=
    pack (arrTok (fin_token hn_eq) (fin_token hn1))
      (fun k (i : Fin (max (ss k ×ˢ rs k).card 1)) => i.castSucc)
  let succArr : Arr (HFin n) (HFin (n + 1)) :=
    pack (arrTok (fin_token hn_eq) (fin_token hn1))
      (fun k (i : Fin (max (ss k ×ˢ rs k).card 1)) => i.succ)
  have hcast_pay : payload castArr =
      pay j (fun k (i : Fin (max (ss k ×ˢ rs k).card 1)) => i.castSucc) := payPack _ _
  have hsucc_pay : payload succArr =
      pay j (fun k (i : Fin (max (ss k ×ˢ rs k).card 1)) => i.succ) := payPack _ _
  have hcast_val (i : HFin n) : hval (ieval castArr i) = hval i := by
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (fin_token hn_eq))
    have he := evalPay (atStage (fin_token hn1) q) (payAt hcast_pay q) his.symm
    rw [valPay (reindexNat hn1 q) he, valPay (reindexNat hn_eq q) his.symm]; rfl
  have hsucc_val (i : HFin n) : hval (ieval succArr i) = hval i + 1 := by
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans (fin_token hn_eq))
    have he := evalPay (atStage (fin_token hn1) q) (payAt hsucc_pay q) his.symm
    rw [valPay (reindexNat hn1 q) he, valPay (reindexNat hn_eq q) his.symm,
      show (1 : Hy ℕ) = germ q.stage (fun _ => 1) from (germ_const _ _).symm]
    change _ = hyMap₂ (fun a b : ℕ => a + b) _ _
    rw [hyMap₂_germ (fun a b : ℕ => a + b)]
    rfl
  have smN1 : G.Small (HFin (n + 1)) := by
    refine ⟨(finite_fin _).out, ?_⟩
    change G.Mod (hnatToReal (hcard (HFin (n + 1))))
    have h1 : hnatToReal (1 : Hy ℕ) = 1 := by
      rw [show (1 : Hy ℕ) = germ Stage.first (fun _ => 1) from (germ_const _ _).symm, hnatToReal, hyMap_germ]
      exact germ_const Stage.first (1 : ℝ)
    rw [card_fin, real_add_nat, h1]
    exact mod_add mn (mod_one G)
  let F : Frame V := {
    index := HFin n
    small := smN
    pre := fun i => spanAt (hval i)
    post := fun i => spanAt (hval i + 1)
    low := loN
    high := highN
    legal_pre := fun Q u => by
      obtain ⟨v, hv⟩ := legalMap_of_internal ⟨castArr, rfl⟩ Q u
      have hp := hspanAt_leg Q v
      convert hp using 1; funext q
      exact congrArg (fun z => Law.code (spanAt z).zone) (by rw [← congrFun hv q, hcast_val])
    legal_post := fun Q u => by
      obtain ⟨v, hv⟩ := legalMap_of_internal ⟨succArr, rfl⟩ Q u
      have hp := hspanAt_leg Q v
      convert hp using 1; funext q
      exact congrArg (fun z => Law.code (spanAt z).zone) (by rw [← congrFun hv q, hsucc_val])
    legal_low := hloN_leg
    legal_high := fun Q u => by
      have hX : C.zoneSpace.plot (I := Q) (fun q => Law.code (flagAfter X (ieval ordX (ieval u q))).zone) := by
        obtain ⟨a, ha⟩ := internalComp (grainAbove_internal X.support.choose)
          (internalComp ⟨ordX, rfl⟩ ⟨u, rfl⟩)
        have hp := ErXtrClean.legal_iff.mp X.legal Q a
        convert hp using 1; funext q
        exact congrArg (fun z => Law.code (X.cut z).zone) (congrFun ha q)
      have hY : C.zoneSpace.plot (I := Q) (fun q => Law.code (flagAfter Y (ieval ordY (ieval u q))).zone) := by
        obtain ⟨a, ha⟩ := internalComp (grainAbove_internal Y.support.choose)
          (internalComp ⟨ordY, rfl⟩ ⟨u, rfl⟩)
        have hp := ErXtrClean.legal_iff.mp Y.legal Q a
        convert hp using 1; funext q
        exact congrArg (fun z => Law.code (Y.cut z).zone) (congrFun ha q)
      have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hX hY
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
        ((κ.allArr _ _).legal_all _ Q)
    join := hspan_step
    meet := hmeet
    telescope := fun h lh => by
      obtain ⟨u, hu⟩ := lh (small_testable smN1) hspanAt_leg
      have ht := hsum_hFin_step' mn (f := fun m : HFin (n + 1) => h (spanAt (hval m))) ⟨u, hu⟩
      simp only [hFinSucc_val, hFinCast_val, hFinLast_val, hFinZero_val, hspan_n, hspan_zero] at ht
      exact ht
  }
  let xC : F.Code X := {
    val := fun i => ieval ordX i
    mod := fun i => s.mod (hmem_s i)
    internal := ⟨ordX, rfl⟩
    low := fun _ => inf_le_left
    high := fun h => (le_flagAfter h).trans le_sup_left
  }
  let yC : F.Code Y := {
    val := fun i => ieval ordY i
    mod := fun i => r.mod (hmem_r i)
    internal := ⟨ordY, rfl⟩
    low := fun _ => inf_le_right
    high := fun h => (le_flagAfter h).trans le_sup_right
  }
  refine ⟨F, xC, yC, fun i => ?_⟩
  change spanAt (hval i + 1) ≤ (flagAdd X Y).cut ((ieval ordX i : Hy ℝ) + ieval ordY i)
  rw [← hspan_step i]
  refine sup_le ((hspan_le _ _).mpr fun k hk => ?_) (le_cut_flagCombine le_rfl)
  apply le_cut_flagCombine
  exact hord_sum_mono k i hk

theorem flagOrderedFrame (X : Flag V) : ∃ (F : Frame V) (x : F.Code X), x.Ordered := by
  have hcut : ∀ t, (flagAdd X (flagZero V)).cut t = X.cut t :=
    fun t => congrArg (fun Z => Z.cut t) (flagAdd_zero_right X)
  obtain ⟨F, x, y, ho⟩ := flagFrame X (flagZero V)
  let z : F.Code X := {
    val := (x.add y).val
    mod := (x.add y).mod
    internal := (x.add y).internal
    low := fun i => by rw [← hcut]; exact (x.add y).low i
    high := fun h => by rw [← hcut]; exact (x.add y).high h
  }
  exact ⟨F, z, fun i => by rw [← hcut]; exact ho i⟩

end Apartment

/-! ## 4. Supermodular Lifts, Pairings, and CAT(0) Flag Metric -/

section Cat0Metric
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {V : C.Obj}

def Supermodular (h : V.Sub → G.R) : Prop :=
  ∀ a b : V.Sub, h a + h b ≤ h (a ⊓ b) + h (a ⊔ b)

private theorem grain_bound_mod (s : W3.Grain G) :
    G.Mod (max |grainLo s| |grainHi s|) := by
  have m1 : G.Mod |grainLo s| := mod_iff.mpr (by simpa only [abs_abs] using mod_iff.mp (s.mod (grainLo_mem s)))
  have m2 : G.Mod |grainHi s| := mod_iff.mpr (by simpa only [abs_abs] using mod_iff.mp (s.mod (grainHi_mem s)))
  rcases le_total |grainLo s| |grainHi s| with h1 | h1
  · rw [max_eq_right h1]; exact m2
  · rw [max_eq_left h1]; exact m1

private theorem grain_supported {X : Flag V} {s : W3.Grain G} (hs : Grained X.cut s)
    (h : V.Sub → G.R) :
    Mesh.Supported (fun t => h (X.cut t) - h (R12EngineLift.Flag.zeroCut V t))
      (max |grainLo s| |grainHi s|) := by
  let b : Hy ℝ := max |grainLo s| |grainHi s|
  refine ⟨grain_bound_mod s, fun t ht => ?_⟩
  dsimp only
  have hbnn : 0 ≤ b := (abs_nonneg _).trans (le_max_left _ _)
  by_cases h1 : t ≤ -b
  · have hlo : t ≤ grainLo s := h1.trans (by
      have hneg : -b ≤ -|grainLo s| := neg_le_neg (le_max_left |grainLo s| |grainHi s|)
      exact hneg.trans (neg_abs_le (grainLo s)))
    rw [hs.full (fun _ hx => hlo.trans (grainLo_le hx)), R12EngineLift.Flag.zeroCut,
      ite_eq_left (h1.trans (neg_nonpos.mpr hbnn)), sub_self]
  · have h2 : b < t := by by_contra hle; exact ht ⟨lt_of_not_ge h1, le_of_not_gt hle⟩
    have hhi : grainHi s < t :=
      ((le_abs_self (grainHi s)).trans (le_max_right |grainLo s| |grainHi s|)).trans_lt h2
    rw [hs.empty (fun _ hx => (le_grainHi hx).trans_lt hhi), R12EngineLift.Flag.zeroCut,
      ite_eq_right (not_le.mpr (hbnn.trans_lt h2)), sub_self]

theorem liftCuts_nonneg (X : Flag V) {h : V.Sub → G.R} (lh : LegalSubVal h)
    (hnn : ∀ a, 0 ≤ h a) (hbot : h ⊥ = 0) (htop : h ⊤ = 0) :
    0 ≤ R12EngineLift.Flag.liftCuts X.cut h := by
  obtain ⟨s, hs⟩ := X.support
  have hsupp := grain_supported hs h
  have hbnn : 0 ≤ max |grainLo s| |grainHi s| := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨u, hu⟩ := mesh_represents_of_legalSubVal (fun Q r => ErXtrClean.legal_iff.mp X.legal Q r)
    lh (grain_bound_mod s) hbnn
  apply mesh_integral_nonneg hsupp hu
  intro t
  unfold R12EngineLift.Flag.zeroCut
  split_ifs
  · rw [htop, sub_zero]; exact hnn _
  · rw [hbot, sub_zero]; exact hnn _

theorem supermodular_defect_of {h : V.Sub → G.R} (sh : Supermodular h) (lh : LegalSubVal h)
    (F : Frame V) (a : V.Sub) : 0 ≤ F.defect h a := by
  unfold Frame.defect
  have tF := small_testable F.small
  have hgap_app : ∃ u, Approx (fun i => Frame.gap h (F.pre i) (F.post i ⊓ a)) u := by
    have lpa : LegalFam (fun i => (F.post i ⊓ a).zone) := fun Q r => by
      have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire)
        (fun q => (F.post (ieval r q)).zone) (fun _ => a.zone)
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (F.legal_post Q r) ((C.zoneAll _).legal_all _ Q)
      have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
        ((κ.allArr _ _).legal_all _ Q)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
        ((κ.allArr _ _).legal_all _ Q)
    have linf : LegalFam (fun i => (F.pre i ⊓ (F.post i ⊓ a)).zone) := fun Q r => by
      have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (F.legal_pre Q r) (lpa Q r)
      have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
        ((κ.allArr _ _).legal_all _ Q)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
        ((κ.allArr _ _).legal_all _ Q)
    have lsup : LegalFam (fun i => (F.pre i ⊔ (F.post i ⊓ a)).zone) := fun Q r => by
      have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (F.legal_pre Q r) (lpa Q r)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
        ((κ.allArr _ _).legal_all _ Q)
    obtain ⟨u1, hu1⟩ := lh tF linf; obtain ⟨u2, hu2⟩ := lh tF lsup
    obtain ⟨u3, hu3⟩ := lh tF F.legal_pre; obtain ⟨u4, hu4⟩ := lh tF lpa
    obtain ⟨w1, hw1⟩ := approx_add hu1 hu2
    obtain ⟨w2, hw2⟩ := approx_sub hw1 hu3
    exact approx_sub hw2 hu4
  have h0 : (0 : G.R) = hsum (I := F.index) (fun _ => 0) := by rw [hsum_const F.small 0, mul_zero]
  rw [h0]
  exact hsum_le F.small (approx_const F.index 0) hgap_app fun i => by
    unfold Frame.gap; linarith [sh (F.pre i) (F.post i ⊓ a)]

theorem supermodular_lift_add {h : V.Sub → G.R} (sh : Supermodular h) (lh : LegalSubVal h)
    (X Y : Flag V) :
    R12EngineLift.Flag.liftCuts X.cut h + R12EngineLift.Flag.liftCuts Y.cut h ≤
      R12EngineLift.Flag.liftCuts (flagAdd X Y).cut h := by
  obtain ⟨F, x, y, o⟩ := flagFrame X Y
  have ldef : LegalSubVal (F.defect h) := by
    intro I tI u hu
    let P := ProdObj I F.index
    have tP : Testable P := testable_prod tI (small_testable F.small)
    have lpre : LegalFam (fun p : P => (F.pre (right p)).zone) := fun Q r => by
      obtain ⟨v, hv⟩ := legalMap_of_internal in_right Q r
      have hp := F.legal_pre Q v
      convert hp using 1; funext q; exact congrArg (fun z => Law.code (F.pre z).zone) (congrFun hv q)
    have lpa : LegalFam (fun p : P => (F.post (right p) ⊓ u (left p)).zone) := fun Q r => by
      obtain ⟨v1, hv1⟩ := legalMap_of_internal in_right Q r
      obtain ⟨v2, hv2⟩ := legalMap_of_internal in_left Q r
      have h1 : C.zoneSpace.plot (I := Q) (fun q => Law.code (F.post (right (ieval r q))).zone) := by
        have hp := F.legal_post Q v1; convert hp using 1; funext q
        exact congrArg (fun z => Law.code (F.post z).zone) (congrFun hv1 q)
      have h2 : C.zoneSpace.plot (I := Q) (fun q => Law.code (u (left (ieval r q))).zone) := by
        have hp := hu Q v2; convert hp using 1; funext q
        exact congrArg (fun z => Law.code (u z).zone) (congrFun hv2 q)
      have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) h1 h2
      have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
        ((κ.allArr _ _).legal_all _ Q)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
        ((κ.allArr _ _).legal_all _ Q)
    have linf : LegalFam (fun p : P => (F.pre (right p) ⊓ (F.post (right p) ⊓ u (left p))).zone) := fun Q r => by
      have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (lpre Q r) (lpa Q r)
      have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
        ((κ.allArr _ _).legal_all _ Q)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
        ((κ.allArr _ _).legal_all _ Q)
    have lsup : LegalFam (fun p : P => (F.pre (right p) ⊔ (F.post (right p) ⊓ u (left p))).zone) := fun Q r => by
      have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
        (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (lpre Q r) (lpa Q r)
      exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
        (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
        ((κ.allArr _ _).legal_all _ Q)
    obtain ⟨u1, hu1⟩ := lh tP linf; obtain ⟨u2, hu2⟩ := lh tP lsup
    obtain ⟨u3, hu3⟩ := lh tP lpre; obtain ⟨u4, hu4⟩ := lh tP lpa
    obtain ⟨w1, hw1⟩ := approx_add hu1 hu2
    obtain ⟨w2, hw2⟩ := approx_sub hw1 hu3
    obtain ⟨w3, hw3⟩ := approx_sub hw2 hu4
    obtain ⟨j0, α, β, hI, hF⟩ := obj_pair_tok I F.index
    let proj1 : Arr P I := pack (arrTok (prodTok hI hF) hI) (fun _ x => x.1)
    let proj2 : Arr P F.index := pack (arrTok (prodTok hI hF) hF) (fun _ x => x.2)
    have hproj1_pay : payload proj1 = pay j0 (fun _ (x : α _ × β _) => x.1) := payPack _ _
    have hproj2_pay : payload proj2 = pay j0 (fun _ (x : α _ × β _) => x.2) := payPack _ _
    obtain ⟨w3', hw3'⟩ := internalComp (f := fun p : P => zip (ieval proj1 p) (ieval proj2 p))
      ⟨w3, rfl⟩ (in_zip ⟨proj1, rfl⟩ ⟨proj2, rfl⟩)
    obtain ⟨r, gs, hgs⟩ := exists_pay ((tok_payload w3').trans (arrTok (prodTok hI hF) (fixedTok ℝ j0)))
    let hIr := atStage hI r; let hFr := atStage hF r
    let sumArr : Arr I (fixed ℝ) := pack (arrTok hIr (fixedTok ℝ r.stage))
      (fun k (a : α (r k)) => ∑' b : β (r k), gs k (a, b))
    have hsumArr_pay : payload sumArr = pay r.stage (fun k (a : α (r k)) => ∑' b : β (r k), gs k (a, b)) :=
      payPack _ _
    refine ⟨sumArr, fun i => ?_⟩
    obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hIr)
    have hfe := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hsumArr_pay q) his.symm)
    let fib : Arr F.index (fixed ℝ) := pack (arrTok (atStage hFr q) (fixedTok ℝ q.stage))
      (fun k (b : β (r (q k))) => gs (q k) (is k, b))
    have hfib_pay : payload fib = pay q.stage (fun k (b : β (r (q k))) => gs (q k) (is k, b)) := payPack _ _
    have hfib : Approx (fun j : F.index => Frame.gap h (F.pre j) (F.post j ⊓ u i)) fib := fun j => by
      obtain ⟨q', js, hjs⟩ := exists_pay ((tok_payload j).trans (atStage hFr q))
      have he1 := fixedPay (evalPay (fixedTok ℝ q'.stage) (payAt hfib_pay q') hjs.symm)
      let p_elt : P := pack (prodTok (atStage (atStage hIr q) q') (atStage (atStage hFr q) q'))
        (fun k => (is (q' k), js k))
      have hp_pay : payload p_elt = pay q'.stage (fun k => (is (q' k), js k)) := payPack _ _
      have hp1 : ieval proj1 p_elt = i := payload_inj <|
        (evalPay (atStage (atStage hIr q) q') (payAt (payAt (payAt hproj1_pay r) q) q') hp_pay).trans
          (payAt his.symm q').symm
      have hp2 : ieval proj2 p_elt = j := payload_inj <|
        (evalPay (atStage (atStage hFr q) q') (payAt (payAt (payAt hproj2_pay r) q) q') hp_pay).trans hjs
      have he2 : (ieval w3 (zip i j) : Hy ℝ) = germ q'.stage (fun k => gs (q (q' k)) (is (q' k), js k)) := by
        rw [← hp1, ← hp2, congrFun hw3' p_elt]
        exact fixedPay (evalPay (fixedTok ℝ q'.stage) (payAt (payAt hgs.symm q) q') hp_pay)
      have h3 := hw3 (zip i j); simp only [left_zip, right_zip] at h3
      rw [he1, ← he2]; exact h3
    have hsum_eq : sumInternal fib = ieval sumArr i := by rw [sumAt (atStage hFr q) hfib_pay, hfe]
    have hdef_eq : F.defect h (u i) = res G (sumInternal fib) := Approx.hsum_eq F.small hfib
    dsimp only; rw [hdef_eq, hsum_eq]
    exact res_approx (by rw [← hsum_eq]; exact Approx.sum_mod F.small hfib)
  have pX : 0 ≤ R12EngineLift.Flag.liftCuts X.cut (F.defect h) :=
    liftCuts_nonneg X ldef (fun a => supermodular_defect_of sh lh F a) (F.defect_bot h) (F.defect_top h)
  have pY : 0 ≤ R12EngineLift.Flag.liftCuts Y.cut (F.defect h) :=
    liftCuts_nonneg Y ldef (fun a => supermodular_defect_of sh lh F a) (F.defect_bot h) (F.defect_top h)
  rw [x.lift_add y o h lh]
  linarith

/-- Moment `a ↦ Flag.liftCuts Z.cut (fun b => (a ⊓ b).dim)` is supermodular and `LegalSubVal`. -/
theorem dim_sort_sub (a b c d : V.Sub) :
    (a ⊓ b).dim + (c ⊓ d).dim ≤ ((a ⊓ c) ⊓ (b ⊓ d)).dim + ((a ⊔ c) ⊓ (b ⊔ d)).dim := by
  have h1 := sub_dim_inf_add_sup (a ⊓ b) (c ⊓ d)
  have h2 : (a ⊓ b) ⊓ (c ⊓ d) = (a ⊓ c) ⊓ (b ⊓ d) := by ac_rfl
  have h3 : (a ⊓ b) ⊔ (c ⊓ d) ≤ (a ⊔ c) ⊓ (b ⊔ d) :=
    sup_le (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left))
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right))
  rw [← h2]; linarith [sub_dim_mono h3]

set_option maxHeartbeats 800000 in
theorem moment_legalSubVal (Z : Flag V) :
    LegalSubVal (V := V) (fun a => R12EngineLift.Flag.liftCuts Z.cut (fun b => (a ⊓ b).dim)) := by
  intro I tI u hu
  obtain ⟨s, hs⟩ := Z.support
  let b : Hy ℝ := max |grainLo s| |grainHi s|
  have mb : G.Mod b := grain_bound_mod s
  have hbnn : 0 ≤ b := (abs_nonneg _).trans (le_max_left _ _)
  let atick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (-b / Mesh.mesh)
  let btick : Hy ℤ := hyMap (fun r : ℝ => ⌊r⌋) (b / Mesh.mesh)
  let T : Obj.{0} := ZSeg atick btick
  have tT : Testable T := testable_zseg_ticks mb hbnn
  let P := ProdObj I T
  have tP : Testable P := testable_prod tI tT
  have hle_ab : atick ≤ btick := by
    obtain ⟨j, fb, fe, hb_eq, he_eq⟩ := hy_pair_germ b Mesh.mesh
    have h0 : ∀ᶠ k in base j, 0 ≤ fb k ∧ 0 < fe k := by
      have h1 : ∀ᶠ k in base j, 0 ≤ fb k := by
        rw [← hb_eq, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hbnn
        exact (hyPred₂_iff (· ≤ ·)).mp hbnn
      have h2 : ∀ᶠ k in base j, 0 < fe k := by
        have hmp := mesh_pos
        rw [← he_eq, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hmp
        exact (hyPred₂_iff (· < ·)).mp hmp
      exact h1.and h2
    have ha : atick = germ j (fun k => ⌊-(fb k) / fe k⌋) := by
      simp only [atick, ← hb_eq, ← he_eq]
      change hyMap (fun r : ℝ => ⌊r⌋) (hyMap₂ (fun x y : ℝ => x / y) (hyMap Neg.neg _) _) = _
      rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ]
    have hb : btick = germ j (fun k => ⌊fb k / fe k⌋) := by
      simp only [btick, ← hb_eq, ← he_eq]
      change hyMap (fun r : ℝ => ⌊r⌋) (hyMap₂ (fun x y : ℝ => x / y) _ _) = _
      rw [hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ]
    rw [ha, hb]
    exact (hyPred₂_iff (· ≤ ·)).mpr (h0.mono fun k ⟨h1, h2⟩ =>
      Int.floor_mono (div_le_div_of_nonneg_right (by linarith) h2.le))
  have htick_int : IsInternal (A := T) (B := fixed ℝ) (fun i : T => Mesh.tick (ZSeg.val i)) := by
    obtain ⟨j1, fa, fb, ha, hb⟩ := hy_pair_germ atick btick
    obtain ⟨r, es, hes⟩ := exists_pay ((tok_payload (I := fixed ℝ) Mesh.mesh).trans (fixedTok ℝ j1))
    have hfa : atick = germ r.stage (fun k => fa (r k)) := reindexGerm ha.symm r
    have hfb : btick = germ r.stage (fun k => fb (r k)) := reindexGerm hb.symm r
    have hfe : Mesh.mesh = germ r.stage es := fixedPay (x := (Mesh.mesh : fixed ℝ)) hes.symm
    have hlen : zsegLen atick btick = germ r.stage (fun k => (fb (r k) - fa (r k) + 1).toNat) := by
      rw [hfa, hfb, zsegLen, hyMap₂_germ]
    let f_arr : Arr T (fixed ℝ) := pack (arrTok (fin_token hlen) (fixedTok ℝ r.stage))
      (fun k (x : Fin ((fb (r k) - fa (r k) + 1).toNat)) => ((fa (r k) + (x.val : ℤ) : ℤ) : ℝ) * es k)
    have hf_pay : payload f_arr = pay r.stage
        (fun k (x : Fin ((fb (r k) - fa (r k) + 1).toNat)) => ((fa (r k) + (x.val : ℤ) : ℤ) : ℝ) * es k) :=
      payPack _ _
    refine ⟨f_arr, funext fun i => ?_⟩
    obtain ⟨q, xs, hxs⟩ := exists_pay ((tok_payload i).trans (fin_token hlen))
    have hval' := valPay (reindexNat hlen q) hxs.symm
    have hev := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hf_pay q) hxs.symm)
    rw [hev, Mesh.tick, ZSeg.val, hval', hnatToInt, hyMap_germ, reindexGerm hfa q, reindexGerm hfe q]
    change hyMap₂ (fun x y : ℝ => x * y) (hyMap (fun z : ℤ => (z : ℝ))
      (hyMap₂ (fun x y : ℤ => x + y) _ _)) _ = _
    rw [hyMap₂_germ (fun x y : ℤ => x + y), hyMap_germ, hyMap₂_germ (fun x y : ℝ => x * y)]
  have hlu : LegalFam (fun p : P => (u (left p)).zone) := fun Q r => by
    obtain ⟨v, hv⟩ := legalMap_of_internal in_left Q r
    have hp := hu Q v; convert hp using 1; funext q
    exact congrArg (fun z => Law.code (u z).zone) (congrFun hv q)
  have hlZ : LegalFam (fun p : P => (Z.cut (Mesh.tick (ZSeg.val (right p)))).zone) := fun Q r => by
    obtain ⟨v, hv⟩ := internalComp htick_int (internalComp in_right ⟨r, rfl⟩)
    have hp := ErXtrClean.legal_iff.mp Z.legal Q v
    convert hp using 1; funext q
    exact congrArg (fun z => Law.code (Z.cut z).zone) (congrFun hv q)
  have hl0 : LegalFam (fun p : P => (R12EngineLift.Flag.zeroCut V (Mesh.tick (ZSeg.val (right p)))).zone) := fun Q r => by
    obtain ⟨v, hv⟩ := internalComp htick_int (internalComp in_right ⟨r, rfl⟩)
    have hp := ErXtrClean.legal_iff.mp (flagZero V).legal Q v
    convert hp using 1; funext q
    exact congrArg (fun z => Law.code (R12EngineLift.Flag.zeroCut V z).zone) (congrFun hv q)
  have hmk_inf {f : P → V.Sub} (hf : LegalFam (fun p : P => (f p).zone)) :
      LegalFam (fun p : P => (u (left p) ⊓ f p).zone) := fun Q r => by
    have hp := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ _
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) (hlu Q r) (hf Q r)
    have hc := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hp
      ((κ.allArr _ _).legal_all _ Q)
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hc
      ((κ.allArr _ _).legal_all _ Q)
  obtain ⟨a1, ha1⟩ := legalSubVal_dim tP (hmk_inf hlZ)
  obtain ⟨a2, ha2⟩ := legalSubVal_dim tP (hmk_inf hl0)
  obtain ⟨w, hw⟩ := approx_sub ha1 ha2
  -- Put `I`, `atick`, `btick`, `Mesh.mesh`, `b` at a single stage `j`!
  obtain ⟨j0, α, hI⟩ := obj_single_tok I
  obtain ⟨j1, fa0, fb0, ha0, hb0⟩ := hy_pair_germ atick btick
  obtain ⟨j2, es0, bs0, he0, hbb0⟩ := hy_pair_germ Mesh.mesh b
  let j01 := j0.joint j1
  let j012 := j01.joint j2
  let rI := (Reidx.grow (Stage.le_joint_left j0 j1)).comp (Reidx.grow (Stage.le_joint_left j01 j2))
  let rAB := (Reidx.grow (Stage.le_joint_right j0 j1)).comp (Reidx.grow (Stage.le_joint_left j01 j2))
  let rEB := Reidx.grow (Stage.le_joint_right j01 j2)
  have hI0 := atStage hI rI
  have hfa0 : atick = germ j012 (fun k => fa0 (rAB k)) := reindexGerm ha0.symm rAB
  have hfb0 : btick = germ j012 (fun k => fb0 (rAB k)) := reindexGerm hb0.symm rAB
  have hfe0 : Mesh.mesh = germ j012 (fun k => es0 (rEB k)) := reindexGerm he0.symm rEB
  have hbb_0 : b = germ j012 (fun k => bs0 (rEB k)) := reindexGerm hbb0.symm rEB
  have hle0 : ∀ᶠ k in base j012, fa0 (rAB k) ≤ fb0 (rAB k) := by
    rw [hfa0, hfb0] at hle_ab; exact (hyPred₂_iff (· ≤ ·)).mp hle_ab
  have hlen0 : zsegLen atick btick = germ j012 (fun k => max (fb0 (rAB k) - fa0 (rAB k) + 1).toNat 1) := by
    rw [hfa0, hfb0, zsegLen, hyMap₂_germ]
    exact germ_eq.mpr (hle0.mono fun k hk =>
      (Nat.max_eq_left (by omega : 1 ≤ (fb0 (rAB k) - fa0 (rAB k) + 1).toNat)).symm)
  let hT0 := fin_token hlen0
  let proj1 : Arr P I := pack (arrTok (prodTok hI0 hT0) hI0) (fun _ x => x.1)
  let proj2 : Arr P T := pack (arrTok (prodTok hI0 hT0) hT0) (fun _ x => x.2)
  have hproj1_pay : payload proj1 = pay j012 (fun _ (x : α (rI _) × Fin _) => x.1) := payPack _ _
  have hproj2_pay : payload proj2 = pay j012 (fun _ (x : α (rI _) × Fin _) => x.2) := payPack _ _
  obtain ⟨w', hw'⟩ := internalComp (f := fun p : P => zip (ieval proj1 p) (ieval proj2 p))
    ⟨w, rfl⟩ (in_zip ⟨proj1, rfl⟩ ⟨proj2, rfl⟩)
  obtain ⟨r, ws, hws⟩ := exists_pay ((tok_payload w').trans (arrTok (prodTok hI0 hT0) (fixedTok ℝ j012)))
  let j := r.stage
  let hIr := atStage hI0 r
  let hTr := atStage hT0 r
  let faj := fun k => fa0 (rAB (r k))
  let fbj := fun k => fb0 (rAB (r k))
  let esj := fun k => es0 (rEB (r k))
  let bsj := fun k => bs0 (rEB (r k))
  have hfa_j : atick = germ j faj := reindexGerm hfa0 r
  have hfb_j : btick = germ j fbj := reindexGerm hfb0 r
  have hfe_j : Mesh.mesh = germ j esj := reindexGerm hfe0 r
  have hbb_j : b = germ j bsj := reindexGerm hbb_0 r
  have hlenj : zsegLen atick btick = germ j (fun k => max (fbj k - faj k + 1).toNat 1) := reindexNat hlen0 r
  let liftVal : ∀ k, α (rI (r k)) → ℝ → ℝ := fun k a t =>
    let idx := ⌊t / esj k + 1 / 2⌋
    if h : faj k ≤ idx ∧ idx ≤ fbj k then
      ws k (a, ⟨(idx - faj k).toNat, Nat.lt_of_lt_of_le
        ((Int.toNat_lt_toNat (by have := h.1; have := h.2; dsimp only [faj, fbj] at *; omega)).mpr
          (by have := h.1; have := h.2; dsimp only [faj, fbj] at *; omega))
        (Nat.le_max_left _ _)⟩)
    else 0
  let outArr : Arr I (fixed ℝ) := pack (arrTok hIr (fixedTok ℝ j))
    (fun k (a : α (rI (r k))) => Mesh.integralAt (esj k) (bsj k) (liftVal k a))
  have hout_pay : payload outArr =
      pay j (fun k (a : α (rI (r k))) => Mesh.integralAt (esj k) (bsj k) (liftVal k a)) := payPack _ _
  refine ⟨outArr, fun i => ?_⟩
  obtain ⟨q, is, his⟩ := exists_pay ((tok_payload i).trans hIr)
  have hev := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hout_pay q) his.symm)
  let fib : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ q.stage) (fixedTok ℝ q.stage))
    (fun k t => liftVal (q k) (is k) t)
  have hfib_pay : payload fib = pay q.stage (fun k t => liftVal (q k) (is k) t) := payPack _ _
  have hsupp : Mesh.Supported (fun t => (u i ⊓ Z.cut t).dim - (u i ⊓ R12EngineLift.Flag.zeroCut V t).dim) b :=
    grain_supported hs (fun x => (u i ⊓ x).dim)
  have hrepr : Mesh.Represents b
      (fun t => (u i ⊓ Z.cut t).dim - (u i ⊓ R12EngineLift.Flag.zeroCut V t).dim) fib := by
    intro idx hlo hhi
    have hi_lo : atick ≤ idx := by
      have hlt : -b / Mesh.mesh < hyMap (fun n : ℤ => (n : ℝ)) idx := by
        rw [div_lt_iff₀ mesh_pos]; exact hlo
      obtain ⟨q', fi, hfi⟩ := exists_pay ((tok_payload (I := fixed ℤ) idx).trans (fixedTok ℤ j))
      have hi_eq : idx = germ q'.stage fi := fixedPay (x := (idx : fixed ℤ)) hfi.symm
      have hb_q' := reindexGerm hbb_j q'
      have he_q' := reindexGerm hfe_j q'
      have hat : atick = germ q'.stage (fun k => ⌊-(bsj (q' k)) / esj (q' k)⌋) := by
        simp only [atick, hb_q', he_q']
        change hyMap (fun r : ℝ => ⌊r⌋) (hyMap₂ (fun x y : ℝ => x / y) (hyMap Neg.neg _) _) = _
        rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ]
      rw [hb_q', he_q', hi_eq] at hlt
      change hyPred₂ (· < ·) (hyMap₂ (fun x y : ℝ => x / y) (hyMap Neg.neg _) _) (hyMap _ _) at hlt
      rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ] at hlt
      have hlt' := (hyPred₂_iff (· < ·)).mp hlt
      rw [hat, hi_eq]
      exact (hyPred₂_iff (· ≤ ·)).mpr (hlt'.mono fun k hk =>
        Int.cast_le.mp ((Int.floor_le _).trans (le_of_lt hk)))
    have hi_hi : idx ≤ btick := by
      have hle' : hyMap (fun n : ℤ => (n : ℝ)) idx ≤ b / Mesh.mesh := by
        rw [le_div_iff₀ mesh_pos]; exact hhi
      obtain ⟨q', fi, hfi⟩ := exists_pay ((tok_payload (I := fixed ℤ) idx).trans (fixedTok ℤ j))
      have hi_eq : idx = germ q'.stage fi := fixedPay (x := (idx : fixed ℤ)) hfi.symm
      have hb_q' := reindexGerm hbb_j q'
      have he_q' := reindexGerm hfe_j q'
      have hbt : btick = germ q'.stage (fun k => ⌊bsj (q' k) / esj (q' k)⌋) := by
        simp only [btick, hb_q', he_q']
        change hyMap (fun r : ℝ => ⌊r⌋) (hyMap₂ (fun x y : ℝ => x / y) _ _) = _
        rw [hyMap₂_germ (fun x y : ℝ => x / y), hyMap_germ]
      rw [hb_q', he_q', hi_eq] at hle'
      change hyPred₂ (· ≤ ·) (hyMap _ _) (hyMap₂ (fun x y : ℝ => x / y) _ _) at hle'
      rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x / y)] at hle'
      have hle'' := (hyPred₂_iff (· ≤ ·)).mp hle'
      rw [hbt, hi_eq]
      exact (hyPred₂_iff (· ≤ ·)).mpr (hle''.mono fun k hk => Int.le_floor.mpr hk)
    obtain ⟨q', fi, hfi⟩ := exists_pay ((tok_payload (I := fixed ℤ) idx).trans (fixedTok ℤ q.stage))
    have hi_eq : idx = germ q'.stage fi := fixedPay (x := (idx : fixed ℤ)) hfi.symm
    have hfa_q' := reindexGerm (reindexGerm hfa_j q) q'
    have hfb_q' := reindexGerm (reindexGerm hfb_j q) q'
    have hfe_q' := reindexGerm (reindexGerm hfe_j q) q'
    have hlo_q' : ∀ᶠ k in base q'.stage, faj (q (q' k)) ≤ fi k := by
      rw [hfa_q', hi_eq] at hi_lo; exact (hyPred₂_iff (· ≤ ·)).mp hi_lo
    have hhi_q' : ∀ᶠ k in base q'.stage, fi k ≤ fbj (q (q' k)) := by
      rw [hfb_q', hi_eq] at hi_hi; exact (hyPred₂_iff (· ≤ ·)).mp hi_hi
    have hpos_q' : ∀ᶠ k in base q'.stage, 0 < esj (q (q' k)) := by
      have hmp := mesh_pos
      rw [hfe_q', show (0 : Hy ℝ) = germ q'.stage (fun _ => 0) from (germ_const _ _).symm] at hmp
      exact (hyPred₂_iff (· < ·)).mp hmp
    have hlen_q' : zsegLen atick btick =
        germ q'.stage (fun k => max (fbj (q (q' k)) - faj (q (q' k)) + 1).toNat 1) :=
      reindexNat (reindexNat hlenj q) q'
    let tIdx : ∀ k, Fin (max (fbj (q (q' k)) - faj (q (q' k)) + 1).toNat 1) := fun k =>
      if h : faj (q (q' k)) ≤ fi k ∧ fi k ≤ fbj (q (q' k)) then
        ⟨(fi k - faj (q (q' k))).toNat, Nat.lt_of_lt_of_le
          ((Int.toNat_lt_toNat (by have := h.1; have := h.2; dsimp only [faj, fbj] at *; omega)).mpr
            (by have := h.1; have := h.2; dsimp only [faj, fbj] at *; omega))
          (Nat.le_max_left _ _)⟩
      else ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)⟩
    let ti : T := pack (fin_token hlen_q') tIdx
    have hti_pay : payload ti = pay q'.stage tIdx := payPack _ _
    have hval_ti : ZSeg.val ti = idx := by
      have hv := valPay hlen_q' hti_pay
      unfold ZSeg.val
      rw [hv, hnatToInt, hyMap_germ, hfa_q', hi_eq]
      change hyMap₂ (fun x y : ℤ => x + y) _ _ = _
      rw [hyMap₂_germ (fun x y : ℤ => x + y)]
      apply germ_eq.mpr
      filter_upwards [hlo_q', hhi_q'] with k h1 h2
      dsimp only [tIdx]; rw [dite_eq_left ⟨h1, h2⟩]; dsimp only; omega
    let p_elt : P := pack (prodTok (atStage (atStage hIr q) q') (atStage (atStage hTr q) q'))
      (fun k => (is (q' k), tIdx k))
    have hp_pay : payload p_elt = pay q'.stage (fun k => (is (q' k), tIdx k)) := payPack _ _
    have hp1 : ieval proj1 p_elt = i := payload_inj <|
      (evalPay (atStage (atStage hIr q) q') (payAt (payAt (payAt hproj1_pay r) q) q') hp_pay).trans
        (payAt his.symm q').symm
    have hp2 : ieval proj2 p_elt = ti := payload_inj <|
      (evalPay (atStage (atStage hTr q) q') (payAt (payAt (payAt hproj2_pay r) q) q') hp_pay).trans hti_pay.symm
    have he2 : (ieval w (zip i ti) : Hy ℝ) = germ q'.stage (fun k => ws (q (q' k)) (is (q' k), tIdx k)) := by
      rw [← hp1, ← hp2, congrFun hw' p_elt]
      exact fixedPay (evalPay (fixedTok ℝ q'.stage) (payAt (payAt hws.symm q) q') hp_pay)
    have htick_eq : Mesh.tick idx = germ q'.stage (fun k => (fi k : ℝ) * esj (q (q' k))) := by
      rw [Mesh.tick, hi_eq, hfe_q']
      change hyMap₂ (fun x y : ℝ => x * y) (hyMap (fun z : ℤ => (z : ℝ)) _) _ = _
      rw [hyMap_germ, hyMap₂_germ (fun x y : ℝ => x * y)]
    obtain ⟨q'', ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick idx)).trans (fixedTok ℝ q'.stage))
    have hts_eq : ∀ᶠ k in base q''.stage, ts k = (fi (q'' k) : ℝ) * esj (q (q' (q'' k))) := by
      have h1 : germ q''.stage ts = germ q''.stage (fun k => (fi (q'' k) : ℝ) * esj (q (q' (q'' k)))) :=
        (fixedPay (x := (Mesh.tick idx : fixed ℝ)) hts.symm).symm.trans (reindexGerm htick_eq q'')
      exact germ_eq.mp h1
    have he1 := fixedPay (evalPay (fixedTok ℝ q''.stage) (payAt (payAt hfib_pay q') q'') hts.symm)
    have heq_ev : (ieval fib (Mesh.tick idx) : Hy ℝ) = ieval w (zip i ti) := by
      rw [he1, reindexGerm he2 q'']
      apply germ_eq.mpr
      filter_upwards [hts_eq, base_reidx_ev q'' hlo_q', base_reidx_ev q'' hhi_q', base_reidx_ev q'' hpos_q'] with k htk h1 h2 hpos
      rw [htk]
      dsimp only [liftVal, tIdx]
      have hdiv : (fi (q'' k) : ℝ) * esj (q (q' (q'' k))) / esj (q (q' (q'' k))) + 1 / 2 =
          (fi (q'' k) : ℝ) + 1 / 2 := by rw [mul_div_cancel_right₀ _ hpos.ne']
      have hfl : ⌊(fi (q'' k) : ℝ) * esj (q (q' (q'' k))) / esj (q (q' (q'' k))) + 1 / 2⌋ = fi (q'' k) := by
        rw [hdiv]; exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      have hcond : faj (q (q' (q'' k))) ≤ ⌊(fi (q'' k) : ℝ) * esj (q (q' (q'' k))) / esj (q (q' (q'' k))) + 1 / 2⌋ ∧
          ⌊(fi (q'' k) : ℝ) * esj (q (q' (q'' k))) / esj (q (q' (q'' k))) + 1 / 2⌋ ≤ fbj (q (q' (q'' k))) := by
        rw [hfl]; exact ⟨h1, h2⟩
      rw [dite_eq_left hcond, dite_eq_left ⟨h1, h2⟩]
      congr 1; exact Prod.ext rfl (Fin.ext (by simp only [hfl]))
    have h3 := hw (zip i ti)
    simp only [left_zip, right_zip, hval_ti] at h3
    rw [heq_ev]; exact h3
  have hls : Mesh.lineSum b fib = ieval outArr i := by
    rw [lineSum_at (reindexGerm hfe_j q) (reindexGerm hbb_j q) hfib_pay, hev]
  dsimp only
  unfold R12EngineLift.Flag.liftCuts
  rw [mesh_integral_eq hsupp hrepr, hls]
  exact res_approx (by rw [← hls]; exact lineSum_mod hsupp hrepr)

private theorem mesh_represents_add {b : Hy ℝ} {f g : Hy ℝ → G.R}
    {u1 u2 : Arr (fixed ℝ) (fixed ℝ)} (rf : Mesh.Represents b f u1) (rg : Mesh.Represents b g u2) :
    ∃ w, Mesh.Represents b (fun t => f t + g t) w := by
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x + y) ⟨u1, rfl⟩ ⟨u2, rfl⟩
  refine ⟨w, fun i h1 h2 => ?_⟩
  change G.Tiny (ieval w (Mesh.tick i) - ((f (Mesh.tick i)).val + (g (Mesh.tick i)).val))
  have hwi : (ieval w (Mesh.tick i) : Hy ℝ) = (ieval u1 (Mesh.tick i) : Hy ℝ) + (ieval u2 (Mesh.tick i) : Hy ℝ) :=
    (congrFun hw (Mesh.tick i)).symm
  rw [hwi, show (ieval u1 (Mesh.tick i) : Hy ℝ) + ieval u2 (Mesh.tick i) -
      ((f (Mesh.tick i)).val + (g (Mesh.tick i)).val) =
    (ieval u1 (Mesh.tick i) - (f (Mesh.tick i)).val) +
    (ieval u2 (Mesh.tick i) - (g (Mesh.tick i)).val) by ring]
  exact tiny_add (rf i h1 h2) (rg i h1 h2)

private theorem mesh_integral_add_le {b : Hy ℝ}
    {f1 f2 g1 g2 : Hy ℝ → G.R} {u1 u2 v1 v2 : Arr (fixed ℝ) (fixed ℝ)}
    (sf1 : Mesh.Supported f1 b) (sf2 : Mesh.Supported f2 b)
    (sg1 : Mesh.Supported g1 b) (sg2 : Mesh.Supported g2 b)
    (rf1 : Mesh.Represents b f1 u1) (rf2 : Mesh.Represents b f2 u2)
    (rg1 : Mesh.Represents b g1 v1) (rg2 : Mesh.Represents b g2 v2)
    (hle : ∀ t, f1 t + f2 t ≤ g1 t + g2 t) :
    Mesh.integral f1 + Mesh.integral f2 ≤ Mesh.integral g1 + Mesh.integral g2 := by
  rw [← mesh_integral_add sf1 sf2 rf1 rf2, ← mesh_integral_add sg1 sg2 rg1 rg2]
  obtain ⟨w1, hw1⟩ := mesh_represents_add rf1 rf2
  obtain ⟨w2, hw2⟩ := mesh_represents_add rg1 rg2
  exact mesh_integral_le
    ⟨sf1.1, fun t ht => by dsimp only; rw [sf1.2 t ht, sf2.2 t ht, add_zero]⟩
    ⟨sg1.1, fun t ht => by dsimp only; rw [sg1.2 t ht, sg2.2 t ht, add_zero]⟩
    hw1 hw2 hle

private theorem sub_add_sub_le
    {x1 x2 y1 y2 d1 d2 e1 e2 : G.R} (h1 : x1 + x2 ≤ y1 + y2) (h2 : e1 + e2 = d1 + d2) :
    (x1 - d1) + (x2 - d2) ≤ (y1 - e1) + (y2 - e2) := by
  have heq1 : (x1 - d1) + (x2 - d2) = (x1 + x2) - (d1 + d2) := by abel
  have heq2 : (y1 - e1) + (y2 - e2) = (y1 + y2) - (e1 + e2) := by abel
  rw [heq1, heq2, h2]
  exact sub_le_sub_right h1 _

private theorem liftCuts_add_le {X1 X2 Y1 Y2 : Flag V} {s : W3.Grain G}
    (hx1 : Grained X1.cut s) (hx2 : Grained X2.cut s)
    (hy1 : Grained Y1.cut s) (hy2 : Grained Y2.cut s)
    {h1 h2 k1 k2 : V.Sub → G.R}
    (lh1 : LegalSubVal h1) (lh2 : LegalSubVal h2)
    (lk1 : LegalSubVal k1) (lk2 : LegalSubVal k2)
    (hle : ∀ t, (h1 (X1.cut t) - h1 (R12EngineLift.Flag.zeroCut V t)) +
        (h2 (X2.cut t) - h2 (R12EngineLift.Flag.zeroCut V t)) ≤
        (k1 (Y1.cut t) - k1 (R12EngineLift.Flag.zeroCut V t)) +
        (k2 (Y2.cut t) - k2 (R12EngineLift.Flag.zeroCut V t))) :
    R12EngineLift.Flag.liftCuts X1.cut h1 + R12EngineLift.Flag.liftCuts X2.cut h2 ≤
      R12EngineLift.Flag.liftCuts Y1.cut k1 + R12EngineLift.Flag.liftCuts Y2.cut k2 := by
  have mb : G.Mod (max |grainLo s| |grainHi s|) := grain_bound_mod s
  have hbnn : 0 ≤ max |grainLo s| |grainHi s| := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨u1, hu1⟩ := mesh_represents_of_legalSubVal
    (fun Q r => ErXtrClean.legal_iff.mp X1.legal Q r) lh1 mb hbnn
  obtain ⟨u2, hu2⟩ := mesh_represents_of_legalSubVal
    (fun Q r => ErXtrClean.legal_iff.mp X2.legal Q r) lh2 mb hbnn
  obtain ⟨v1, hv1⟩ := mesh_represents_of_legalSubVal
    (fun Q r => ErXtrClean.legal_iff.mp Y1.legal Q r) lk1 mb hbnn
  obtain ⟨v2, hv2⟩ := mesh_represents_of_legalSubVal
    (fun Q r => ErXtrClean.legal_iff.mp Y2.legal Q r) lk2 mb hbnn
  exact mesh_integral_add_le
    (grain_supported hx1 h1) (grain_supported hx2 h2)
    (grain_supported hy1 k1) (grain_supported hy2 k2)
    hu1 hu2 hv1 hv2 hle

theorem moment_supermodular (Z : Flag V) :
    Supermodular (fun a => R12EngineLift.Flag.liftCuts Z.cut (fun b => (a ⊓ b).dim)) := by
  intro a c
  obtain ⟨s, hs⟩ := Z.support
  exact liftCuts_add_le hs hs hs hs
    (legalSubVal_inf_dim a) (legalSubVal_inf_dim c)
    (legalSubVal_inf_dim (a ⊓ c)) (legalSubVal_inf_dim (a ⊔ c)) fun t => by
      have h1 := dim_sort_sub a (Z.cut t) c (Z.cut t)
      rw [inf_idem, sup_idem] at h1
      by_cases ht : t ≤ 0
      · have hz : R12EngineLift.Flag.zeroCut V t = ⊤ := ite_eq_left ht
        rw [hz, inf_top_eq, inf_top_eq, inf_top_eq, inf_top_eq]
        exact sub_add_sub_le h1 (sub_dim_inf_add_sup a c)
      · have hz : R12EngineLift.Flag.zeroCut V t = ⊥ := ite_eq_right ht
        rw [hz, inf_bot_eq, inf_bot_eq, inf_bot_eq, inf_bot_eq, sub_bot_dim, sub_zero, sub_zero, sub_zero, sub_zero]
        exact h1

/-- Key superadditivity of `Flag.pairCuts` (`X.pair Z + Y.pair Z ≤ (X + Y).pair Z`). -/
theorem flag_pair_superadd (X Y Z : Flag V) :
    R12EngineLift.Flag.pairCuts X.cut Z.cut + R12EngineLift.Flag.pairCuts Y.cut Z.cut ≤
      R12EngineLift.Flag.pairCuts (flagAdd X Y).cut Z.cut :=
  supermodular_lift_add (moment_supermodular Z) (moment_legalSubVal Z) X Y

theorem flag_pair_comm (X Y : Flag V) :
    R12EngineLift.Flag.pairCuts X.cut Y.cut = R12EngineLift.Flag.pairCuts Y.cut X.cut := by
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  rw [x.pair y, y.pair x]
  congr 1; funext i; ring

theorem flag_pair_superadd_right (X Y Z : Flag V) :
    R12EngineLift.Flag.pairCuts X.cut Y.cut + R12EngineLift.Flag.pairCuts X.cut Z.cut ≤
      R12EngineLift.Flag.pairCuts X.cut (flagAdd Y Z).cut := by
  rw [flag_pair_comm X Y, flag_pair_comm X Z, flag_pair_comm X (flagAdd Y Z)]
  exact flag_pair_superadd Y Z X

private theorem frame_mass_approx (F : Frame V) : ∃ u, Approx F.mass u := by
  obtain ⟨u1, hu1⟩ := legalSubVal_dim (small_testable F.small) F.legal_post
  obtain ⟨u2, hu2⟩ := legalSubVal_dim (small_testable F.small) F.legal_pre
  exact approx_sub hu1 hu2

private theorem code_mul_mass_approx (F : Frame V)
    (a b : F.index → Hy ℝ) (ha : IsInternal (A := F.index) (B := fixed ℝ) a)
    (hb : IsInternal (A := F.index) (B := fixed ℝ) b) (ma : ∀ i, G.Mod (a i)) (mb : ∀ i, G.Mod (b i)) :
    ∃ u, Approx (fun i => res G (a i) * res G (b i) * F.mass i) u := by
  obtain ⟨um, hum⟩ := frame_mass_approx F
  obtain ⟨ua, hua⟩ := ha; obtain ⟨ub, hub⟩ := hb
  obtain ⟨w1, hw1⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => p * q) ⟨ua, rfl⟩ ⟨ub, rfl⟩
  obtain ⟨w2, hw2⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => p * q) ⟨w1, rfl⟩ ⟨um, rfl⟩
  refine ⟨w2, fun i => ?_⟩
  have hm : (ieval w2 i : Hy ℝ) = a i * b i * ieval um i := by
    have h1 : (ieval w2 i : Hy ℝ) = ieval w1 i * ieval um i := (congrFun hw2 i).symm
    have h2 : (ieval w1 i : Hy ℝ) = ieval ua i * ieval ub i := (congrFun hw1 i).symm
    rw [h1, h2, ← congrFun hua i, ← congrFun hub i]
  rw [hm]
  have hmu : G.Mod (ieval um i) := by
    have h1 := mod_add (mod_of_tiny (show G.Tiny (ieval um i - (F.mass i).val) from hum i))
      (mod_mem (F.mass i).property)
    change G.Mod (ieval um i - (F.mass i).val + (F.mass i).val) at h1
    rwa [sub_add_cancel] at h1
  have h1 : G.Tiny (a i * b i - (res G (a i)).val * (res G (b i)).val) := by
    rw [show a i * b i - (res G (a i)).val * (res G (b i)).val =
      (a i - (res G (a i)).val) * b i + (res G (a i)).val * (b i - (res G (b i)).val) by ring]
    exact tiny_add (tiny_mul_mod (res_approx (ma i)) (mb i))
      (by rw [mul_comm]; exact tiny_mul_mod (res_approx (mb i)) (mod_mem (res G (a i)).property))
  change G.Tiny (a i * b i * ieval um i - ((res G (a i)).val * (res G (b i)).val) * (F.mass i).val)
  rw [show a i * b i * ieval um i - ((res G (a i)).val * (res G (b i)).val) * (F.mass i).val =
    (a i * b i - (res G (a i)).val * (res G (b i)).val) * ieval um i +
    ((res G (a i)).val * (res G (b i)).val) * (ieval um i - (F.mass i).val) by ring]
  exact tiny_add (tiny_mul_mod h1 hmu)
    (by rw [mul_comm]; exact tiny_mul_mod (hum i) (mod_mul (mod_mem (res G (a i)).property) (mod_mem (res G (b i)).property)))

private theorem code_sq_diff_mass_approx (F : Frame V)
    (a b : F.index → Hy ℝ) (ha : IsInternal (A := F.index) (B := fixed ℝ) a)
    (hb : IsInternal (A := F.index) (B := fixed ℝ) b) (ma : ∀ i, G.Mod (a i)) (mb : ∀ i, G.Mod (b i)) :
    ∃ u, Approx (fun i => (res G (a i) - res G (b i)) ^ 2 * F.mass i) u := by
  obtain ⟨um, hum⟩ := frame_mass_approx F
  obtain ⟨ua, hua⟩ := ha; obtain ⟨ub, hub⟩ := hb
  obtain ⟨wd, hwd⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => (p - q) ^ 2) ⟨ua, rfl⟩ ⟨ub, rfl⟩
  obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => p * q) ⟨wd, rfl⟩ ⟨um, rfl⟩
  refine ⟨w, fun i => ?_⟩
  have hm : (ieval w i : Hy ℝ) = (a i - b i) ^ 2 * ieval um i := by
    have h1 : (ieval w i : Hy ℝ) = ieval wd i * ieval um i := (congrFun hw i).symm
    have h2 : (ieval wd i : Hy ℝ) = (ieval ua i - ieval ub i) ^ 2 := by
      have h0 := (congrFun hwd i).symm
      obtain ⟨j, fa, fb, hfa, hfb⟩ := hy_pair_germ (ieval ua i) (ieval ub i)
      rw [← hfa, ← hfb] at h0 ⊢
      rw [hyMap₂_germ] at h0
      rw [h0, sq]
      change _ = hyMap₂ (fun p q : ℝ => p * q) (hyMap₂ (fun p q : ℝ => p - q) _ _)
        (hyMap₂ (fun p q : ℝ => p - q) _ _)
      rw [hyMap₂_germ (fun p q : ℝ => p - q), hyMap₂_germ (fun p q : ℝ => p * q)]
      exact germ_eq.mpr (Eventually.of_forall fun k => by ring)
    rw [h1, h2, ← congrFun hua i, ← congrFun hub i]
  rw [hm]
  have hmu : G.Mod (ieval um i) := by
    have h1 := mod_add (mod_of_tiny (show G.Tiny (ieval um i - (F.mass i).val) from hum i))
      (mod_mem (F.mass i).property)
    change G.Mod (ieval um i - (F.mass i).val + (F.mass i).val) at h1
    rwa [sub_add_cancel] at h1
  have hdiff : G.Tiny ((a i - b i) - ((res G (a i)).val - (res G (b i)).val)) := by
    rw [show (a i - b i) - ((res G (a i)).val - (res G (b i)).val) =
      (a i - (res G (a i)).val) + -(b i - (res G (b i)).val) by ring]
    exact tiny_add (res_approx (ma i)) (tiny_neg (res_approx (mb i)))
  have hsq : G.Tiny ((a i - b i) ^ 2 - ((res G (a i)).val - (res G (b i)).val) ^ 2) := by
    rw [show (a i - b i) ^ 2 - ((res G (a i)).val - (res G (b i)).val) ^ 2 =
      ((a i - b i) - ((res G (a i)).val - (res G (b i)).val)) *
      ((a i - b i) + ((res G (a i)).val - (res G (b i)).val)) by ring]
    exact tiny_mul_mod hdiff (mod_add (mod_sub (ma i) (mb i))
      (mod_sub (mod_mem (res G (a i)).property) (mod_mem (res G (b i)).property)))
  change G.Tiny ((a i - b i) ^ 2 * ieval um i - ((res G (a i)).val - (res G (b i)).val) ^ 2 * (F.mass i).val)
  rw [show (a i - b i) ^ 2 * ieval um i - ((res G (a i)).val - (res G (b i)).val) ^ 2 * (F.mass i).val =
    ((a i - b i) ^ 2 - ((res G (a i)).val - (res G (b i)).val) ^ 2) * ieval um i +
    ((res G (a i)).val - (res G (b i)).val) ^ 2 * (ieval um i - (F.mass i).val) by ring]
  exact tiny_add (tiny_mul_mod hsq hmu)
    (by rw [mul_comm]; exact tiny_mul_mod (hum i) (mod_pow (mod_sub (mod_mem (res G (a i)).property) (mod_mem (res G (b i)).property)) 2))

theorem flag_d_sq_code {F : Frame V} {X Y : Flag V} (x : F.Code X) (y : F.Code Y) :
    R12EngineLift.Flag.pairCuts X.cut X.cut + R12EngineLift.Flag.pairCuts Y.cut Y.cut -
      2 * R12EngineLift.Flag.pairCuts X.cut Y.cut =
      hsum (I := F.index) (fun i => (x.res i - y.res i) ^ 2 * F.mass i) := by
  rw [x.pair x, y.pair y, x.pair y]
  have hxx := code_mul_mass_approx F x.val x.val x.internal x.internal x.mod x.mod
  have hyy := code_mul_mass_approx F y.val y.val y.internal y.internal y.mod y.mod
  have hxy := code_mul_mass_approx F x.val y.val x.internal y.internal x.mod y.mod
  have h2xy : 2 * hsum (I := F.index) (fun i => x.res i * y.res i * F.mass i) =
      hsum (I := F.index) (fun i => x.res i * y.res i * F.mass i) +
      hsum (I := F.index) (fun i => x.res i * y.res i * F.mass i) := by ring
  rw [h2xy]
  dsimp only [Frame.Code.res]
  rw [← hsum_add F.small hxx hyy, ← hsum_add F.small hxy hxy]
  obtain ⟨u1, hu1⟩ := hxx; obtain ⟨u2, hu2⟩ := hyy; obtain ⟨u3, hu3⟩ := hxy
  rw [← hsum_sub F.small (approx_add hu1 hu2) (approx_add hu3 hu3)]
  congr 1; funext i; ring

theorem flag_d_sq_nonneg (X Y : Flag V) :
    0 ≤ R12EngineLift.Flag.pairCuts X.cut X.cut + R12EngineLift.Flag.pairCuts Y.cut Y.cut -
      2 * R12EngineLift.Flag.pairCuts X.cut Y.cut := by
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  rw [flag_d_sq_code x y]
  have h0 : (0 : G.R) = hsum (I := F.index) (fun _ => 0) := by rw [hsum_const F.small 0, mul_zero]
  rw [h0]
  exact hsum_le F.small (approx_const F.index 0)
    (code_sq_diff_mass_approx F x.val y.val x.internal y.internal x.mod y.mod)
    fun i => mul_nonneg (sq_nonneg _) (F.mass_nonneg i)

private theorem hsqrt_nonneg (x : Hy ℝ) : 0 ≤ hsqrt x := by
  obtain ⟨j, fx, rfl⟩ := hy_single_germ x
  rw [show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm]
  change germ j (fun _ => 0) ≤ hyMap Real.sqrt (germ j fx)
  rw [hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => Real.sqrt_nonneg (fx k))

private theorem hsqrt_sq {x : Hy ℝ} (hx : 0 ≤ x) : hsqrt x ^ 2 = x := by
  obtain ⟨j, fx, rfl⟩ := hy_single_germ x
  have hnn : ∀ᶠ k in base j, 0 ≤ fx k := by
    rw [show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hx
    exact (hyPred₂_iff (· ≤ ·)).mp hx
  change hyMap Real.sqrt (germ j fx) ^ 2 = germ j fx
  rw [hyMap_germ, sq]
  change hyMap₂ (fun a b : ℝ => a * b) _ _ = _
  rw [hyMap₂_germ (fun a b : ℝ => a * b)]
  exact germ_eq.mpr (hnn.mono fun k hk => Real.mul_self_sqrt hk)

private theorem hsum_mul_left {G : Scale} {I : Obj.{0}} (sm : G.Small I) (c : G.R)
    {f : I → G.R} (hf : ∃ u : Arr I (fixed ℝ), Approx f u) :
    hsum (I := I) (fun i => c * f i) = c * hsum (I := I) f := by
  let _ : HFinite I := ⟨sm.1⟩
  obtain ⟨w, hw⟩ := hf
  obtain ⟨j0, α, hI⟩ := obj_single_tok I
  obtain ⟨r, ws, hws⟩ := exists_pay ((tok_payload w).trans (arrTok hI (fixedTok ℝ j0)))
  obtain ⟨q, cs, hcs⟩ := exists_pay ((tok_payload (I := fixed ℝ) c.val).trans (fixedTok ℝ r.stage))
  let hIq := atStage (atStage hI r) q
  let cw : Arr I (fixed ℝ) := pack (arrTok hIq (fixedTok ℝ q.stage)) (fun k a => cs k * ws (q k) a)
  have hcw_pay : payload cw = pay q.stage (fun k a => cs k * ws (q k) a) := payPack _ _
  have hc_eq : c.val = germ q.stage cs := fixedPay (x := (c.val : fixed ℝ)) hcs.symm
  have hcw_app : Approx (fun i => c * f i) cw := fun i => by
    obtain ⟨p, is, his⟩ := exists_pay ((tok_payload i).trans hIq)
    have he1 := fixedPay (evalPay (fixedTok ℝ p.stage) (payAt hcw_pay p) his.symm)
    have he2 := fixedPay (evalPay (fixedTok ℝ p.stage) (payAt (payAt hws.symm q) p) his.symm)
    have hmul : (ieval cw i : Hy ℝ) = c.val * ieval w i := by
      rw [he1, he2, reindexGerm hc_eq p]
      change _ = hyMap₂ (fun a b : ℝ => a * b) _ _
      exact (hyMap₂_germ (fun a b : ℝ => a * b) _ _ _).symm
    change G.Tiny (ieval cw i - c.val * (f i).val)
    rw [hmul, ← mul_sub, mul_comm]
    exact tiny_mul_mod (hw i) (mod_mem c.property)
  rw [Approx.hsum_eq sm hcw_app, Approx.hsum_eq sm hw]
  have hsum_mul : sumInternal cw = c.val * sumInternal w := by
    rw [sumAt hIq hcw_pay, sumAt hIq (payAt hws.symm q), hc_eq]
    change _ = hyMap₂ (fun a b : ℝ => a * b) _ _
    rw [hyMap₂_germ (fun a b : ℝ => a * b)]
    refine germ_eq.mpr ?_
    filter_upwards [(finiteAt hIq).mp sm.1] with k hfk
    let _ := Fintype.ofFinite (α (r (q k)))
    simp only [tsum_fintype, Finset.mul_sum]
  have hrm : res G (c.val * sumInternal w) = res G c.val * res G (sumInternal w) :=
    res_mul_of_mod (mod_mem c.property) (Approx.sum_mod sm hw)
  rw [hsum_mul, hrm, res_val]

private theorem mod_hsqrt {G : Scale} {x : Hy ℝ} (mx : G.Mod x) : G.Mod (hsqrt x) := by
  have hle : hsqrt x ≤ 1 + |x| := by
    obtain ⟨j1, f1, rfl⟩ := hy_single_germ x
    rw [show (1 : Hy ℝ) = germ j1 (fun _ => 1) from (germ_const _ _).symm]
    change hyMap Real.sqrt (germ j1 f1) ≤ hyMap₂ (fun a b : ℝ => a + b) (germ j1 (fun _ => 1)) |germ j1 f1|
    rw [hyMap_germ, abs_germ, hyMap₂_germ (fun a b : ℝ => a + b)]
    refine (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => ?_)
    rcases le_total (f1 k) 0 with h0 | h0
    · rw [Real.sqrt_eq_zero_of_nonpos h0]; linarith [abs_nonneg (f1 k)]
    · nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (f1 k), le_abs_self (f1 k)]
  have hm1 : G.Mod (1 + |x|) :=
    mod_add (mod_one G) (mod_iff.mpr (by simpa only [abs_abs] using mod_iff.mp mx))
  obtain ⟨m, hm⟩ := mod_iff.mp hm1
  exact mod_iff.mpr ⟨m, by rw [abs_of_nonneg (hsqrt_nonneg x)]; exact hle.trans ((le_abs_self _).trans hm)⟩

/-- Exact squared distance identity `(X.d Y)^2 = X.pair X + Y.pair Y - 2 * X.pair Y`. -/
theorem flag_d_sq_pair (X Y : Flag V) :
    X.d Y ^ 2 = R12EngineLift.Flag.pairCuts X.cut X.cut + R12EngineLift.Flag.pairCuts Y.cut Y.cut -
      2 * R12EngineLift.Flag.pairCuts X.cut Y.cut := by
  let s : G.R := R12EngineLift.Flag.pairCuts X.cut X.cut + R12EngineLift.Flag.pairCuts Y.cut Y.cut -
    2 * R12EngineLift.Flag.pairCuts X.cut Y.cut
  have hnn : (0 : Hy ℝ) ≤ s.val := flag_d_sq_nonneg X Y
  have hms : G.Mod (hsqrt s.val) := mod_hsqrt (mod_mem s.property)
  change (res G (hsqrt s.val)) ^ 2 = s
  rw [sq, ← res_mul_of_mod hms hms, ← sq, hsqrt_sq hnn]
  exact res_val s

theorem flag_d_nonneg (X Y : Flag V) : 0 ≤ X.d Y := by
  let s : G.R := R12EngineLift.Flag.pairCuts X.cut X.cut + R12EngineLift.Flag.pairCuts Y.cut Y.cut -
    2 * R12EngineLift.Flag.pairCuts X.cut Y.cut
  exact res_nonneg_of_mod (mod_hsqrt (mod_mem s.property)) (hsqrt_nonneg s.val)

theorem flag_d_comm (X Y : Flag V) : X.d Y = Y.d X := by
  unfold R12EngineLift.Flag.d R12EngineLift.Flag.distCuts
  rw [flag_pair_comm X Y]
  congr 3; ring

theorem flag_d_scale (X Y : Flag V) (a : Hy ℝ) (ma : G.Mod a) :
    (flagScale X a ma).d (flagScale Y a ma) = max (res G a) 0 * X.d Y := by
  have hnonneg : 0 ≤ max (res G a) 0 * X.d Y := mul_nonneg (le_max_right _ _) (flag_d_nonneg X Y)
  apply (sq_eq_sq₀ (flag_d_nonneg _ _) hnonneg).mp
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  rw [flag_d_sq_pair, flag_d_sq_code (x.scale a ma) (y.scale a ma), mul_pow,
    flag_d_sq_pair, flag_d_sq_code x y]
  have hma0 : G.Mod (max a 0) := by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h]; exact mod_zero G
    · rw [max_eq_left h]; exact ma
  have hres_max : res G (max a 0) = max (res G a) 0 := by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h, res_zero, max_eq_right ((res_mono ma (mod_zero G) h).trans_eq (res_zero G))]
    · rw [max_eq_left h, max_eq_left ((res_zero G).symm.le.trans (res_mono (mod_zero G) ma h))]
  have hfun : (fun i => ((x.scale a ma).res i - (y.scale a ma).res i) ^ 2 * F.mass i) =
      fun i => (max (res G a) 0 ^ 2) * ((x.res i - y.res i) ^ 2 * F.mass i) :=
    funext fun i => by
      have hx' : (x.scale a ma).res i = max (res G a) 0 * x.res i := by
        change res G (max a 0 * x.val i) = _; rw [res_mul_of_mod hma0 (x.mod i), hres_max]; rfl
      have hy' : (y.scale a ma).res i = max (res G a) 0 * y.res i := by
        change res G (max a 0 * y.val i) = _; rw [res_mul_of_mod hma0 (y.mod i), hres_max]; rfl
      rw [hx', hy']; ring
  rw [hfun]
  exact hsum_mul_left F.small (max (res G a) 0 ^ 2)
    (code_sq_diff_mass_approx F x.val y.val x.internal y.internal x.mod y.mod)

theorem flag_d_shift (X Y : Flag V) (a : Hy ℝ) (ma : G.Mod a) :
    (flagShift X a ma).d (flagShift Y a ma) = X.d Y := by
  apply (sq_eq_sq₀ (flag_d_nonneg _ _) (flag_d_nonneg _ _)).mp
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  rw [flag_d_sq_pair, flag_d_sq_code (x.shift a ma) (y.shift a ma),
    flag_d_sq_pair, flag_d_sq_code x y]
  congr 1; funext i
  have h1 : (x.shift a ma).res i = x.res i + res G a := res_add_of_mod (x.mod i) ma
  have h2 : (y.shift a ma).res i = y.res i + res G a := res_add_of_mod (y.mod i) ma
  rw [h1, h2]; ring

theorem flag_pair_scale (X Y : Flag V) (a : Hy ℝ) (ma : G.Mod a) :
    R12EngineLift.Flag.pairCuts (flagScale X a ma).cut Y.cut =
      max (res G a) 0 * R12EngineLift.Flag.pairCuts X.cut Y.cut := by
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  rw [(x.scale a ma).pair y, x.pair y]
  have hma0 : G.Mod (max a 0) := by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h]; exact mod_zero G
    · rw [max_eq_left h]; exact ma
  have hres_max : res G (max a 0) = max (res G a) 0 := by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h, res_zero, max_eq_right ((res_mono ma (mod_zero G) h).trans_eq (res_zero G))]
    · rw [max_eq_left h, max_eq_left ((res_zero G).symm.le.trans (res_mono (mod_zero G) ma h))]
  have hfun : (fun i => (x.scale a ma).res i * y.res i * F.mass i) =
      fun i => max (res G a) 0 * (x.res i * y.res i * F.mass i) := funext fun i => by
    have h1 : (x.scale a ma).res i = max (res G a) 0 * x.res i := by
      change res G (max a 0 * x.val i) = _; rw [res_mul_of_mod hma0 (x.mod i), hres_max]; rfl
    rw [h1]; ring
  rw [hfun]
  exact hsum_mul_left F.small (max (res G a) 0)
    (code_mul_mass_approx F x.val y.val x.internal y.internal x.mod y.mod)

theorem flag_norm_add_sq (A B : Flag V) :
    R12EngineLift.Flag.pairCuts (flagAdd A B).cut (flagAdd A B).cut =
      R12EngineLift.Flag.pairCuts A.cut A.cut + R12EngineLift.Flag.pairCuts B.cut B.cut +
      2 * R12EngineLift.Flag.pairCuts A.cut B.cut := by
  obtain ⟨F, a, b, _⟩ := flagFrame A B
  rw [(a.add b).pair (a.add b), a.pair a, b.pair b, a.pair b]
  have haa := code_mul_mass_approx F a.val a.val a.internal a.internal a.mod a.mod
  have hbb := code_mul_mass_approx F b.val b.val b.internal b.internal b.mod b.mod
  have hab := code_mul_mass_approx F a.val b.val a.internal b.internal a.mod b.mod
  have h2 : 2 * hsum (I := F.index) (fun i => a.res i * b.res i * F.mass i) =
      hsum (I := F.index) (fun i => a.res i * b.res i * F.mass i) +
      hsum (I := F.index) (fun i => a.res i * b.res i * F.mass i) := by ring
  rw [h2]
  dsimp only [Frame.Code.res]
  rw [← hsum_add F.small haa hbb, ← hsum_add F.small hab hab]
  obtain ⟨u1, hu1⟩ := haa; obtain ⟨u2, hu2⟩ := hbb; obtain ⟨u3, hu3⟩ := hab
  rw [← hsum_add F.small (approx_add hu1 hu2) (approx_add hu3 hu3)]
  congr 1; funext i
  have hr : res G ((a.add b).val i) = res G (a.val i) + res G (b.val i) := res_add_of_mod (a.mod i) (b.mod i)
  rw [hr]; ring

theorem flag_d_add_sq (X Y Z W : Flag V) :
    (flagAdd X Z).d (flagAdd Y W) ^ 2 ≤ X.d Y ^ 2 + Z.d W ^ 2 +
      2 * (R12EngineLift.Flag.pairCuts X.cut Z.cut + R12EngineLift.Flag.pairCuts Y.cut W.cut -
           R12EngineLift.Flag.pairCuts X.cut W.cut - R12EngineLift.Flag.pairCuts Y.cut Z.cut) := by
  rw [flag_d_sq_pair, flag_d_sq_pair X Y, flag_d_sq_pair Z W,
    flag_norm_add_sq X Z, flag_norm_add_sq Y W]
  have h1 := flag_pair_superadd X Z (flagAdd Y W)
  have h2 := flag_pair_superadd_right X Y W
  have h3 := flag_pair_superadd_right Z Y W
  have h4 := flag_pair_comm Y Z
  linarith

/-- Cauchy-Schwarz for the quasibilinear difference pairing. -/
theorem flag_pair_diff_cs (X Y Z W : Flag V) :
    R12EngineLift.Flag.pairCuts X.cut Z.cut + R12EngineLift.Flag.pairCuts Y.cut W.cut -
    R12EngineLift.Flag.pairCuts X.cut W.cut - R12EngineLift.Flag.pairCuts Y.cut Z.cut ≤
      X.d Y * Z.d W := by
  rcases (flag_d_nonneg X Y).eq_or_lt with h | h
  · by_contra hlt
    rw [← h, zero_mul] at hlt
    have hD : 0 < R12EngineLift.Flag.pairCuts X.cut Z.cut + R12EngineLift.Flag.pairCuts Y.cut W.cut -
        R12EngineLift.Flag.pairCuts X.cut W.cut - R12EngineLift.Flag.pairCuts Y.cut Z.cut := by linarith
    let s : G.R := (Z.d W ^ 2 + 1) / (2 * (R12EngineLift.Flag.pairCuts X.cut Z.cut +
        R12EngineLift.Flag.pairCuts Y.cut W.cut -
        R12EngineLift.Flag.pairCuts X.cut W.cut - R12EngineLift.Flag.pairCuts Y.cut Z.cut))
    have hs_pos : 0 < s := div_pos (by nlinarith) (by linarith)
    have hms : G.Mod s.val := mod_mem s.property
    have hf := (sq_nonneg ((flagAdd (flagScale X s.val hms) W).d (flagAdd (flagScale Y s.val hms) Z))).trans
      (flag_d_add_sq (flagScale X s.val hms) (flagScale Y s.val hms) W Z)
    rw [flag_d_scale, flag_pair_scale, flag_pair_scale, flag_pair_scale, flag_pair_scale,
      res_val, max_eq_left hs_pos.le, ← h, mul_zero, zero_pow (by decide), zero_add, flag_d_comm W Z] at hf
    have hmul : 2 * s * (R12EngineLift.Flag.pairCuts X.cut Z.cut + R12EngineLift.Flag.pairCuts Y.cut W.cut -
        R12EngineLift.Flag.pairCuts X.cut W.cut - R12EngineLift.Flag.pairCuts Y.cut Z.cut) = Z.d W ^ 2 + 1 := by
      dsimp only [s]; field_simp [hD.ne']
    nlinarith
  rcases (flag_d_nonneg Z W).eq_or_lt with k | k
  · by_contra hlt
    rw [← k, mul_zero] at hlt
    have hD : 0 < R12EngineLift.Flag.pairCuts X.cut Z.cut + R12EngineLift.Flag.pairCuts Y.cut W.cut -
        R12EngineLift.Flag.pairCuts X.cut W.cut - R12EngineLift.Flag.pairCuts Y.cut Z.cut := by linarith
    let s : G.R := (X.d Y ^ 2 + 1) / (2 * (R12EngineLift.Flag.pairCuts X.cut Z.cut +
        R12EngineLift.Flag.pairCuts Y.cut W.cut -
        R12EngineLift.Flag.pairCuts X.cut W.cut - R12EngineLift.Flag.pairCuts Y.cut Z.cut))
    have hs_pos : 0 < s := div_pos (by nlinarith) (by linarith)
    have hms : G.Mod s.val := mod_mem s.property
    have hf := (sq_nonneg ((flagAdd X (flagScale W s.val hms)).d (flagAdd Y (flagScale Z s.val hms)))).trans
      (flag_d_add_sq X Y (flagScale W s.val hms) (flagScale Z s.val hms))
    rw [flag_d_scale, flag_pair_comm X (flagScale W s.val hms), flag_pair_comm Y (flagScale Z s.val hms),
      flag_pair_comm X (flagScale Z s.val hms), flag_pair_comm Y (flagScale W s.val hms),
      flag_pair_scale, flag_pair_scale, flag_pair_scale, flag_pair_scale,
      flag_pair_comm W X, flag_pair_comm Z Y, flag_pair_comm Z X, flag_pair_comm W Y,
      res_val, max_eq_left hs_pos.le, flag_d_comm W Z, ← k, mul_zero, zero_pow (by decide), add_zero] at hf
    have hmul : 2 * s * (R12EngineLift.Flag.pairCuts X.cut Z.cut + R12EngineLift.Flag.pairCuts Y.cut W.cut -
        R12EngineLift.Flag.pairCuts X.cut W.cut - R12EngineLift.Flag.pairCuts Y.cut Z.cut) = X.d Y ^ 2 + 1 := by
      dsimp only [s]; field_simp [hD.ne']
    nlinarith
  have hm1 : G.Mod (Z.d W).val := mod_mem (Z.d W).property
  have hm2 : G.Mod (X.d Y).val := mod_mem (X.d Y).property
  have hf := (sq_nonneg _).trans
    (flag_d_add_sq (flagScale X (Z.d W).val hm1) (flagScale Y (Z.d W).val hm1)
      (flagScale W (X.d Y).val hm2) (flagScale Z (X.d Y).val hm2))
  rw [flag_d_scale, flag_d_scale, flag_d_comm W Z,
    flag_pair_scale, flag_pair_scale, flag_pair_scale, flag_pair_scale,
    flag_pair_comm X (flagScale W _ _), flag_pair_comm Y (flagScale Z _ _),
    flag_pair_comm X (flagScale Z _ _), flag_pair_comm Y (flagScale W _ _),
    flag_pair_scale, flag_pair_scale, flag_pair_scale, flag_pair_scale,
    flag_pair_comm W X, flag_pair_comm Z Y, flag_pair_comm Z X, flag_pair_comm W Y,
    res_val, res_val, max_eq_left h.le, max_eq_left k.le] at hf
  have hpos : 0 < X.d Y * Z.d W := mul_pos h k
  nlinarith

theorem flag_d_quad (X Y Z W : Flag V) :
    X.d W ^ 2 + Y.d Z ^ 2 ≤ X.d Z ^ 2 + Y.d W ^ 2 + 2 * X.d Y * Z.d W := by
  rw [flag_d_sq_pair X W, flag_d_sq_pair Y Z, flag_d_sq_pair X Z, flag_d_sq_pair Y W]
  linarith [flag_pair_diff_cs X Y Z W]

theorem flag_d_triangle (X Y Z : Flag V) : X.d Z ≤ X.d Y + Y.d Z := by
  have hq := flag_d_quad X Y Y Z
  rw [R12EngineLift.Flag.d_self, zero_pow (by decide), add_zero] at hq
  nlinarith [flag_d_nonneg X Z, flag_d_nonneg X Y, flag_d_nonneg Y Z]

theorem flag_d_add (X Y Z W : Flag V) : (flagAdd X Z).d (flagAdd Y W) ≤ X.d Y + Z.d W := by
  have h1 := flag_d_add_sq X Y Z W
  have h2 := flag_pair_diff_cs X Y Z W
  nlinarith [flag_d_nonneg (flagAdd X Z) (flagAdd Y W), flag_d_nonneg X Y, flag_d_nonneg Z W]

theorem flag_d_mid_sq (X Y Z : Flag V) :
    (flagMid X Y).d Z ^ 2 ≤ (X.d Z ^ 2 + Y.d Z ^ 2) / 2 - X.d Y ^ 2 / 4 := by
  have mhalf : G.Mod ((1 : Hy ℝ) / 2) := mod_iff.mpr ⟨0, by rw [pow_zero, abs_of_nonneg (by norm_num)]; norm_num⟩
  have hr_half : res G ((1 : Hy ℝ) / 2) = 1 / 2 := by
    have h2 : (2 : Hy ℝ) ≠ 0 := by norm_num
    have hm2 : G.Mod (2 : Hy ℝ) := mod_two G
    have hmul := res_mul_of_mod hm2 mhalf
    rw [mul_div_cancel₀ 1 h2, res_one] at hmul
    have hr2 : res G (2 : Hy ℝ) = 2 := by
      rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one]
      norm_num
    rw [hr2] at hmul
    linarith
  have hnorm_mid : R12EngineLift.Flag.pairCuts (flagMid X Y).cut (flagMid X Y).cut =
      (R12EngineLift.Flag.pairCuts X.cut X.cut + R12EngineLift.Flag.pairCuts Y.cut Y.cut) / 2 - X.d Y ^ 2 / 4 := by
    unfold flagMid
    rw [flag_pair_scale, flag_pair_comm _ (flagScale _ _ _), flag_pair_scale, hr_half,
      max_eq_left (by norm_num)]
    have hnorm := flag_d_sq_pair X Y
    have hadd_p := flag_norm_add_sq X Y
    linarith
  have hpair_mid : (R12EngineLift.Flag.pairCuts X.cut Z.cut + R12EngineLift.Flag.pairCuts Y.cut Z.cut) / 2 ≤
      R12EngineLift.Flag.pairCuts (flagMid X Y).cut Z.cut := by
    unfold flagMid
    rw [flag_pair_scale, hr_half, max_eq_left (by norm_num)]
    linarith [flag_pair_superadd X Y Z]
  rw [flag_d_sq_pair (flagMid X Y) Z, hnorm_mid, flag_d_sq_pair X Z, flag_d_sq_pair Y Z]
  linarith

theorem flag_d_mid_quad (X Y Z W : Flag V) :
    (flagMid X Z).d (flagMid Y W) ^ 2 ≤ X.quadGap Y Z W / 4 := by
  have h := flag_d_mid_sq Y W (flagMid X Z)
  have k := flag_d_mid_sq X Z W
  have m := flag_d_mid_sq X Z Y
  unfold R12EngineLift.Flag.quadGap
  rw [flag_d_comm (flagMid Y W), flag_d_comm Y (flagMid X Z), flag_d_comm W (flagMid X Z)] at h
  rw [flag_d_comm X W] at k
  rw [flag_d_comm Z Y] at m
  linarith

theorem flag_quadGap_nonneg (X Y Z W : Flag V) : 0 ≤ X.quadGap Y Z W := by
  linarith [flag_d_mid_quad X Y Z W, sq_nonneg ((flagMid X Z).d (flagMid Y W))]

/-! ## 5. Sorting, Inf/Sup Contraction, and Tail Triangle Inequality -/

section SortAndTail

theorem flag_tr_sort (X Y : Flag V) :
    R12EngineLift.Flag.liftCuts X.cut (fun U => U.dim) + R12EngineLift.Flag.liftCuts Y.cut (fun U => U.dim) =
      R12EngineLift.Flag.liftCuts (flagInf X Y).cut (fun U => U.dim) +
      R12EngineLift.Flag.liftCuts (flagSup X Y).cut (fun U => U.dim) := by
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  rw [x.tr, y.tr, (x.inf y).tr, (x.sup y).tr]
  obtain ⟨um, hum⟩ := frame_mass_approx F
  have hp_app (c : F.index → Hy ℝ) (hc : IsInternal (A := F.index) (B := fixed ℝ) c) (mc : ∀ i, G.Mod (c i)) :
      ∃ u, Approx (fun i => res G (c i) * F.mass i) u := by
    obtain ⟨uc, huc⟩ := hc
    obtain ⟨w, hw⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun p q : ℝ => p * q) ⟨uc, rfl⟩ ⟨um, rfl⟩
    refine ⟨w, fun i => ?_⟩
    have hm : (ieval w i : Hy ℝ) = c i * ieval um i := by
      have h1 : (ieval w i : Hy ℝ) = ieval uc i * ieval um i := (congrFun hw i).symm
      rw [h1, ← congrFun huc i]
    rw [hm]
    have hmu : G.Mod (ieval um i) := by
      have h1 := mod_add (mod_of_tiny (show G.Tiny (ieval um i - (F.mass i).val) from hum i))
        (mod_mem (F.mass i).property)
      change G.Mod (ieval um i - (F.mass i).val + (F.mass i).val) at h1
      rwa [sub_add_cancel] at h1
    change G.Tiny (c i * ieval um i - (res G (c i)).val * (F.mass i).val)
    rw [show c i * ieval um i - (res G (c i)).val * (F.mass i).val =
      (c i - (res G (c i)).val) * ieval um i + (res G (c i)).val * (ieval um i - (F.mass i).val) by ring]
    exact tiny_add (tiny_mul_mod (res_approx (mc i)) hmu)
      (by rw [mul_comm]; exact tiny_mul_mod (hum i) (mod_mem (res G (c i)).property))
  dsimp only [Frame.Code.res]
  rw [← hsum_add F.small (hp_app x.val x.internal x.mod) (hp_app y.val y.internal y.mod),
    ← hsum_add F.small (hp_app (x.inf y).val (x.inf y).internal (x.inf y).mod)
      (hp_app (x.sup y).val (x.sup y).internal (x.sup y).mod)]
  congr 1; funext i
  have hmin : res G ((x.inf y).val i) = min (res G (x.val i)) (res G (y.val i)) :=
    res_min_of_mod (x.mod i) (y.mod i)
  have hmax : res G ((x.sup y).val i) = max (res G (x.val i)) (res G (y.val i)) :=
    res_max_of_mod (x.mod i) (y.mod i)
  rw [hmin, hmax]
  rcases le_total (res G (x.val i)) (res G (y.val i)) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; ring

theorem moment_sort (X Y : Flag V) (a c : V.Sub) :
    R12EngineLift.Flag.liftCuts X.cut (fun b => (a ⊓ b).dim) +
    R12EngineLift.Flag.liftCuts Y.cut (fun b => (c ⊓ b).dim) ≤
      R12EngineLift.Flag.liftCuts (flagInf X Y).cut (fun b => ((a ⊓ c) ⊓ b).dim) +
      R12EngineLift.Flag.liftCuts (flagSup X Y).cut (fun b => ((a ⊔ c) ⊓ b).dim) := by
  obtain ⟨s, hx, hy⟩ := flag_common_grain X Y
  have hinf_g : Grained (flagInf X Y).cut s :=
    ⟨fun h => inf_le_inf (hx.le h) (hy.le h),
     fun h => by change X.cut _ ⊓ Y.cut _ = ⊤; rw [hx.full h, hy.full h, top_inf_eq],
     fun h => by change X.cut _ ⊓ Y.cut _ = ⊥; rw [hx.empty h, hy.empty h, bot_inf_eq]⟩
  have hsup_g : Grained (flagSup X Y).cut s :=
    ⟨fun h => sup_le_sup (hx.le h) (hy.le h),
     fun h => by change X.cut _ ⊔ Y.cut _ = ⊤; rw [hx.full h, hy.full h, top_sup_eq],
     fun h => by change X.cut _ ⊔ Y.cut _ = ⊥; rw [hx.empty h, hy.empty h, bot_sup_eq]⟩
  exact liftCuts_add_le hx hy hinf_g hsup_g
    (legalSubVal_inf_dim a) (legalSubVal_inf_dim c)
    (legalSubVal_inf_dim (a ⊓ c)) (legalSubVal_inf_dim (a ⊔ c)) fun t => by
      have h1 := dim_sort_sub a (X.cut t) c (Y.cut t)
      change ((a ⊓ X.cut t).dim - (a ⊓ R12EngineLift.Flag.zeroCut V t).dim) +
          ((c ⊓ Y.cut t).dim - (c ⊓ R12EngineLift.Flag.zeroCut V t).dim) ≤
        (((a ⊓ c) ⊓ (X.cut t ⊓ Y.cut t)).dim - ((a ⊓ c) ⊓ R12EngineLift.Flag.zeroCut V t).dim) +
        (((a ⊔ c) ⊓ (X.cut t ⊔ Y.cut t)).dim - ((a ⊔ c) ⊓ R12EngineLift.Flag.zeroCut V t).dim)
      by_cases ht : t ≤ 0
      · have hz : R12EngineLift.Flag.zeroCut V t = ⊤ := ite_eq_left ht
        rw [hz, inf_top_eq, inf_top_eq, inf_top_eq, inf_top_eq]
        exact sub_add_sub_le h1 (sub_dim_inf_add_sup a c)
      · have hz : R12EngineLift.Flag.zeroCut V t = ⊥ := ite_eq_right ht
        rw [hz, inf_bot_eq, inf_bot_eq, inf_bot_eq, inf_bot_eq, sub_bot_dim, sub_zero, sub_zero, sub_zero, sub_zero]
        exact h1

theorem flag_pair_sort (X Y Z T : Flag V) :
    R12EngineLift.Flag.pairCuts X.cut Y.cut + R12EngineLift.Flag.pairCuts Z.cut T.cut ≤
      R12EngineLift.Flag.pairCuts (flagInf X Z).cut (flagInf Y T).cut +
      R12EngineLift.Flag.pairCuts (flagSup X Z).cut (flagSup Y T).cut := by
  obtain ⟨s, hx, hz⟩ := flag_common_grain X Z
  have hinf_g : Grained (flagInf X Z).cut s :=
    ⟨fun h => inf_le_inf (hx.le h) (hz.le h),
     fun h => by change X.cut _ ⊓ Z.cut _ = ⊤; rw [hx.full h, hz.full h, top_inf_eq],
     fun h => by change X.cut _ ⊓ Z.cut _ = ⊥; rw [hx.empty h, hz.empty h, bot_inf_eq]⟩
  have hsup_g : Grained (flagSup X Z).cut s :=
    ⟨fun h => sup_le_sup (hx.le h) (hz.le h),
     fun h => by change X.cut _ ⊔ Z.cut _ = ⊤; rw [hx.full h, hz.full h, top_sup_eq],
     fun h => by change X.cut _ ⊔ Z.cut _ = ⊥; rw [hx.empty h, hz.empty h, bot_sup_eq]⟩
  exact liftCuts_add_le hx hz hinf_g hsup_g
    (moment_legalSubVal Y) (moment_legalSubVal T)
    (moment_legalSubVal (flagInf Y T)) (moment_legalSubVal (flagSup Y T)) fun t => by
      have hk := moment_sort Y T (X.cut t) (Z.cut t)
      have hzero_bot (B : Flag V) : R12EngineLift.Flag.liftCuts B.cut (fun u => (⊥ ⊓ u).dim) = 0 := by
        unfold R12EngineLift.Flag.liftCuts
        have : (fun r => (⊥ ⊓ B.cut r).dim - (⊥ ⊓ R12EngineLift.Flag.zeroCut V r).dim) = fun _ => 0 := by
          funext r; simp [sub_bot_dim]
        rw [this]; exact mesh_integral_zero G
      have hzero_top (B : Flag V) :
          R12EngineLift.Flag.liftCuts B.cut (fun u => (⊤ ⊓ u).dim) = R12EngineLift.Flag.liftCuts B.cut (fun u => u.dim) := by
        unfold R12EngineLift.Flag.liftCuts; congr 1; funext r; simp
      change (R12EngineLift.Flag.liftCuts Y.cut (fun u => (X.cut t ⊓ u).dim) -
            R12EngineLift.Flag.liftCuts Y.cut (fun u => (R12EngineLift.Flag.zeroCut V t ⊓ u).dim)) +
          (R12EngineLift.Flag.liftCuts T.cut (fun u => (Z.cut t ⊓ u).dim) -
            R12EngineLift.Flag.liftCuts T.cut (fun u => (R12EngineLift.Flag.zeroCut V t ⊓ u).dim)) ≤
        (R12EngineLift.Flag.liftCuts (flagInf Y T).cut (fun u => ((X.cut t ⊓ Z.cut t) ⊓ u).dim) -
          R12EngineLift.Flag.liftCuts (flagInf Y T).cut (fun u => (R12EngineLift.Flag.zeroCut V t ⊓ u).dim)) +
        (R12EngineLift.Flag.liftCuts (flagSup Y T).cut (fun u => ((X.cut t ⊔ Z.cut t) ⊓ u).dim) -
          R12EngineLift.Flag.liftCuts (flagSup Y T).cut (fun u => (R12EngineLift.Flag.zeroCut V t ⊓ u).dim))
      by_cases ht : t ≤ 0
      · have hz : R12EngineLift.Flag.zeroCut V t = ⊤ := ite_eq_left ht
        rw [hz, hzero_top Y, hzero_top T, hzero_top (flagInf Y T), hzero_top (flagSup Y T)]
        exact sub_add_sub_le hk (flag_tr_sort Y T).symm
      · have hz : R12EngineLift.Flag.zeroCut V t = ⊥ := ite_eq_right ht
        rw [hz, hzero_bot Y, hzero_bot T, hzero_bot (flagInf Y T), hzero_bot (flagSup Y T),
          sub_zero, sub_zero, sub_zero, sub_zero]
        exact hk

theorem flag_norm_inf_add_sup (X Y : Flag V) :
    R12EngineLift.Flag.pairCuts (flagInf X Y).cut (flagInf X Y).cut +
    R12EngineLift.Flag.pairCuts (flagSup X Y).cut (flagSup X Y).cut =
      R12EngineLift.Flag.pairCuts X.cut X.cut + R12EngineLift.Flag.pairCuts Y.cut Y.cut := by
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  rw [(x.inf y).pair (x.inf y), (x.sup y).pair (x.sup y), x.pair x, y.pair y]
  dsimp only [Frame.Code.res]
  rw [← hsum_add F.small
      (code_mul_mass_approx F (x.inf y).val (x.inf y).val (x.inf y).internal (x.inf y).internal (x.inf y).mod (x.inf y).mod)
      (code_mul_mass_approx F (x.sup y).val (x.sup y).val (x.sup y).internal (x.sup y).internal (x.sup y).mod (x.sup y).mod),
    ← hsum_add F.small
      (code_mul_mass_approx F x.val x.val x.internal x.internal x.mod x.mod)
      (code_mul_mass_approx F y.val y.val y.internal y.internal y.mod y.mod)]
  congr 1; funext i
  rw [show res G ((x.inf y).val i) = min (res G (x.val i)) (res G (y.val i)) from res_min_of_mod (x.mod i) (y.mod i),
    show res G ((x.sup y).val i) = max (res G (x.val i)) (res G (y.val i)) from res_max_of_mod (x.mod i) (y.mod i)]
  rcases le_total (res G (x.val i)) (res G (y.val i)) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; ring

theorem flag_d_sort (X Y Z W : Flag V) :
    (flagInf X Y).d (flagInf Z W) ^ 2 + (flagSup X Y).d (flagSup Z W) ^ 2 ≤
      X.d Z ^ 2 + Y.d W ^ 2 := by
  rw [flag_d_sq_pair, flag_d_sq_pair, flag_d_sq_pair X Z, flag_d_sq_pair Y W]
  linarith [flag_norm_inf_add_sup X Y, flag_norm_inf_add_sup Z W, flag_pair_sort X Z Y W]

theorem flag_d_sup (X Y Z : Flag V) : (flagSup X Z).d (flagSup Y Z) ≤ X.d Y := by
  have h := flag_d_sort X Z Y Z
  rw [R12EngineLift.Flag.d_self, zero_pow (by decide), add_zero] at h
  nlinarith [flag_d_nonneg (flagSup X Z) (flagSup Y Z), flag_d_nonneg X Y,
    sq_nonneg ((flagInf X Z).d (flagInf Y Z))]

theorem flag_d_inf (X Y Z : Flag V) : (flagInf X Z).d (flagInf Y Z) ≤ X.d Y := by
  have h := flag_d_sort X Z Y Z
  rw [R12EngineLift.Flag.d_self, zero_pow (by decide), add_zero] at h
  nlinarith [flag_d_nonneg (flagInf X Z) (flagInf Y Z), flag_d_nonneg X Y,
    sq_nonneg ((flagSup X Z).d (flagSup Y Z))]

theorem flag_tail_eq (X Y : Flag V) (a : G.R) :
    X.tail Y a = (flagSup (flagShift X a.val (mod_mem a.property)) Y).d Y := rfl

theorem flag_tail_nonneg (X Y : Flag V) (a : G.R) : 0 ≤ X.tail Y a := by
  rw [flag_tail_eq]
  exact flag_d_nonneg _ _

theorem flag_d_congr {X1 X2 Y1 Y2 : Flag V} (hx : X1.cut = X2.cut) (hy : Y1.cut = Y2.cut) :
    X1.d Y1 = X2.d Y2 := by
  unfold R12EngineLift.Flag.d; rw [hx, hy]

theorem flag_tail_bound (X Y Z : Flag V) (a : G.R)
    (hx : ∀ t, X.cut (t - a.val) ≤ Z.cut t) (hy : ∀ t, Y.cut t ≤ Z.cut t) :
    X.tail Y a ≤ Z.d Y := by
  rw [flag_tail_eq]
  have h1 := flag_d_inf Z Y (flagSup (flagShift X a.val (mod_mem a.property)) Y)
  have hL : (flagInf Z (flagSup (flagShift X a.val (mod_mem a.property)) Y)).cut =
      (flagSup (flagShift X a.val (mod_mem a.property)) Y).cut := by
    funext t; change Z.cut t ⊓ (X.cut (t - a.val) ⊔ Y.cut t) = X.cut (t - a.val) ⊔ Y.cut t
    exact inf_eq_right.mpr (sup_le (hx t) (hy t))
  have hR : (flagInf Y (flagSup (flagShift X a.val (mod_mem a.property)) Y)).cut = Y.cut := by
    funext t; change Y.cut t ⊓ (X.cut (t - a.val) ⊔ Y.cut t) = Y.cut t
    exact inf_eq_left.mpr le_sup_right
  rwa [flag_d_congr hL hR] at h1

theorem flag_tail_antitone (X Y Z : Flag V) (a : G.R) (h : ∀ t, Y.cut t ≤ Z.cut t) :
    X.tail Z a ≤ X.tail Y a := by
  let S := flagSup (flagShift X a.val (mod_mem a.property)) Y
  have hd := flag_d_sup S Y Z
  have hR : (flagSup Y Z).cut = Z.cut := funext fun t => sup_eq_right.mpr (h t)
  rw [flag_d_congr rfl hR] at hd
  exact (flag_tail_bound X Z (flagSup S Z) a
    (fun _ => le_trans le_sup_left le_sup_left)
    (fun _ => le_sup_right)).trans hd

theorem flag_tail_triangle (X Y Z : Flag V) (a b : G.R) :
    X.tail Z (a + b) ≤ X.tail Y a + Y.tail Z b := by
  have mb : G.Mod b.val := mod_mem b.property
  let Xb := flagShift X b.val mb
  let Yb := flagShift Y b.val mb
  let U := flagSup Yb Z
  have h1 : X.tail Z (a + b) = Xb.tail Z a := by
    unfold R12EngineLift.Flag.tail R12EngineLift.Flag.shiftedSup; congr 1; funext t
    change X.cut (t - (a.val + b.val)) ⊔ Z.cut t = X.cut ((t - a.val) - b.val) ⊔ Z.cut t
    rw [sub_sub]
  have h2 : Xb.tail Yb a = X.tail Y a := by
    rw [flag_tail_eq, flag_tail_eq]
    have hsh : (flagSup (flagShift Xb a.val (mod_mem a.property)) Yb).cut =
        (flagShift (flagSup (flagShift X a.val (mod_mem a.property)) Y) b.val mb).cut := by
      funext t
      change X.cut ((t - a.val) - b.val) ⊔ Y.cut (t - b.val) =
        X.cut ((t - b.val) - a.val) ⊔ Y.cut (t - b.val)
      rw [sub_right_comm]
    rw [flag_d_congr hsh rfl, flag_d_shift]
  rw [h1, ← h2]
  have hle1 : Xb.tail Z a ≤ (flagSup (flagShift Xb a.val (mod_mem a.property)) U).d Z :=
    flag_tail_bound Xb Z (flagSup (flagShift Xb a.val (mod_mem a.property)) U) a
      (fun _ => le_sup_left) (fun _ => le_trans le_sup_right le_sup_right)
  have htri : (flagSup (flagShift Xb a.val (mod_mem a.property)) U).d Z ≤
      (flagSup (flagShift Xb a.val (mod_mem a.property)) U).d U + U.d Z :=
    flag_d_triangle _ U Z
  have hant : Xb.tail U a ≤ Xb.tail Yb a :=
    flag_tail_antitone Xb Yb U a (fun _ => le_sup_left)
  exact hle1.trans (htri.trans (add_le_add hant le_rfl))

theorem flag_tail_le_d (X Y : Flag V) : X.tail Y 0 ≤ X.d Y := by
  apply (sq_le_sq₀ (flag_tail_nonneg X Y 0) (flag_d_nonneg X Y)).mp
  obtain ⟨F, x, y, _⟩ := flagFrame X Y
  have h0 : (flagSup (flagShift X (0 : G.R).val (mod_mem (0 : G.R).property)) Y).cut = (flagSup X Y).cut := by
    funext t; change X.cut (t - 0) ⊔ Y.cut t = X.cut t ⊔ Y.cut t; rw [sub_zero]
  rw [flag_tail_eq, flag_d_congr h0 rfl, flag_d_sq_pair, flag_d_sq_code (x.sup y) y,
    flag_d_sq_pair, flag_d_sq_code x y]
  apply hsum_le F.small
    (code_sq_diff_mass_approx F (x.sup y).val y.val (x.sup y).internal y.internal (x.sup y).mod y.mod)
    (code_sq_diff_mass_approx F x.val y.val x.internal y.internal x.mod y.mod)
  intro i
  apply mul_le_mul_of_nonneg_right _ (F.mass_nonneg i)
  rw [show res G ((x.sup y).val i) = max (res G (x.val i)) (res G (y.val i)) from res_max_of_mod (x.mod i) (y.mod i)]
  rcases le_total (res G (x.val i)) (res G (y.val i)) with h | h
  · rw [max_eq_right h, sub_self, zero_pow (by decide)]; exact sq_nonneg _
  · rw [max_eq_left h]

theorem flag_abs_tail_sub (X Y Z W : Flag V) (a : G.R) :
    |X.tail Y a - Z.tail W a| ≤ X.d Z + Y.d W := by
  have hone (A B C D : Flag V) : A.tail B a ≤ C.tail D a + (A.d C + B.d D) := by
    have h1 := flag_tail_triangle A C B 0 a
    have h2 := flag_tail_triangle C D B a 0
    rw [zero_add] at h1; rw [add_zero] at h2
    have h3 := flag_tail_le_d A C
    have h4 := flag_tail_le_d D B
    rw [flag_d_comm D B] at h4
    linarith
  exact abs_le.mpr ⟨by linarith [hone Z W X Y, flag_d_comm Z X, flag_d_comm W Y],
    by linarith [hone X Y Z W]⟩

end SortAndTail

end Cat0Metric

end FrameMetric

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
