import Conjectures.Cuts.Refute025d488ae07d3ea9798f9e75.Rows

/- Finite presentations of the coordinates and the estimates at column scale 110. -/

noncomputable section
namespace ReefObstruction

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W2 W2.ScaleExt
open W3.XTR (Packet Tape Menu Pure Preserves hpermApply)
open Filter GermKit
open scoped Classical

namespace BoardTransfer

open XTR.Player (HasCode test_of_bits bits_prod finite_prod tape_finite tape_bits
  real_le_iff real_add_nat real_mul_nat real_nat_nn scale_row finite_fin card_fin q_mod)
open W1.ScaleSeq (QN)

variable {U R : Obj.{0}}

/-- All subsets of the column set take exactly one bit per column. -/
theorem subset_bits (U : Obj.{0}) [f : HFinite U] :
    hcard (HFinset U) = SAM.powTwo (hcard U) := by
  obtain ⟨j, A, ha⟩ := obj_single_tok U
  rw [cardAt (finsetTok ha), cardAt ha, SAM.powTwo, hyMap_germ]
  apply germ_eq.mpr
  filter_upwards [(finiteAt ha).mp f.out] with k hk
  let _ := Fintype.ofFinite (A k)
  simp only [Nat.card_eq_fintype_card, Fintype.card_finset]

theorem board_bits (U R : Obj.{0}) [HFinite U] [HFinite R] :
    hcard (ProdObj (HFinset U) (Tape U R)) =
      SAM.powTwo (hcard U + hcard U * hcard R) :=
  bits_prod (subset_bits U) tape_bits

theorem board_bound (small : XTR.locTier.Mod (hnatToReal (hcard U)))
    (row : hnatToReal (hcard R) ≤ XTR.rowCap) :
    hcard U + hcard U * hcard R ≤ W3.XTR.lanes := by
  rw [← real_le_iff, real_add_nat, real_mul_nat, add_comm]
  exact scale_row small small (real_nat_nn _) row (real_nat_nn _)

/-- The two separate test spaces used as arguments of the field table. -/
theorem subset_testable [HFinite U] (small : XTR.locTier.Mod (hnatToReal (hcard U))) :
    Testable (HFinset U) :=
  (HasCode.subsets small).test

theorem tape_testable [HFinite U] [HFinite R]
    (small : XTR.locTier.Mod (hnatToReal (hcard U)))
    (row : hnatToReal (hcard R) ≤ XTR.rowCap) :
    Testable (Tape U R) := by
  let _ : HFinite (Tape U R) := tape_finite
  refine test_of_bits (tape_bits (I:=U) (J:=R)) ?_
  rw [← real_le_iff, real_mul_nat]
  exact (le_add_of_nonneg_right (real_nat_nn (hcard U))).trans
    (scale_row small small (real_nat_nn _) row (real_nat_nn _))

theorem board_testable [HFinite U] [HFinite R]
    (small : XTR.locTier.Mod (hnatToReal (hcard U)))
    (row : hnatToReal (hcard R) ≤ XTR.rowCap) :
    Testable (ProdObj (HFinset U) (Tape U R)) := by
  let _ : HFinite (HFinset U) := (HasCode.subsets small).1
  let _ : HFinite (Tape U R) := tape_finite
  let _ : HFinite (ProdObj (HFinset U) (Tape U R)) := finite_prod
  exact test_of_bits (board_bits U R) (board_bound small row)

theorem columns_small_110 : XTR.locTier.Mod (hnatToReal (hcard (HFin (QN 110)))) := by
  rw [card_fin]
  exact q_mod (i:=110) (by decide)

theorem board_testable_110 [HFinite R] (row : hnatToReal (hcard R) ≤ XTR.rowCap) :
    Testable (ProdObj (HFinset (HFin (QN 110))) (Tape (HFin (QN 110)) R)) := by
  let _ : HFinite (HFin (QN 110)) := finite_fin _
  exact board_testable columns_small_110 row

end BoardTransfer

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W2 W2.ScaleExt
open W3.XTR (Packet Tape Menu Pure Preserves hpermApply)
open Filter GermKit
open scoped Classical

namespace BoardTransfer

variable {U : Obj.{0}} {j : Stage} {A : Sample → Type}

private def emptyD (X : Type) : D.{0} := ⟨Finset X, ∅⟩

theorem empty_pay (ha : U.token = g j A) :
    payload (XTR.emptySet U) = pay j (fun k => (∅ : Finset (A k))) := by
  have eq : payload (XTR.emptySet U) = G.map emptyD U.token := by
    let t := obj_single_tok U
    have h := t.choose_spec.choose_spec
    exact (payPack (finsetTok h) (fun _ => ∅)).trans (congrArg (G.map emptyD) h.symm)
  rw [eq, ha]
  rfl

private def oneD (x : D.{0}) : D.{0} := ⟨Finset x.type, {x.val}⟩

theorem one_pay {i : U} {is : ∀ k, A k} (hi : payload i = pay j is) :
    payload (XTR.oneSet i) = pay j (fun k => ({is k} : Finset (A k))) := by
  have eq : payload (XTR.oneSet i) = G.map oneD (payload i) := by
    let t := obj_single_tok U
    have h := t.choose_spec.choose_spec
    let v := exists_pay ((tok_payload i).trans h)
    exact (payPack (finsetTok (atStage h v.choose)) (fun k => {v.choose_spec.choose k})).trans
      (congrArg (G.map oneD) v.choose_spec.choose_spec)
  rw [eq, hi]
  rfl

theorem mem_one (i u : U) : HFinset.mem u (XTR.oneSet i) ↔ u = i := by
  obtain ⟨j, A, ha⟩ := obj_single_tok U
  obtain ⟨r, xs, hx⟩ := exists_pay ((tok_payload i).trans ha)
  obtain ⟨t, ys, hy⟩ := exists_pay ((tok_payload u).trans (atStage ha r))
  have hi := payAt (x:=i) hx.symm t
  rw [XTR.memPay hy.symm (one_pay hi), ← payload_inj.eq_iff, ← hy, hi, pay_eq]
  simp only [Finset.mem_singleton]

theorem not_mem_empty (i : U) : ¬ HFinset.mem i (XTR.emptySet U) := by
  obtain ⟨j, A, ha⟩ := obj_single_tok U
  obtain ⟨r, x, hx⟩ := exists_pay ((tok_payload i).trans ha)
  intro hi
  obtain ⟨k, hk⟩ := ((XTR.memPay hx.symm (empty_pay (atStage ha r))).mp hi).exists
  exact Finset.notMem_empty _ hk

private def imageD (X : Type) (z : D.{0} × D.{0}) : D.{0} :=
  if h : z.1.type = Equiv.Perm X then
    if e : z.2.type = Finset X then
      ⟨Finset X, (cast e z.2.val).map (cast h z.1.val).toEmbedding⟩
    else z.2
  else z.2

private theorem imageD_mk {X : Type} (p : Equiv.Perm X) (s : Finset X) :
    imageD X (⟨Equiv.Perm X, p⟩, ⟨Finset X, s⟩) =
      ⟨Finset X, s.map p.toEmbedding⟩ := by simp [imageD]

private theorem himage_map (q : HPerm U) (S : HFinset U) :
    payload (XTR.himage q S) =
      G.map₂ imageD U.token (G.map₂ Prod.mk (payload q) (payload S)) := by
  let a := obj_single_tok U
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload q).trans (permTok h))
  let r := t.choose
  let p := t.choose_spec.choose
  let u := exists_pay ((tok_payload S).trans (finsetTok (atStage h r)))
  let v := u.choose
  let xs := u.choose_spec.choose
  have hp := payAt (x:=q) t.choose_spec.choose_spec.symm v
  have hs : payload S = pay v.stage xs := u.choose_spec.choose_spec.symm
  have ha := atStage (atStage h r) v
  have he : payload (XTR.himage q S) =
      pay v.stage (fun k => (xs k).map (p (v k)).toEmbedding) :=
    payPack (finsetTok ha) _
  refine he.trans (Eq.trans (congrArg₂ (G.map₂ imageD) ha
    (congrArg₂ (G.map₂ Prod.mk) hp hs)) ?_).symm
  exact congrArg (g v.stage) (funext fun k => imageD_mk (p (v k)) (xs k))

theorem himage_pay (ha : U.token = g j A)
    {q : HPerm U} {qs : ∀ k, Equiv.Perm (A k)} (hq : payload q = pay j qs)
    {S : HFinset U} {ss : ∀ k, Finset (A k)} (hs : payload S = pay j ss) :
    payload (XTR.himage q S) = pay j (fun k => (ss k).map (qs k).toEmbedding) := by
  rw [himage_map, ha, hq, hs]
  simp only [pay, G.map₂_g, imageD_mk]

theorem himage_one (q : HPerm U) (i : U) :
    XTR.himage q (XTR.oneSet i) = XTR.oneSet (hpermApply q i) := by
  obtain ⟨j, A, ha⟩ := obj_single_tok U
  obtain ⟨r, ps, hp⟩ := exists_pay ((tok_payload q).trans (permTok ha))
  obtain ⟨v, xs, hx⟩ := exists_pay ((tok_payload i).trans (atStage ha r))
  have hq := payAt (x:=q) hp.symm v
  apply payload_inj
  rw [himage_pay (atStage (atStage ha r) v) hq (one_pay hx.symm),
    one_pay (XTR.permPay hq hx.symm)]
  simp only [Finset.map_singleton, Equiv.coe_toEmbedding]

theorem rect_union (ha : U.token = g j A) [∀ k, DecidableEq (A k)]
    {S T W : HFinset U} {ss ts : ∀ k, Finset (A k)}
    (hs : payload S = pay j ss) (ht : payload T = pay j ts)
    (hw : payload W = pay j (fun k => ss k ∪ ts k))
    (hd : ∀ᶠ k in base j, Disjoint (ss k) (ts k)) :
    XTR.Rect (XTR.emptySet U) S W T := by
  intro i
  obtain ⟨r, x, hx⟩ := exists_pay ((tok_payload i).trans ha)
  have ms := XTR.memPay hx.symm (payAt hs r)
  have mt := XTR.memPay hx.symm (payAt ht r)
  have mw := XTR.memPay hx.symm (payAt hw r)
  by_cases hi : HFinset.mem i S
  · right
    have a := ms.mp hi
    have b : ¬ HFinset.mem i T := by
      intro h
      obtain ⟨k, d, u, v⟩ := ((P751.move r hd).and (a.and (mt.mp h))).exists
      exact Finset.disjoint_left.mp d u v
    exact ⟨iff_of_false (not_mem_empty i) b,
      iff_of_true (mw.mpr (a.mono fun _ h => Finset.mem_union_left _ h)) hi⟩
  · left
    refine ⟨iff_of_false (not_mem_empty i) hi, ?_⟩
    rw [mw, mt]
    have hn := Ultrafilter.eventually_not.mpr (fun h => hi (ms.mpr h))
    exact eventually_congr (hn.mono fun _ h => by simp [h])

end BoardTransfer

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W2 W2.ScaleExt
open W3.XTR (Packet Tape Menu Pure Preserves hpermApply)
open Filter GermKit
open scoped Classical

namespace BoardTransfer

variable {U R V : Obj.{0}} {j : Stage} {A B C : Sample → Type}
  {S : HFinset U} {ss : ∀ k, Finset (A k)}
  {x y : Tape U R} {xs ys : ∀ k, B k → A k → Bool}

theorem tape_token (ha : U.token = g j A) (hb : R.token = g j B) :
    (Tape U R).token = g j (fun k => B k → A k → Bool) :=
  arrTok hb (arrTok ha (fixedTok Bool j))

theorem board_token (ha : U.token = g j A) (hb : R.token = g j B) :
    (ProdObj (HFinset U) (Tape U R)).token =
      g j (fun k => Finset (A k) × (B k → A k → Bool)) :=
  prodTok (finsetTok ha) (tape_token ha hb)

theorem bit_pay (ha : U.token = g j A) (hx : payload x = pay j xs)
    {r : R} {rs : ∀ k, B k} (hr : payload r = pay j rs)
    {i : U} {cols : ∀ k, A k} (hi : payload i = pay j cols) :
    payload (ieval (ieval x r) i) = pay j (fun k => xs k (rs k) (cols k)) :=
  evalPay (fixedTok Bool j) (evalPay (arrTok ha (fixedTok Bool j)) hx hr) hi

/-- Pointwise agreement on the ordinary masks yields the internal reading condition. -/
theorem reads_of_agree (ha : U.token = g j A) (hb : R.token = g j B)
    (hs : payload S = pay j ss) (hx : payload x = pay j xs) (hy : payload y = pay j ys)
    (h : ∀ᶠ k in base j, ∀ r i, i ∈ ss k → xs k r i = ys k r i) :
    ∀ (r : R) (i : U), HFinset.mem i S → ieval (ieval x r) i = ieval (ieval y r) i := by
  intro r i m
  obtain ⟨p, rs, hr⟩ := exists_pay ((tok_payload r).trans hb)
  obtain ⟨q, is, hi⟩ := exists_pay ((tok_payload i).trans (atStage ha p))
  have mem := (XTR.memPay hi.symm (payAt (payAt hs p) q)).mp m
  have token := atStage (atStage ha p) q
  have row := payAt (x:=r) hr.symm q
  have a := bit_pay token (payAt (payAt hx p) q) row hi.symm
  have b := bit_pay token (payAt (payAt hy p) q) row hi.symm
  apply payload_inj
  refine a.trans ((pay_eq.mpr ?_).trans b.symm)
  exact ((P751.move q (P751.move p h)).and mem).mono fun _ hk => hk.1 _ _ hk.2

theorem reads_of_column (ha : U.token = g j A) (hb : R.token = g j B)
    {i : U} {cols : ∀ k, A k} (hi : payload i = pay j cols)
    (hx : payload x = pay j xs) (hy : payload y = pay j ys)
    (h : ∀ᶠ k in base j, ∀ r, xs k r (cols k) = ys k r (cols k)) :
    ∀ (r : R) (u : U), HFinset.mem u (XTR.oneSet i) →
      ieval (ieval x r) u = ieval (ieval y r) u := by
  apply reads_of_agree ha hb (one_pay hi) hx hy
  filter_upwards [h] with k hk
  intro r u hu
  rw [Finset.mem_singleton.mp hu]
  exact hk r

theorem tape_eval_pay (hc : V.token = g j C)
    {f : Arr (Tape U R) V} {fs : ∀ k, (B k → A k → Bool) → C k}
    (hf : payload f = pay j fs) (hx : payload x = pay j xs) :
    payload (ieval f x) = pay j (fun k => fs k (xs k)) :=
  evalPay hc hf hx

theorem tape_eval_germ {α : Type}
    {f : Arr (Tape U R) (fixed α)} {fs : ∀ k, (B k → A k → Bool) → α}
    (hf : payload f = pay j fs) (hx : payload x = pay j xs) :
    (ieval f x : Hy α) = germ j (fun k => fs k (xs k)) :=
  fixedPay (tape_eval_pay (fixedTok α j) hf hx)

theorem pair_pay (hs : payload S = pay j ss) (hx : payload x = pay j xs) :
    payload (ipair S x) = pay j (fun k => (ss k, xs k)) :=
  Rep.pair hs hx

theorem board_eval_pay (hc : V.token = g j C)
    {f : Arr (ProdObj (HFinset U) (Tape U R)) V}
    {fs : ∀ k, Finset (A k) × (B k → A k → Bool) → C k}
    (hf : payload f = pay j fs) (hs : payload S = pay j ss) (hx : payload x = pay j xs) :
    payload (ieval f (ipair S x)) = pay j (fun k => fs k (ss k, xs k)) :=
  evalPay hc hf (pair_pay hs hx)

theorem board_eval_germ {α : Type}
    {f : Arr (ProdObj (HFinset U) (Tape U R)) (fixed α)}
    {fs : ∀ k, Finset (A k) × (B k → A k → Bool) → α}
    (hf : payload f = pay j fs) (hs : payload S = pay j ss) (hx : payload x = pay j xs) :
    (ieval f (ipair S x) : Hy α) = germ j (fun k => fs k (ss k, xs k)) :=
  fixedPay (board_eval_pay (fixedTok α j) hf hs hx)

theorem curried_pay (ha : U.token = g j A) (hb : R.token = g j B) (hc : V.token = g j C)
    {f : Arr (HFinset U) (Arr (Tape U R) V)}
    {fs : ∀ k, Finset (A k) → (B k → A k → Bool) → C k}
    (hf : payload f = pay j fs) (hs : payload S = pay j ss) (hx : payload x = pay j xs) :
    payload (ieval (ieval f S) x) = pay j (fun k => fs k (ss k) (xs k)) :=
  tape_eval_pay hc (evalPay (arrTok (tape_token ha hb) hc) hf hs) hx

theorem curried_germ (ha : U.token = g j A) (hb : R.token = g j B) {α : Type}
    {f : Arr (HFinset U) (Arr (Tape U R) (fixed α))}
    {fs : ∀ k, Finset (A k) → (B k → A k → Bool) → α}
    (hf : payload f = pay j fs) (hs : payload S = pay j ss) (hx : payload x = pay j xs) :
    (ieval (ieval f S) x : Hy α) = germ j (fun k => fs k (ss k) (xs k)) :=
  fixedPay (curried_pay ha hb (fixedTok α j) hf hs hx)

end BoardTransfer

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W2 W2.ScaleExt
open W3.XTR (Packet Tape Menu Pure Preserves hpermApply)
open Filter GermKit
open scoped Classical

namespace BoardTransfer

variable {U R : Obj.{0}} {j : Stage} {A B : Sample → Type}
  {q : HPerm U} {qs : ∀ k, Equiv.Perm (A k)}

private def sewD (X : Type) (d : D.{0}) : D.{0} :=
  if h : d.type = Equiv.Perm X then
    ⟨Equiv.Perm (X → Bool), Equiv.arrowCongr (cast h d.val) (Equiv.refl Bool)⟩
  else d

private theorem sewD_mk {X : Type} (p : Equiv.Perm X) :
    sewD X ⟨Equiv.Perm X, p⟩ =
      ⟨Equiv.Perm (X → Bool), Equiv.arrowCongr p (Equiv.refl Bool)⟩ := by
  simp [sewD]

private theorem sew_map (q : HPerm U) :
    payload (XTR.sew q) = G.map₂ sewD U.token (payload q) := by
  let a := obj_single_tok U
  have h := a.choose_spec.choose_spec
  let t := exists_pay ((tok_payload q).trans (permTok h))
  let r := t.choose
  let p := t.choose_spec.choose
  have hp : payload q = pay r.stage p := t.choose_spec.choose_spec.symm
  have ht := atStage h r
  have e : payload (XTR.sew q) =
      pay r.stage (fun k => Equiv.arrowCongr (p k) (Equiv.refl Bool)) :=
    payPack (XTR.packetTok ht) _
  refine e.trans (Eq.trans (congrArg₂ (G.map₂ sewD) ht hp) ?_).symm
  exact congrArg (g r.stage) (funext fun k => sewD_mk (p k))

theorem sew_pay (ha : U.token = g j A) (hq : payload q = pay j qs) :
    payload (XTR.sew q) = pay j (fun k => Equiv.arrowCongr (qs k) (Equiv.refl Bool)) := by
  rw [sew_map, ha, hq]
  simp only [pay, G.map₂_g, sewD_mk]

theorem permute_pay (ha : U.token = g j A) (hb : R.token = g j B)
    (hq : payload q = pay j qs) :
    payload (XTR.align (R:=R) (XTR.sew q)) = pay j (fun k => permute (R:=B k) (qs k)) :=
  GateTransfer.align_pay ha hb (sew_pay ha hq)

theorem permute_apply_pay (ha : U.token = g j A) (hb : R.token = g j B)
    (hq : payload q = pay j qs) {x : Tape U R} {xs : ∀ k, BitRows (A k) (B k)}
    (hx : payload x = pay j xs) :
    payload (hpermApply (XTR.align (XTR.sew q)) x) = pay j (fun k => permute (qs k) (xs k)) :=
  XTR.permPay (permute_pay ha hb hq) hx

theorem permute_column {I J : Type} (p : Equiv.Perm I) (x : BitRows I J) (r : J) (i : I) :
    permute p x r (p i) = x r i := by
  change x r (p.symm (p i)) = _
  rw [p.symm_apply_apply]

end BoardTransfer

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.ErXtrClean.XTR (locPrice locTier ledgerD)
open Conjectures.Bsd.ErXtrClean.XTR.Player (q_ge_two q_separate q_bound q_mod)
open W1 (Scale)
open W1.ScaleSeq (Q QN)
open W2.ScaleExt

namespace Sizes

variable {s d y u v : Hy ℝ}

theorem n_large : 10^12 ≤ Q 110 := by
  calc
    (10 : Hy ℝ)^12 ≤ 2^40 := by norm_num
    _ ≤ (Q 100)^40 := pow_le_pow_left₀ (by norm_num) (q_ge_two 100) 40
    _ ≤ Q 110 := q_separate (by decide) _

theorem n_ok : locTier.Mod (Q 110) := q_mod (by decide)

private theorem price_bound {z : Hy ℝ} (h : locPrice.Mod z) : |z| ≤ Q 110 :=
  q_bound (by decide) h

private theorem mod_from_bound {G : Scale} {x b : Hy ℝ} (hb : G.Mod b) (h : |x| ≤ b) :
    G.Mod x := by
  obtain ⟨k, hk⟩ := mod_iff.mp hb
  exact mod_iff.mpr ⟨k, h.trans ((le_abs_self _).trans hk)⟩

private theorem tiny_lower {G H : Scale} {x : Hy ℝ}
    (up : ∀ z : Hy ℝ, G.Mod z → H.Mod z) (h : H.Tiny x) : G.Tiny x := by
  refine tiny_iff.mpr fun k => ?_
  have hp := pow_pos (v_pos G) k
  have hm : G.Mod (G.v ^ k) := mod_iff.mpr ⟨k, (abs_of_pos hp).le⟩
  have he := tiny_iff.mp (tiny_mul_mod h (up _ hm)) 0
  rw [pow_zero, inv_one, abs_mul, abs_of_pos hp] at he
  rw [← one_div]
  exact (lt_div_iff₀ hp).mpr he

private theorem down_tier {x : Hy ℝ} (h : ledgerD.Tiny x) : locTier.Tiny x := by
  have hq : ledgerD.Mod (Q 509999901) := q_mod (by decide)
  exact tiny_lower (fun _ hm => mod_from_bound hq (q_bound (by decide) hm)) h

private theorem down_price {x : Hy ℝ} (h : locTier.Tiny x) : locPrice.Tiny x :=
  tiny_lower (fun _ hm => mod_from_bound n_ok (price_bound hm)) h

theorem signal (hd : 0 < d) (hs : 0 ≤ s) (h : ledgerD.EqMod (s/d) u)
    (a : ¬locPrice.Tiny u) : 0 < s ∧ ¬locPrice.Tiny (s/d) := by
  have ha : ¬locPrice.Tiny (s/d) := by
    intro hsmall
    have ht := tiny_add hsmall (tiny_neg (down_price (down_tier h)))
    apply a
    rwa [show s/d + -(s/d - u) = u by ring] at ht
  refine ⟨(div_lt_div_iff_of_pos_right hd).mp ?_, ha⟩
  rw [zero_div]
  refine lt_of_le_of_ne (div_nonneg hs hd.le) ?_
  intro he
  apply ha
  rw [← he]
  exact tiny_iff.mpr fun k => by
    rw [abs_zero]
    exact inv_pos.mpr (pow_pos (v_pos _) k)

theorem loss (hd : 0 < d) (hs : 0 < s) (a : ¬locPrice.Tiny (s/d))
    (h : ledgerD.EqMod (y/d) v) (e : locTier.Tiny v) :
    y ≤ s / (Q 110)^20 := by
  have ht : locTier.Tiny (y/d) := by
    simpa only [sub_add_cancel] using tiny_add (down_tier h) e
  have hm : locTier.Mod (Q 110 ^ 20) := by
    obtain ⟨k, hk⟩ := mod_iff.mp n_ok
    exact mod_iff.mpr ⟨k * 20, by
      rw [pow_mul, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hk _⟩
  have hn : 0 < Q 110 := lt_of_lt_of_le (by norm_num) (q_ge_two _)
  apply (le_div_iff₀ (pow_pos hn 20)).mpr
  by_contra! he
  have hp : 0 < s / d := div_pos hs hd
  apply a
  refine tiny_of_abs_le (down_price (tiny_mul_mod ht hm)) ?_
  rw [abs_of_pos hp]
  refine le_trans ?_ (le_abs_self _)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right he.le hd.le

/-- The price-scale growth coefficient and inverse signal together
consume at most one power of the board width. -/
private theorem coefficient {x : Hy ℝ} (hx : locPrice.Mod x) (k : ℕ) :
    8 * 20000^2 * (locPrice.v^k * x^2) ≤ Q 110 := by
  have hc : locPrice.Mod (8 * 20000^2) := by
    refine mod_iff.mpr ⟨32, ?_⟩
    calc
      |(8 : Hy ℝ) * 20000^2| ≤ 2^32 := by norm_num
      _ ≤ locPrice.v^32 := pow_le_pow_left₀ (by norm_num) (two_le_v _) _
  have hk : locPrice.Mod (locPrice.v^k) :=
    mod_iff.mpr ⟨k, (abs_of_pos (pow_pos (v_pos _) _)).le⟩
  exact (le_abs_self _).trans (price_bound (mod_mul hc (mod_mul hk
    (by rw [pow_two]; exact mod_mul hx hx))))

private theorem growth_bound {m x : Hy ℝ} (hx : locPrice.Mod x)
    (hm : 0 ≤ m) (hm' : m ≤ Q 110)
    (e : W1.Grow locPrice.v (v^2) ((m+1)^3)) :
    v * x ≤ (Q 110)^2 / 20000 := by
  have hn : 1 ≤ Q 110 := le_trans (by norm_num) (q_ge_two _)
  have hp : 0 < Q 110 := lt_of_lt_of_le zero_lt_one hn
  obtain ⟨k, hk⟩ := e
  rw [abs_of_nonneg (sq_nonneg v), abs_of_pos (v_pos _),
    max_eq_right (two_le_v _), abs_of_nonneg (by positivity : 0 ≤ (m+1)^3)] at hk
  have hcube : (m+1)^3 ≤ (2 * Q 110)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hn, hm']) _
  have hsq : (v * x * 20000)^2 ≤ ((Q 110)^2)^2 := by
    calc
      _ = v^2 * (x^2 * 20000^2) := by ring
      _ ≤ locPrice.v^k * (2 * Q 110)^3 * (x^2 * 20000^2) :=
        mul_le_mul_of_nonneg_right (hk.trans
          (mul_le_mul_of_nonneg_left hcube (pow_pos (v_pos _) _).le)) (by positivity)
      _ = 8 * 20000^2 * (locPrice.v^k * x^2) * (Q 110)^3 := by ring
      _ ≤ Q 110 * (Q 110)^3 :=
        mul_le_mul_of_nonneg_right (coefficient hx k) (by positivity)
      _ = _ := by ring
  exact (le_div_iff₀ (by norm_num : (0 : Hy ℝ) < 20000)).mpr
    (le_of_sq_le_sq hsq (by positivity))

theorem upper {m : Hy ℝ} (hd : 0 < d) (hs : 0 < s) (a : ¬locPrice.Tiny (s/d))
    (h : ledgerD.EqMod (y/d) v) (hm : 0 ≤ m) (hm' : m ≤ Q 110)
    (e : W1.Grow locPrice.v (v^2) ((m+1)^3)) :
    y ≤ s * (Q 110)^2 / 10000 := by
  have hi := mod_inv_of_nontiny a
  have he := tiny_mul_mod (down_price (down_tier h)) hi
  have herr : (y/d - v) * (s/d)⁻¹ ≤ 1 := by
    exact (le_abs_self _).trans (by simpa only [pow_zero, inv_one] using (tiny_iff.mp he 0).le)
  have hmain := growth_bound hi hm hm' e
  have hr : y / s ≤ (Q 110)^2 / 10000 := by
    rw [show y / s = (y/d - v) * (s/d)⁻¹ + v * (s/d)⁻¹ by field_simp; ring]
    have hw : (20000 : Hy ℝ) ≤ Q 110 := le_trans (by norm_num) n_large
    have hw' : (20000 : Hy ℝ)^2 ≤ (Q 110)^2 := pow_le_pow_left₀ (by norm_num) hw _
    linarith only [herr, hmain, hw']
  calc
    y ≤ (Q 110)^2 / 10000 * s := (div_le_iff₀ hs).mp hr
    _ = _ := by ring

end Sizes
end ReefObstruction
end
