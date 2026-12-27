import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X02Empirical
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Scripts
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
import Conjectures.Bsd.ShaAvJetsComplete.M09aGrowth
import Conjectures.Bsd.ShaAvJetsComplete.M09d2OpDiv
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
namespace Conjectures.Bsd.ErXtrClean.XTR
open ScaleExt
private def belongs (x s : D.{0}) : Prop :=
  ∃ h : s.type = Finset x.type, x.val ∈ cast h s.val

private theorem belongs_mk {A : Type} (x : A) (s : Finset A) :
    belongs ⟨A,x⟩ ⟨Finset A,s⟩ = (x ∈ s) := by simp [belongs]

private theorem memMap {A : Obj.{0}} (x : A) (s : HFinset A) :
    HFinset.mem x s ↔ (G.map₂ belongs (payload x) (payload s)).1 = (gc Prop True).1 := by
  let st := obj_single_tok A
  have ha := st.choose_spec.choose_spec
  let ps := exists_pay ((tok_payload s).trans (finsetTok ha))
  let r := ps.choose
  let ss := ps.choose_spec.choose
  let px := exists_pay ((tok_payload x).trans (atStage ha r))
  let q := px.choose
  let xs := px.choose_spec.choose
  have hs : payload s = pay r.stage ss := ps.choose_spec.choose_spec.symm
  have hx : payload x = pay q.stage xs := px.choose_spec.choose_spec.symm
  have eq : G.map₂ belongs (payload x) (payload s) =
      g q.stage (fun k => xs k ∈ ss (q k)) :=
    (congrArg₂ (G.map₂ belongs) hx (payAt hs q)).trans
      (congrArg (g q.stage) (funext fun k => belongs_mk (xs k) (ss (q k))))
  rw [eq]
  change Truth (germ q.stage (fun k => xs k ∈ ss (q k))) ↔ _
  unfold Truth germ
  rw [Equiv.apply_symm_apply]

theorem memPay {I : Obj.{0}} {j : Stage} {A : Sample → Type}
    {x : I} {s : HFinset I} {xs : ∀ k, A k} {ss : ∀ k, Finset (A k)}
    (hx : payload x = pay j xs) (hs : payload s = pay j ss) :
    HFinset.mem x s ↔ ∀ᶠ k in base j, xs k ∈ ss k := by
  have eq : G.map₂ belongs (payload x) (payload s) = g j (fun k => xs k ∈ ss k) :=
    (congrArg₂ (G.map₂ belongs) hx hs).trans
      (congrArg (g j) (funext fun k => belongs_mk (xs k) (ss k)))
  rw [memMap,eq]
  change (↑((fun k => xs k ∈ ss k) ∘ trim j) : Germ full Prop) =
    ↑((fun _ => True) ∘ trim Stage.first) ↔ _
  rw [Germ.coe_eq]
  change (∀ᶠ w in full, (xs (trim j w) ∈ ss (trim j w)) = True) ↔
    ∀ᶠ w in full, xs (trim j w) ∈ ss (trim j w)
  simp only [eq_iff_iff,iff_true]

def ceilR (x : Hy ℝ) := hintToReal (hyMap (fun y : ℝ => ⌈y⌉) x)

theorem le_ceilR (x : Hy ℝ) : x ≤ ceilR x := by
  obtain ⟨j,f,rfl⟩ := hy_single_germ x
  rw [ceilR,hintToReal,hyMap_germ,hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => Int.le_ceil _)

private def grid (r : ℤ) := (Finset.Icc (-r) r).image (fun i : ℤ => (i : ℝ))

private theorem grid_card {r : ℤ} (h : 0 ≤ r) : ((grid r).card : ℝ) ≤ (r : ℝ) + r + 1 := by
  apply le_trans (Nat.cast_le.mpr Finset.card_image_le)
  rw [Int.card_Icc]
  have e : ((r + 1 - -r).toNat : ℤ) = r + 1 - -r := by omega
  exact_mod_cast (show ((r + 1 - -r).toNat : ℤ) ≤ r + r + 1 by omega)

private theorem grid_le {r : ℤ} {x : ℝ} (h : x ∈ grid r) : |x| ≤ (r : ℝ) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨l,u⟩ := Finset.mem_Icc.mp hi
  exact abs_le.mpr ⟨by exact_mod_cast l,by exact_mod_cast u⟩

theorem int_neg (r : Hy ℤ) : hintToReal (-r) = -hintToReal r := by
  obtain ⟨j,f,rfl⟩ := hy_single_germ r
  change hyMap (fun i : ℤ => (i : ℝ)) (hyMap (fun a : ℤ => -a) _) = hyMap (fun a : ℝ => -a) (hintToReal _)
  rw [hintToReal,hyMap_germ,hyMap_germ,hyMap_germ,hyMap_germ]
  simp only [Int.cast_neg]

theorem integer_grain {H : Scale} {r : Hy ℤ} (nn : 0 ≤ r) (mr : H.Mod (hintToReal r)) :
    ∃ s : W3.Grain H, HFinset.mem (hintToReal r) s.points ∧
      HFinset.mem (-hintToReal r) s.points ∧
      ∀ x : Hy ℝ, -hintToReal r ≤ x → x ≤ hintToReal r → HFinset.mem (ceilR x) s.points := by
  classical
  obtain ⟨j,f,rfl⟩ := hy_single_germ r
  have z : (0 : Hy ℤ) = germ j (fun _ => 0) := (germ_const _ _).symm
  rw [z] at nn
  have hn := (hyPred₂_iff (· ≤ ·)).mp nn
  let s := pack (finsetTok (fixedTok ℝ j)) (fun k => grid (f k))
  have hs : payload s = pay j (fun k => grid (f k)) := payPack _ _
  have e : hintToReal (germ j f) = germ j (fun k => (f k : ℝ)) := hyMap_germ _ _ _
  have neg : -hintToReal (germ j f) = germ j (fun k => -(f k : ℝ)) := by
    rw [e]
    exact hyMap_germ (fun x : ℝ => -x) _ _
  have plus := payFixed (hintToReal (germ j f)) e
  have minus := payFixed (-hintToReal (germ j f)) neg
  have top := (memPay plus hs).mpr (hn.mono fun k h =>
    Finset.mem_image.mpr ⟨f k,Finset.mem_Icc.mpr ⟨neg_le_self h,le_rfl⟩,rfl⟩)
  have bot := (memPay minus hs).mpr (hn.mono fun k h =>
    Finset.mem_image.mpr ⟨-f k,Finset.mem_Icc.mpr ⟨le_rfl,neg_le_self h⟩,Int.cast_neg _⟩)
  have light : Light H s := by
    have b := mod_add (mod_add mr mr) (mod_one H)
    obtain ⟨n,h⟩ := mod_iff.mp b
    refine ⟨mod_iff.mpr ⟨n,le_trans ?_ h⟩⟩
    rw [cardPay (fixedTok ℝ j) hs,hnatToReal,hyMap_germ,e]
    have one : (1 : Hy ℝ) = germ j (fun _ => 1) := (germ_const _ _).symm
    have add (a b : Sample → ℝ) : germ j a + germ j b = germ j (fun k => a k + b k) :=
      hyMap₂_germ (· + ·) _ _ _
    have p : (0 : Hy ℝ) ≤ germ j (fun k => ((grid (f k)).card : ℝ)) := by
      rw [show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    rw [abs_of_nonneg p,one,add,add]
    exact le_trans ((hyPred₂_iff (· ≤ ·)).mpr (hn.mono fun _ hi => grid_card hi)) (le_abs_self _)
  have mg : ∀ {x : Hy ℝ}, HFinset.mem x s → H.Mod x := by
    intro x h
    obtain ⟨q,xs,hx⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ j))
    have he := (memPay (x := (show fixed ℝ from x)) hx.symm (payAt hs q)).mp h
    obtain ⟨n,u⟩ := mod_iff.mp mr
    refine mod_iff.mpr ⟨n,le_trans ?_ u⟩
    rw [fixedPay (x := (show fixed ℝ from x)) hx.symm,fixedPay (payAt plus q)]
    apply le_trans _ (le_abs_self _)
    apply abs_le.mpr
    constructor
    · change hyMap (fun a : ℝ => -a) _ ≤ _
      rw [hyMap_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (he.mono fun _ l => (abs_le.mp (grid_le l)).1)
    · exact (hyPred₂_iff (· ≤ ·)).mpr (he.mono fun _ l => (abs_le.mp (grid_le l)).2)
  refine ⟨⟨s,light,⟨_,top⟩,mg⟩,top,bot,?_⟩
  intro x l u
  obtain ⟨q,xs,hx⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ j))
  have ex := fixedPay (x := (show fixed ℝ from x)) hx.symm
  rw [ex,fixedPay (payAt minus q)] at l
  rw [ex,fixedPay (payAt plus q)] at u
  have ec : ceilR x = germ q.stage (fun k => ((⌈xs k⌉ : ℤ) : ℝ)) := by
    rw [ceilR,ex,hintToReal,hyMap_germ,hyMap_germ]
  apply (memPay (payFixed (show fixed ℝ from ceilR x) ec) (payAt hs q)).mpr
  filter_upwards [(hyPred₂_iff (· ≤ ·)).mp l,(hyPred₂_iff (· ≤ ·)).mp u] with k hk h'
  refine Finset.mem_image.mpr ⟨⌈xs k⌉,Finset.mem_Icc.mpr ⟨?_,Int.ceil_le.mpr h'⟩,rfl⟩
  exact_mod_cast (hk.trans (Int.le_ceil (xs k)))

end Conjectures.Bsd.ErXtrClean.XTR
end
