import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Sigma
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Evaluation

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, RankCircuits.NSA.Legal,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit

instance testable_sigma (I : Obj.{0}) (A : ArrU I (fixed (Type 0)))
    [ha : Testable I] [hb : ∀ i, Testable (evalU A i)] : Testable (ISigma A) := by
  let c := sumChart A
  have hf : ∀ᶠ k in base c.j, ∀ i, Finite (c.b k i) :=
    (Transfer.tr_all I c.a (fun i => IsHFinite (evalU A i)) (fun k i => Finite (c.b k i))
      c.hi (fun _ r _ hv => (c.fibre (t:=r) hv).finite)).mp (fun i => (hb i).finite)
  have hfin := (c.hi.finite.mp ha.finite).and hf
  change Testable c.Z
  refine ⟨c.hz.finite.mpr (hfin.mono ?_),?_⟩
  · rintro k ⟨h1,h2⟩
    infer_instance
  by_cases e : Nonempty I
  · have ex : ∃ i : I, hcard c.Z ≤ hcard I * hcard (evalU A i) := by
      refine (Transfer.tr_ex I c.a (fun i => hcard c.Z ≤ hcard I * hcard (evalU A i))
        (fun k i => Nat.card (Sigma (c.b k)) ≤ Nat.card (c.a k) * Nat.card (c.b k i))
        c.hi ?_).mpr ?_
      · exact fun i r v hv =>
          (c.hz.card.reidx r).le_nat ((c.hi.card.reidx r).mul_nat (c.fibre (t:=r) hv).card)
      · refine (hfin.and ((Transfer.tr_nonempty _ _ c.hi).mp e)).mono ?_
        rintro k ⟨⟨h1,h2⟩,hne⟩
        let := Fintype.ofFinite (c.a k)
        obtain ⟨i,hi⟩ := Finite.exists_max (fun i => Nat.card (c.b k i))
        refine ⟨i,?_⟩
        rw [Nat.card_sigma]
        calc
          _ ≤ ∑ _j : c.a k, Nat.card (c.b k i) := Finset.sum_le_sum (fun j _ => hi j)
          _ = _ := by simp [Nat.card_eq_fintype_card]
    obtain ⟨i,h⟩ := ex
    rw [← hcard_prod] at h
    obtain ⟨n,hn⟩ := (testable_prod I (evalU A i)).card
    exact ⟨n,h.trans hn⟩
  · have h0 : hcard c.Z = std 0 := by
      apply (c.hz.card.eq_iff (rep_std c.j 0)).mpr
      refine ((Transfer.tr_not _ _ (Transfer.tr_nonempty _ _ c.hi)).mp e).mono ?_
      intro k hk
      have : IsEmpty (Sigma (c.b k)) := ⟨fun z => hk ⟨z.1⟩⟩
      simp
    exact ⟨0,by rw [underN,h0,pow_zero]; exact std_le.mpr (Nat.zero_le 1)⟩

theorem plot_ipack {I : Probe} {A B : I → Obj.{0}} [ht : ∀ i, Testable (A i)]
    {f : ∀ i, A i → B i} (hA : Plot A) (hB : Plot B) (hf : Plot f) :
    Plot (fun i => ipack (f i)) := by
  obtain ⟨a,rfl⟩ := (plot_internalU (I:=I) (A:=fixed (Type 0)) A).mp hA
  obtain ⟨b,rfl⟩ := (plot_internalU (I:=I) (A:=fixed (Type 0)) B).mp hB
  let c := sumChart a
  let z (w : ISigma a) := f (ISigma.fst w) (ISigma.snd w)
  have hl : Legal (fun w : ISigma a => ibox (z w)) := by
    apply legal_fun
    intro J y hy
    have h1 : Plot (fun j => ISigma.fst (y j)) := (legal_of_internalMap ISigma.fst_internal).map hy
    have h2 : Plot (fun j => ISigma.snd (y j)) := ISigma.snd_internal.comp hy.internalU
    exact plot_ibox ((hf.asLegal.map h1).app h2)
  obtain ⟨r,β,hb⟩ := (c.hi.arrU (rep_std c.j (Type 0))).exists_rep b
  obtain ⟨s,g,hg⟩ := unbox_family (B:=fun w : ISigma a => evalU b (ISigma.fst w))
    (x:=z) (c.hz.reidx r) (fun k w => β k w.1) (fun w q wv hw =>
      Rep.evalU ((c.hi.reidx r).reidx q) (rep_std q.stage (Type 0)) (hb.reidx q)
        (c.fst_rep (t:=r.comp q) hw)) hl.internalU
  change InternalMap (fun i => ibox (ipack (f i)))
  let d := r.comp s
  refine InternalMap.of_rep (c.hi.reidx d) (rep_std s.stage D.{0})
    (fun k i => D.mk (c.b (d k) i → β (s k) i) (fun x => g k ⟨i,x⟩)) ?_
  intro i q iv hi
  have htA := c.fibre (t:=d.comp q) hi
  have htB := Rep.evalU ((c.hi.reidx d).reidx q) (rep_std q.stage (Type 0)) ((hb.reidx s).reidx q) hi
  obtain ⟨p,hp⟩ := (htA.arr htB).exists_represented (fun k x => g (q k) ⟨iv k,x⟩)
  have e : ipack (f i) = p := by
    apply arr_ext
    intro x
    rw [ipack_apply (hf.legal i)]
    obtain ⟨u,xv,hx⟩ := htA.exists_rep x
    have hm := c.pack_rep (t:=(d.comp q).comp u) (hi.reidx u) hx
    have he := hg (ISigma.mk i x) (q.comp u) (fun k => ⟨iv (u k),xv k⟩) hm
    have hv := Rep.eval (htA.reidx u) (htB.reidx u) (hp.reidx u) hx
    apply ibox_inj
    have heq : ibox (z (ISigma.mk i x)) = ibox (f i x) :=
      ISigma.apply_mk (fun j t => ibox (f j t)) i x
    exact heq.symm.trans (Rep.unique (rep_ibox.mpr he) (rep_ibox.mpr hv))
  rw [e]
  exact rep_ibox.mpr hp

section
variable {I : Probe} {A : I → Obj.{0}} [∀ i, Testable (A i)] {p : ∀ i, A i → Prop}

theorem plot_ppred (hA : Plot A) (hp : Plot p) : Plot (fun i => ppred (p i)) := by
  have hB : Plot (fun _ : I => fixed Prop) := by
    apply (plot_internalU (A:=fixed (Type 0)) _).mpr
    exact InternalMap.const _ _
  exact plot_ipack (f:=fun i x => std (p i x)) hA hB
    (plot_fun fun _ r _ h => legal_std_prop.map ((hp.reindex r).app h))

theorem plot_internal_forall (hA : Plot A) (hp : Plot p) :
    Plot (fun i => ∀ x, p i x) := by
  have e : (fun i => ∀ x, p i x) = fun i => iAll (ppred (p i)) :=
    funext fun i => propext ((iAll_iff _).trans
      (forall_congr' fun _ => mem_ppred (hp.legal i) _)).symm
  rw [e]
  exact plot_iAll hA (plot_ppred hA hp)

theorem plot_internal_exists (hA : Plot A) (hp : Plot p) :
    Plot (fun i => ∃ x, p i x) := by
  have e : (fun i => ∃ x, p i x) = (fun i => ¬ ∀ x, ¬p i x) := by simp
  rw [e]
  exact legal_not.map (plot_internal_forall (p:=fun i x => ¬p i x) hA
    (plot_fun fun _ r _ h => legal_not.map ((hp.reindex r).app h)))
end
end Conjectures.Bsd.ShaInitialV2.W2
