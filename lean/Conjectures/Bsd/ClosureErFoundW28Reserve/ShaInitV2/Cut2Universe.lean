import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut1Universe
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Saturation

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Universe-independent sequence extensions and legality.
   Adapted from openai/math, RankCircuits.NSA.{Saturation,LegalRules,Present}
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
universe u v

theorem extend_seqU {I : Obj.{u}} (x : ℕ → I) :
    ∃ f : ArrU HNat I, ∀ n, evalU f (std n) = x n := by
  classical
  obtain ⟨j,hj⟩ := Stage.sequence_bound fun n => support (payload (x n))
  choose d hd using fun n => support_le (hj n)
  let a (i : Sample) := (d 0 i).type
  have hi : Rep j I a := by
    apply rep_obj.mpr
    change I.token = tok (g j (d 0))
    rw [hd, tok_payload]
  let y (n : ℕ) (i : Sample) : a i :=
    if t : (d n i).type = a i then cast t (d n i).val else (d 0 i).val
  have hy (n : ℕ) : Rep j (x n) (y n) := by
    have e : (fun i => (d n i).type) =ᶠ[base j] a := by
      apply geq.mp
      change tok (g j (d n)) = _
      rw [hd, tok_payload, rep_obj.mp hi]
    unfold Rep
    rw [← hd]
    refine geq.mpr (e.mono fun i he => ?_)
    change d n i = D.mk (a i) (y n i)
    simp only [y, dite_eq_left he]
    exact (D.mk.injEq ..).mpr ⟨he,(cast_heq he (d n i).val).symm⟩
  obtain ⟨f,hf⟩ := ((rep_std j ℕ).arrU hi).exists_represented (fun i n => y n i)
  exact ⟨f,fun n => (Rep.evalU (rep_std j ℕ) hi hf (rep_std j n)).unique (hy n)⟩

theorem extend_fixedU {α : Type u} (x : ℕ → Hy α) :
    ∃ f : ArrU HNat (fixed α), ∀ n, evalU f (std n) = x n := extend_seqU x

end Conjectures.Bsd.ShaAvArenaV2.NSA

namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
universe u v w

theorem legal_evalU_const {A : Obj.{u}} {B : Obj.{v}} (f : ArrU A B) :
    Legal (evalU f) := legal_of_internalMap ⟨f,rfl⟩

theorem saturationU {I : Obj.{u}} (P : ℕ → I → Prop) (hp : ∀ n, Legal (P n))
    (h : ∀ n, ∃ x, ∀ m ≤ n, P m x) : ∃ x, ∀ m, P m x := by
  choose a ha using h
  obtain ⟨f,hf⟩ := extend_seqU a
  obtain ⟨v,hv⟩ := horizon_values
  obtain ⟨i,hi⟩ := sat_small (fun n (i : HFin W1.horizonN) => P n (evalU f (ieval v i)))
    (fun n => legal_fun fun _ _ hx =>
      (hp n).map ((legal_evalU_const f).map ((legal_ieval_const v).map hx)))
    (fun n => by
      obtain ⟨i,e⟩ := hv n
      exact ⟨i, fun m hm => by rw [e, hf]; exact ha n m hm⟩)
  exact ⟨_,hi⟩

theorem saturation_ipredU {I : Obj.{u}} (P : ℕ → ArrU I (fixed Prop))
    (h : ∀ n, ∃ x, ∀ m ≤ n, Truth (evalU (P m) x)) :
    ∃ x, ∀ m, Truth (evalU (P m) x) :=
  saturationU _ (fun n => IsPredicateU.legal ⟨P n,fun _ => Iff.rfl⟩) h

theorem legal_internal_nonempty : Legal (fun A : Obj.{u} => Nonempty A) := by
  apply legal_fun
  intro I A hA
  have e (a : Obj.{u}) : Nonempty a = Truth (Lift.map Nonempty a) := by
    obtain ⟨s,v,hv⟩ := exists_rep_hy a
    exact propext ((Transfer.tr_nonempty a v hv).trans (rep_truth (Lift.rep_map Nonempty hv)).symm)
  simp_rw [e]
  exact legal_truth.map (Lift.plot_map Nonempty hA)

theorem legal_internal_eq : Legal (fun (A : Obj.{u}) (x y : A) => x = y) := by
  have e {A : Obj.{u}} (x y : A) :
      (x = y) = Truth (Lift.map₂ Eq (ibox x) (ibox y)) := by
    obtain ⟨s,a,b,ha,hb⟩ := pair_rep_hy (ibox x) (ibox y)
    exact propext ((show x = y ↔ ibox x = ibox y from
      ⟨congrArg ibox,ibox_inj⟩).trans ((ha.eq_iff hb).trans
      (rep_truth (Lift.rep_map₂ Eq ha hb)).symm))
  apply legal_fun
  intro I A _
  apply plot_fun
  intro J r x hx
  apply plot_fun
  intro K t y hy
  simp_rw [e]
  exact legal_truth.map (Lift.plot_map₂ Eq (plot_ibox (hx.reindex t)) (plot_ibox hy))

section
variable {I : Obj.{u}} {α : I → Type v} {β : I → Type w}
    {S : Space} [∀ i, Law (α i) S] (R : ∀ i, α i → β i → Prop)

theorem legal_family_presentU (b : ∀ i, β i) (a : ∀ i, α i)
    (ha : Legal a) (h : ∀ i, R i (a i) (b i)) :
    letI : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
    Legal b := by
  let : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
  exact legal_fun fun _ r hr =>
    (plot_present (fun j => R (r j)) _).mpr ⟨_,ha.map hr,fun _ => h _⟩

theorem legal_family_present_iffU [TestableU I] (b : ∀ i, β i) :
    letI : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
    Legal b ↔ ∃ a : ∀ i, α i, Legal a ∧ ∀ i, R i (a i) (b i) := by
  let : ∀ i, Law (β i) S.witness := fun i => Law.present (R i)
  refine ⟨?_,fun ⟨_,ha,h⟩ => legal_family_presentU R _ _ ha h⟩
  intro hb
  obtain ⟨J,r,s,e⟩ := TestableU.exists_retract (A:=I)
  have hr : Plot (fun j : J => evalU r j) := (plot_internalU _).mpr ⟨r,rfl⟩
  obtain ⟨a,ha,h⟩ := (plot_present (fun j => R (evalU r j)) _).mp (hb.map hr)
  let P (k : I → I) := ∃ f : ∀ i, α (k i), Legal f ∧ ∀ i, R (k i) (f i) (b (k i))
  have p : P (fun i => evalU r (evalU s i)) :=
    ⟨fun i => a (evalU s i),legal_fun fun _ _ hx =>
      ha.asLegal.map ((legal_evalU_const s).map hx),fun _ => h _⟩
  rw [funext e] at p
  exact p

end
end Conjectures.Bsd.ShaInitialV2.W2
