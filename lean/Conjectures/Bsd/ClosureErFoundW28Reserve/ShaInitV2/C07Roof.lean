import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07HPrime

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/Square/Roof.lean and NSA/{HMeasure,RSum}.lean.
   Membership and cardinality use the same representing family of finite sets. -/
noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2
open Filter Conjectures.Bsd.ShaAvArenaV2.NSA Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit

namespace Cut7
open scoped Classical

private def dynMem (x s : D.{0}) : Prop :=
  if h : s.type = Finset x.type then x.val ∈ cast h s.val else False

private theorem dynMem_mk {A : Type} (x : A) (s : Finset A) :
    dynMem ⟨A,x⟩ ⟨Finset A,s⟩ = (x ∈ s) := by simp [dynMem]

theorem mem_map {I : Obj.{0}} (x : I) (s : HFinset I) :
    x ∈ s ↔ Truth ((germEquiv Prop).symm (G.map₂ dynMem (payload x) (payload s))) := by
  classical
  let t := obj_single_tok I
  let j := t.choose
  let α := t.choose_spec.choose
  have hI : I.token = g j α := t.choose_spec.choose_spec
  have hS : (HFinset I).token = g j (fun k => Finset (α k)) := by
    rw [HFinset, obj₁, Obj.token_ofToken, hI]; rfl
  let ps := exists_pay ((tok_payload s).trans hS)
  let rs := ps.choose
  let sv := ps.choose_spec.choose
  let pi := exists_pay ((tok_payload x).trans (hI.trans (g_reidx rs α).symm))
  let ri := pi.choose
  let iv := pi.choose_spec.choose
  have hx : payload x = pay ri.stage iv := pi.choose_spec.choose_spec.symm
  have hs : payload s = pay ri.stage (fun k => sv (ri k)) :=
    ps.choose_spec.choose_spec.symm.trans (pay_reidx ri sv).symm
  rw [hx,hs]
  exact iff_of_eq (congrArg (fun g0 => Truth ((germEquiv Prop).symm g0))
    (congrArg (g ri.stage) (funext fun i => dynMem_mk (iv i) (sv (ri i)))).symm)

theorem mem_at {I : Obj.{0}} {x : I} {s : HFinset I} {j : Stage} {α : Sample → Type}
    {xs : ∀ k, α k} {ss : ∀ k, Finset (α k)}
    (hx : payload x = pay j xs) (hs : payload s = pay j ss) :
    x ∈ s ↔ ∀ᶠ k in base j, xs k ∈ ss k := by
  rw [mem_map, hx, hs]
  simp only [pay, G.map₂_g, dynMem_mk]
  change Truth (germ j (fun k => xs k ∈ ss k)) ↔ _
  unfold Truth
  rw [germ, Equiv.apply_symm_apply]
  change (↑((fun i => xs i ∈ ss i) ∘ trim j) : Germ full Prop) =
    ↑((fun _ => True) ∘ trim Stage.first) ↔ _
  rw [Germ.coe_eq]
  change (∀ᶠ w in full, (xs (trim j w) ∈ ss (trim j w)) = True) ↔
    ∀ᶠ w in full, xs (trim j w) ∈ ss (trim j w)
  simp only [eq_iff_iff, iff_true]

private def dynCard (A : Type) (s : D.{0}) : ℕ :=
  if h : s.type = Finset A then (cast h s.val : Finset A).card else 0

private theorem dynCard_mk {A : Type} (s : Finset A) :
    dynCard A (D.mk _ s) = s.card := by simp [dynCard]

theorem card_map {I : Obj.{0}} (s : HFinset I) :
    HFinset.card s = (germEquiv ℕ).symm (G.map₂ dynCard I.token (payload s)) := by
  classical
  let t := obj_single_tok I
  let j := t.choose
  let α := t.choose_spec.choose
  have hI : I.token = g j α := t.choose_spec.choose_spec
  have hS : (HFinset I).token = g j (fun k => Finset (α k)) := by
    rw [HFinset, obj₁, Obj.token_ofToken, hI]; rfl
  let ps := exists_pay ((tok_payload s).trans hS)
  let rs := ps.choose
  let sv := ps.choose_spec.choose
  have hs : payload s = pay rs.stage sv := ps.choose_spec.choose_spec.symm
  rw [hI, ← g_reidx rs α, hs]
  change germ rs.stage (fun k => (sv k).card) = _
  exact congrArg (germ rs.stage) (funext fun i => (dynCard_mk (sv i)).symm)

theorem card_at {I : Obj.{0}} {s : HFinset I} {j : Stage} {α : Sample → Type}
    {ss : ∀ k, Finset (α k)} (hi : I.token = g j α) (hs : payload s = pay j ss) :
    HFinset.card s = germ j (fun k => (ss k).card) := by
  rw [card_map, hi, hs]
  exact congrArg (germ j) (funext fun i => dynCard_mk (ss i))

theorem fixed_at (A : Type) (j : Stage) : (fixed A).token = g j (fun _ => A) := by
  change germEquiv Type (std A) = _
  rw [← germ_const j A]
  exact (germEquiv Type).apply_symm_apply _

theorem finset_at (A : Type) (j : Stage) :
    (HFinset (fixed A)).token = g j (fun _ => Finset A) := by
  rw [HFinset, obj₁, Obj.token_ofToken, fixed_at A j]
  rfl

theorem elem_at {A : Type} (j : Stage) (x : Sample → A) :
    payload (I := fixed A) (germ j x) = pay j x := by
  change (payCEquiv A (germEquiv A (germ j x))).1 = _
  rw [germ,Equiv.apply_symm_apply]
  rfl

theorem light_subset {G : W1.Scale} {A : Type} [Nonempty A] {s t : HFinset (fixed A)}
    (h : ∀ ⦃x : Hy A⦄, x ∈ s → x ∈ t) (ht : Light G t) : Light G s := by
  classical
  obtain ⟨r,a,ha⟩ := exists_pay ((tok_payload s).trans (finset_at A Stage.first))
  obtain ⟨q,b,hb⟩ := exists_pay ((tok_payload t).trans (finset_at A r.stage))
  let j := q.stage
  let u : Sample → Finset A := fun k => a (q k)
  have hs : payload s = pay j u := ha.symm.trans (pay_reidx q a).symm
  have ht' : payload t = pay j b := hb.symm
  have he : ∀ᶠ k in base j, u k ⊆ b k := by
    apply (Ultrafilter.eventually_or (f := uf.map (trim j))).mp
      (Eventually.of_forall fun k => Classical.em (u k ⊆ b k)) |>.resolve_right
    intro hn
    have sel (k : Sample) : ∃ x : A, ¬ u k ⊆ b k → x ∈ u k ∧ x ∉ b k := by
      by_cases hsub : u k ⊆ b k
      · exact ⟨Classical.arbitrary A,fun h0 => (h0 hsub).elim⟩
      · obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp hsub
        exact ⟨x,fun _ => ⟨hx,hx'⟩⟩
    choose x hx using sel
    have hx1 := hn.mono (fun k hk => (hx k hk).1)
    have hx2 := (mem_at (elem_at j x) ht').mp (h ((mem_at (elem_at j x) hs).mpr hx1))
    obtain ⟨k,hk,hk'⟩ := (hn.and hx2).exists
    exact (hx k hk).2 hk'
  obtain ⟨n,hn⟩ := ScaleExt.mod_iff.mp ht.bound
  constructor
  apply ScaleExt.mod_iff.mpr
  refine ⟨n, le_trans ?_ hn⟩
  rw [card_at (fixed_at A j) hs,card_at (fixed_at A j) ht']
  have l : 0 ≤ hnatToReal (germ j (fun k => (u k).card)) := by
    change hyPred₂ (· ≤ ·) (std (0 : ℝ)) (hyMap (fun n : ℕ => (n : ℝ)) _)
    rw [← germ_const j (0 : ℝ),hyMap_germ]
    exact (hyPred₂_iff _).mpr (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  rw [abs_of_nonneg l]
  apply le_trans _ (le_abs_self _)
  unfold hnatToReal
  rw [hyMap_germ,hyMap_germ]
  exact (hyPred₂_iff (· ≤ ·)).mpr (he.mono fun k hk => Nat.cast_le.mpr (Finset.card_le_card hk))

end Cut7

namespace Roof

variable {G : W1.Scale} (t : Roof G)

theorem gaps_r :
    W1.Much 2 1 t.r.v ∧ W1.Much t.r.v 1 t.h.v ∧ W1.Much t.h.v 1 G.v := by
  have e : (⊥ : W1.Scale).v = 2 := by simp [W1.Scale.v]
  rw [← e]
  exact t.gaps

theorem gaps_h :
    W1.Much t.h.v 1 G.v ∧ W1.Much t.r.v 1 t.h.v ∧ W1.Much 2 1 t.r.v :=
  ⟨t.gaps.2.2,t.gaps.2.1,t.gaps_r.1⟩

instance pays_small : Light t.r t.pays :=
  Cut7.light_subset (A := Nat.Primes) t.pays_subset t.small
instance pays_light : Light G t.pays :=
  Cut7.light_subset (A := Nat.Primes) t.pays_subset t.primes_light

end Roof
end Conjectures.Bsd.ShaInitialV2.W2
