import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Diagonal
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2LegalRules

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, RankCircuits.NSA.{Saturation,Legal},
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   Restrict a sequence of witnesses to the testable horizon and use the
   simultaneous diagonal for internal predicates on that single probe. -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel

theorem idx_large (n : ℕ) : std n ≤ W1.idx := by
  rw [← germ_const Stage.first n]
  exact (hyPred₂_iff (· ≤ ·) (y := Sample.idx)).mpr (idx_large_at .first n)

theorem horizonN_gt (n : ℕ) : std n < W1.horizonN := by
  rw [← germ_const Stage.first n, W1.horizonN]
  exact (hyPred₂_iff (· < ·)).mpr ((idx_large_at .first (n+1)).mono fun _ h =>
    lt_of_lt_of_le (Nat.lt_succ_self n) (h.trans (le_max_left ..)))

instance testable_horizon : Testable (HFin W1.horizonN) :=
  ⟨(inferInstance : HFinite (HFin W1.horizonN)).out, 1, by
    rw [hcard_hFin, underN, pow_one]⟩

/-- A single internal map out of the horizon contains all standard indices. -/
theorem horizon_values :
    ∃ u : Arr (HFin W1.horizonN) HNat, ∀ n : ℕ, ∃ i, ieval u i = std n := by
  classical
  obtain ⟨j,v,hv⟩ := hy_single_germ W1.horizonN
  have ht (n : ℕ) : ∀ᶠ k in base j, n < v k := by
    have h := horizonN_gt n
    rw [← hv, ← germ_const j n] at h
    exact (hyPred₂_iff (· < ·)).mp h
  obtain ⟨r,_,hr⟩ := reindex_of_eventually (ht 0)
  have hn : Rep j W1.horizonN v := hv ▸ rep_germ j v
  have hi := hn.fin.reidx r
  have hb := rep_std r.stage ℕ
  obtain ⟨u,hu⟩ := (hi.arr hb).exists_represented (fun _ i => i.val)
  refine ⟨u,fun n => ?_⟩
  have hl : ∀ᶠ i in base r.stage, n < v (r i) := by
    have e := (hn.reidx r).unique (rep_germ r.stage (fun i => v (r i)))
    have h := horizonN_gt n
    rw [e, ← germ_const r.stage n] at h
    exact (hyPred₂_iff (· < ·)).mp h
  let y (i : Sample) : Fin (v (r i)) := if e : n < v (r i) then ⟨n,e⟩ else ⟨0,hr i⟩
  obtain ⟨i,hyi⟩ := hi.exists_represented y
  refine ⟨i, ((Rep.eval hi hb hu hyi).eq_iff (rep_std r.stage n)).mpr ?_⟩
  exact hl.mono fun k hk => by simp only [y, dif_pos hk]

variable {A B : Obj.{0}}

theorem arr_nonempty (f : A → B) : Nonempty (Arr A B).El := by
  by_cases h : Nonempty A
  · exact ⟨iconst A (f h.some)⟩
  · exact ⟨(internalMap_iff.mp (InternalMap.empty h f)).choose⟩

def ipack (f : A → B) : Arr A B := by
  classical
  exact if h : IsInternal f then h.choose else (arr_nonempty f).some

theorem ipack_apply_of_internal {f : A → B} (h : IsInternal f) (a : A) :
    ieval (ipack f) a = f a := by
  rw [ipack, dif_pos h]
  exact (congrFun h.choose_spec a).symm

theorem ipack_apply [Testable A] {f : A → B} (h : Legal f) (a : A) :
    ieval (ipack f) a = f a := ipack_apply_of_internal h.internal _

def ppred (p : A → Prop) : IPred A := ipack (fun x => std (p x))

theorem mem_ppred [Testable A] {p : A → Prop} (hp : Legal p) (a : A) :
    a ∈ ppred p ↔ p a := by
  change Truth (ieval (ipack (fun x => std (p x))) a) ↔ p a
  rw [ipack_apply_of_internal ((predicate_iff _).mp hp.predicate), truth_std]

def iAll (p : IPred A) : Prop := ∀ x, x ∈ p

theorem iAll_iff (p : IPred A) : iAll p ↔ ∀ x, x ∈ p := Iff.rfl

theorem sat_small [Testable A] (P : ℕ → A → Prop) (hp : ∀ n, Legal (P n))
    (h : ∀ n, ∃ x, ∀ m ≤ n, P m x) : ∃ x, ∀ m, P m x := by
  obtain ⟨x,hx⟩ := saturation_ipred (fun m => ppred (P m)) (fun n => by
    obtain ⟨a,ha⟩ := h n
    exact ⟨a,fun m hm => (mem_ppred (hp m) a).mpr (ha m hm)⟩)
  exact ⟨x, fun m => (mem_ppred (hp m) x).mp (hx m)⟩

theorem saturation {I : Obj.{0}} (P : ℕ → I → Prop) (hp : ∀ n, Legal (P n))
    (h : ∀ n, ∃ x, ∀ m ≤ n, P m x) : ∃ x, ∀ m, P m x := by
  choose a ha using h
  obtain ⟨f,hf⟩ := extend_seq a
  obtain ⟨u,hu⟩ := horizon_values
  obtain ⟨i,hi⟩ := sat_small (fun n (i : HFin W1.horizonN) => P n (ieval f (ieval u i)))
    (fun n => legal_fun fun _ _ hx =>
      (hp n).map ((legal_ieval_const f).map ((legal_ieval_const u).map hx)))
    (fun n => by
      obtain ⟨i,e⟩ := hu n
      exact ⟨i, fun m hm => by rw [e, hf]; exact ha n m hm⟩)
  exact ⟨_,hi⟩

theorem overspill {p : Hy ℕ → Prop} (hp : Legal p) (h : ∀ n, p (std n)) :
    ∃ k, p k ∧ ∀ n, std n ≤ k := by
  have hl (n : ℕ) : Legal (fun k : Hy ℕ => p k ∧ std n ≤ k) := by
    apply legal_fun
    intro I x hx
    exact (legal_and.map (hp.map hx)).app
      (legal_truth.map (Lift.plot_map₂ (fun a b : ℕ => a ≤ b) (legal_auto (std n)).plot hx))
  obtain ⟨k,hk⟩ := saturation (I := HNat) _ hl (fun n => by
    refine ⟨std n,fun m hm => ⟨h n,?_⟩⟩
    rw [← germ_const Stage.first m, ← germ_const Stage.first n]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => hm))
  exact ⟨k,(hk 0).1, fun n => (hk n).2⟩

end Conjectures.Bsd.ShaInitialV2.W2
