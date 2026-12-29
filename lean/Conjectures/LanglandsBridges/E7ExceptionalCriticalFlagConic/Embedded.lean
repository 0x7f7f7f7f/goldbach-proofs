import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Data

noncomputable section
open scoped Classical
namespace EFC

abbrev Raw (K : Type) := (I → K) × (L → K)

variable {K : Type} [Field K] {a : L} {S : Finset L}

def emb : Space K →ₗ[K] Raw K where
  toFun v := (v.1, coord v)
  map_add' v w := Prod.ext rfl (funext (coord_add v w))
  map_smul' t v := Prod.ext rfl (funext (coord_smul t v))

theorem emb_inj (K : Type) [Field K] : Function.Injective (emb (K := K)) := by
  intro v w h
  exact space_ext (fun i => congrArg (fun y : Raw K => y.1 i) h)
    (fun b _ => congrArg (fun y : Raw K => y.2 b) h)

namespace Frozen

def basis (K : Type) [Field K] (a : L) : Raw K :=
  (0, fun b => if b = a then 1 else 0)

def act (a : L) (v : Raw K) : Raw K :=
  let m := ∑ i : I, ((D a (e i) + D (e i) a : ℤ) : K) * v.1 i
  ((fun i : I => -(a i : K) * v.2 (-a)),
    (fun b : L =>
      (if b = a then -m else 0) +
      (if D b b = 1 ∧ D (b - a) (b - a) = 1 then
        (if D a (b - a) % 2 = 0 then (1 : K) else -1) * v.2 (b - a)
      else 0)))

def step (v : Raw K) (p : L × K) : Raw K :=
  v + p.2 • act p.1 v + (p.2 ^ 2 * v.2 (-p.1)) • basis K p.1

def flag (v : Raw K) : Prop :=
  ∃ (w : List (L × K)) (r : K), r ≠ 0 ∧ (∀ p ∈ w, Rt p.1) ∧
    v = r • w.foldl step (basis K (-theta))

end Frozen

def FrozenCrit (S : Finset L) (l u : L → K) (d : K) (v : Raw K) : Prop :=
  Frozen.flag v ∧
    (∑ i : Fin 6, v.2 (e i.castSucc)) + (∑ a ∈ S, l a * v.2 (-a)) = 0 ∧
    (∑ i : Fin 6, Frozen.act (-(e i.castSucc)) v) + (∑ a ∈ S, l a • Frozen.act a v) = 0 ∧
    d * v.2 (-beta) + (∑ a ∈ S, u a * v.2 (-a)) = 0

private theorem emb_rv (ha : Rt a) : emb (rv K a) = Frozen.basis K a := by
  refine Prod.ext rfl (funext ?_)
  intro b
  change coord (rv K a) b = if b = a then 1 else 0
  by_cases hb : Rt b
  · exact coord_rv K a hb
  · have hn : b ≠ a := fun h => hb (h.symm ▸ ha)
    rw [coord_not _ hb, ite_eq_right hn]

theorem emb_last (K : Type) [Field K] :
    emb (last K) = ((0, fun b => if b = e 6 then (1 : K) else 0) : Raw K) :=
  emb_rv (rt_e 6)

private theorem emb_root (ha : Rt a) (v : Space K) :
    emb (rootOp K a v) = Frozen.act a (emb v) := by
  refine Prod.ext (funext ?_) (funext ?_)
  · intro i
    change -(coord v (-a) * (a i : K)) = -(a i : K) * coord v (-a)
    rw [neg_mul, mul_comm]
  · intro b
    change coord (rootOp K a v) b = (if b = a then -charge a v.1 else 0) +
      (if Rt b ∧ Rt (b - a) then sign K a (b - a) * coord v (b - a) else 0)
    by_cases hb : Rt b
    · rw [coord_rootOp _ _ hb]
      by_cases hc : Rt (b - a)
      · simp [hb, hc]
      · simp [hc, coord_not _ hc]
    · have hn : b ≠ a := fun h => hb (h.symm ▸ ha)
      simp [hb, hn, coord_not _ hb]

private theorem emb_step (p : L × K) (hp : Rt p.1) (v : Space K) :
    emb (x p.1 p.2 v) = Frozen.step (emb v) p := by
  rw [x_apply, smul_smul, map_add, map_add, map_smul, map_smul, emb_root hp, emb_rv hp]
  rfl

private theorem emb_word (w : List (L × K)) (hw : ∀ p ∈ w, Rt p.1) (v : Space K) :
    emb (w.foldl (fun z p => x p.1 p.2 z) v) = w.foldl Frozen.step (emb v) := by
  induction w generalizing v with
  | nil => rfl
  | cons p t ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (fun q hq => hw q (List.mem_cons_of_mem _ hq)),
      emb_step p (hw p (by simp))]

private theorem frozen_flag_iff (v : Raw K) :
    Frozen.flag v ↔ ∃ w, flag w ∧ v = emb w := by
  have hs : emb (start K) = Frozen.basis K (-theta) :=
    emb_rv (rt_neg (by decide +kernel : Rt theta))
  constructor
  · rintro ⟨word, r, hr, hw, rfl⟩
    refine ⟨_, ⟨word, r, hr, hw, rfl⟩, ?_⟩
    rw [map_smul, emb_word word hw, hs]
  · rintro ⟨_, ⟨word, r, hr, hw, rfl⟩, rfl⟩
    refine ⟨word, r, hr, hw, ?_⟩
    rw [map_smul, emb_word word hw, hs]

private theorem emb_ad (hS : table S) (l : L → K) (v : Space K) :
    emb (ad (A S l) v) =
      (∑ i : Fin 6, Frozen.act (-(e i.castSucc)) (emb v)) +
      (∑ a ∈ S, l a • Frozen.act a (emb v)) := by
  rw [A, f, rad, ad_add, ad_sum, ad_sum, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.sum_apply, map_add, map_sum, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hi := rt_neg (rt_e i.castSucc)
    rw [ad_rv K hi, emb_root hi]
  · apply Finset.sum_congr rfl
    intro a ha
    have hr := ((hS a).mp ha).1
    rw [ad_smul, ad_rv K hr, LinearMap.smul_apply, map_smul, emb_root hr]

theorem crit_raw (hS : table S) (l u : L → K) (d : K) (v : Raw K) :
    FrozenCrit S l u d v ↔ ∃ w, crit S l u d w ∧ v = emb w := by
  rw [FrozenCrit, frozen_flag_iff]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz, hc, hj⟩
    refine ⟨w, ⟨hw, hz, ?_, hj⟩, rfl⟩
    apply emb_inj K
    rw [emb_ad hS, hc, map_zero]
  · rintro ⟨w, ⟨hw, hz, hc, hj⟩, rfl⟩
    refine ⟨⟨w, hw, rfl⟩, hz, ?_, hj⟩
    rw [← emb_ad hS, hc, map_zero]

end EFC
