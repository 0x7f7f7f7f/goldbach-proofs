import Mathlib


namespace KTFlag
open Submodule Finset
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

lemma point (p : V →ₗ[K] K) (U : Submodule K V) (h : ¬ U ≤ p.ker) :
    ∃ x ∈ U, p x = 1 := by
  have hn : ∃ y ∈ U, p y ≠ 0 := by
    by_contra! hc
    exact h fun y hy => LinearMap.mem_ker.mpr (hc y hy)
  obtain ⟨y,hy,he⟩ := hn
  exact ⟨(p y)⁻¹ • y, U.smul_mem _ hy, by simp [he]⟩

lemma up_down (p : V →ₗ[K] K) (T : Submodule K V) (ht : T ≤ p.ker)
    (x : V) (hx : p x = 1) : (T ⊔ K ∙ x) ⊓ p.ker = T := by
  refine le_antisymm ?_ (le_inf le_sup_left ht)
  intro y hy
  obtain ⟨z,hz,w,hw,eq⟩ := Submodule.mem_sup.mp hy.1
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have h := LinearMap.mem_ker.mp hy.2
  rw [← eq, map_add, LinearMap.mem_ker.mp (ht hz),map_smul,hx] at h
  have ha : a = 0 := by simpa using h
  simpa [← eq,ha] using hz

lemma down_up (p : V →ₗ[K] K) (U : Submodule K V) (x : V)
    (hx : x ∈ U) (he : p x = 1) : (U ⊓ p.ker) ⊔ K ∙ x = U := by
  refine le_antisymm (sup_le inf_le_left ((span_singleton_le_iff_mem _ _).mpr hx)) ?_
  intro y hy
  exact Submodule.mem_sup.mpr ⟨y - p y • x,
    ⟨U.sub_mem hy (U.smul_mem _ hx),LinearMap.mem_ker.mpr (by simp [he])⟩,
    _,Submodule.mem_span_singleton.mpr ⟨p y,rfl⟩,sub_add_cancel ..⟩

lemma rk (p : V →ₗ[K] K) (U : Submodule K V) (h : ¬ U ≤ p.ker) :
    Module.finrank K (U ⊓ p.ker : Submodule K V) + 1 = Module.finrank K U := by
  obtain ⟨x,hx,he⟩ := point p U h
  have hn : x ∉ U ⊓ p.ker := fun e => one_ne_zero (he.symm.trans (LinearMap.mem_ker.mp e.2))
  rw [← Submodule.finrank_sup_span_singleton hn,down_up p U x hx he]

noncomputable def wt (W U : Submodule K V) : ℤ :=
  let r := Module.finrank K W - Module.finrank K U
  (-1 : ℤ)^r * (Fintype.card K : ℤ)^(r.choose 2)

variable [Fintype V]

noncomputable def plane (p : V →ₗ[K] K) (U : Submodule K V) : Finset V := by
  classical
  exact univ.filter fun x => x ∈ U ∧ p x = 1

lemma mem_plane {p : V →ₗ[K] K} {U : Submodule K V} {x : V} :
    x ∈ plane p U ↔ x ∈ U ∧ p x = 1 := by
  classical
  simp [plane]

lemma size (p : V →ₗ[K] K) (U : Submodule K V) (h : ¬ U ≤ p.ker) :
    (plane p U).card = Fintype.card K ^ Module.finrank K (U ⊓ p.ker : Submodule K V) := by
  classical
  obtain ⟨x,hx,he⟩ := point p U h
  let A := U ⊓ p.ker
  let f : A → ↥(plane p U) := fun a =>
    ⟨a.val+x, mem_plane.mpr ⟨U.add_mem a.property.1 hx,
      by rw [map_add, LinearMap.mem_ker.mp a.property.2,he,zero_add]⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b e
      exact Subtype.ext (add_right_cancel (show a.val + x = b.val + x from congrArg Subtype.val e))
    · intro a
      obtain ⟨ha,ha'⟩ := mem_plane.mp a.property
      exact ⟨⟨a.val-x, U.sub_mem ha hx,LinearMap.mem_ker.mpr (by simp [ha',he])⟩,
        Subtype.ext (sub_add_cancel a.val x)⟩
  rw [← Fintype.card_coe,← Fintype.card_congr (Equiv.ofBijective f bij)]
  exact Module.card_eq_pow_finrank (K := K) (V := A)

lemma shift (p : V →ₗ[K] K) (U W : Submodule K V) (h : ¬ U ≤ p.ker) (hu : U ≤ W) :
    ((plane p U).card : ℤ) * wt W (U ⊓ p.ker) =
      -((plane p W).card : ℤ) * wt W U := by
  have hw : ¬ W ≤ p.ker := fun e => h (hu.trans e)
  have hr := rk p U h
  have hs := rk p W hw
  have hle := Submodule.finrank_mono hu
  let r := Module.finrank K W - Module.finrank K U
  have e : Module.finrank K W - Module.finrank K (U ⊓ p.ker : Submodule K V) = r+1 := by
    unfold r; omega
  have a : Module.finrank K (W ⊓ p.ker : Submodule K V) =
      Module.finrank K (U ⊓ p.ker : Submodule K V) + r := by unfold r; omega
  have b : (r+1).choose 2 = r + r.choose 2 := by
    simpa using Nat.choose_succ_succ r 1
  rw [size p U h, size p W hw, a]
  simp only [wt,e,b,Nat.cast_mul,Nat.cast_pow,pow_add,pow_one]
  unfold r
  ring

variable [Fintype (Submodule K V)] [DecidableLE (Submodule K V)]

lemma cancel (S W : Submodule K V) (hlt : S < W) :
    (∑ U : Submodule K V with S ≤ U ∧ U ≤ W, wt W U) = 0 := by
  classical
  have hh : ∃ x ∈ W, x ∉ S := by
    by_contra! h
    exact hlt.not_ge fun x hx => h x hx
  obtain ⟨v,hv,hn⟩ := hh
  obtain ⟨p,hp,hps⟩ := Submodule.exists_le_ker_of_notMem hn
  have hw : ¬ W ≤ p.ker := fun h => hp (LinearMap.mem_ker.mp (h hv))
  let L := univ.filter fun U : Submodule K V => S ≤ U ∧ U ≤ W
  let A := L.filter fun U => U ≤ p.ker
  let B := L.filter fun U => ¬ U ≤ p.ker
  have ma (U : Submodule K V) : U ∈ A ↔ (S ≤ U ∧ U ≤ W) ∧ U ≤ p.ker := by simp [A,L]
  have mb (U : Submodule K V) : U ∈ B ↔ (S ≤ U ∧ U ≤ W) ∧ ¬ U ≤ p.ker := by simp [B,L]
  have forx (x : V) (hx : x ∈ plane p W) :
      (∑ U ∈ B with x ∈ U, wt W (U ⊓ p.ker)) = ∑ T ∈ A, wt W T := by
    obtain ⟨hxw,he⟩ := mem_plane.mp hx
    have add (T : Submodule K V) (ht : T ∈ A) : T ⊔ K ∙ x ∈ B.filter (fun U => x ∈ U) := by
      obtain ⟨⟨hst,htw⟩,htk⟩ := (ma _).mp ht
      have hxx : x ∈ T ⊔ K ∙ x := (span_singleton_le_iff_mem _ _).mp le_sup_right
      refine mem_filter.mpr ⟨(mb _).mpr ⟨⟨hst.trans le_sup_left, sup_le htw
        ((span_singleton_le_iff_mem _ _).mpr hxw)⟩,?_⟩,hxx⟩
      exact fun h => one_ne_zero (he.symm.trans (LinearMap.mem_ker.mp (h hxx)))
    have cut (U : Submodule K V) (hu : U ∈ B.filter (fun U => x ∈ U)) : U ⊓ p.ker ∈ A := by
      obtain ⟨⟨hsu,huw⟩,_⟩ := (mb _).mp (mem_filter.mp hu).1
      exact (ma _).mpr ⟨⟨le_inf hsu hps,inf_le_left.trans huw⟩,inf_le_right⟩
    exact Finset.sum_bij' (fun U _ => U ⊓ p.ker) (fun T _ => T ⊔ K ∙ x)
      cut add (fun U hu => down_up p U x (mem_filter.mp hu).2 he)
      (fun T ht => up_down p T ((ma _).mp ht).2 x he) (fun _ _ => rfl)
  have fix (U : Submodule K V) (hu : U ∈ B) :
      (plane p W).filter (fun x => x ∈ U) = plane p U := by
    have le := ((mb _).mp hu).1.2
    ext x
    simp only [mem_filter,mem_plane]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨le h.1,h.2⟩,h.1⟩⟩
  have key : ((plane p W).card : ℤ) * (∑ T ∈ A, wt W T) =
      -((plane p W).card : ℤ) * ∑ U ∈ B, wt W U := by
    calc
      _ = ∑ _x ∈ plane p W, ∑ T ∈ A, wt W T := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ x ∈ plane p W, ∑ U ∈ B with x ∈ U, wt W (U ⊓ p.ker) :=
        sum_congr rfl fun x hx => (forx x hx).symm
      _ = _ := by
        simp_rw [sum_filter]
        rw [sum_comm,Finset.mul_sum]
        apply sum_congr rfl
        intro U hu
        rw [← sum_filter,fix U hu,sum_const,nsmul_eq_mul]
        exact shift p U W ((mb _).mp hu).2 ((mb _).mp hu).1.2
  have pos : ((plane p W).card : ℤ) ≠ 0 := by
    rw [size p W hw]
    positivity
  change (∑ U ∈ L, wt W U) = 0
  rw [← sum_filter_add_sum_filter_not L (fun U => U ≤ p.ker)]
  apply mul_left_cancel₀ pos
  rw [mul_add,mul_zero]
  change ((plane p W).card : ℤ) * (∑ U ∈ A, wt W U) + _ = 0
  rw [key,neg_mul]
  exact neg_add_cancel _


end KTFlag

theorem Conjectures.Liuxiv.FlagKoszulInversion : (∀ (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype (Submodule K V)] [DecidableLE (Submodule K V)]
    (f : Submodule K V → ℤ) (W : Submodule K V),
  let q : ℤ := Fintype.card K
  let Z := fun U : Submodule K V => ∑ S : Submodule K V with S ≤ U, f S
  (∑ U : Submodule K V with U ≤ W,
    let r := Module.finrank K W - Module.finrank K U
    (-1 : ℤ) ^ r * q ^ (r.choose 2) * Z U) = f W) := by
  classical
  intro K V _ _ _ _ _ _ _ f W
  let : Finite V := Module.finite_of_finite K
  let : Fintype V := Fintype.ofFinite V
  change (∑ U : Submodule K V with U ≤ W, KTFlag.wt W U *
    (∑ S : Submodule K V with S ≤ U, f S)) = f W
  have kernel (S : Submodule K V) :
      (∑ U : Submodule K V with S ≤ U ∧ U ≤ W, KTFlag.wt W U) =
        if S = W then 1 else 0 := by
    by_cases eq : S = W
    · subst S
      rw [if_pos rfl]
      rw [Finset.sum_eq_single W]
      · simp [KTFlag.wt]
      · intro U hU hne
        exact (hne (le_antisymm (Finset.mem_filter.mp hU).2.2 (Finset.mem_filter.mp hU).2.1)).elim
      · simp
    rw [if_neg eq]
    by_cases le : S ≤ W
    · exact KTFlag.cancel S W (lt_of_le_of_ne le eq)
    · apply Finset.sum_eq_zero
      intro U hU
      exact (le ((Finset.mem_filter.mp hU).2.1.trans (Finset.mem_filter.mp hU).2.2)).elim
  trans ∑ U : Submodule K V with U ≤ W, ∑ S : Submodule K V,
    if S ≤ U then KTFlag.wt W U * f S else 0
  · apply Finset.sum_congr rfl
    intro U _
    rw [Finset.mul_sum,Finset.sum_filter]
  rw [Finset.sum_comm]
  trans ∑ S : Submodule K V, (if S = W then (1 : ℤ) else 0) * f S
  · apply Finset.sum_congr rfl
    intro S _
    rw [← kernel S,Finset.sum_mul,Finset.sum_filter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro U _
    by_cases a : S ≤ U <;> by_cases b : U ≤ W <;> simp [a,b]
  · simp
