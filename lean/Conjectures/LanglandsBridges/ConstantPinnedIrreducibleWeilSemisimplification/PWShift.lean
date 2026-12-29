import Mathlib

/-! Generalized eigenspaces of the forward shift. We record weight rescaling on the
span of these eigenspaces by extending the corresponding linear map on their direct
sum. In particular finite differences can handle powers of nonsemisimple matrices. -/

noncomputable section
namespace PW.Shift
variable {k : Type} [Field k]

def op (k : Type) [Field k] : Module.End k (ℕ → k) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev delta (u : k) : Module.End k (ℕ → k) := op k - u • 1

abbrev E (u : k) : Submodule k (ℕ → k) := (op k).maxGenEigenspace u

theorem of_delta_mem {u : k} {f : ℕ → k} (hf : delta u f ∈ E u) : f ∈ E u := by
  obtain ⟨r,hr⟩ := ((op k).mem_maxGenEigenspace u _).mp hf
  apply ((op k).mem_maxGenEigenspace u _).mpr
  refine ⟨r+1, ?_⟩
  rw [pow_succ, mul_apply_eq_comp]
  exact hr

theorem const_mem (x : k) : (fun _ : ℕ => x) ∈ E 1 := by
  apply of_delta_mem
  have h : delta 1 (fun _ : ℕ => x) = 0 := by
    funext n
    change x - 1 * x = 0
    ring
  rw [h]
  exact (E 1).zero_mem

theorem mul_mem {u v : k} {f g : ℕ → k} (hf : f ∈ E u) (hg : g ∈ E v) :
    f * g ∈ E (u*v) := by
  obtain ⟨r,hr⟩ := ((op k).mem_maxGenEigenspace u _).mp hf
  obtain ⟨s,hs⟩ := ((op k).mem_maxGenEigenspace v _).mp hg
  clear hf hg
  induction r generalizing s f g with
  | zero =>
    rw [pow_zero,one_apply_eq_self] at hr
    rw [hr, zero_mul]
    exact (E _).zero_mem
  | succ r ihr =>
    rw [pow_succ,mul_apply_eq_comp] at hr
    induction s generalizing g with
    | zero =>
      rw [pow_zero,one_apply_eq_self] at hs
      rw [hs, mul_zero]
      exact (E _).zero_mem
    | succ s ihs =>
      have hs' : (delta v ^ s) (delta v g) = 0 := by
        rw [pow_succ,mul_apply_eq_comp] at hs
        exact hs
      apply of_delta_mem
      have he : delta (u*v) (f*g) =
          delta u f * delta v g + v • (delta u f * g) + u • (f * delta v g) := by
        funext n
        change f (n+1)*g (n+1) - (u*v)*(f n*g n) =
          (f (n+1) - u*f n)*(g (n+1) - v*g n) +
          v*((f (n+1)-u*f n)*g n) + u*(f n*(g (n+1)-v*g n))
        ring
      rw [he]
      apply (E _).add_mem
      · exact (E _).add_mem (ihr hr _ hs') ((E _).smul_mem _ (ihr hr _ hs))
      · exact (E _).smul_mem _ (ihs hs')

theorem rescale (χ : k → k) :
    ∃ D : Module.End k (ℕ → k), ∀ u f, f ∈ E u → D f = χ u • f := by
  classical
  have hi : Function.Injective (DirectSum.coeLinearMap (E (k:=k))) :=
    (op k).independent_maxGenEigenspace.dfinsupp_lsum_injective
  obtain ⟨b,hb⟩ := (DirectSum.coeLinearMap (E (k:=k))).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let D := DirectSum.toModule k k (ℕ → k) (M := fun i => ↥(E i))
    (fun i => χ i • (E i).subtype)
  refine ⟨D.comp b, ?_⟩
  intro u f hf
  let z := DirectSum.lof k k (fun i => ↥(E i)) u ⟨f,hf⟩
  have hz : DirectSum.coeLinearMap (E (k:=k)) z = f :=
    DirectSum.coeLinearMap_lof E u ⟨f,hf⟩
  have hz' : b f = z := by
    rw [← hz, ← LinearMap.comp_apply, hb]
    rfl
  rw [LinearMap.comp_apply, hz']
  unfold D z
  rw [DirectSum.toModule_lof]
  rfl

/-- A sequence and the value obtained by weighting its generalized eigenmodes and
evaluating at zero. The inductive presentation makes this relation multiplicative
without any assumption that the ambient sequence space is a direct sum. -/
inductive Packet (v : k → ℚ) (d : ℕ) (a : kˣ) : (ℕ → k) → k → Prop where
  | pure {f : ℕ → k} {u : k} (z : ℤ) (hu : u ≠ 0) (hz : (z : ℚ) = v u * d)
      (hf : f ∈ E u) : Packet v d a f ((a ^ z : kˣ).val * f 0)
  | add {f g : ℕ → k} {x y : k} (hf : Packet v d a f x) (hg : Packet v d a g y) :
      Packet v d a (f+g) (x+y)

namespace Packet

variable {v : k → ℚ} {d : ℕ} {a : kˣ} {f g : ℕ → k} {x y : k}

theorem zero_of_eq_zero (hf : Packet v d a f x) (h : f = 0) : x = 0 := by
  obtain ⟨D,hD⟩ := rescale fun u : k => (a ^ (v u * d).num : kˣ).val
  have he : D f 0 = x := by
    clear h
    induction hf with
    | @pure f u z hu hz hf =>
      rw [hD _ _ hf, Pi.smul_apply, smul_eq_mul, ← hz, Rat.num_intCast]
    | add _ _ hf hg =>
      rw [map_add, Pi.add_apply,hf,hg]
  rw [← he,h,map_zero]
  rfl

variable (hv : ∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y)
include hv

theorem const (c : k) : Packet v d a (fun _ => c) c := by
  have h : v 1 = 0 := by
    have hh := hv 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at hh
    exact (add_eq_left.mp hh.symm)
  simpa using pure (a:=a) (v:=v) (d:=d) 0 one_ne_zero (by simp [h]) (const_mem c)

theorem mul (hf : Packet v d a f x) (hg : Packet v d a g y) :
    Packet v d a (f*g) (x*y) := by
  induction hf with
  | add _ _ hf hg =>
    rw [add_mul, add_mul]
    exact hf.add hg
  | @pure f u z hu hz hf =>
    induction hg with
    | add _ _ hg hh =>
      rw [mul_add, mul_add]
      exact hg.add hh
    | @pure g w t hw ht hg =>
      have ht' : ((z+t : ℤ) : ℚ) = v (u*w) * d := by
        rw [Int.cast_add, hz, ht, hv u w hu hw, add_mul]
      have h := pure (a:=a) (v:=v) (d:=d) (z+t) (mul_ne_zero hu hw) ht' (mul_mem hf hg)
      rw [zpow_add, Units.val_mul, Pi.mul_apply, mul_mul_mul_comm] at h
      exact h

theorem sum {ι : Type} (s : Finset ι) (F : ι → ℕ → k) (Y : ι → k)
    (h : ∀ i ∈ s, Packet v d a (F i) (Y i)) :
    Packet v d a (∑ i ∈ s, F i) (∑ i ∈ s, Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact const hv 0
  | @insert i s hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (hs (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Packet
end PW.Shift
