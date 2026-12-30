import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Base

namespace GS03
noncomputable section
open Finset TH GS03Support
open scoped Classical

def Apart (S : Finset ℕ) (q : ℕ) := ∀ i ∈ S, ∀ j ∈ S, i < j → i+256*q < j

def prev (S : Finset ℕ) (x : ℕ) := (S.filter fun i => i ≤ x).sup id

lemma prev_le (S : Finset ℕ) (x : ℕ) : prev S x ≤ x :=
  Finset.sup_le fun _ hi => (mem_filter.mp hi).2

lemma le_prev {S : Finset ℕ} {i x : ℕ} (hi : i ∈ S) (hx : i ≤ x) : i ≤ prev S x :=
  le_sup (f := id) (mem_filter.mpr ⟨hi,hx⟩)

lemma prev_mono (S : Finset ℕ) {x y : ℕ} (h : x ≤ y) : prev S x ≤ prev S y :=
  Finset.sup_le fun _ hi => le_prev (mem_filter.mp hi).1 ((mem_filter.mp hi).2.trans h)

lemma prev_skip {S : Finset ℕ} {x : ℕ} (h : x ∉ S) : prev S x = prev S (x-1) := by
  refine le_antisymm (Finset.sup_le ?_) (prev_mono _ (Nat.sub_le ..))
  intro i hi
  obtain ⟨hi,hix⟩ := mem_filter.mp hi
  change i ≤ prev S (x-1)
  exact le_prev hi (by have : i ≠ x := fun e => h (e ▸ hi); omega)

variable {N q B J : ℕ} {F : Locations} {U : Finset ℕ}

theorem sites (hd : Dense N B F U) (hb : 256*q ≤ B) (hj : J ≤ N) :
    ∃ S : Finset ℕ, Apart S q ∧ (∀ i ∈ S, i % 12 = 0 ∧ Disjoint U (F i)) ∧
      ∀ x ≤ J, x ≤ prev S x + 3*B := by
  let A := (Icc 1 J).filter fun i => i % 12 = 0 ∧ Disjoint U (F i)
  let V := A.powerset.filter fun S => Apart S q
  have hn : V.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),by simp [Apart]⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image V card hn
  obtain ⟨hS,hs⟩ := mem_filter.mp hS
  have hsa := mem_powerset.mp hS
  refine ⟨S,hs,fun i hi => (mem_filter.mp (hsa hi)).2,?_⟩
  intro x hx
  by_contra! h
  obtain ⟨y,hy,hy',hr,hu⟩ := hd (prev S x+B) (by omega)
  have hyA : y ∈ A := mem_filter.mpr ⟨mem_Icc.mpr (by omega),hr,hu⟩
  have hyS : y ∉ S := fun hyS => by have := le_prev hyS (show y ≤ x by omega); omega
  have hsep : ∀ i ∈ S, i+256*q < y ∨ y+256*q < i := by
    intro i hi
    by_cases hix : i ≤ x
    · have := le_prev hi hix
      omega
    · omega
  have hap : Apart (insert y S) q := by
    intro i hi j hj hij
    rcases mem_insert.mp hi with he|hi₁ <;> rcases mem_insert.mp hj with he'|hj₁
    · omega
    · have := hsep j hj₁; omega
    · have := hsep i hi₁; omega
    · exact hs i hi₁ j hj₁ hij
  have hc := hmax (insert y S) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hyA hsa),hap⟩)
  rw [card_insert_of_notMem hyS] at hc
  omega

private lemma short_range {u v : ℕ} {f : Seq} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i ∈ Icc 1 J, |f i| ≤ c) (hu : u ≤ v) (hv : v ≤ J)
    (hd : v ≤ u + 4*B) (hsmall : c * (4*(B:ℝ)) ≤ q) :
    |mass f v - mass f u| ≤ q := by
  rw [← tail_mass f hu]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => c) ?_).trans ?_)
  · intro i hi
    rw [mem_Ioc] at hi
    exact hf i (mem_Icc.mpr (by omega))
  · rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,mul_comm]
    exact (mul_le_mul_of_nonneg_left (show ((v-u:ℕ):ℝ) ≤ 4*B by
      exact_mod_cast (show v-u ≤ 4*B by omega)) hc).trans hsmall

private lemma floor_step {q x y : ℝ} (hq : 0 < q) (h : |x-y| ≤ q) :
    Dig ((⌊x/q⌋:ℝ) - ⌊y/q⌋) := by
  have hi : x/q ≤ y/q+1 := by
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ hq]
    linarith only [(abs_le.mp h).2]
  have hj : y/q ≤ x/q+1 := by
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ hq]
    linarith only [(abs_le.mp h).1]
  have h₁ := Int.floor_le_floor hi
  have h₂ := Int.floor_le_floor hj
  rw [Int.floor_add_one] at h₁ h₂
  have h₃ : ⌊x/q⌋ - ⌊y/q⌋ = 0 ∨ ⌊x/q⌋ - ⌊y/q⌋ = 1 ∨ ⌊x/q⌋ - ⌊y/q⌋ = -1 := by omega
  unfold Dig
  exact_mod_cast h₃

theorem place {c : ℝ} {f : Seq} (hd : Dense N B F U) (hb : 256*q ≤ B)
    (hq : 0 < q) (hj : J ≤ N) (hc : 0 ≤ c) (hf : ∀ i ∈ Icc 1 J, |f i| ≤ c)
    (hsmall : c * (4*(B:ℝ)) ≤ q) :
    ∃ H : Seq, Close J q H f 2 ∧ Sparse q H 1 ∧ (∀ i ∈ Icc 1 J, Dig (H i)) ∧
      (∀ i, H i ≠ 0 → i % 12 = 0 ∧ Disjoint U (F i)) := by
  obtain ⟨S,hs,hm,hcvr⟩ := sites hd hb hj
  let v (x : ℕ) : ℝ := ⌊mass f (prev S x)/(q:ℝ)⌋
  let H (x : ℕ) := v x - v (x-1)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hmem (i : ℕ) (hi : H i ≠ 0) : i ∈ S := by
    by_contra hn
    unfold H v at hi
    rw [prev_skip hn,sub_self] at hi
    exact hi rfl
  have he (x : ℕ) : mass H x = v x := by
    induction x with
    | zero => simp [mass,v,show prev S 0 = 0 by have := prev_le S 0;omega]
    | succ x ih => rw [mass_step,ih]; unfold H; rw [Nat.add_sub_cancel]; ring
  refine ⟨H,?_,?_,?_,fun i hi => hm i (hmem i hi)⟩
  · intro x hx
    rw [he]
    have hl : v x * (q:ℝ) ≤ mass f (prev S x) :=
      (le_div_iff₀ hq').mp (Int.floor_le _)
    have hu : mass f (prev S x) < (v x+1) * (q:ℝ) :=
      (div_lt_iff₀ hq').mp (Int.lt_floor_add_one _)
    have h := abs_le.mp (short_range hc hf (prev_le S x) hx
      (show x ≤ prev S x + 4*B by have := hcvr x hx; omega) hsmall)
    rw [abs_le]; constructor <;> linarith only [h,hl,hu,hq']
  · intro u v' hv
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    obtain ⟨hj,h₂⟩ := mem_filter.mp hj
    rw [mem_Ioc] at hi hj
    rcases lt_trichotomy i j with h|h|h
    · have := hs i (hmem i h₁) j (hmem j h₂) h; omega
    · exact h
    · have := hs j (hmem j h₂) i (hmem i h₁) h; omega
  · intro i hi
    rw [mem_Icc] at hi
    refine floor_step hq' ?_
    refine short_range hc hf (prev_mono S (Nat.sub_le i 1)) ((prev_le S i).trans hi.2) ?_ hsmall
    have := hcvr (i-1) (by omega)
    have := prev_le S i
    omega

end
end GS03
