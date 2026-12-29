import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.EndMass

-- SPDX-License-Identifier: Apache-2.0
/- Splitting the two classes of endpoints before the divisibility argument. -/
namespace TilingPlane
open Function
open scoped Classical
noncomputable section

variable {A I : Type} [Fintype I]

def endPos (W : Width) (a b : I → ℕ) (j : Bool × Bool × I) : ℝ :=
  if j.1 then (a j.2.2 : ℝ) + (if j.2.1 then 0 else W.a)
  else (b j.2.2 : ℝ) + (if j.2.1 then W.a else 1)

def endCoef (j : Bool × Bool × I) : ℤ := if j.2.1 then 1 else -1

omit [Fintype I] in
lemma endPos_le (W : Width) (a b : I → ℕ) (j : Bool × Bool × I) :
    W.w (endPos W a b j) ≤ 1 := by
  obtain ⟨t,d,i⟩ := j
  cases t <;> cases d <;> simp [endPos,W.on_nat,W.split,W.unit]

variable {W : Width} {F : Row A} {a b : I → ℕ} {C : ℤ}

lemma FlatBars.spread_zero (hb : FlatBars W F a b C) (x : ℝ) :
    spread (endPos W a b) endCoef F.atPoint x = 0 := by
  have he := hb.jumps x
  unfold Row.places at he
  simp only [spread,Fintype.sum_prod_type,Fintype.sum_bool,endPos,endCoef,
    Bool.false_eq_true, ↓reduceIte,one_mul,neg_one_mul,add_zero,Finset.sum_neg_distrib]
  simp_rw [← sub_sub,sub_right_comm x (_ : ℝ) W.a,sub_right_comm x (_ : ℝ) 1]
  linarith

lemma FlatBars.equal (hb : FlatBars W F a b C) {s : ℝ}
    (hp : F.repeats s) (hs : 0 < s) (hc : 0 < C) (x : ℝ) :
    F.places a x = F.places b x := by
  have hw : AddSubgroup.zmultiples s ≤ W.w.ker :=
    AddSubgroup.zmultiples_le.mpr (hb.pitch hp hs hc)
  have ht : ∀ v ∈ AddSubgroup.zmultiples s, ∀ z, F.atPoint (z+v) = F.atPoint z := by
    intro v hv
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
    exact (F.atPoint_period hp).zsmul n
  have hk := peak_mod _ _ (F.atPoint_sparse hs hp) ht hb.spread_zero W.w hw
    1 (endPos_le W a b) (x+W.a)
  simp [Fintype.sum_prod_type,endPos,endCoef,W.on_nat,W.split,
    W.unit, add_sub_add_right_eq_sub] at hk
  unfold Row.places
  linarith

lemma FlatBars.unit_period (hb : FlatBars W F a b C) {s : ℝ}
    (hp : F.repeats s) (hs : 0 < s) (hc : 0 < C) (x : ℝ) :
    F.places a x = F.places a (x-1) := by
  have h := hb.jumps x
  rw [← hb.equal hp hs hc,← hb.equal hp hs hc] at h
  linarith

theorem FlatBars.divides [Nonempty I] (hb : FlatBars W F a b C) {s : ℝ}
    (hp : F.repeats s) (hs : 0 < s) (hc : 0 < C)
    (h₀ : ∀ g : ℕ → ℤ, ∑ i, g (a i % 14) = 15 * ∑ j ∈ Finset.range 14, g j)
    (h₁ : ∀ i, 14 ∣ b i) : 14 ∣ C := by
  have e := hb.equal hp hs hc
  have h := F.places_step a b h₀ h₁ e (hb.unit_period hp hs hc)
  have k (x : ℝ) : 14 ∣ F.places b x := by rw [← e]; exact h x
  rw [← hb 0]
  exact dvd_add (F.load_divisible a h _ _ _) (F.load_divisible b k _ _ _)

end
end TilingPlane
