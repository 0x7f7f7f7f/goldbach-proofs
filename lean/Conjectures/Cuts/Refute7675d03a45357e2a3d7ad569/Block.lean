import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Base

namespace GS03
noncomputable section
open Finset TH GS03Support
open scoped Classical

def Bit (x : ℝ) := x = 0 ∨ x = 1

def Ready (h f : Seq) (i : ℕ) := Bit (f i) ∧ Bit (f i + h i)

def Thin (q N : ℕ) (h : Seq) :=
  ∀ u v, v ≤ N → v ≤ u + 256*q → (occupied h u v).card ≤ 8

variable {N q n u v : ℕ} {h : Seq}

private lemma select (hd : ∀ i ∈ Icc 1 N, Dig (h i)) (hs : Thin q N h)
    (hq : 3 ≤ q) (hn : 100 ≤ n) (hn' : n ≤ 200)
    (hv : v ≤ N) (hl : u+n*q ≤ v) (hu : v ≤ u+n*q+q) :
    ∃ f : Seq, (∀ i ∈ Ioc u v, Ready h f i) ∧ (∑ i ∈ Ioc u v, f i) = n ∧
      ∀ x, u ≤ x → x ≤ v → |(q:ℝ)*(∑ i ∈ Ioc u x, f i)-((x:ℝ)-u)| ≤ 256*q := by
  let X := Ioc u v
  let L := X.filter fun i => h i = -1
  let R := X.filter fun i => h i = 1
  have hx : v ≤ u+256*q := by
    have := Nat.mul_le_mul_right q hn'
    omega
  have hc := hs u v hv hx
  have h₁ : L.card ≤ 8 := by
    refine (card_le_card ?_).trans hc
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by rw [he]; norm_num⟩
  have h₂ : R.card ≤ 8 := by
    refine (card_le_card ?_).trans hc
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by rw [he]; norm_num⟩
  have h₃ : L ⊆ X \ R := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨hi,fun hh => ?_⟩
    linarith only [he,(mem_filter.mp hh).2]
  have h₄ : n ≤ (X \ R).card := by
    rw [card_sdiff_of_subset (show R ⊆ X from filter_subset _ _),show X=Ioc u v from rfl,Nat.card_Ioc]
    have := Nat.mul_le_mul_left n hq
    omega
  obtain ⟨Y,hly,hy,hyc⟩ := exists_subsuperset_card_eq h₃ (by omega : L.card ≤ n) h₄
  let f (i : ℕ) : ℝ := if i ∈ Y then 1 else 0
  have hsum : (∑ i ∈ X, f i) = n := by
    have he : X.filter (fun i => i ∈ Y) = Y := by
      ext i; simp only [mem_filter]
      exact ⟨fun hh => hh.2,fun hi => ⟨(mem_sdiff.mp (hy hi)).1,hi⟩⟩
    unfold f
    rw [sum_boole,he,hyc]
  refine ⟨f,?_,hsum,?_⟩
  · intro i hi
    have hi' := mem_Ioc.mp hi
    have hh : Bit (f i) := by unfold f; split <;> simp [Bit]
    refine ⟨hh,?_⟩
    rcases hd i (mem_Icc.mpr (by omega)) with he|he|he
    · rwa [he,add_zero]
    · have hnY : i ∉ Y := fun h => (mem_sdiff.mp (hy h)).2 (mem_filter.mpr ⟨hi,he⟩)
      simp [Bit,f,he,hnY]
    · have hiY : i ∈ Y := hly (mem_filter.mpr ⟨hi,he⟩)
      simp [Bit,f,he,hiY]
  · intro x hl' hu'
    have hp (i : ℕ) : 0 ≤ f i := by unfold f; split <;> norm_num
    have hs₁ : 0 ≤ ∑ i ∈ Ioc u x, f i := sum_nonneg fun i _ => hp i
    have hs₂ : ∑ i ∈ Ioc u x, f i ≤ 200 := by
      refine (sum_le_sum_of_subset_of_nonneg (show Ioc u x ⊆ X from
        Ioc_subset_Ioc le_rfl hu') (fun i _ _ => hp i)).trans ?_
      rw [hsum];exact_mod_cast hn'
    have hxl : (u:ℝ) ≤ x := by exact_mod_cast hl'
    have hxu : (x:ℝ) ≤ (u:ℝ)+256*q := by exact_mod_cast hu'.trans hx
    have hpq := Nat.cast_nonneg (α := ℝ) q
    rw [abs_le]; constructor <;> linarith only [hxl,hxu,hpq,mul_nonneg hpq hs₁,
      mul_le_mul_of_nonneg_left hs₂ hpq]

lemma first_half (hd : ∀ i ∈ Icc 1 N, Dig (h i)) (hs : Thin q N h)
    (hq : 3 ≤ q) (hn : 100 ≤ n) (hv : v ≤ N) (hl : n*q ≤ v) (hu : v ≤ n*q+q) :
    ∃ f : Seq, (∀ i ∈ Icc 1 v, Ready h f i) ∧ mass f v = n ∧
      ∀ x ≤ v, |(q:ℝ)*mass f x - (x:ℝ)| ≤ 256*q := by
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hn' : n ≤ 200
    · obtain ⟨f,hr,hm,hx⟩ := select (u := 0) hd hs hq hn hn' hv (by omega) (by omega)
      have he (x : ℕ) : Ioc 0 x = Icc 1 x := by ext i; simp only [mem_Ioc,mem_Icc];omega
      simp only [he,Nat.cast_zero,sub_zero] at hr hm hx
      exact ⟨f,hr,hm,fun x hh => hx x (Nat.zero_le x) hh⟩
    let p := (n-100)*q
    have he : p+100*q = n*q := by unfold p;rw [← Nat.add_mul,Nat.sub_add_cancel hn]
    obtain ⟨f,hf,hm,hx⟩ := ih (n-100) (by omega) (v := p) (by omega)
      (by omega) le_rfl (by unfold p;omega)
    obtain ⟨g,hg,hg',hg''⟩ := select (u := p) (n := 100) hd hs hq le_rfl
      (by decide) hv (by omega) (by omega)
    let z (i : ℕ) := if i ≤ p then f i else g i
    have hf' (x : ℕ) (hxp : x ≤ p) : mass z x = mass f x := by
      refine sum_congr rfl fun i hi => ite_eq_left ?_
      exact (mem_Icc.mp hi).2.trans hxp
    have hgz (x : ℕ) (hxp : p ≤ x) :
        mass z x = ((n-100:ℕ):ℝ) + ∑ i ∈ Ioc p x, g i := by
      have hgz' : (∑ i ∈ Ioc p x, g i) = mass z x - mass z p := by
        rw [← tail_mass _ hxp]
        exact sum_congr rfl fun i hi => (ite_eq_right (not_le.mpr (mem_Ioc.mp hi).1)).symm
      rw [hgz',hf' _ le_rfl,hm];ring
    refine ⟨z,?_,?_,?_⟩
    · intro i hi
      unfold Ready z
      split
      · exact hf i (mem_Icc.mpr ⟨(mem_Icc.mp hi).1,by assumption⟩)
      · exact hg i (mem_Ioc.mpr ⟨by omega,(mem_Icc.mp hi).2⟩)
    · rw [hgz _ (by omega),hg',← Nat.cast_add,Nat.sub_add_cancel hn]
    · intro x hxl
      rcases le_total x p with h|h
      · rw [hf' x h]; exact hx _ h
      · rw [hgz _ h]
        have ha := hg'' x h hxl
        have hp : (p:ℝ) = ((n-100:ℕ):ℝ)*q := by unfold p;rw [Nat.cast_mul]
        rw [abs_le] at ha ⊢
        constructor <;> linarith only [ha,hp]

end
end GS03
