import Mathlib

section
section
namespace BM
noncomputable section
variable {r : ℕ}
abbrev Grid (r:ℕ) := Fin r → ℕ
def Q (r:ℕ) := {x : Fin r → ℝ | ∀ i, 0 ≤ x i}
def L (w:Fin r → ℚ) (x:Fin r → ℝ) := ∑ i, (w i : ℝ) * x i
def X (n:Grid r) (i:Fin r) := (n i : ℝ)
def tail (μ:Grid r → ℝ) (n:Grid r) := ∑' y, if n ≤ y then μ y else 0
def moment (w:Fin r → ℚ) (q:ℝ) (μ:Grid r → ℝ) (s:ℝ) (n:Grid r) := μ n * q^(s * L w (X n))
def grid (w:Fin r → ℚ) (q:ℝ) (H:(Fin r → ℝ) → ℝ) (s:ℝ) (n:Grid r) :=
  if ∀ i, w i = 0 → n i = 0 then q ^ (s * L w (X n) - H (X n)) else 0
end
end BM
end

section

namespace Opt

theorem linpos : ∀ S : Finset ℝ, ∃ L : ℝ →ₗ[ℚ] ℚ, L 1 = 1 ∧ ∀ t ∈ S, 0 < t → 0 < L t := by
  classical
  intro S
  let ι := Module.Free.ChooseBasisIndex ℚ ℝ
  let b : Module.Basis ι ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  let T := insert 1 (S.filter fun t => 0 < t)
  let U := ⋂ t ∈ T, {f : ι → ℝ | 0 < b.constr ℚ f t}
  have hc (t : ℝ) : Continuous (fun f : ι → ℝ => b.constr ℚ f t) := by
    simp only [Module.Basis.constr_apply,Finsupp.sum,Algebra.smul_def]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have ho : IsOpen U := isOpen_biInter_finset fun t _ => isOpen_lt continuous_const (hc t)
  have hn : U.Nonempty := by
    refine ⟨b,Set.mem_iInter₂.mpr fun t ht => ?_⟩
    have hi : b.constr ℚ (fun i => b i) = LinearMap.id := b.constr_self ℚ LinearMap.id
    change 0 < b.constr ℚ (fun i => b i) t
    rw [hi,LinearMap.id_apply]
    rcases Finset.mem_insert.mp ht with rfl | h
    · exact one_pos
    exact (Finset.mem_filter.mp h).2
  have hd : DenseRange (fun u : ι → ℚ => fun i => (u i : ℝ)) :=
    DenseRange.piMap (X := fun _ : ι => ℚ) (Y := fun _ => ℝ)
      (f := fun _ => ((↑) : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  obtain ⟨u,hu⟩ := hd.exists_mem_open ho hn
  let L := b.constr ℚ u
  have he : b.constr ℚ (fun i => (u i : ℝ)) = (Algebra.linearMap ℚ ℝ).comp L := by
    apply b.ext
    intro i
    simp [L]
  have hp (t : ℝ) (ht : t ∈ T) : 0 < L t := by
    have h : 0 < b.constr ℚ (fun i => (u i : ℝ)) t := Set.mem_iInter₂.mp hu t ht
    rw [he, LinearMap.comp_apply, Algebra.linearMap_apply,eq_ratCast] at h
    exact_mod_cast h
  have h1 := hp 1 (Finset.mem_insert_self _ _)
  refine ⟨(L 1)⁻¹ • L,?_,fun t ht ht' => ?_⟩
  · exact inv_mul_cancel₀ h1.ne'
  exact mul_pos (inv_pos.mpr h1)
    (hp t (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht,ht'⟩)))

end Opt
end

section
namespace BM
open Set

theorem minimum {r : ℕ} (w : Fin r → ℚ) (H : (Fin r → ℝ) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∃ i, 0 < w i) (hc : ContinuousOn H (Q r))
    (hh : ∀ x ∈ Q r, ∀ c : ℝ, 0 ≤ c → H (fun i => c*x i) = c*H x)
    (hn : ∀ x ∈ Q r, x ≠ 0 → 0 < H x) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ (∀ x ∈ Q r, η * (∑ i, x i) ≤ H x) ∧
      (∀ x ∈ Q r, c*L w x ≤ H x) ∧ (∃ x ∈ Q r, L w x = 1 ∧ H x = c) ∧
      IsCompact {x | x ∈ Q r ∧ L w x = 1 ∧ H x = c} := by
  classical
  obtain ⟨i,hi⟩ := hp
  let v : Fin r → ℝ := Pi.single i 1
  have hv : v ∈ Q r := by
    intro j
    by_cases hj : j = i
    · simp [hj,v]
    · simp [v,Pi.single_eq_of_ne hj]
  have hcQ : IsClosed (Q r) := isClosed_Ici (a := (0 : Fin r → ℝ))
  let T := {x ∈ Q r | ∑ j, x j = 1}
  have ht : IsCompact T := by
    have ht' : IsClosed T := hcQ.isClosed_eq (by fun_prop) continuousOn_const
    refine (isCompact_Icc (a := (0 : Fin r → ℝ)) (b := 1)).of_isClosed_subset ht' ?_
    intro x hx
    refine ⟨hx.1,fun j => ?_⟩
    change x j ≤ (1:ℝ)
    rw [← hx.2]
    exact Finset.single_le_sum (fun k _ => hx.1 k) (Finset.mem_univ _)
  obtain ⟨y,hy,hm⟩ := ht.exists_isMinOn ⟨v,hv,by simp [v]⟩ (hc.mono (fun _ hx => hx.1))
  have hη : 0 < H y := hn y hy.1 (by
    intro he
    have hy' := hy.2
    simp [he] at hy')
  have het (x : Fin r → ℝ) (hx : x ∈ Q r) : H y * (∑ j, x j) ≤ H x := by
    let d := ∑ j, x j
    have hd : 0 ≤ d := Finset.sum_nonneg fun j _ => hx j
    rcases hd.eq_or_lt with hd0|hdp
    · rw [show (∑ j, x j) = 0 from hd0.symm,mul_zero]
      by_cases hx0 : x = 0
      · have h0 := hh x hx 0 le_rfl
        rw [show (fun j => (0:ℝ) * x j) = x by ext; simp [hx0],zero_mul] at h0
        exact h0.ge
      exact (hn x hx hx0).le
    have hT : (fun j => d⁻¹ * x j) ∈ T :=
      ⟨fun j => mul_nonneg (inv_nonneg.mpr hd) (hx j),by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hdp.ne'⟩
    have h : H y ≤ H (fun j => d⁻¹ * x j) := hm hT
    rw [hh _ hx _ (inv_nonneg.mpr hd),inv_mul_eq_div] at h
    exact (le_div_iff₀ hdp).mp h
  let P := {x ∈ Q r | L w x = 1}
  have hP : IsClosed P := hcQ.isClosed_eq (by unfold L;fun_prop) continuousOn_const
  have hPc : ContinuousOn H P := hc.mono (fun _ hx => hx.1)
  have normP (x : Fin r → ℝ) (hx : x ∈ Q r) (hL : 0 < L w x) :
      (fun j => (L w x)⁻¹ * x j) ∈ P := by
    refine ⟨fun j => mul_nonneg (inv_nonneg.mpr hL.le) (hx j),?_⟩
    calc
      _ = (L w x)⁻¹ * L w x := by
        unfold L
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := inv_mul_cancel₀ hL.ne'
  have hLv : 0 < L w v := by
    apply Finset.sum_pos' (fun j _ => mul_nonneg (by exact_mod_cast hw j) (hv j))
    exact ⟨i,Finset.mem_univ _,by simp [v,hi]⟩
  let z := fun j => (L w v)⁻¹ * v j
  have hz : z ∈ P := normP v hv hLv
  let U := {x ∈ P | H x ≤ H z}
  have hU : IsCompact U := by
    refine (isCompact_Icc (a := (0 : Fin r → ℝ)) (b := fun _ => H z/H y)).of_isClosed_subset
      (hP.isClosed_le hPc continuousOn_const) ?_
    intro x hx
    refine ⟨hx.1.1,fun j => ?_⟩
    have hj : x j ≤ ∑ k, x k := Finset.single_le_sum (fun k _ => hx.1.1 k) (Finset.mem_univ _)
    apply hj.trans
    apply (le_div_iff₀ hη).mpr
    rw [mul_comm]
    exact (het x hx.1.1).trans hx.2
  obtain ⟨m,hmu,hmin⟩ := hU.exists_isMinOn ⟨z,hz,le_rfl⟩ (hPc.mono (fun _ hx => hx.1))
  have hmp : 0 < H m := hn m hmu.1.1 (by
    intro he
    have h1 := hmu.1.2
    simp [he,L] at h1)
  refine ⟨H m,H y,hmp,hη,het,?_,⟨m,hmu.1.1,hmu.1.2,rfl⟩,?_⟩
  · intro x hx
    by_cases hL : 0 < L w x
    · have hm' (u : Fin r → ℝ) (hu : u ∈ P) : H m ≤ H u := by
        rcases le_total (H u) (H z) with h|h
        · exact hmin (show u ∈ U from ⟨hu,h⟩)
        exact hmu.2.trans h
      have h := hm' _ (normP x hx hL)
      rw [hh x hx _ (by positivity),inv_mul_eq_div] at h
      exact (le_div_iff₀ hL).mp h
    exact (mul_nonpos_of_nonneg_of_nonpos hmp.le (le_of_not_gt hL)).trans
      ((mul_nonneg hη.le (Finset.sum_nonneg fun j _ => hx j)).trans (het x hx))
  have he : {x | x ∈ Q r ∧ L w x = 1 ∧ H x = H m} = {x ∈ U | H x = H m} := by
    ext x
    constructor
    · rintro ⟨hx,hl,he⟩
      exact ⟨⟨⟨hx,hl⟩,he.le.trans hmu.2⟩,he⟩
    · rintro ⟨⟨⟨hx,hl⟩,_⟩,he⟩
      exact ⟨hx,hl,he⟩
  rw [he]
  exact hU.of_isClosed_subset (hU.isClosed.isClosed_eq
    (hPc.mono (fun _ hx => hx.1)) continuousOn_const) (fun _ hx => hx.1)

end BM
end

section
namespace BM
open Finset

private theorem geomCol {w:ℚ} {q a:ℝ} (hw:0≤w) (hq:1<q) (ha:0<a) :
    ∃ C:ℝ,1≤C ∧ ∀ s:ℝ,a ≤ s → ∀ y:ℕ,
      let m := if w=0 then 0 else y
      let g := fun n:ℕ => q^(s*((w:ℝ)*n))
      g y ≤ ∑ n ∈ range (m+1),g n ∧ (∑ n ∈ range (m+1),g n) ≤ C*g y := by
  rcases hw.eq_or_lt with he | hw
  · subst w
    exact ⟨1,le_rfl,fun _ _ y => by simp⟩
  have hw' : (0:ℝ)<w := by exact_mod_cast hw
  have hq' : 0 < q := by linarith
  let z := q^(-a*(w:ℝ))
  have hz : 0<z := Real.rpow_pos_of_pos hq' _
  have hz' : z<1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by nlinarith)
  have hg := summable_geometric_of_lt_one hz.le hz'
  refine ⟨∑' n:ℕ,z^n,by simpa using hg.le_tsum 0 (fun j _ => pow_nonneg hz.le j),?_⟩
  intro s hs y m g
  have hm : m=y := ite_eq_right hw.ne'
  rw [hm]
  have hnn (i:ℕ) : 0 ≤ g i := Real.rpow_nonneg hq'.le _
  refine ⟨single_le_sum (f:=g) (fun i _ => hnn i) (mem_range.mpr (Nat.lt_succ_self _)),?_⟩
  rw [← Finset.sum_range_reflect g]
  calc
    _ ≤ (∑ n ∈ range (y+1),z^n) * g y := by
      rw [sum_mul]
      apply sum_le_sum
      intro j hj
      have hj' : j ≤ y := Nat.le_of_lt_succ (mem_range.mp hj)
      unfold z g
      rw [Nat.add_sub_cancel, Nat.cast_sub hj',← Real.rpow_mul_natCast hq'.le,← Real.rpow_add hq']
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      linarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (w:ℝ)*j)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hg.sum_le_tsum _ (fun _ _ => by positivity)) (hnn _)

theorem col {r:ℕ} (w:Fin r → ℚ) (q:ℝ) (hw:∀ i,0≤w i) (hq:1<q) (a:ℝ) (ha:0<a) :
    ∃ B:ℝ, 1≤B ∧ ∀ s:ℝ, a ≤ s → ∀ y:Grid r,
      let f:=fun n:Grid r => if (∀ i,w i=0 → n i=0) ∧ n≤y then q^(s*L w (X n)) else 0
      Summable f ∧ q^(s*L w (X y)) ≤ ∑' n,f n ∧ (∑' n,f n) ≤ B*q^(s*L w (X y)) := by
  have hq' : 0 < q := by linarith
  choose C hC hc using fun i => geomCol (hw i) hq ha
  refine ⟨∏ i,C i, Finset.one_le_prod₀ (fun i _ => hC i),?_⟩
  intro s hs y f
  let t := fun i => range ((if w i=0 then 0 else y i)+1)
  let S := Fintype.piFinset t
  let g := fun i (n:ℕ) => q^(s*((w i:ℝ)*n))
  have hmem (n:Grid r) : n∈S ↔ (∀ i,w i=0 → n i=0) ∧ n≤y := by
    rw [show S = Fintype.piFinset t from rfl, Fintype.mem_piFinset]
    simp only [t,mem_range,Nat.lt_succ_iff]
    constructor
    · intro h
      exact ⟨fun i hi => Nat.eq_zero_of_le_zero (by simpa only [ite_eq_left hi] using h i),
        fun i => (h i).trans (by split <;> simp)⟩
    rintro ⟨hw,hy⟩ i
    split
    · next hi => exact (hw i hi).le
    · exact hy i
  have h0 (n:Grid r) (hn:n∉S) : f n=0 := ite_eq_right (mt (hmem n).mpr hn)
  have eq (n:Grid r) : q^(s*L w (X n)) = ∏ i,g i (n i) := by
    rw [L,Finset.mul_sum,Real.rpow_sum_of_pos hq']
    rfl
  have heq : (∑' n,f n) = ∏ i, ∑ j ∈ t i,g i j := by
    rw [tsum_eq_sum h0,Finset.prod_univ_sum]
    exact sum_congr rfl fun n hn => (ite_eq_left ((hmem n).mp hn)).trans (eq n)
  have hp (i:Fin r) (n:ℕ) : 0≤g i n := Real.rpow_nonneg hq'.le _
  refine ⟨summable_of_ne_finset_zero h0,?_⟩
  rw [heq,eq,← prod_mul_distrib]
  exact ⟨prod_le_prod₀ (fun i _ => hp i _) (fun i _ => (hc i s hs (y i)).1),
    prod_le_prod₀ (fun i _ => sum_nonneg (fun j _ => hp i j)) (fun i _ => (hc i s hs (y i)).2)⟩
end BM
end

section

namespace BM

private theorem double {α : Type} (F : α → α → ℝ)
    (hn : ∀ i j, 0 ≤ F i j) (hr : ∀ i, Summable (F i))
    (hc : ∀ j, Summable (fun i => F i j)) :
    (Summable (fun i => ∑' j, F i j) ↔ Summable (fun j => ∑' i, F i j)) ∧
    (Summable (fun i => ∑' j, F i j) →
      (∑' i, ∑' j, F i j) = ∑' j, ∑' i, F i j) := by
  have h1 := summable_prod_of_nonneg (f := Function.uncurry F) (fun _ => hn _ _)
  have h2 := summable_prod_of_nonneg (f := fun p : α × α => F p.2 p.1) (fun _ => hn _ _)
  exact ⟨⟨fun h => (h2.mp (h1.mpr ⟨hr,h⟩).prod_symm).2,
    fun h => (h1.mp (h2.mpr ⟨hc,h⟩).prod_symm).2⟩,
    fun h => Summable.tsum_comm (h1.mpr ⟨hr,h⟩).prod_symm⟩

theorem compare {r : ℕ} (w : Fin r → ℚ) (H : (Fin r → ℝ) → ℝ)
    (q : ℝ) (μ : Grid r → ℝ) (W : Grid r → ℤ) (hw : ∀ i,0≤w i)
    (hq : 1<q) (hm : ∀ n,0≤μ n) (hμ : HasSum μ 1)
    (ht : ∀ n,tail μ n=q^(-(W n:ℝ)))
    (hW : ∃ C : ℝ, 0≤C ∧ ∀ n, |(W n:ℝ)-H (X n)|≤C)
    (a : ℝ) (ha : 0<a)
    (hcol : ∃ B : ℝ, 1≤B ∧ ∀ s : ℝ, a ≤ s → ∀ y : Grid r,
      let f := fun n : Grid r =>
        if (∀ i,w i=0 → n i=0) ∧ n≤y then q^(s*L w (X n)) else 0
      Summable f ∧ q^(s*L w (X y)) ≤ ∑' n,f n ∧
        (∑' n,f n) ≤ B*q^(s*L w (X y))) :
    ∃ C : ℝ, 1≤C ∧ ∀ s : ℝ, a ≤ s →
      (Summable (moment w q μ s) ↔ Summable (grid w q H s)) ∧
      (Summable (moment w q μ s) →
        (∑' n,moment w q μ s n) ≤ C * (∑' n,grid w q H s n) ∧
        (∑' n,grid w q H s n) ≤ C * (∑' n,moment w q μ s n)) := by
  obtain ⟨D,hD,herr⟩ := hW
  obtain ⟨B,hB,hc⟩ := hcol
  have hq' : 0 < q := zero_lt_one.trans hq
  have hQ := Real.one_le_rpow hq.le hD
  have hQ' := zero_le_one.trans hQ
  have hQB := le_mul_of_one_le_right hQ' hB
  refine ⟨q^D*B,hQ.trans hQB,fun s hs => ?_⟩
  let k := fun (y n : Grid r) =>
    if (∀ i,w i=0 → n i=0) ∧ n≤y then q^(s*L w (X n)) else 0
  let F := fun n y => μ y * k y n
  let R := fun n => ∑' y, F n y
  let U := fun y => ∑' n, F n y
  have hp (n : Grid r) : 0 ≤ q^(s*L w (X n)) := by
    apply zero_le_one.trans
    apply Real.one_le_rpow hq.le
    apply mul_nonneg (ha.le.trans hs)
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (by exact_mod_cast hw i) (Nat.cast_nonneg _)
  have hF (n y) : 0 ≤ F n y := by
    apply mul_nonneg (hm _)
    unfold k
    split
    · exact hp _
    exact le_rfl
  have hU (y) : Summable (fun n => F n y) := (hc s hs y).1.mul_left (μ y)
  have hR (n) : Summable (F n) := by
    apply Summable.of_nonneg_of_le (hF n) _ (hμ.summable.mul_right (q^(s*L w (X n))))
    intro y
    apply mul_le_mul_of_nonneg_left _ (hm y)
    unfold k
    split
    · exact le_rfl
    exact hp _
  obtain ⟨hrc,heq⟩ := double F hF hR hU
  have hr (n) : R n = if ∀ i,w i=0 → n i=0 then q^(s*L w (X n) - (W n:ℝ)) else 0 := by
    by_cases h : ∀ i,w i=0 → n i=0
    · rw [ite_eq_left h,sub_eq_add_neg,Real.rpow_add hq',← ht,tail,mul_comm,← tsum_mul_right]
      apply tsum_congr
      intro y
      unfold F k
      by_cases hny : n ≤ y
      · rw [ite_eq_left (And.intro h hny),ite_eq_left hny]
      rw [ite_eq_right (show ¬ ((∀ i,w i=0 → n i=0) ∧ n≤y) from fun h' => hny h'.2),
        ite_eq_right hny,mul_zero,zero_mul]
    simp [R,F,k,h]
  have h1 (n) : moment w q μ s n ≤ U n := by
    unfold U F moment
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hc s hs n).2.1 (hm _)
  have h2 (n) : U n ≤ B * moment w q μ s n := by
    unfold U F moment
    rw [tsum_mul_left,mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hc s hs n).2.2 (hm _)
  have h3 (n) : R n ≤ q^D * grid w q H s n := by
    rw [hr,grid]
    split
    · rw [← Real.rpow_add hq']
      exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith [(abs_le.mp (herr n)).1])
    rw [mul_zero]
  have h4 (n) : grid w q H s n ≤ q^D * R n := by
    rw [hr,grid]
    split
    · rw [← Real.rpow_add hq']
      exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith [(abs_le.mp (herr n)).2])
    rw [mul_zero]
  have hgrid (n) : 0 ≤ grid w q H s n := by unfold grid; split <;> positivity
  have hmom (n) : 0 ≤ moment w q μ s n := mul_nonneg (hm n) (hp n)
  have hrm : Summable (moment w q μ s) ↔ Summable U :=
    ⟨fun h => Summable.of_nonneg_of_le (fun n => (hmom n).trans (h1 n)) h2 (h.mul_left B),
     fun h => Summable.of_nonneg_of_le hmom h1 h⟩
  have hrg : Summable (grid w q H s) ↔ Summable R :=
    ⟨fun h => Summable.of_nonneg_of_le (fun n => tsum_nonneg (hF n)) h3 (h.mul_left _),
     fun h => Summable.of_nonneg_of_le hgrid h4 (h.mul_left _)⟩
  refine ⟨hrm.trans (hrc.symm.trans hrg.symm),fun hm' => ?_⟩
  have hu : Summable U := hrm.mp hm'
  have hr' : Summable R := hrc.mpr hu
  have hg := hrg.mpr hr'
  have he : (∑' n,R n) = ∑' n,U n := heq hr'
  constructor
  · calc
      _ ≤ ∑' n,U n := hm'.tsum_le_tsum h1 hu
      _ = ∑' n,R n := he.symm
      _ ≤ ∑' n,q^D * grid w q H s n := hr'.tsum_le_tsum h3 (hg.mul_left _)
      _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_right hQB (tsum_nonneg hgrid)
  · calc
      _ ≤ ∑' n,q^D*R n := hg.tsum_le_tsum h4 (hr'.mul_left _)
      _ = q^D * ∑' n,U n := by rw [tsum_mul_left,he]
      _ ≤ q^D * ∑' n,B * moment w q μ s n :=
        mul_le_mul_of_nonneg_left (hu.tsum_le_tsum h2 (hm'.mul_left B)) hQ'
      _ = _ := by rw [tsum_mul_left,← mul_assoc]

end BM
end

section
namespace BM
open Finset Filter
open scoped Topology

-- A minimum remains minimal under any small perturbation preserving the
-- active linear equalities. Move back along the same line to prove equality.
private theorem exactRat (S:Finset ℝ) (c:ℝ)
    (h : ∀ T:ℝ →ₗ[ℚ] ℝ,T 1=1 → (∀ x∈S,0<x → 0<T x) → c ≤ T c) :
    ∃ T:ℝ →ₗ[ℚ] ℚ,T 1=1 ∧ (∀ x∈S,0<x → 0<T x) ∧ (T c:ℝ)=c := by
  obtain ⟨T,h1,hg⟩ := Opt.linpos S
  let R := (Algebra.linearMap ℚ ℝ).comp T
  have hR (x:ℝ) : R x = (T x:ℝ) := rfl
  have hR1 : R 1 = 1 := by rw [hR,h1];norm_num
  have hc : c ≤ R c := h R hR1 fun x hx hx' => by rw [hR];exact_mod_cast hg x hx hx'
  refine ⟨T,h1,hg,le_antisymm ?_ hc⟩
  let P := fun t:ℝ => (1+t) • (LinearMap.id : ℝ →ₗ[ℚ] ℝ) - t • R
  have hp (t x:ℝ) : P t x = (1+t)*x - t*R x := rfl
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x∈S,0<x → 0<P t x := by
    apply (eventually_all_finite S.finite_toSet).mpr
    intro x _
    by_cases hx : 0<x
    · have hh : Continuous (fun t => P t x) := by simp only [hp];fun_prop
      exact ((hh.continuousAt.tendsto.eventually
        (lt_mem_nhds (show 0 < P 0 x by simp [hp,hx]))).filter_mono
          nhdsWithin_le_nhds).mono (fun _ h' _ => h')
    exact Eventually.of_forall (fun _ h' => (hx h').elim)
  obtain ⟨t,ht,hgt⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht' : 0<t := hgt
  have htc := h (P t) (by rw [hp,hR1];ring) ht
  rw [hp,hR] at htc
  nlinarith

theorem ratMin {r:ℕ} (w:Fin r → ℚ) (H:(Fin r → ℝ) → ℝ) {K p:ℕ} {c:ℝ}
    (hL:∀ x∈Q r,c*L w x≤H x) (hx:∃ x∈Q r,L w x=1 ∧ H x=c)
    (hB:let B := fun (x : Fin r → ℝ) (u : Fin r × Fin K) => x u.1 / (p:ℝ)^u.2.val
        ∀ x ∈ Q r, ∃ v : Fin r → ℚ, ∀ y ∈ Q r,
          (∀ i j, B x i ≤ B x j → B y i ≤ B y j) →
          H y = ∑ i, (v i : ℝ)*y i) :
    ∃ c' : ℚ, (c':ℝ) = c ∧ ∃ u:Fin r → ℚ, (∀ i,0≤u i) ∧
      L w (fun i => (u i:ℝ))=1 ∧ H (fun i => (u i:ℝ))=c := by
  classical
  let B := fun (x : Fin r → ℝ) (u : Fin r × Fin K) => x u.1 / (p:ℝ)^u.2.val
  obtain ⟨x,hx,hx',he⟩ := hx
  obtain ⟨v,hv⟩ := hB x hx
  let S := univ.image x ∪ univ.image (fun i : (Fin r × Fin K) × (Fin r × Fin K) =>
    B x i.2 - B x i.1)
  have transfer (T:ℝ →ₗ[ℚ] ℝ) (h1:T 1=1) (hg:∀ t∈S,0<t → 0<T t) :
      let y := fun j => T (x j)
      y ∈ Q r ∧ L w y=1 ∧ H y=T c := by
    intro y
    have nn (t:ℝ) (ht:t∈S) (hn:0≤t) : 0≤T t := by
      rcases hn.eq_or_lt with h'|h'
      · rw [← h',map_zero]
      exact (hg t ht h').le
    have hq : y ∈ Q r := fun i => nn (x i) (mem_union_left _ (mem_image_of_mem _ (mem_univ i))) (hx i)
    have hm (u:ℚ) (z:ℝ) : T ((u:ℝ)*z)=(u:ℝ)*T z := by rw [← Rat.smul_def,map_smul,Rat.smul_def]
    have hb (i:Fin r × Fin K) : T (B x i)=B y i := by
      specialize hm (((p:ℚ)^i.2.val)⁻¹) (x i.1)
      simpa [B,y,div_eq_mul_inv,mul_comm] using hm
    have hord (i j:Fin r × Fin K) (hij:B x i ≤ B x j) : B y i ≤ B y j := by
      have hg' := nn (B x j-B x i) (mem_union_right _ (mem_image_of_mem _ (mem_univ (i,j))))
        (sub_nonneg.mpr hij)
      rwa [map_sub,hb,hb,sub_nonneg] at hg'
    have hl := (congrArg T hx').trans h1
    refine ⟨hq,by simpa only [L,map_sum,hm,y] using hl,?_⟩
    rw [hv y hq hord,← he,hv x hx (fun _ _ => id),map_sum]
    exact (Finset.sum_congr rfl (fun i _ => hm (v i) (x i))).symm
  obtain ⟨T,h1,hg,hc⟩ := exactRat S c (by
    intro R hr h
    obtain ⟨hy,hl,h'⟩ := transfer R hr h
    simpa only [hl,mul_one,h'] using hL _ hy)
  let R := (Algebra.linearMap ℚ ℝ).comp T
  have hr : R 1=1 := by change (T 1:ℝ)=1;rw [h1];norm_num
  obtain ⟨hy,hl,h'⟩ := transfer R hr (fun t ht h => by
    change (0:ℝ)<(T t:ℝ)
    exact_mod_cast hg t ht h)
  refine ⟨T c,hc,fun i => T (x i),fun i => ?_,hl,h'.trans hc⟩
  have hf : 0≤(T (x i):ℝ) := hy i
  exact_mod_cast hf
end BM
end

section

namespace BM
open Filter
open scoped Topology

private lemma geometric (r:ℕ) {q t:ℝ} (hq:1<q) (ht:0<t) :
    Summable fun n:Grid r => q^(-t*(∑ i, X n i)) := by
  have hq0 := zero_lt_one.trans hq
  have h : Summable (fun n:ℕ => q^(-t*(n:ℝ))) := by
    simp_rw [Real.rpow_mul_natCast hq0.le]
    exact summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos ht))
  induction r with
  | zero =>
    have : Finite (Grid 0) := Finite.of_subsingleton
    let _ : Fintype (Grid 0) := Fintype.ofFinite _
    exact (hasSum_fintype _).summable
  | succ r ih =>
    apply (Fin.consEquiv (fun _ : Fin (r+1) => ℕ)).summable_iff.mp
    refine (h.mul_of_nonneg ih (fun _ => by change 0 ≤ _; positivity)
      (fun _ => by change 0 ≤ _; positivity)).congr fun n => ?_
    simp only [Function.comp_apply, X, Fin.sum_univ_succ, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ, mul_add, Real.rpow_add hq0]

private lemma integers {r:ℕ} (u:Fin r→ℚ) (hu:∀ i,0≤u i) :
    ∃ M:ℝ, 0<M ∧ ∃ v:ℕ → Grid r, ∀ k, X (v k) = fun i => (k:ℝ)*M*(u i:ℝ) := by
  let D (i:Fin r) := (u i).den
  let m (i:Fin r) := (∏ j ∈ Finset.univ.erase i, D j)*(u i).num.toNat
  refine ⟨((∏ i, D i : ℕ):ℝ),?_,fun k i => k*m i,?_⟩
  · exact_mod_cast Finset.prod_pos (fun i _ => (u i).den_pos)
  intro k
  funext i
  have hnum := Rat.num_nonneg.mpr (hu i)
  have he : ((u i).num.toNat:ℝ) = ((u i).num:ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hnum)
  have hden : ((u i).den:ℝ) ≠ 0 := by exact_mod_cast (u i).den_ne_zero
  unfold X m
  rw [← Finset.prod_erase_mul Finset.univ D (Finset.mem_univ i), Nat.cast_mul,
    Nat.cast_mul,Nat.cast_mul,he,Rat.cast_def]
  unfold D
  field_simp

private lemma tail_ge {r:ℕ} {μ:Grid r → ℝ} (hm:∀ n,0≤μ n) (hμ:HasSum μ 1) (n:Grid r) :
    μ n ≤ tail μ n := by
  have h : Summable (fun y => if n ≤ y then μ y else 0) :=
    Summable.of_nonneg_of_le (fun y => by split <;> simp [hm])
      (fun y => by split <;> simp [hm]) hμ.summable
  simpa [tail] using h.le_tsum n (fun y _ => by split <;> simp [hm])

private lemma monoL {r:ℕ} {w:Fin r → ℚ} (hw:∀ i,0≤w i) {n m : Grid r} (hn:n ≤ m) :
    L w (X n) ≤ L w (X m) := by
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast hw i)
  unfold X; exact_mod_cast (hn i)

private lemma unbounded {r:ℕ} {w:Fin r → ℚ} {H:(Fin r → ℝ) → ℝ}
    {q:ℝ} {μ:Grid r → ℝ} {W:Grid r → ℤ}
    (hw:∀ i,0≤w i) (hh:∀ x∈Q r,∀ c:ℝ,0≤c → H (fun i=>c*x i)=c*H x)
    (hq:1<q) (hm:∀ n,0≤μ n) (ht:∀ n,tail μ n=q^(-(W n:ℝ)))
    {C:ℝ} (hW:∀ n, |(W n:ℝ)-H (X n)|≤C)
    {c:ℝ} (hc:0<c) (hu:∃ u:Fin r→ℚ,(∀ i,0≤u i) ∧
      L w (fun i=>(u i:ℝ))=1 ∧ H (fun i=>(u i:ℝ))=c)
    {s:ℝ} (hs:c ≤ s) (hsum:Summable (moment w q μ s)) : False := by
  have hq0 := zero_lt_one.trans hq
  obtain ⟨u,hu,hLu,hHu⟩ := hu
  obtain ⟨M,hM,v,hv⟩ := integers u hu
  have hvL (k:ℕ) : L w (X (v k)) = (k:ℝ)*M := by
    rw [hv]
    calc
      _ = ((k:ℝ)*M)*L w (fun i=>(u i:ℝ)) := by
        unfold L
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hLu,mul_one]
  have hvH (k:ℕ) : H (X (v k)) = (k:ℝ)*M*c := by
    rw [hv,hh (fun i=>(u i:ℝ)) (fun i => by change (0:ℝ) ≤ (u i:ℝ); exact_mod_cast hu i) _ (by positivity),hHu]
  let g := fun (k:ℕ) (n:Grid r) => (if v k ≤ n then μ n else 0)*q^(s*((k:ℝ)*M))
  have hlim : Tendsto (fun k => ∑' n, g k n) atTop (𝓝 0) := by
    have hto := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hM
    rw [← tsum_zero (β:=Grid r) (α:=ℝ)]
    refine tendsto_tsum_of_dominated_convergence (f:=g) hsum ?_ ?_
    · intro n
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hto.eventually (eventually_gt_atTop (L w (X n)))] with k hk
      have hnot : ¬v k ≤ n := fun hn => by
        have hnk := monoL hw hn
        rw [hvL] at hnk
        exact (not_le.mpr hk) hnk
      simp [g,hnot]
    · refine Eventually.of_forall fun k n => ?_
      unfold g moment
      rw [Real.norm_eq_abs]
      split
      next hn =>
        rw [abs_of_nonneg (mul_nonneg (hm _) (by positivity)),← hvL]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le
          (mul_le_mul_of_nonneg_left (monoL hw hn) (hc.le.trans hs))) (hm _)
      next => rw [zero_mul,abs_zero]; exact mul_nonneg (hm _) (by positivity)
  have hpos : q^(-C) ≤ (0:ℝ) := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    unfold g
    rw [tsum_mul_right,← tail,ht,← Real.rpow_add hq0]
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    have hWk := (abs_le.mp (hW (v k))).2
    rw [hvH] at hWk
    nlinarith only [hWk, mul_le_mul_of_nonneg_left hs (show 0 ≤ (k:ℝ)*M by positivity)]
  exact (not_lt.mpr hpos) (Real.rpow_pos_of_pos hq0 _)

theorem threshold {r:ℕ} (w:Fin r → ℚ) (H:(Fin r → ℝ) → ℝ) (q:ℝ)
    (μ:Grid r → ℝ) (W:Grid r → ℤ) (hw:∀ i,0≤w i)
    (hh:∀ x∈Q r,∀ c:ℝ,0≤c → H (fun i=>c*x i)=c*H x)
    (hq:1<q) (hm:∀ n,0≤μ n) (hμ:HasSum μ 1) (ht:∀ n,tail μ n=q^(-(W n:ℝ)))
    (hW:∃ C:ℝ,0≤C ∧ ∀ n, |(W n:ℝ)-H (X n)|≤C)
    {c η:ℝ} (hc:0<c) (he:0<η) (hlo:∀ x∈Q r, η*(∑ i,x i) ≤ H x)
    (hL:∀ x∈Q r,c*L w x≤H x)
    (hu:∃ u:Fin r→ℚ,(∀ i,0≤u i) ∧ L w (fun i=>(u i:ℝ))=1 ∧ H (fun i=>(u i:ℝ))=c) :
    ∀ s:ℝ,Summable (moment w q μ s) ↔ s<c := by
  obtain ⟨C,_,hW⟩ := hW
  intro s
  constructor
  · intro hsum
    exact lt_of_not_ge fun hs => unbounded hw hh hq hm ht hW hc hu hs hsum
  intro hs
  have hq0 := zero_lt_one.trans hq
  let t := max s 0 / c
  have ht₀ : 0 ≤ t := div_nonneg (le_max_right _ _) hc.le
  have ht₁ : 0 < 1-t := sub_pos.mpr ((div_lt_one hc).mpr (max_lt hs hc))
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hm n) (by positivity))
    (fun n => ?_) ((geometric r hq (mul_pos ht₁ he)).mul_left (q^C))
  have hx : X n ∈ Q r := fun i => Nat.cast_nonneg (n i)
  have hl : 0 ≤ L w (X n) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by exact_mod_cast hw i) (hx i)
  have hsL : s * L w (X n) ≤ t * H (X n) := by
    calc
      _ ≤ max s 0 * L w (X n) := mul_le_mul_of_nonneg_right (le_max_left _ _) hl
      _ = t * (c * L w (X n)) := by unfold t; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hL _ hx) ht₀
  refine (mul_le_mul_of_nonneg_right (tail_ge hm hμ n) (by positivity : 0≤q^(s*L w (X n)))).trans ?_
  rw [ht,← Real.rpow_add hq0,← Real.rpow_add hq0]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  linarith only [hsL,(abs_le.mp (hW n)).1, mul_le_mul_of_nonneg_left (hlo _ hx) ht₁.le]

end BM
end

open scoped Classical in
private theorem hcb38p0 : (∀ (r p K : Nat), 2 ≤ p → 0 < K →
    ∀ (w : Fin r → ℚ), (∀ i, 0 ≤ w i) → (∃ i, 0 < w i) →
    ∀ (H : (Fin r → ℝ) → ℝ),
    let Q := {x : Fin r → ℝ | ∀ i, 0 ≤ x i}
    let L := fun x : Fin r → ℝ => ∑ i, (w i : ℝ) * x i
    let B := fun (x : Fin r → ℝ) (u : Fin r × Fin K) => x u.1 / (p:ℝ)^u.2.val
    ContinuousOn H Q →
    (∀ x ∈ Q, ∀ c : ℝ, 0 ≤ c → H (fun i => c*x i) = c*H x) →
    (∀ x ∈ Q, x ≠ 0 → 0 < H x) →
    (∀ x ∈ Q, ∃ v : Fin r → ℚ, ∀ y ∈ Q,
       (∀ i j, B x i ≤ B x j → B y i ≤ B y j) →
       H y = ∑ i, (v i : ℝ)*y i) →
    ∀ (q : ℝ), 1 < q →
    ∀ (μ : (Fin r → Nat) → ℝ), (∀ n, 0 ≤ μ n) → HasSum μ 1 →
    let X := fun (n : Fin r → Nat) (i : Fin r) => (n i : ℝ)
    let tail := fun n : Fin r → Nat => ∑' y, if n ≤ y then μ y else 0
    ∀ (W : (Fin r → Nat) → ℤ),
    (∀ n, tail n = q ^ (-(W n : ℝ))) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, |(W n : ℝ) - H (X n)| ≤ C) →
    let moment := fun (s : ℝ) (n : Fin r → Nat) => μ n * q ^ (s * L (X n))
    let grid := fun (s : ℝ) (n : Fin r → Nat) =>
      if ∀ i, w i = 0 → n i = 0 then q ^ (s * L (X n) - H (X n)) else 0
    ∃ c : ℚ, 0 < c ∧
      (∀ x ∈ Q, (c:ℝ) * L x ≤ H x) ∧
      (∃ u : Fin r → ℚ, (∀ i, 0 ≤ u i) ∧
        L (fun i => (u i : ℝ)) = 1 ∧ H (fun i => (u i : ℝ)) = (c : ℝ)) ∧
      IsCompact {x | x ∈ Q ∧ L x = 1 ∧ H x = (c:ℝ)} ∧
      (∀ s : ℝ, 0 < s → (Summable (moment s) ↔ Summable (grid s))) ∧
    (∀ s : ℝ, Summable (moment s) ↔ s < (c:ℝ)) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → ∃ C : ℝ, 1 ≤ C ∧
      ∀ s : ℝ, a ≤ s → s ≤ b → s < (c:ℝ) →
        (∑' n, moment s n) ≤ C * (∑' n, grid s n) ∧
        (∑' n, grid s n) ≤ C * (∑' n, moment s n))) := by
  classical
  intro r p K _ _ w hw hp H Q L B hc hh hn hB q hq μ hm hμ X tail W ht hW moment grid
  obtain ⟨c,η,hc,he,hlo,hL,hx,hK⟩ := BM.minimum w H hw hp hc hh hn
  obtain ⟨d,hd,hu⟩ := BM.ratMin (K:=K) (p:=p) w H hL hx hB
  have hth := BM.threshold w H q μ W hw hh hq hm hμ ht hW hc he hlo hL hu
  have hcomp (a:ℝ) (ha:0<a) :=
    BM.compare w H q μ W hw hq hm hμ ht hW a ha (BM.col w q hw hq a ha)
  have hd' : 0<d := by exact_mod_cast (show (0:ℝ)<(d:ℝ) by rwa [hd])
  refine ⟨d,hd',?_⟩
  rw [hd]
  refine ⟨hL,hu,hK,?_,hth,?_⟩
  · intro s hs
    obtain ⟨_,_,h⟩ := hcomp s hs
    exact (h s le_rfl).1
  · intro a b ha _
    obtain ⟨C,hC,h⟩ := hcomp a ha
    exact ⟨C,hC,fun s hs _ hs' => (h s hs).2 ((hth s).mpr hs')⟩
end

theorem Conjectures.EdgePublic.HcRationalCriticalMomentAndEndpoint : (by
  classical
  exact (∀ (r p K : Nat), 2 ≤ p → 0 < K →
    ∀ (w : Fin r → ℚ), (∀ i, 0 ≤ w i) → (∃ i, 0 < w i) →
    ∀ (H : (Fin r → ℝ) → ℝ),
    let Q := {x : Fin r → ℝ | ∀ i, 0 ≤ x i}
    let L := fun x : Fin r → ℝ => ∑ i, (w i : ℝ) * x i
    let B := fun (x : Fin r → ℝ) (u : Fin r × Fin K) => x u.1 / (p:ℝ)^u.2.val
    ContinuousOn H Q →
    (∀ x ∈ Q, ∀ c : ℝ, 0 ≤ c → H (fun i => c*x i) = c*H x) →
    (∀ x ∈ Q, x ≠ 0 → 0 < H x) →
    (∀ x ∈ Q, ∃ v : Fin r → ℚ, ∀ y ∈ Q,
       (∀ i j, B x i ≤ B x j → B y i ≤ B y j) →
       H y = ∑ i, (v i : ℝ)*y i) →
    ∀ (q : ℝ), 1 < q →
    ∀ (μ : (Fin r → Nat) → ℝ), (∀ n, 0 ≤ μ n) → HasSum μ 1 →
    let X := fun (n : Fin r → Nat) (i : Fin r) => (n i : ℝ)
    let tail := fun n : Fin r → Nat => ∑' y, if n ≤ y then μ y else 0
    ∀ (W : (Fin r → Nat) → ℤ),
    (∀ n, tail n = q ^ (-(W n : ℝ))) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, |(W n : ℝ) - H (X n)| ≤ C) →
    let moment := fun (s : ℝ) (n : Fin r → Nat) => μ n * q ^ (s * L (X n))
    let grid := fun (s : ℝ) (n : Fin r → Nat) =>
      if ∀ i, w i = 0 → n i = 0 then q ^ (s * L (X n) - H (X n)) else 0
    ∃ c : ℚ, 0 < c ∧
      (∀ x ∈ Q, (c:ℝ) * L x ≤ H x) ∧
      (∃ u : Fin r → ℚ, (∀ i, 0 ≤ u i) ∧
        L (fun i => (u i : ℝ)) = 1 ∧ H (fun i => (u i : ℝ)) = (c : ℝ)) ∧
      IsCompact {x | x ∈ Q ∧ L x = 1 ∧ H x = (c:ℝ)} ∧
      (∀ s : ℝ, 0 < s → (Summable (moment s) ↔ Summable (grid s))) ∧
    (∀ s : ℝ, Summable (moment s) ↔ s < (c:ℝ)) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → ∃ C : ℝ, 1 ≤ C ∧
      ∀ s : ℝ, a ≤ s → s ≤ b → s < (c:ℝ) →
        (∑' n, moment s n) ≤ C * (∑' n, grid s n) ∧
        (∑' n, grid s n) ≤ C * (∑' n, moment s n)))) := by
  exact hcb38p0
