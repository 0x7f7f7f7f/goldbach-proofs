import Mathlib

section
section
namespace Opt
noncomputable section
variable {r d : ℕ}
def w (A : Fin d → Fin r → ℤ) (a : Fin d) (x : Fin r → ℝ) : ℝ :=
  ∑ j, (A a j:ℝ)*x j
def bil (A : Fin d → Fin r → ℤ) (x y : Fin r → ℝ) : ℝ :=
  ∑ a, w A a x * w A a y
def Q (A : Fin d → Fin r → ℤ) (x : Fin r → ℝ) : ℝ :=
  ∑ a, (w A a x)^2
def ok (A : Fin d → Fin r → ℤ) (s:Finset (Fin d)) (x:Fin r → ℝ) : Prop :=
  ∀ a ∈ s, 1 ≤ w A a x
def cert (A : Fin d → Fin r → ℤ) (s:Finset (Fin d)) (x:Fin r → ℝ) (c : Fin d → ℝ) : Prop :=
  ok A s x ∧ (∀ a, 0 ≤ c a ∧ (c a≠0 → a∈s ∧ w A a x=1)) ∧
    ∀ y, bil A x y = ∑ a, c a * w A a y
end
end Opt

end

section
namespace Opt
open Finset

theorem common {I:Type} [Fintype I] (r d:I→ℕ)
    (x:∀ i,Finset (Fin (d i))→ Fin (r i) → ℚ) :
    ∃ b:ℕ, 0<b ∧ ∀ i s, ∃ z:Fin (r i)→ℤ, ∀ j, (z j:ℝ) / b = (x i s j:ℝ) := by
  classical
  let b := ∏ i, ∏ s, ∏ j, (x i s j).den
  have hb : 0<b := by
    unfold b
    apply Finset.prod_pos;intro i _
    apply Finset.prod_pos;intro s _
    exact Finset.prod_pos (fun j _ => (x i s j).den_pos)
  refine ⟨b,hb,fun i s => ?_⟩
  have h (j:Fin (r i)) : (x i s j).den ∣ b := by
    refine dvd_trans (Finset.dvd_prod_of_mem (fun j => (x i s j).den) (mem_univ j)) ?_
    refine dvd_trans (Finset.dvd_prod_of_mem (fun s => ∏ j, (x i s j).den) (mem_univ s)) ?_
    exact Finset.dvd_prod_of_mem _ (mem_univ i)
  choose k hk using h
  refine ⟨fun j => (x i s j).num * k j,fun j => ?_⟩
  have hn : (0:ℝ)<b := by exact_mod_cast hb
  have hd : (0:ℝ)<(x i s j).den := by exact_mod_cast (x i s j).den_pos
  rw [Rat.cast_def,div_eq_div_iff hn.ne' hd.ne',hk j]
  push_cast
  ring
end Opt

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
namespace Opt
open Finset

theorem reps {r d:ℕ} (A:Fin d → Fin r → ℤ) (hQ : ∀ x, Q A x = 0 → x=0) :
    ∃ u : Fin d → Fin r → ℝ, ∀ a y, bil A (u a) y = w A a y := by
  let T : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun x j => ∑ a, w A a x * A a j
      map_add' := by
        intro x y
        ext j
        simp only [Pi.add_apply,w,mul_add,sum_add_distrib,add_mul]
      map_smul' := by
        intro c x
        ext j
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,w,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have eq (x y) : bil A x y = ∑ j, T x j * y j := by
    change bil A x y = ∑ j, (∑ a, w A a x * A a j) * y j
    simp only [bil, w, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro x hx
    have hz : T x=0 := hx
    apply hQ
    have h : Q A x = bil A x x := by simp only [Q,bil,sq]
    rw [h,eq,hz]
    simp
  have hs := LinearMap.injective_iff_surjective.mp hinj
  choose u hu using fun a => hs (fun j => (A a j:ℝ))
  exact ⟨u,fun a y => by rw [eq,hu];rfl⟩

theorem min_unique {r d:ℕ} (A:Fin d → Fin r → ℤ) (s:Finset (Fin d))
    (hQ : ∀ x, Q A x = 0 → x=0) (x:Fin r → ℝ) (c:Fin d → ℝ) (h:cert A s x c)
    (y:Fin r → ℝ) (hy:ok A s y) : Q A x≤Q A y ∧ (Q A x=Q A y → y=x) := by
  have hm : bil A x x ≤ bil A x y := by
    rw [h.2.2,h.2.2]
    apply Finset.sum_le_sum
    intro a _
    by_cases hc : c a=0
    · simp [hc]
    obtain ⟨hs,ha⟩ := (h.2.1 a).2 hc
    rw [ha]
    exact mul_le_mul_of_nonneg_left (hy a hs) (h.2.1 a).1
  have hd : Q A (y-x) = Q A y-Q A x+2*(bil A x x-bil A x y) := by
    simp only [Q,bil,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hw : w A a (y-x) = w A a y - w A a x := by
      simp only [w,Pi.sub_apply,mul_sub,sum_sub_distrib]
    rw [hw]
    ring
  have hn : 0≤Q A (y-x) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact ⟨by linarith,fun he => sub_eq_zero.mp (hQ _ (by linarith))⟩
end Opt

end

section

namespace Opt

theorem rational {r d:ℕ} (A : Fin d → Fin r → ℤ) (s : Finset (Fin d))
    (h:∃ x c, cert A s x c)
    (hL:∀ S:Finset ℝ, ∃ L:ℝ →ₗ[ℚ] ℚ, L 1=1 ∧ ∀ t∈S, 0<t → 0<L t) :
    ∃ (x:Fin r→ℚ) (c:Fin d→ℚ), cert A s (fun j => (x j:ℝ)) (fun a => (c a:ℝ)) := by
  classical
  obtain ⟨x,c,hx,hc,hbil⟩ := h
  let S := Finset.univ.image c ∪ s.image (fun a => w A a x - 1)
  obtain ⟨L,hL1,hpos⟩ := hL S
  let T : ℝ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp L.toAddMonoidHom
  have hT1 : T 1 = 1 := by change (L 1 : ℝ) = 1; rw [hL1]; norm_num
  have hT (t:ℝ) (ht:t∈S) (ht0:0≤t) : 0≤T t := by
    rcases ht0.eq_or_lt with h0|h0
    · rw [← h0,map_zero]
    · change (0:ℝ) ≤ (L t : ℝ)
      exact_mod_cast (hpos t ht h0).le
  have hz (i:ℤ) (t:ℝ) : T ((i:ℝ)*t) = (i:ℝ)*T t := by
    rw [← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]
  have hw (a:Fin d) : T (w A a x) = w A a (fun j => T (x j)) := by
    simp only [w,map_sum,hz]
  refine ⟨fun j => L (x j),fun a => L (c a),?_⟩
  change cert A s (fun j => T (x j)) (fun a => T (c a))
  refine ⟨?_,?_,?_⟩
  · intro a ha
    have hp := hT (w A a x - 1)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)) (sub_nonneg.mpr (hx a ha))
    rw [map_sub,hT1,hw] at hp
    exact sub_nonneg.mp hp
  · intro a
    refine ⟨hT (c a) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (hc a).1,fun hne => ?_⟩
    obtain ⟨ha,he⟩ := (hc a).2 (fun h0 => hne ((congrArg T h0).trans (map_zero T)))
    exact ⟨ha,by rw [← hw,he,hT1]⟩
  · intro y
    have hcoord (j:Fin r) :
        (∑ a, (A a j:ℝ) * w A a (fun k => T (x k))) = ∑ a, (A a j:ℝ) * T (c a) := by
      have h' := hbil (fun k => if k=j then 1 else 0)
      have ht (a:Fin d) : w A a (fun k => if k=j then 1 else 0) = (A a j:ℝ) := by
        simp [w]
      simp only [bil,ht] at h'
      have ht' (t:ℝ) (i:ℤ) : T (t * (i:ℝ)) = (i:ℝ)*T t := by rw [mul_comm,hz]
      have H := congrArg T h'
      simpa only [map_sum,ht',hw] using H
    have hexp (u:Fin d → ℝ) : (∑ a, u a * w A a y) =
        ∑ j, (∑ a, (A a j:ℝ) * u a) * y j := by
      simp only [w,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
    unfold bil
    rw [hexp,hexp]
    exact Finset.sum_congr rfl fun j _ => by rw [hcoord]

end Opt

end

section

namespace Opt
open Set Filter
open scoped Topology
noncomputable section
variable {r d : ℕ} (A : Fin d → Fin r → ℤ)

private def certRow (a : Fin d) : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := w A a
    map_add' := fun x y => by simp [w,mul_add,Finset.sum_add_distrib]
    map_smul' := fun t x => by
      simp only [w,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring }

private def certBil (y : Fin r → ℝ) : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun x => bil A x y
    map_add' := fun x z => by
      have ha (i : Fin d) : w A i (x+z) = w A i x + w A i z := map_add (certRow A i) x z
      simp only [bil,ha,add_mul,Finset.sum_add_distrib]
    map_smul' := fun t x => by
      have hs (i : Fin d) : w A i (t • x) = t * w A i x := map_smul (certRow A i) t x
      simp only [bil,hs,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc] }

private theorem certStep (m v : Fin r → ℝ)
    (h : ∀ t : ℝ, 0 < t → t < 1 → Q A m ≤ Q A ((1-t) • m + t • v)) :
    Q A m ≤ bil A v m := by
  let E := fun t : ℝ => 2*(bil A v m - Q A m) + t*Q A (v-m)
  have he (t : ℝ) : Q A ((1-t) • m + t • v) - Q A m = t * E t := by
    have h₁ (i : Fin d) : w A i ((1-t) • m + t • v) = (1-t) * w A i m + t * w A i v := by
      change certRow A i _ = _
      rw [map_add,map_smul,map_smul]
      rfl
    have h₂ (i : Fin d) : w A i (v-m) = w A i v - w A i m := map_sub (certRow A i) _ _
    simp only [E,Q,bil,h₁,h₂,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc : Continuous E := by unfold E; fun_prop
  have hn : 0 ≤ E 0 := by
    apply ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0))
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht
    have ht' := sub_nonneg.mpr (h t ht.1 ht.2)
    rw [he] at ht'
    exact nonneg_of_mul_nonneg_right ht' ht.1
  unfold E at hn
  linarith

private theorem certConvex (s : Finset (Fin d)) (hs : s.Nonempty)
    (u : Fin d → Fin r → ℝ) (hu : ∀ a y, bil A (u a) y = w A a y) :
    ∃ (m : Fin r → ℝ) (b : Fin d → ℝ), (∀ a, 0 ≤ b a) ∧ ∑ a, b a = 1 ∧
      (∀ a, b a ≠ 0 → a ∈ s) ∧
      (∀ y, bil A m y = ∑ a, b a * w A a y) ∧
      (∀ a ∈ s, Q A m ≤ w A a m) := by
  classical
  let T := {b : Fin d → ℝ | (∀ a, 0 ≤ b a) ∧ ∑ a, b a = 1}
  have hT : IsCompact T := by
    have closed : IsClosed T := by
      have he : T = (⋂ a, {b : Fin d → ℝ | 0 ≤ b a}) ∩ {b | ∑ a, b a = 1} := by
        ext b
        simp [T]
      rw [he]
      exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    refine (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).of_isClosed_subset closed ?_
    intro b hb
    refine ⟨hb.1,fun a => ?_⟩
    change b a ≤ (1:ℝ)
    rw [← hb.2]
    exact Finset.single_le_sum (fun i _ => hb.1 i) (Finset.mem_univ _)
  have hcT : Convex ℝ T := by
    intro b hb c hc t v ht hv htv
    refine ⟨fun i => add_nonneg (mul_nonneg ht (hb.1 i)) (mul_nonneg hv (hc.1 i)),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,hb.2,hc.2,mul_one,htv]
  let P := T ∩ ⋂ a, ⋂ (_ : a ∉ s), {c : Fin d → ℝ | c a = 0}
  have hP : IsCompact P := hT.inter_right
    (isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply a) continuous_const)
  have hv (i : Fin d) (hi : i ∈ s) : Pi.single i (1:ℝ) ∈ P := by
    refine ⟨⟨fun j => ?_,by simp⟩,mem_iInter.mpr fun a => mem_iInter.mpr fun ha => ?_⟩
    · by_cases hj : j = i
      · simp [hj]
      · simp [Pi.single_eq_of_ne hj]
    exact Pi.single_eq_of_ne (show a ≠ i from fun he => ha (he.symm ▸ hi)) _
  obtain ⟨i,hi⟩ := hs
  let M := fun c : Fin d → ℝ => ∑ a, c a • u a
  have hc : Continuous (fun c => Q A (M c)) := by unfold Q w M; fun_prop
  obtain ⟨b,hb,hmin⟩ := hP.exists_isMinOn ⟨_,hv i hi⟩ hc.continuousOn
  have hbs (a : Fin d) (ha : a ∉ s) : b a = 0 := mem_iInter.mp (mem_iInter.mp hb.2 a) ha
  refine ⟨M b,b,hb.1.1,hb.1.2,fun a ha => by_contra fun h => ha (hbs a h),?_,?_⟩
  · intro y
    change certBil A y (∑ a, b a • u a) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul,← hu a y]
    rfl
  intro a ha
  rw [← hu a (M b)]
  apply certStep
  intro t ht ht'
  let v : Fin d → ℝ := Pi.single a 1
  have hv' : M v = u a := by
    unfold M
    rw [Finset.sum_eq_single a]
    · simp [v]
    · intro j _ hj
      simp [v,Pi.single_eq_of_ne hj]
    · simp
  have hp : (1-t) • b + t • v ∈ P := by
    refine ⟨hcT hb.1 (hv a ha).1 (by linarith) ht.le (by ring),
      mem_iInter.mpr fun j => mem_iInter.mpr fun hj => ?_⟩
    change ((1-t) • b + t • v) j = 0
    have hz : v j = 0 := mem_iInter.mp (mem_iInter.mp (hv a ha).2 j) hj
    simp [hbs j hj,hz]
  have he : M ((1-t) • b + t • v) = (1-t) • M b + t • u a := by
    rw [← hv']
    simp only [M,Pi.add_apply,Pi.smul_apply,add_smul,Finset.smul_sum,Finset.sum_add_distrib,smul_assoc]
  rw [← he]
  exact hmin hp

theorem realCert (s : Finset (Fin d)) (hQ : ∀ x, Q A x = 0 → x = 0)
    (h : ∃ x, ok A s x) (u : Fin d → Fin r → ℝ) (hu : ∀ a y, bil A (u a) y = w A a y) :
    ∃ x c, cert A s x c := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0,0,by simp [cert,ok,bil,w]⟩
  obtain ⟨x,hx⟩ := h
  obtain ⟨m,b,hb,hsum,hbs,he,hle⟩ := certConvex A s hs u hu
  have hpos : 0 < Q A m := by
    have hn : 0 ≤ Q A m := Finset.sum_nonneg fun a _ => sq_nonneg _
    refine lt_of_le_of_ne hn fun hz => ?_
    have h1 : 1 ≤ bil A m x := by
      rw [he,← hsum]
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : b a = 0
      · simp [ha]
      exact le_mul_of_one_le_right (hb a) (hx a (hbs a ha))
    rw [hQ m hz.symm, show bil A 0 x = 0 by simp [bil,w]] at h1
    norm_num at h1
  have hzero (a : Fin d) : b a * (w A a m - Q A m) = 0 := by
    have hn (i : Fin d) (_ : i ∈ Finset.univ) : 0 ≤ b i * (w A i m - Q A m) := by
      by_cases hi : b i = 0
      · simp [hi]
      exact mul_nonneg (hb i) (sub_nonneg.mpr (hle i (hbs i hi)))
    apply (Finset.sum_eq_zero_iff_of_nonneg hn).mp _ a (Finset.mem_univ _)
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hsum,one_mul,← he]
    simp [bil,Q,sq]
  have hrow (a : Fin d) : w A a ((Q A m)⁻¹ • m) = (Q A m)⁻¹ * w A a m :=
    map_smul (certRow A a) _ _
  refine ⟨(Q A m)⁻¹ • m,fun a => (Q A m)⁻¹*b a,?_,?_,?_⟩
  · intro a ha
    rw [hrow,inv_mul_eq_div]
    exact (one_le_div hpos).mpr (hle a ha)
  · intro a
    refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) (hb a),fun hne => ?_⟩
    have hne' := right_ne_zero_of_mul hne
    refine ⟨hbs a hne',?_⟩
    rw [hrow,sub_eq_zero.mp ((mul_eq_zero.mp (hzero a)).resolve_left hne'),inv_mul_cancel₀ hpos.ne']
  intro y
  change certBil A y ((Q A m)⁻¹ • m) = _
  rw [map_smul]
  change (Q A m)⁻¹ * bil A m y = _
  simp only [he,Finset.mul_sum,mul_assoc]

end
end Opt

end

open scoped Classical in
private theorem hc21p0 : ((∀ (I:Type) [Fintype I] (r d:I → ℕ)
      (A:∀ i, Fin (d i) → Fin (r i) → ℤ),
      let w:=fun i a (x:Fin (r i) → ℝ) => ∑ j, (A i a j:ℝ)*x j
      let Q:=fun i x => ∑ a, (w i a x)^2
      let K:=fun i (s:Finset (Fin (d i))) => {x | ∀ a∈s, 1≤w i a x}
      (∀ i x, Q i x=0 → x=0) →
      ∃ b:ℕ, 0<b ∧ ∀ i s, (K i s).Nonempty →
        ∃ z:Fin (r i) → ℤ,
          let x:=fun j => (z j:ℝ)/b
          x∈K i s ∧
          (∀ y∈K i s, Q i x≤Q i y ∧ (Q i x=Q i y → y=x)) ∧
          (∃ c:Fin (d i) → ℚ, (∀ a, 0≤c a ∧ (c a≠0 → a∈s ∧ w i a x=1)) ∧
            ∀ y, (∑ a, w i a x*w i a y)=∑ a, (c a:ℝ)*w i a y) ∧
          ∀ σ:(Fin (r i) → ℝ) ≃ₗ[ℝ] (Fin (r i) → ℝ),
            (∀ y, Q i (σ y)=Q i y) → Set.MapsTo σ (K i s) (K i s) →
            σ (fun j => (z j:ℝ))=(fun j => (z j:ℝ)))) := by
  classical
  intro I _ r d A w Q K hQ
  have hh (i:I) (s:Finset (Fin (d i))) : ∃ x : Fin (r i) → ℚ, ∃ c : Fin (d i) → ℚ,
      (K i s).Nonempty → Opt.cert (A i) s (fun j => (x j:ℝ)) (fun a => (c a:ℝ)) := by
    by_cases h : (K i s).Nonempty
    · obtain ⟨u,hu⟩ := Opt.reps (A i) (hQ i)
      obtain ⟨x,c,hx⟩ := Opt.rational (A i) s (Opt.realCert (A i) s (hQ i) h u hu) Opt.linpos
      exact ⟨x,c,fun _ => hx⟩
    exact ⟨0,0,fun h' => (h h').elim⟩
  choose x c hx using hh
  obtain ⟨b,hb,hbz⟩ := Opt.common r d x
  refine ⟨b,hb,fun i s h => ?_⟩
  obtain ⟨z,hz⟩ := hbz i s
  let t := fun j => (x i s j:ℝ)
  have he : (fun j => (z j:ℝ)/b) = t := funext hz
  have hcert := hx i s h
  have hmin : ∀ y ∈ K i s, Q i t ≤ Q i y ∧ (Q i t=Q i y → y=t) :=
    Opt.min_unique (A i) s (hQ i) _ _ hcert
  refine ⟨z,?_⟩
  dsimp only
  rw [he]
  refine ⟨hcert.1,hmin,⟨c i s,?_,hcert.2.2⟩,?_⟩
  · intro a
    obtain ⟨hp,hne⟩ := hcert.2.1 a
    exact ⟨by simpa using hp,fun hq => hne (by simpa using hq)⟩
  intro σ hσ hK
  have hu := (hmin (σ t) (hK hcert.1)).2 (hσ t).symm
  have eq : (fun j => (z j:ℝ)) = (b:ℝ) • t := by
    ext j
    rw [Pi.smul_apply,smul_eq_mul,← he]
    exact (mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)).symm
  rw [eq,map_smul,hu]
end

section
open scoped Classical in
private theorem hc21p1 : ((∀ (G L:Type) [Group G] [AddCommGroup L] [MulAction G L]
      (d:ℕ) (ι:L →+ (Fin d → ℤ)) (ρ:G → (Fin d → ℤ) ≃+ (Fin d → ℤ))
      (b:ℕ) (η:Fin d → ℚ) (z:Fin d → ℤ),
      Function.Injective ι → Function.Surjective ι →
      (∀ g u, ι (g • u)=ρ g (ι u)) →
      (∀ j, (z j:ℚ)=b*η j) →
      (∀ g j, ((ρ g z) j:ℚ)=b*η j) →
      ∃! u₀:L, (∀ j, (ι u₀ j:ℚ)=b*η j) ∧ ∀ g:G, g • u₀=u₀)) := by
  classical
  intro G L _ _ _ d ι ρ b η z hi hs he hz hr
  obtain ⟨u,hu⟩ := hs z
  refine ⟨u,⟨by rw [hu];exact hz,fun g => hi ?_⟩,fun v hv => hi ?_⟩
  · rw [he,hu]
    ext j
    exact_mod_cast (hr g j).trans (hz j).symm
  rw [hu]
  ext j
  exact_mod_cast (hv.1 j).trans (hz j).symm
end

section
open scoped Classical in
private theorem hc21p2 : (∀ (F V W X Y:Type) [Field F]
      [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
      [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
      (t:ℚ) (A:V →ₗ[F] W) (B:X →ₗ[F] Y)
      (P:X ≃ₗ[F] Module.Dual F W) (Q:Y ≃ₗ[F] Module.Dual F V)
      (p:ℚ → Submodule F X),
      1<t → (∀ s<0, p s=⊥) → LinearMap.ker B≤p (-t) →
      (∀ x v, P x (A v) = -Q (B x) v) →
      Function.Surjective A) := by
  classical
  intro F V W X Y _ _ _ _ _ _ _ _ _ t A B P Q p ht hneg hk h
  have hB : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot]
    exact eq_bot_iff.mpr (hk.trans_eq (hneg _ (by linarith)))
  rw [← LinearMap.dualMap_injective_iff]
  intro f g he
  obtain ⟨x,rfl⟩ := P.surjective f
  obtain ⟨y,rfl⟩ := P.surjective g
  suffices x=y by rw [this]
  apply hB
  apply Q.injective
  ext v
  have hv : P x (A v) = P y (A v) := DFunLike.congr_fun he v
  rw [h,h,neg_inj] at hv
  exact hv
end

theorem Conjectures.EdgePublic.HcCommonPeriodOfOptimalCocharacters : (by
  classical
  exact ((∀ (I:Type) [Fintype I] (r d:I → ℕ)
      (A:∀ i, Fin (d i) → Fin (r i) → ℤ),
      let w:=fun i a (x:Fin (r i) → ℝ) => ∑ j, (A i a j:ℝ)*x j
      let Q:=fun i x => ∑ a, (w i a x)^2
      let K:=fun i (s:Finset (Fin (d i))) => {x | ∀ a∈s, 1≤w i a x}
      (∀ i x, Q i x=0 → x=0) →
      ∃ b:ℕ, 0<b ∧ ∀ i s, (K i s).Nonempty →
        ∃ z:Fin (r i) → ℤ,
          let x:=fun j => (z j:ℝ)/b
          x∈K i s ∧
          (∀ y∈K i s, Q i x≤Q i y ∧ (Q i x=Q i y → y=x)) ∧
          (∃ c:Fin (d i) → ℚ, (∀ a, 0≤c a ∧ (c a≠0 → a∈s ∧ w i a x=1)) ∧
            ∀ y, (∑ a, w i a x*w i a y)=∑ a, (c a:ℝ)*w i a y) ∧
          ∀ σ:(Fin (r i) → ℝ) ≃ₗ[ℝ] (Fin (r i) → ℝ),
            (∀ y, Q i (σ y)=Q i y) → Set.MapsTo σ (K i s) (K i s) →
            σ (fun j => (z j:ℝ))=(fun j => (z j:ℝ))) ∧
    (∀ (G L:Type) [Group G] [AddCommGroup L] [MulAction G L]
      (d:ℕ) (ι:L →+ (Fin d → ℤ)) (ρ:G → (Fin d → ℤ) ≃+ (Fin d → ℤ))
      (b:ℕ) (η:Fin d → ℚ) (z:Fin d → ℤ),
      Function.Injective ι → Function.Surjective ι →
      (∀ g u, ι (g • u)=ρ g (ι u)) →
      (∀ j, (z j:ℚ)=b*η j) →
      (∀ g j, ((ρ g z) j:ℚ)=b*η j) →
      ∃! u₀:L, (∀ j, (ι u₀ j:ℚ)=b*η j) ∧ ∀ g:G, g • u₀=u₀) ∧
    ∀ (F V W X Y:Type) [Field F]
      [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
      [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
      (t:ℚ) (A:V →ₗ[F] W) (B:X →ₗ[F] Y)
      (P:X ≃ₗ[F] Module.Dual F W) (Q:Y ≃ₗ[F] Module.Dual F V)
      (p:ℚ → Submodule F X),
      1<t → (∀ s<0, p s=⊥) → LinearMap.ker B≤p (-t) →
      (∀ x v, P x (A v) = -Q (B x) v) →
      Function.Surjective A)) := by
  exact ⟨hc21p0, hc21p1, hc21p2⟩
