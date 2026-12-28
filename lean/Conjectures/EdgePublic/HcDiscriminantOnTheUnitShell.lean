import Conjectures.EdgePublic.HcDiscriminantOnTheUnitShell.Compact
import Conjectures.EdgePublic.HcDiscriminantOnTheUnitShell.Roots
import Conjectures.EdgePublic.HcDiscriminantOnTheUnitShell.Nonzero
import Conjectures.EdgePublic.HcDiscriminantOnTheUnitShell.Deriv
import Conjectures.EdgePublic.HcDiscriminantOnTheUnitShell.Value

theorem Conjectures.EdgePublic.HcDiscriminantOnTheUnitShell : (by
  classical
  exact (∀ (F L K Y : Type) [NontriviallyNormedField F] [NontriviallyNormedField L]
      [NontriviallyNormedField K] [IsUltrametricDist K] [Algebra F L] [Algebra L K]
      [TopologicalSpace Y] [Zero Y] (p : ℕ) [Fact p.Prime] [CharP K p],
    let I := Fin (p-1)
    let J := Fin p
    let e := algebraMap F L
    let h := algebraMap L K
    let shell : Set (I → F) := {z | ‖z‖=1}
    ∀ (π : F) (a : K) (u : Y → I → F) (C : Y → Matrix I I L) (d : Y → L),
    5 ≤ p → 0 < ‖π‖ → ‖π‖ < 1 →
    (∀ t, ‖e t‖=‖t‖) → (∀ t, ‖h t‖=‖t‖) →
    IsCompact shell → IsIntegral L a → (minpoly L a).natDegree=p →
    ContinuousAt u 0 → u 0=0 → ContinuousAt d 0 → h (d 0) = -(a^p) →
    ContinuousAt C 0 → IsUnit (C 0) →
    let mul := fun (y : Y) (z : I → F) => (C y).mulVec (fun i => e (z i))
    let P : Y → Polynomial K := fun y => (Polynomial.X : Polynomial K)^p +
      (∑ i : I, Polynomial.C (h (mul y (u y) i)) * Polynomial.X^(p-1-i.val)) +
      Polynomial.C (h (d y))
    let deriv := fun (y : Y) (r : K) => Polynomial.eval r (Polynomial.derivative (P y))
    let limit := fun z => ∑ i : I, ((p-1-i.val : ℕ):K)*h (mul 0 z i)*a^(p-2-i.val)
    let val := fun t : K => Real.log ‖t‖ / Real.log ‖π‖
    let δ := fun z => (p:ℝ)*val (limit z)
    let disc := fun r : J → K => ∏ i, ∏ j ∈ Finset.univ.erase i, (r i-r j)
    (∀ ε : ℝ, 0<ε → ∃ U : Set Y, IsOpen U ∧ 0 ∈ U ∧
      ∀ y ∈ U, ∀ r : K, Polynomial.eval r (P y)=0 →
        ‖r-a‖ < ε ∧ ∀ (j : ℕ) (z : I → F), z ∈ shell → u y=π^j • z →
          ‖deriv y r / (h (e π))^j - limit z‖ < ε) ∧
    (∀ z ∈ shell, limit z ≠ 0) ∧
    (∃ c : ℝ, 0<c ∧ ∀ z ∈ shell, c ≤ ‖limit z‖) ∧
    (∀ z ∈ shell, ∃ V, IsOpen V ∧ z ∈ V ∧ ∀ w ∈ V ∩ shell, δ w=δ z) ∧
    Set.Finite (δ '' shell) ∧ (∃ B : ℝ, ∀ z ∈ shell, |δ z| ≤ B) ∧
    (∀ y (r : J → K), P y=(∏ i : J, ((Polynomial.X : Polynomial K) - Polynomial.C (r i))) →
      disc r = ∏ i, deriv y (r i)) ∧
    ∃ U : Set Y, IsOpen U ∧ 0 ∈ U ∧
      ∀ y ∈ U, ∀ (j : ℕ) (z : I → F), z ∈ shell → u y=π^j • z →
        (∀ r : K, Polynomial.eval r (P y)=0 →
          ‖deriv y r / (h (e π))^j‖ = ‖limit z‖) ∧
        ∀ r : J → K, P y=(∏ i : J, ((Polynomial.X : Polynomial K) - Polynomial.C (r i))) →
          disc r ≠ 0 ∧ val (disc r)=p*(j:ℝ)+δ z ∧
          ∀ b : ℝ, (∃ n : ℤ, val (disc r)+b=n) → ∃ m : ℤ, δ z+b=m)) := by
  classical
  intro F L K Y _ _ _ _ _ _ _ _ p _ _ I J e h shell π a u C d hp hπ hπ' he hh
    hs ha hd hu hu0 hdc hd0 hC hC0 mul P deriv limit val δ disc
  have hec : Continuous e := (AddMonoidHomClass.isometry_of_norm e he).continuous
  have hhc : Continuous h := (AddMonoidHomClass.isometry_of_norm h hh).continuous
  have ht : 0 < ‖h (e π)‖ := by rwa [hh,he]
  have ht' : ‖h (e π)‖ < 1 := by rwa [hh,he]
  have hm (y) (z:I → F) (c:F) : mul y (c • z) = e c • mul y z := by
    have H : (fun i => e ((c • z) i)) = e c • (fun i => e (z i)) := by
      ext i
      simp [RingHom.map_mul]
    dsimp only [mul]
    rw [H, Matrix.mulVec_smul]
  have hn (z) (hz:z ∈ shell) : limit z ≠ 0 := by
    apply UnitDisc.nonzero p hp a ha hd (mul 0 z)
    intro hv
    have h1 : (fun i => e (z i)) = 0 :=
      Matrix.mulVec_injective_iff_isUnit.mpr hC0 (hv.trans (Matrix.mulVec_zero _).symm)
    have h2 : z = 0 := by
      ext i
      apply (algebraMap F L).injective
      exact (congrFun h1 i).trans (map_zero e).symm
    change ‖z‖ = 1 at hz
    simp [h2] at hz
  let G := fun (q:Y × K) (z:I → F) =>
    ∑ i : I, ((p-1-i.val : ℕ):K)*h (mul q.1 z i)*q.2^(p-2-i.val)
  have hc (z:I → F) : ContinuousAt (fun q : (Y × K) × (I → F) => G q.1 q.2) ((0,a),z) := by
    have hc' : ContinuousAt (fun q : (Y × K) × (I → F) => C q.1.1) ((0,a),z) :=
      ContinuousAt.comp (f := fun q : (Y × K) × (I → F) => q.1.1)
        (x := ((0,a),z)) hC (by fun_prop)
    let A := fun q : (Matrix I I L × K) × (I → F) =>
      ∑ i : I, ((p-1-i.val : ℕ):K)*h (q.1.1.mulVec (fun j => e (q.2 j)) i)*q.1.2^(p-2-i.val)
    have ha' : Continuous A := by
      unfold A
      simp only [Matrix.mulVec,dotProduct]
      fun_prop
    exact ha'.continuousAt.comp (f := fun q : (Y × K) × (I → F) => ((C q.1.1,q.1.2),q.2))
      ((hc'.prodMk_nhds continuousAt_fst.snd).prodMk_nhds continuousAt_snd)
  have hl : Continuous limit := by
    unfold limit mul
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  obtain ⟨hmin,hlocal,hfin,hbound⟩ := UnitDisc.compact shell hs limit hl hn
    (fun x => (p:ℝ) * (Real.log x / Real.log ‖π‖))
  have hD (y) (j:ℕ) (z:I → F) (hy:u y = π^j • z) (r:K) :
      deriv y r / (h (e π))^j = G (y,r) z := by
    have eq (i:I) : h (mul y (u y) i) = (h (e π))^j * h (mul y z i) := by
      rw [hy,hm,Pi.smul_apply,smul_eq_mul,map_mul,map_pow,map_pow]
    unfold deriv P G
    simp_rw [eq]
    exact UnitDisc.scaled p _ _ _ _ (pow_ne_zero _ (norm_pos_iff.mp ht))
  have hcB : ContinuousAt (fun y i => h (mul y (u y) i)) 0 := by
    let A := fun q : (Matrix I I L) × (I → F) => fun i =>
      h (q.1.mulVec (fun j => e (q.2 j)) i)
    have ha' : Continuous A := by
      unfold A
      simp only [Matrix.mulVec,dotProduct]
      fun_prop
    exact ha'.continuousAt.comp (f := fun y => (C y,u y)) (hC.prodMk_nhds hu)
  have h0 : (fun i => h (mul 0 (u 0) i)) = 0 := by
    ext i
    simp [mul,hu0,Matrix.mulVec,dotProduct]
  have hmain (ε:ℝ) (heps:0<ε) : ∃ U:Set Y, IsOpen U ∧ 0 ∈ U ∧
      ∀ y ∈ U, ∀ r : K, Polynomial.eval r (P y)=0 →
        ‖r-a‖ < ε ∧ ∀ (j : ℕ) (z : I → F), z ∈ shell → u y=π^j • z →
          ‖deriv y r / (h (e π))^j - limit z‖ < ε := by
    have hevent := UnitDisc.uniform ((0:Y),a) shell hs G (fun z _ => hc z) ε heps
    obtain ⟨U,hU,V,hV,hsub⟩ := mem_nhds_prod_iff.mp hevent
    obtain ⟨η,hη,hηV⟩ := Metric.mem_nhds_iff.mp hV
    have hr := UnitDisc.roots p hp a _ (fun y => h (d y)) hcB h0
      (hhc.continuousAt.comp hdc) hd0 (min ε η) (lt_min heps hη)
    obtain ⟨W, hW,ho,hW0⟩ := mem_nhds_iff.mp (Filter.inter_mem hU hr)
    refine ⟨W,ho,hW0,fun y hy r hroot => ?_⟩
    have b := (hW hy).2 r hroot
    refine ⟨lt_of_lt_of_le b (min_le_left ..),fun j z hz hyz => ?_⟩
    rw [hD y j z hyz]
    have hv : r ∈ V := hηV (Metric.mem_ball.mpr (by
      rw [dist_eq_norm]; exact lt_of_lt_of_le b (min_le_right ..)))
    exact hsub (show (y,r) ∈ U ×ˢ V from ⟨(hW hy).1,hv⟩) z hz
  have hdisc (y) (r:J → K) (hr:P y=∏ i, (Polynomial.X - Polynomial.C (r i))) :
      disc r = ∏ i, deriv y (r i) := UnitDisc.disc p _ r hr
  obtain ⟨B,_,hB⟩ := hbound
  refine ⟨hmain,hn,hmin,hlocal,hfin,⟨B,hB⟩,hdisc,?_⟩
  obtain ⟨c,hc0,hcm⟩ := hmin
  obtain ⟨U,ho,hU,hw⟩ := hmain c hc0
  refine ⟨U,ho,hU,fun y hy j z hz hyz => ?_⟩
  have same (r:K) (hr:Polynomial.eval r (P y) = 0) :
      ‖deriv y r / (h (e π))^j‖ = ‖limit z‖ :=
    UnitDisc.same (lt_of_lt_of_le ((hw y hy r hr).2 j z hz hyz) (hcm z hz))
  refine ⟨same,fun r hr => ?_⟩
  rw [hdisc y r hr]
  have heq (i) := same (r i) (by
    rw [hr, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
  simpa only [hh,he] using
    (UnitDisc.value p (h (e π)) (limit z) j ht ht' (hn z hz) (fun i => deriv y (r i)) heq)
