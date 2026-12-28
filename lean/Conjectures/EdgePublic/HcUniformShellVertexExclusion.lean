import Mathlib

namespace Shell138

open Filter Topology

theorem partTwo : (∀ (F E G Y J:Type) [NontriviallyNormedField F] [ProperSpace F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E] [Group G]
 (π:F) (d r m:ℕ) (e:E ≃L[F] (Fin r → F)) (β:Fin r → Fin d → ℤ)
 (t:(Fin d → ℤ) → E ≃ₗ[F] E) (ad:G →* (E ≃ₗ[F] E))
 (T:Submodule ℂ (LocallyConstant E ℂ)) (pull:G → T ≃ₗ[ℂ] T)
 (dil:ℕ → T →ₗ[ℂ] T) (B:E →ₗ[F] E →ₗ[F] F) (ψ:F → ℂ)
 (b:Fin m → T) (osc:Fin m → F → E → T) (br:E →ₗ[F] E →ₗ[F] E)
 (K:Set E) (ball:Y → Set E) (o:Y) (h:(Fin d → ℤ) → Y → ℝ)
 (lam:J → Fin d → ℤ) (v:J → Fin m),
 0<‖π‖ → ‖π‖<1 → IsCompact K → IsLocallyConstant ψ → ψ 0=1 →
 (∀ x y,ψ (x+y)=ψ x*ψ y) → (∃ x,ψ x≠1) →
 (∀ f,f∈T ↔ HasCompactSupport (f:E → ℂ)) →
 (∀ g f X,(pull g f).val X=f.val (ad g X)) →
 (∀ k f X,(dil k f).val X=f.val (π^k • X)) →
 (∀ i a ξ X,(osc i a ξ).val X=(b i).val X*ψ (a*B X ξ)) →
 (∀ l X i,e (t l X) i=π^(∑ a,β i a*l a) * e X i) →
 (∀ i,tsupport ((b i).val:E → ℂ)⊆ball o) →
 (∀ j Z,Z∈tsupport ((b (v j)).val:E → ℂ) →
   ∀ y,h (lam j) y<h (lam j) o → Z∉ball y) →
 (∀ (i:Fin m) (W:ℕ → T →ₗ[ℂ] ℂ) (a:ℕ → F) (ξ:ℕ → E) (E₀:E),
   (∀ j g f,W j (pull g f)=W j f) →
   Filter.Tendsto (fun j => ‖a j‖) Filter.atTop Filter.atTop →
   Filter.Tendsto ξ Filter.atTop (nhds E₀) → E₀≠0 →
   (∀ j,W j (osc i (a j) (ξ j))≠0) →
   ∃ Z∈tsupport ((b i).val:E → ℂ),br Z E₀=0) →
 (∀ (E₀:E) (l:ℕ → Fin d → ℤ),E₀≠0 →
   (∀ i,e E₀ i≠0 → Filter.Tendsto (fun j => ∑ a,β i a*l j a)
      Filter.atTop Filter.atTop) →
   ∃ y:Y, (∀ Z∈ball o,br Z E₀=0 → Z∈ball y) ∧
     ∀ᶠ j in Filter.atTop,h (l j) y<h (l j) o) →
 let y:=fun (j:J) (X:E) => (t (lam j)).symm X
 (∀ (k:ℕ → ℕ) (a:ℕ → J) (X:ℕ → E),
   (∀ n,X n∈K) → Filter.Tendsto (fun n => ‖y (a n) (X n)‖) Filter.atTop Filter.atTop →
   ∃ (s:ℕ → ℕ) (c:ℕ → F) (E₀:E),StrictMono s ∧ (∀ n,c n≠0) ∧ E₀≠0 ∧
   Filter.Tendsto (fun n => ‖c n‖) Filter.atTop (nhds 0) ∧
   Filter.Tendsto (fun n => c n • y (a (s n)) (X (s n))) Filter.atTop (nhds E₀) ∧
   Filter.Tendsto (fun n => ‖π^(-(k (s n):ℤ))/c n‖) Filter.atTop Filter.atTop ∧
   ∀ i,e E₀ i≠0 → Filter.Tendsto (fun n => ∑ z,β i z*lam (a (s n)) z)
     Filter.atTop Filter.atTop) ∧
 ∃ R:ℝ,∀ (k:ℕ) (j:J) (X:E),X∈K → ∀ W:T →ₗ[ℂ] ℂ,
 (∀ g f,W (pull g f)=W f) →
 W (dil k (osc (v j) (π^(-(k:ℤ))) ((t (lam j)).symm X)))≠0 →
 ‖(t (lam j)).symm X‖≤R) := by
  classical
  intro F E G Y J _ _ _ _ _ _ π d r m e β t ad T pull dil B ψ b osc br K ball o h lam v
    hπ hπ' hK hψ hψ0 hψa hψn hT hpull hdil hosc hcoord hball hexcl hstat hcent y
  let : ProperSpace E := FiniteDimensional.proper F E
  have hnorm : (∀ (k:ℕ → ℕ) (a:ℕ → J) (X:ℕ → E),
   (∀ n,X n∈K) → Filter.Tendsto (fun n => ‖y (a n) (X n)‖) Filter.atTop Filter.atTop →
   ∃ (s:ℕ → ℕ) (c:ℕ → F) (E₀:E),StrictMono s ∧ (∀ n,c n≠0) ∧ E₀≠0 ∧
   Filter.Tendsto (fun n => ‖c n‖) Filter.atTop (nhds 0) ∧
   Filter.Tendsto (fun n => c n • y (a (s n)) (X (s n))) Filter.atTop (nhds E₀) ∧
   Filter.Tendsto (fun n => ‖π^(-(k (s n):ℤ))/c n‖) Filter.atTop Filter.atTop ∧
   ∀ i,e E₀ i≠0 → Filter.Tendsto (fun n => ∑ z,β i z*lam (a (s n)) z)
     Filter.atTop Filter.atTop) := by
    intro k a X hX hlarge
    let D := fun n => y (a n) (X n)
    have hD : Tendsto (fun n => ‖D n‖) atTop atTop := hlarge
    have hr : 1 < ‖π⁻¹‖ := by rw [norm_inv]; exact one_lt_inv₀ hπ |>.mpr hπ'
    have hscale (n : ℕ) : ∃ c : F, c ≠ 0 ∧ (D n ≠ 0 →
        ‖c • D n‖ < 1 ∧ 1 / ‖π⁻¹‖ ≤ ‖c • D n‖) := by
      by_cases hz : D n = 0
      · exact ⟨1, one_ne_zero, fun hn => (hn hz).elim⟩
      obtain ⟨c, hc, hu, hl, _⟩ := rescale_to_shell hr zero_lt_one hz
      exact ⟨c, hc, fun _ => ⟨hu, hl⟩⟩
    choose c hc hsc using hscale
    let A := Metric.closedBall (0 : E) 1 \ Metric.ball 0 (1 / ‖π⁻¹‖)
    have hA : IsCompact A := (isCompact_closedBall 0 1).diff Metric.isOpen_ball
    have hpos : ∀ᶠ n in atTop, 0 < ‖D n‖ := hD.eventually (eventually_gt_atTop 0)
    have hev : ∀ᶠ n in atTop, (c n • D n, X n) ∈ A ×ˢ K := by
      filter_upwards [hpos] with n hn
      obtain ⟨hu,hl⟩ := hsc n (norm_pos_iff.mp hn)
      exact ⟨by simpa [A, Metric.mem_closedBall, Metric.mem_ball] using And.intro hu.le hl, hX n⟩
    obtain ⟨p, hp, s, hs, ht⟩ :=
      (hA.prod hK).tendsto_subseq' (x := fun n => (c n • D n, X n)) hev.frequently
    have hE : Tendsto (fun n => c (s n) • D (s n)) atTop (𝓝 p.1) := ht.fst_nhds
    have hE0 : p.1 ≠ 0 := by
      intro hz
      apply hp.1.2
      rw [hz, Metric.mem_ball, dist_self]
      exact div_pos zero_lt_one (lt_trans zero_lt_one hr)
    have hc0 : Tendsto (fun n => ‖c n‖) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hD.const_div_atTop 1)
        (Eventually.of_forall fun n => norm_nonneg _)
      filter_upwards [hpos] with n hn
      apply (le_div_iff₀ hn).mpr
      rw [← norm_smul]
      exact (hsc n (norm_pos_iff.mp hn)).1.le
    have hcs : Tendsto (fun n => ‖c (s n)‖) atTop (𝓝 0) := hc0.comp hs.tendsto_atTop
    refine ⟨s, c ∘ s, p.1, hs, fun n => hc (s n), hE0, hcs, hE, ?_, ?_⟩
    · have ht0 := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hcs (s := Set.Ioi 0) (Eventually.of_forall fun n => norm_pos_iff.mpr (hc (s n)))
      refine tendsto_atTop_mono ?_ ht0.inv_tendsto_nhdsGT_zero
      intro n
      change ‖c (s n)‖⁻¹ ≤ ‖π ^ (-(k (s n) : ℤ)) / c (s n)‖
      rw [norm_div, norm_zpow, div_eq_mul_inv]
      apply le_mul_of_one_le_left (by positivity)
      simpa using zpow_le_zpow_right_of_le_one₀ hπ hπ'.le
        (show -(k (s n) : ℤ) ≤ 0 by simp)
    · intro i hi
      let L := fun n => ∑ z, β i z * lam (a (s n)) z
      have hnum : Tendsto (fun n => c (s n) * e (X (s n)) i) atTop (𝓝 (0 : F)) := by
        have htX : Tendsto (fun n => X (s n)) atTop (𝓝 p.2) := ht.snd_nhds
        have hXi := (e.continuous.continuousAt.tendsto.comp htX).apply_nhds i
        simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr hcs).mul hXi
      have hden : Tendsto (fun n => e (c (s n) • D (s n)) i) atTop (𝓝 (e p.1 i)) :=
        (e.continuous.continuousAt.tendsto.comp hE).apply_nhds i
      have hp0 : Tendsto (fun n => π ^ L n) atTop (𝓝 (0 : F)) := by
        have hq := hnum.div hden hi
        rw [zero_div] at hq
        apply hq.congr'
        filter_upwards [hden.eventually (eventually_ne_nhds hi)] with n hn
        rw [Pi.div_apply, div_eq_iff hn, e.map_smul, Pi.smul_apply, smul_eq_mul]
        have heq : e (X (s n)) i = π ^ L n * e (D (s n)) i := by
          simpa only [D, y, LinearEquiv.apply_symm_apply, L] using
            hcoord (lam (a (s n))) (D (s n)) i
        rw [heq]
        ring
      apply tendsto_atTop.2
      intro M
      filter_upwards [hp0.norm.eventually (gt_mem_nhds
        (show ‖(0:F)‖ < ‖π‖ ^ M by rw [norm_zero]; positivity))] with n hn
      rw [norm_zpow] at hn
      exact (zpow_le_zpow_iff_right_of_lt_one₀ hπ hπ').mp hn.le
  refine ⟨hnorm, ?_⟩
  by_contra! hbad
  choose k a X hx W hw hne hlarge using fun n : ℕ => hbad (n : ℝ)
  have ht : Tendsto (fun n => ‖y (a n) (X n)‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hlarge n).le) tendsto_natCast_atTop_atTop
  obtain ⟨s, c, E₀, hs, hc, hE₀, _, htE, htπ, htL⟩ := hnorm k a X hx ht
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber (fun n => v (a (s n)))
  let P := fun n => v (a (s n)) = i
  have hP : (Set.ofPred P).Infinite := Set.infinite_coe_iff.mp hi
  let u := Nat.nth P
  have hu : Tendsto u atTop atTop := (Nat.nth_strictMono hP).tendsto_atTop
  have heq (n : ℕ) : v (a (s (u n))) = i := Nat.nth_mem_of_infinite hP n
  let w := fun n => (W (s (u n))).comp (dil (k (s (u n))))
  let α := fun n => π ^ (-(k (s (u n)) : ℤ)) / c (u n)
  let ξ := fun n => c (u n) • y (a (s (u n))) (X (s (u n)))
  have hinv (n : ℕ) (g : G) (f : T) : w n (pull g f) = w n f := by
    have he (l : ℕ) : dil l (pull g f) = pull g (dil l f) := by
      apply Subtype.ext
      apply LocallyConstant.ext
      intro Z
      rw [hdil, hpull, hpull, hdil, map_smul]
    simp only [w, LinearMap.comp_apply, he, hw]
  have hnon (n : ℕ) : w n (osc i (α n) (ξ n)) ≠ 0 := by
    have he : osc i (α n) (ξ n) = osc (v (a (s (u n)))) (π ^ (-(k (s (u n)) : ℤ)))
        (y (a (s (u n))) (X (s (u n)))) := by
      rw [heq n]
      apply Subtype.ext
      apply LocallyConstant.ext
      intro Z
      rw [hosc, hosc]
      dsimp only [α, ξ]
      rw [map_smul, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (hc (u n))]
    rw [he]
    exact hne (s (u n))
  obtain ⟨Z,hZ,hbr⟩ := hstat i w α ξ E₀ hinv (htπ.comp hu) (htE.comp hu) hE₀ hnon
  obtain ⟨y',hy',hlt⟩ := hcent E₀ (fun n => lam (a (s (u n)))) hE₀
    (fun j hj => (htL j hj).comp hu)
  obtain ⟨n,hn⟩ := hlt.exists
  exact hexcl (a (s (u n))) Z (by rw [heq n]; exact hZ) y' hn (hy' Z (hball i hZ) hbr)

end Shell138

namespace Shell138

theorem partOne :
(∀ (F E J:Type) [NontriviallyNormedField F] [NormedAddCommGroup E]
 [NormedSpace F E] (π:F) (m:ℕ) (b:Fin m → LocallyConstant E ℂ)
 (U:ℤ → Set E) (N:Set E) (v:J → Fin m) (g:J → E ≃ₗ[F] E)
 (p:ℤ → J → LocallyConstant E ℂ),
 π≠0 → (∀ k,IsOpen (U k) ∧ IsClosed (U k)) → N⊆U (-1) →
 (∀ k X,X∈U k ↔ π^k • X∈U 0) →
 (∀ j k X,g j X∈U k ↔ X∈U k) →
 (∀ i,HasCompactSupport (b i:E → ℂ)) →
 (∀ k j X,p k j X=b (v j) (π^k • (g j).symm X)) →
 (∀ k,LocallyFinite (fun j => tsupport (p k j:E → ℂ))) →
 (∀ k X (S:Finset J),(∀ j,p k j X≠0 → j∈S) →
   (X∈U k → ∑ j∈S,p k j X=1) ∧ (X∉U k → ∑ j∈S,p k j X=0)) →
 ∃ b':Fin m → LocallyConstant E ℂ,
 (∀ i X,(X∈U (-1) → b' i X=0) ∧ (X∉U (-1) → b' i X=b i X)) ∧
 (∀ i,HasCompactSupport (b' i:E → ℂ) ∧ Disjoint (tsupport (b' i:E → ℂ)) N) ∧
 ∀ (k:ℤ) (f:LocallyConstant E ℂ),HasCompactSupport (f:E → ℂ) →
 ∃ S:Finset J,∀ X:E,
 (X∈U k\U (k-1) → (∑ j∈S,b' (v j) (π^k • (g j).symm X))*f X=f X) ∧
 (X∉U k\U (k-1) → (∑ j∈S,b' (v j) (π^k • (g j).symm X))*f X=0)) := by
  classical
  intro F E J _ _ _ π m b U N v g p hπ hU hN hs hg hb hp hloc hsum
  have hc : IsClopen (U (-1)) := ⟨(hU _).2, (hU _).1⟩
  let b' := fun i => (b i).indicator hc.compl
  have hzero (i : Fin m) (X : E) (hX : X ∈ U (-1)) : b' i X = 0 :=
    (b i).indicator_of_notMem hc.compl (fun h => h hX)
  have heq (i : Fin m) (X : E) (hX : X ∉ U (-1)) : b' i X = b i X :=
    (b i).indicator_of_mem hc.compl hX
  refine ⟨b', fun i X => ⟨hzero i X, heq i X⟩, ?_, ?_⟩
  · intro i
    have hsub : Function.support (b' i : E → ℂ) ⊆ (U (-1))ᶜ :=
      fun X hX h => hX (hzero i X h)
    constructor
    · apply (hb i).mono
      intro X hX
      exact fun h => hX ((heq i X (hsub hX)).trans h)
    · have hcl : tsupport (b' i : E → ℂ) ⊆ (U (-1))ᶜ :=
        closure_minimal hsub hc.compl.isClosed
      exact Set.disjoint_left.mpr fun _ hX hXN => hcl hX (hN hXN)
  intro k f hf
  have hfin := (hloc k).finite_nonempty_inter_compact hf.isCompact
  let S := hfin.toFinset
  refine ⟨S, ?_⟩
  intro X
  by_cases hfx : f X = 0
  · simp only [hfx, mul_zero, implies_true, and_self]
  have hmem (j : J) (hj : p k j X ≠ 0) : j ∈ S :=
    hfin.mem_toFinset.mpr ⟨X, subset_tsupport _ hj, subset_tsupport _ hfx⟩
  have hm (j : J) : π ^ k • (g j).symm X ∈ U (-1) ↔ X ∈ U (k-1) := by
    rw [hs (-1) _, ← mul_smul, ← zpow_add₀ hπ, show (-1 : ℤ) + k = k-1 by omega,
      ← hs (k-1) _, ← hg j (k-1) ((g j).symm X), (g j).apply_symm_apply]
  have hsame (hx : X ∉ U (k-1)) :
      (∑ j ∈ S, b' (v j) (π ^ k • (g j).symm X)) = ∑ j ∈ S, p k j X := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hp]
    exact heq _ _ (mt (hm j).mp hx)
  constructor
  · intro hx
    rw [hsame hx.2, (hsum k X S hmem).1 hx.1, one_mul]
  · intro hx
    by_cases hlo : X ∈ U (k-1)
    · have hz : (∑ j ∈ S, b' (v j) (π ^ k • (g j).symm X)) = 0 :=
        Finset.sum_eq_zero fun j _ => hzero _ _ ((hm j).mpr hlo)
      rw [hz, zero_mul]
    · have hhi : X ∉ U k := fun h => hx ⟨h, hlo⟩
      rw [hsame hlo, (hsum k X S hmem).2 hhi, zero_mul]

end Shell138

namespace Shell138
open MeasureTheory

theorem firstThree : ∀ (F E A J:Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
 [NormedAddCommGroup E] [IsUltrametricDist E] [NormedSpace F E]
 [FiniteDimensional F E] [MeasurableSpace E] [BorelSpace E]
 (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
 (π:F) (ψ:F → ℂ) (B:E →ₗ[F] E →ₗ[F] F)
 (T:Submodule ℂ (LocallyConstant E ℂ)) (ft:T ≃ₗ[ℂ] T)
 (m:ℕ) (b:Fin m → T) (N K C:Set E) (jac:ℕ → ℂ)
 (f:ℕ → Fin m → E → T) (osc:T → ℕ → E → T)
 (TW DW:A → T →ₗ[ℂ] ℂ) (v:J → Fin m) (x:J → E → E),
 0<‖π‖ → ‖π‖<1 → IsLocallyConstant ψ → ψ 0=1 →
 (∀ a b,ψ (a+b)=ψ a*ψ b) → (∀ a,‖ψ a‖=1) →
 (∀ z,z∈N ↔ -z∈N) → IsCompact K →
 (∀ a,a∈T ↔ HasCompactSupport (a:E → ℂ)) →
 (∀ a X,(ft a).val X=∫ Z,a.val Z*ψ (B Z X) ∂μ) →
 (∀ a X,(ft.symm a).val X=∫ Z,a.val Z*ψ (-B Z X) ∂μ) →
 (∀ k (a:T),(∫ Z,a.val (π^k • Z) ∂μ)=jac k*(∫ Z,a.val Z ∂μ)) →
 (∀ k i ξ Z,(f k i ξ).val Z=(b i).val (π^k • Z)*ψ (B Z ξ)) →
 (∀ a k z X,(osc a k z).val X=a.val X*ψ (π^(-(k:ℤ))*B z X)) →
 (∀ i,Disjoint (tsupport ((b i).val:E → ℂ)) N) →
 (∀ w a,DW w a=TW w (ft a)) →
 (∀ (a:T) (L:Set E),IsCompact L → Disjoint L N →
   ∃ k₀:ℕ,∀ k≥k₀,∀ z∈L,∀ w,DW w (osc a k z)=0) →
 (∀ w k j X,X∈C → TW w (f k (v j) (x j X))≠0 → x j X∈K) →
 (∀ k i ξ X,(ft.symm (f k i ξ)).val X=
   jac k*(ft.symm (b i)).val (π^(-(k:ℤ)) • (X-ξ))) ∧
 ∃ (M:AddSubgroup E) (L:Set E) (a:T),
 IsOpen (M:Set E) ∧ IsCompact (M:Set E) ∧
 (∀ i,tsupport ((ft.symm (b i)).val:E → ℂ)⊆M) ∧
 (∀ k:ℕ,∀ Z∈M,π^k • Z∈M) ∧ IsOpen L ∧ IsCompact L ∧
 (∀ X,(X∈L → a.val X=1) ∧ (X∉L → a.val X=0)) ∧
 (∀ k i ξ,ξ∈K → tsupport ((ft.symm (f k i ξ)).val:E → ℂ)⊆L) := by
  classical
  intro F E A J _ _ _ _ _ _ _ _ _ μ _ π ψ B T ft m b N K C jac f osc TW DW v x
    hπ hπ1 _hlc _h0 hadd _hnorm _hN hK hT _hft hinv hjac hf _hosc _hdis _hTW _hvan _hfreq
  have hπne : π ≠ 0 := norm_pos_iff.mp hπ
  have hscale (k : ℕ) (i : Fin m) (ξ X : E) :
      (ft.symm (f k i ξ)).val X =
        jac k * (ft.symm (b i)).val (π^(-(k:ℤ)) • (X-ξ)) := by
    let η := π^(-(k:ℤ)) • (X-ξ)
    have htest (Z : E) :
        (f 0 i (-η)).val Z = (b i).val Z * ψ (-B Z η) := by simp [hf]
    have hphase (Z : E) : B Z ξ + -B Z X = -B (π^k • Z) η := by
      simp only [η, map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub, zpow_neg, zpow_natCast]
      rw [← mul_sub, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hπne)]
      ring
    rw [hinv, hinv]
    change _ = jac k * (∫ Z, (b i).val Z * ψ (-B Z η) ∂μ)
    simp_rw [← htest]
    rw [← hjac]
    apply integral_congr_ae
    filter_upwards with Z
    rw [hf k, htest, mul_assoc, ← hadd, hphase]
  refine ⟨hscale, ?_⟩
  let : ProperSpace E := FiniteDimensional.proper F E
  have hcomp (i : Fin m) : IsCompact (tsupport ((ft.symm (b i)).val : E → ℂ)) :=
    (hT _).mp (ft.symm (b i)).property
  obtain ⟨R, hR, hbound⟩ := (hK.union (isCompact_iUnion hcomp)).isBounded.exists_pos_norm_le
  let M : AddSubgroup E := by
    refine { carrier := Metric.closedBall (0 : E) R, zero_mem' := Metric.mem_closedBall_self hR.le, add_mem' := ?_, neg_mem' := by simp }
    intro y z hy hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hy hz ⊢
    exact (IsUltrametricDist.norm_add_le_max y z).trans (max_le hy hz)
  have hmem (Z : E) : Z ∈ M ↔ ‖Z‖ ≤ R := by
    change Z ∈ Metric.closedBall (0 : E) R ↔ _
    rw [Metric.mem_closedBall, dist_zero_right]
  have hopen : IsOpen (M : Set E) := IsUltrametricDist.isOpen_closedBall (0:E) hR.ne'
  have hclosed : IsClosed (M : Set E) := Metric.isClosed_closedBall
  have hcompact : IsCompact (M : Set E) := isCompact_closedBall (0:E) R
  have hsupport (i : Fin m) : tsupport ((ft.symm (b i)).val : E → ℂ) ⊆ M :=
    fun Z hZ => (hmem Z).mpr (hbound Z (.inr (Set.mem_iUnion.mpr ⟨i, hZ⟩)))
  have hstable (k : ℕ) (Z : E) (hZ : Z ∈ M) : π^k • Z ∈ M := by
    rw [hmem, norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg Z) (pow_le_one₀ hπ.le hπ1.le)).trans
      ((hmem Z).mp hZ)
  have hcl : IsClopen (M : Set E) := ⟨hclosed, hopen⟩
  let a := LocallyConstant.charFn ℂ hcl
  have ha : a ∈ T := by
    apply (hT a).mpr
    apply HasCompactSupport.of_support_subset_isCompact hcompact
    intro Z hZ
    by_contra hn
    exact hZ ((LocallyConstant.charFn_eq_zero ℂ Z hcl).mpr hn)
  refine ⟨M, M, ⟨a, ha⟩, hopen, hcompact, hsupport, hstable, hopen, hcompact, ?_, ?_⟩
  · exact fun X => ⟨(LocallyConstant.charFn_eq_one ℂ X hcl).mpr,
      (LocallyConstant.charFn_eq_zero ℂ X hcl).mpr⟩
  intro k i ξ hξ
  apply closure_minimal _ hclosed
  intro X hX
  have hne : (ft.symm (f k i ξ)).val X ≠ 0 := hX
  rw [hscale] at hne
  have hη : π^(-(k:ℤ)) • (X-ξ) ∈ M :=
    hsupport i (subset_closure (show π^(-(k:ℤ)) • (X-ξ) ∈
      Function.support ((ft.symm (b i)).val : E → ℂ) from right_ne_zero_of_mul hne))
  have hd := hstable k _ hη
  rw [smul_smul, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero k hπne), one_smul] at hd
  have hξM := (hmem ξ).mpr (hbound ξ (.inl hξ))
  simpa using M.add_mem hd hξM

end Shell138

namespace Shell138

open MeasureTheory Filter
open scoped Topology

theorem finitePhases {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (S L : Set E) (hS : IsCompact S) (hL : IsCompact L)
    (w : E → ℂ) (hw : Integrable w μ) (hs : Function.support w ⊆ S)
    (P : E → E → ℂ) (hP : IsLocallyConstant (fun p : E × E => P p.1 p.2)) :
    ∃ (n:ℕ) (c:Fin n → ℂ) (z:Fin n → E), (∀ j, z j ∈ S) ∧
      ∀ X ∈ L, (∫ Z, w Z * P Z X ∂μ) = ∑ j, c j * P (z j) X := by
  classical
  let Q : E → L → ℂ := fun z x => P z x
  have hQ : IsLocallyConstant Q := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    have haux : IsLocallyConstant (fun p : E × E => P z p.2) :=
      hP.comp_continuous (show Continuous (fun p : E × E => (z,p.2)) from continuous_const.prodMk continuous_snd)
    have hopen : IsOpen {p : E × E | P p.1 p.2 = P z p.2} :=
      (hP.prodMk haux) {p : ℂ × ℂ | p.1 = p.2}
    obtain ⟨U,V,hu,_,hzu,hlv,h⟩ := generalized_tube_lemma
      (isCompact_singleton (x:=z)) hL hopen (by rintro ⟨u,v⟩ ⟨rfl,_⟩; rfl)
    filter_upwards [hu.mem_nhds (hzu (Set.mem_singleton z))] with u hu'
    funext x
    exact h (show (u,x.val) ∈ U ×ˢ V from ⟨hu',hlv x.property⟩)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let R := fun s : S => Q s.val
  let I := Set.range R
  let : Fintype I := (hQ.comp_continuous (continuous_subtype_val (p:=fun z => z ∈ S))).range_finite.fintype
  choose z hz using (fun i : I => show ∃ z : S, R z = i.val from i.property)
  let D := fun i : I => {z : E | Q z = i.val}
  let t := fun i : I => (D i).indicator w
  let c := fun i : I => ∫ Z, t i Z ∂μ
  have hi (i : I) : Integrable (t i) μ := hw.indicator (hQ.isOpen_fiber i.val).measurableSet
  let e := (Fintype.equivFin I).symm
  refine ⟨_,fun j => c (e j),fun j => (z (e j)).val,fun j => (z (e j)).property,?_⟩
  intro X hX
  have heq (Z : E) : w Z * P Z X = ∑ i : I, t i Z * P (z i).val X := by
    by_cases h : w Z = 0
    · simp [t,Set.indicator,h]
    have hzS := hs (show Z ∈ Function.support w from h)
    let i : I := ⟨Q Z,⟨⟨Z,hzS⟩,rfl⟩⟩
    rw [Finset.sum_eq_single i]
    · have he : P (z i).val X = P Z X := congrFun (hz i) ⟨X,hX⟩
      rw [he, show t i Z = w Z from Set.indicator_of_mem (show Z ∈ D i from rfl) _]
    · intro j _ hj
      have hn : Z ∉ D j := fun h => hj (Subtype.ext (Eq.symm h))
      rw [show t j Z = 0 from Set.indicator_of_notMem hn _, zero_mul]
    · simp
  calc
    _ = ∫ Z, ∑ i : I, t i Z * P (z i).val X ∂μ := by simp_rw [heq]
    _ = ∑ i : I, c i * P (z i).val X := by
      rw [integral_finsetSum Finset.univ (fun i _ => (hi i).mul_const (P (z i).val X))]
      simp only [integral_mul_const, c]
    _ = _ := (e.sum_comp (fun i => c i * P (z i).val X)).symm

end Shell138

namespace Shell138
open Filter MeasureTheory

set_option maxHeartbeats 1200000 in
theorem partThree : ∀ (F E A J:Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
 [NormedAddCommGroup E] [IsUltrametricDist E] [NormedSpace F E]
 [FiniteDimensional F E] [MeasurableSpace E] [BorelSpace E]
 (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
 (π:F) (ψ:F → ℂ) (B:E →ₗ[F] E →ₗ[F] F)
 (T:Submodule ℂ (LocallyConstant E ℂ)) (ft:T ≃ₗ[ℂ] T)
 (m:ℕ) (b:Fin m → T) (N K C:Set E) (jac:ℕ → ℂ)
 (f:ℕ → Fin m → E → T) (osc:T → ℕ → E → T)
 (TW DW:A → T →ₗ[ℂ] ℂ) (v:J → Fin m) (x:J → E → E),
 0<‖π‖ → ‖π‖<1 → IsLocallyConstant ψ → ψ 0=1 →
 (∀ a b,ψ (a+b)=ψ a*ψ b) → (∀ a,‖ψ a‖=1) →
 (∀ z,z∈N ↔ -z∈N) → IsCompact K →
 (∀ a,a∈T ↔ HasCompactSupport (a:E → ℂ)) →
 (∀ a X,(ft a).val X=∫ Z,a.val Z*ψ (B Z X) ∂μ) →
 (∀ a X,(ft.symm a).val X=∫ Z,a.val Z*ψ (-B Z X) ∂μ) →
 (∀ k (a:T),(∫ Z,a.val (π^k • Z) ∂μ)=jac k*(∫ Z,a.val Z ∂μ)) →
 (∀ k i ξ Z,(f k i ξ).val Z=(b i).val (π^k • Z)*ψ (B Z ξ)) →
 (∀ a k z X,(osc a k z).val X=a.val X*ψ (π^(-(k:ℤ))*B z X)) →
 (∀ i,Disjoint (tsupport ((b i).val:E → ℂ)) N) →
 (∀ w a,DW w a=TW w (ft a)) →
 (∀ (a:T) (L:Set E),IsCompact L → Disjoint L N →
   ∃ k₀:ℕ,∀ k≥k₀,∀ z∈L,∀ w,DW w (osc a k z)=0) →
 (∀ w k j X,X∈C → TW w (f k (v j) (x j X))≠0 → x j X∈K) →
 (∀ k i ξ X,(ft.symm (f k i ξ)).val X=
   jac k*(ft.symm (b i)).val (π^(-(k:ℤ)) • (X-ξ))) ∧
 ∃ (M:AddSubgroup E) (L:Set E) (a:T),
 IsOpen (M:Set E) ∧ IsCompact (M:Set E) ∧
 (∀ i,tsupport ((ft.symm (b i)).val:E → ℂ)⊆M) ∧
 (∀ k:ℕ,∀ Z∈M,π^k • Z∈M) ∧ IsOpen L ∧ IsCompact L ∧
 (∀ X,(X∈L → a.val X=1) ∧ (X∉L → a.val X=0)) ∧
 (∀ k i ξ,ξ∈K → tsupport ((ft.symm (f k i ξ)).val:E → ℂ)⊆L) ∧
 (∀ k i ξ,ξ∈K → ∃ (n:ℕ) (c:Fin n → ℂ) (z:Fin n → E),
   (∀ l,z l∈Neg.neg '' tsupport ((b i).val:E → ℂ)) ∧
   ft.symm (f k i ξ)=∑ l,c l • osc a k (z l)) ∧
 (∃ k₀:ℕ,∀ k≥k₀,∀ i ξ,ξ∈K → ∀ w,TW w (f k i ξ)=0) ∧
 ∃ k₀:ℕ,∀ k≥k₀,∀ j X,X∈C → ∀ w,TW w (f k (v j) (x j X))=0 := by
  classical
  intro F E A J _ _ _ _ _ _ _ _ _ μ _ π ψ B T ft m b N K C jac f osc TW DW v x
    hπ hπ1 hlc h0 hadd hnorm hN hK hT hft hinv hjac hf hosc hdis hTW hvan hfreq
  obtain ⟨hscale,M,L,a,hMo,hMc,hMs,hMp,hLo,hLc,ha,hsup⟩ :=
    firstThree F E A J μ π ψ B T ft m b N K C jac f osc TW DW v x
      hπ hπ1 hlc h0 hadd hnorm hN hK hT hft hinv hjac hf hosc hdis hTW hvan hfreq
  refine ⟨hscale,M,L,a,hMo,hMc,hMs,hMp,hLo,hLc,ha,hsup,?_⟩
  let S := fun i => tsupport ((b i).val:E → ℂ)
  have hS (i) : IsCompact (S i) := (hT _).mp (b i).property
  have expand : ∀ (k:ℕ) (i:Fin m) (ξ:E), ξ ∈ K →
      ∃ (n:ℕ) (c:Fin n → ℂ) (z:Fin n → E),
      (∀ l,z l ∈ Neg.neg '' S i) ∧
      ft.symm (f k i ξ) = ∑ l, c l • osc a k (z l) := by
    intro k i ξ hξ
    let r := π^(-(k:ℤ))
    let w := fun Z => jac k * (f 0 i (r • ξ)).val Z
    have hw : Integrable w μ := by
      have hi : Integrable ((f 0 i (r • ξ)).val : E → ℂ) μ :=
        (f 0 i (r • ξ)).val.continuous.integrable_of_hasCompactSupport ((hT _).mp (f 0 i (r • ξ)).property)
      exact hi.const_mul _
    have hw' : Function.support w ⊆ S i := by
      intro Z hZ
      apply subset_tsupport
      change (b i).val Z ≠ 0
      intro h
      apply hZ
      simp [w,hf,h]
    let P := fun (Z X:E) => ψ (r*B (-Z) X)
    let B' : E →ₗ[F] E →L[F] F := LinearMap.toContinuousLinearMap.toLinearMap.comp B
    have hc : Continuous (fun p : E × E => B (-p.1) p.2) :=
      (B'.continuous_of_finiteDimensional.comp continuous_fst.neg).clm_apply continuous_snd
    have hP : IsLocallyConstant (fun p : E × E => P p.1 p.2) :=
      hlc.comp_continuous (continuous_const.mul hc)
    obtain ⟨n,c,z,hz,he⟩ := finitePhases μ _ _ (hS i) hLc w hw hw' P hP
    refine ⟨n,c,fun j => -z j,fun j => ⟨z j,hz j,rfl⟩,?_⟩
    apply Subtype.ext
    apply LocallyConstant.ext
    intro X
    let ev : T →ₗ[ℂ] ℂ := (LocallyConstant.evalₗ ℂ X).comp T.subtype
    change (ft.symm (f k i ξ)).val X = ev (∑ j, c j • osc a k (-z j))
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    change _ = ∑ j, c j * (osc a k (-z j)).val X
    by_cases hx : X ∈ L
    · simp only [hosc,(ha X).1 hx,one_mul]
      refine Eq.trans ?_ (he X hx)
      rw [hscale, hinv, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with Z
      change jac k * ((b i).val Z * ψ (-B Z (r • (X-ξ)))) = w Z * P Z X
      unfold w P
      rw [hf, pow_zero, one_smul, mul_assoc (jac k), mul_assoc, ← hadd]
      simp only [map_smul, map_sub, map_neg, LinearMap.neg_apply, smul_eq_mul]
      ring_nf
    · have he0 : (ft.symm (f k i ξ)).val X = 0 := by
        by_contra h
        exact hx (hsup k i ξ hξ (subset_tsupport _ h))
      simp [he0,hosc,(ha X).2 hx]
  refine ⟨expand,?_⟩
  have ev : ∀ᶠ k in atTop, ∀ i, ∀ z ∈ Neg.neg '' S i, ∀ w, DW w (osc a k z) = 0 := by
    refine eventually_all.mpr (fun i => ?_)
    have hd : Disjoint (Neg.neg '' S i) N := by
      rw [Set.disjoint_left]
      rintro _ ⟨z,hz,rfl⟩ hn
      exact Set.disjoint_left.mp (hdis i) hz ((hN z).mpr hn)
    exact eventually_atTop.2 (hvan a _ ((hS i).image continuous_neg) hd)
  obtain ⟨k₀,hk⟩ := eventually_atTop.1 ev
  have hz (k : ℕ) (hle : k₀ ≤ k) (i) (ξ) (hξ : ξ ∈ K) (w) : TW w (f k i ξ) = 0 := by
    obtain ⟨n,c,z,hs,he⟩ := expand k i ξ hξ
    rw [← ft.apply_symm_apply (f k i ξ), ← hTW, he, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul, hk k hle i _ (hs j) w, smul_zero]
  refine ⟨⟨k₀,hz⟩,k₀,?_⟩
  intro k hle j X hX w
  by_contra hn
  exact hn (hz k hle (v j) _ (hfreq w k j X hX hn) w)

end Shell138

open Shell138

theorem Conjectures.EdgePublic.HcUniformShellVertexExclusion : (by
  classical
  exact ((∀ (F E J:Type) [NontriviallyNormedField F] [NormedAddCommGroup E]
 [NormedSpace F E] (π:F) (m:ℕ) (b:Fin m → LocallyConstant E ℂ)
 (U:ℤ → Set E) (N:Set E) (v:J → Fin m) (g:J → E ≃ₗ[F] E)
 (p:ℤ → J → LocallyConstant E ℂ),
 π≠0 → (∀ k,IsOpen (U k) ∧ IsClosed (U k)) → N⊆U (-1) →
 (∀ k X,X∈U k ↔ π^k • X∈U 0) →
 (∀ j k X,g j X∈U k ↔ X∈U k) →
 (∀ i,HasCompactSupport (b i:E → ℂ)) →
 (∀ k j X,p k j X=b (v j) (π^k • (g j).symm X)) →
 (∀ k,LocallyFinite (fun j => tsupport (p k j:E → ℂ))) →
 (∀ k X (S:Finset J),(∀ j,p k j X≠0 → j∈S) →
   (X∈U k → ∑ j∈S,p k j X=1) ∧ (X∉U k → ∑ j∈S,p k j X=0)) →
 ∃ b':Fin m → LocallyConstant E ℂ,
 (∀ i X,(X∈U (-1) → b' i X=0) ∧ (X∉U (-1) → b' i X=b i X)) ∧
 (∀ i,HasCompactSupport (b' i:E → ℂ) ∧ Disjoint (tsupport (b' i:E → ℂ)) N) ∧
 ∀ (k:ℤ) (f:LocallyConstant E ℂ),HasCompactSupport (f:E → ℂ) →
 ∃ S:Finset J,∀ X:E,
 (X∈U k\U (k-1) → (∑ j∈S,b' (v j) (π^k • (g j).symm X))*f X=f X) ∧
 (X∉U k\U (k-1) → (∑ j∈S,b' (v j) (π^k • (g j).symm X))*f X=0)) ∧
(∀ (F E G Y J:Type) [NontriviallyNormedField F] [ProperSpace F]
 [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E] [Group G]
 (π:F) (d r m:ℕ) (e:E ≃L[F] (Fin r → F)) (β:Fin r → Fin d → ℤ)
 (t:(Fin d → ℤ) → E ≃ₗ[F] E) (ad:G →* (E ≃ₗ[F] E))
 (T:Submodule ℂ (LocallyConstant E ℂ)) (pull:G → T ≃ₗ[ℂ] T)
 (dil:ℕ → T →ₗ[ℂ] T) (B:E →ₗ[F] E →ₗ[F] F) (ψ:F → ℂ)
 (b:Fin m → T) (osc:Fin m → F → E → T) (br:E →ₗ[F] E →ₗ[F] E)
 (K:Set E) (ball:Y → Set E) (o:Y) (h:(Fin d → ℤ) → Y → ℝ)
 (lam:J → Fin d → ℤ) (v:J → Fin m),
 0<‖π‖ → ‖π‖<1 → IsCompact K → IsLocallyConstant ψ → ψ 0=1 →
 (∀ x y,ψ (x+y)=ψ x*ψ y) → (∃ x,ψ x≠1) →
 (∀ f,f∈T ↔ HasCompactSupport (f:E → ℂ)) →
 (∀ g f X,(pull g f).val X=f.val (ad g X)) →
 (∀ k f X,(dil k f).val X=f.val (π^k • X)) →
 (∀ i a ξ X,(osc i a ξ).val X=(b i).val X*ψ (a*B X ξ)) →
 (∀ l X i,e (t l X) i=π^(∑ a,β i a*l a) * e X i) →
 (∀ i,tsupport ((b i).val:E → ℂ)⊆ball o) →
 (∀ j Z,Z∈tsupport ((b (v j)).val:E → ℂ) →
   ∀ y,h (lam j) y<h (lam j) o → Z∉ball y) →
 (∀ (i:Fin m) (W:ℕ → T →ₗ[ℂ] ℂ) (a:ℕ → F) (ξ:ℕ → E) (E₀:E),
   (∀ j g f,W j (pull g f)=W j f) →
   Filter.Tendsto (fun j => ‖a j‖) Filter.atTop Filter.atTop →
   Filter.Tendsto ξ Filter.atTop (nhds E₀) → E₀≠0 →
   (∀ j,W j (osc i (a j) (ξ j))≠0) →
   ∃ Z∈tsupport ((b i).val:E → ℂ),br Z E₀=0) →
 (∀ (E₀:E) (l:ℕ → Fin d → ℤ),E₀≠0 →
   (∀ i,e E₀ i≠0 → Filter.Tendsto (fun j => ∑ a,β i a*l j a)
      Filter.atTop Filter.atTop) →
   ∃ y:Y, (∀ Z∈ball o,br Z E₀=0 → Z∈ball y) ∧
     ∀ᶠ j in Filter.atTop,h (l j) y<h (l j) o) →
 let y:=fun (j:J) (X:E) => (t (lam j)).symm X
 (∀ (k:ℕ → ℕ) (a:ℕ → J) (X:ℕ → E),
   (∀ n,X n∈K) → Filter.Tendsto (fun n => ‖y (a n) (X n)‖) Filter.atTop Filter.atTop →
   ∃ (s:ℕ → ℕ) (c:ℕ → F) (E₀:E),StrictMono s ∧ (∀ n,c n≠0) ∧ E₀≠0 ∧
   Filter.Tendsto (fun n => ‖c n‖) Filter.atTop (nhds 0) ∧
   Filter.Tendsto (fun n => c n • y (a (s n)) (X (s n))) Filter.atTop (nhds E₀) ∧
   Filter.Tendsto (fun n => ‖π^(-(k (s n):ℤ))/c n‖) Filter.atTop Filter.atTop ∧
   ∀ i,e E₀ i≠0 → Filter.Tendsto (fun n => ∑ z,β i z*lam (a (s n)) z)
     Filter.atTop Filter.atTop) ∧
 ∃ R:ℝ,∀ (k:ℕ) (j:J) (X:E),X∈K → ∀ W:T →ₗ[ℂ] ℂ,
 (∀ g f,W (pull g f)=W f) →
 W (dil k (osc (v j) (π^(-(k:ℤ))) ((t (lam j)).symm X)))≠0 →
 ‖(t (lam j)).symm X‖≤R) ∧
∀ (F E A J:Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
 [NormedAddCommGroup E] [IsUltrametricDist E] [NormedSpace F E]
 [FiniteDimensional F E] [MeasurableSpace E] [BorelSpace E]
 (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
 (π:F) (ψ:F → ℂ) (B:E →ₗ[F] E →ₗ[F] F)
 (T:Submodule ℂ (LocallyConstant E ℂ)) (ft:T ≃ₗ[ℂ] T)
 (m:ℕ) (b:Fin m → T) (N K C:Set E) (jac:ℕ → ℂ)
 (f:ℕ → Fin m → E → T) (osc:T → ℕ → E → T)
 (TW DW:A → T →ₗ[ℂ] ℂ) (v:J → Fin m) (x:J → E → E),
 0<‖π‖ → ‖π‖<1 → IsLocallyConstant ψ → ψ 0=1 →
 (∀ a b,ψ (a+b)=ψ a*ψ b) → (∀ a,‖ψ a‖=1) →
 (∀ z,z∈N ↔ -z∈N) → IsCompact K →
 (∀ a,a∈T ↔ HasCompactSupport (a:E → ℂ)) →
 (∀ a X,(ft a).val X=∫ Z,a.val Z*ψ (B Z X) ∂μ) →
 (∀ a X,(ft.symm a).val X=∫ Z,a.val Z*ψ (-B Z X) ∂μ) →
 (∀ k (a:T),(∫ Z,a.val (π^k • Z) ∂μ)=jac k*(∫ Z,a.val Z ∂μ)) →
 (∀ k i ξ Z,(f k i ξ).val Z=(b i).val (π^k • Z)*ψ (B Z ξ)) →
 (∀ a k z X,(osc a k z).val X=a.val X*ψ (π^(-(k:ℤ))*B z X)) →
 (∀ i,Disjoint (tsupport ((b i).val:E → ℂ)) N) →
 (∀ w a,DW w a=TW w (ft a)) →
 (∀ (a:T) (L:Set E),IsCompact L → Disjoint L N →
   ∃ k₀:ℕ,∀ k≥k₀,∀ z∈L,∀ w,DW w (osc a k z)=0) →
 (∀ w k j X,X∈C → TW w (f k (v j) (x j X))≠0 → x j X∈K) →
 (∀ k i ξ X,(ft.symm (f k i ξ)).val X=
   jac k*(ft.symm (b i)).val (π^(-(k:ℤ)) • (X-ξ))) ∧
 ∃ (M:AddSubgroup E) (L:Set E) (a:T),
 IsOpen (M:Set E) ∧ IsCompact (M:Set E) ∧
 (∀ i,tsupport ((ft.symm (b i)).val:E → ℂ)⊆M) ∧
 (∀ k:ℕ,∀ Z∈M,π^k • Z∈M) ∧ IsOpen L ∧ IsCompact L ∧
 (∀ X,(X∈L → a.val X=1) ∧ (X∉L → a.val X=0)) ∧
 (∀ k i ξ,ξ∈K → tsupport ((ft.symm (f k i ξ)).val:E → ℂ)⊆L) ∧
 (∀ k i ξ,ξ∈K → ∃ (n:ℕ) (c:Fin n → ℂ) (z:Fin n → E),
   (∀ l,z l∈Neg.neg '' tsupport ((b i).val:E → ℂ)) ∧
   ft.symm (f k i ξ)=∑ l,c l • osc a k (z l)) ∧
 (∃ k₀:ℕ,∀ k≥k₀,∀ i ξ,ξ∈K → ∀ w,TW w (f k i ξ)=0) ∧
 ∃ k₀:ℕ,∀ k≥k₀,∀ j X,X∈C → ∀ w,TW w (f k (v j) (x j X))=0)) := by
  exact ⟨partOne,partTwo,partThree⟩
