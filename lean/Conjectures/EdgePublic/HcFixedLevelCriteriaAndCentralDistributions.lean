import Mathlib

section
open scoped Classical in
private theorem hc47p0 : ((∀ (G E:Type) [Group G] [AddCommGroup E] [Module ℂ E]
      (r:Representation ℂ G E) (U V:Subgroup G) (P Q:Module.End ℂ E)
      (e:E) (y:G) (W:E →ₗ[ℂ] ℂ),
      let S:={w:E | ∃ (g:G) (v:E), (∀ u∈U, r u v=v) ∧ w=r g v}
      LinearMap.range P≤Submodule.span ℂ S → (∀ g, P*r g=r g*P) →
      (∀ g∈V, Q*r g=r g*Q) → Q (P e)=P e →
      W (r y e)=W (P (r y e)) → W (r y e)≠0 →
      P e≠0 ∧ ∃ g:G, ∃ v∈LinearMap.range Q, v≠0 ∧
        ∀ h∈V, g⁻¹*h*g∈U → r h v=v)) := by
  classical
  intro G E _ _ _ r U V P Q e y W S hP hcomm hQ hfix he hne
  have hp : P e ≠ 0 := by
    intro h
    apply hne
    rw [he,show P (r y e) = r y (P e) from DFunLike.congr_fun (hcomm y) e,
      h,map_zero,map_zero]
  have hex : ∃ x ∈ S, Q x ≠ 0 := by
    by_contra! hn
    have hle : Submodule.span ℂ S ≤ LinearMap.ker Q :=
      Submodule.span_le.mpr (fun x hx => hn x hx)
    have hz : Q (P e) = 0 := hle (hP ⟨e,rfl⟩)
    exact hp (hfix.symm.trans hz)
  obtain ⟨x,⟨g,v,hv,rfl⟩,hx⟩ := hex
  refine ⟨hp,g,Q (r g v),⟨r g v,rfl⟩,hx,?_⟩
  intro h hh hu
  rw [← show Q (r h (r g v)) = r h (Q (r g v)) from
    DFunLike.congr_fun (hQ h hh) (r g v)]
  have heq : r h (r g v) = r g (r (g⁻¹*h*g) v) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    simp [← mul_assoc]
  rw [heq,hv _ hu]
end

section
open scoped Classical in
private theorem hc47p1 : ((∀ (G:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (X:Type) (U:ℕ → Subgroup G) (good:Set (Subgroup G))
      (W:X → ℂ) (P:ℕ → X → ℂ) (supp:X → Set G)
      (D:Type) (e:Subgroup G → D → G → X) (fixed:D → Set G → Prop),
      let hc:=fun (A:Subgroup G) (Y:Set G) => ∀ V∈good, V≤A →
        ∀ d, ∀ y∈Y, W (e V d y)≠0 → ∃ g:G, fixed d {h | h∈V ∧ g⁻¹*h*g∈A}
      let eq:=fun (C:Set G) m => ∀ f, supp f⊆C → W f=P m f
      let loc:=∀ x:G, ∃ A∈good, hc A {y | x⁻¹*y∈A}
      let glob:=∃ A∈good, hc A Set.univ
      (∀ m, U m∈good) →
      (∀ x:G, ∃ C:Set G, x∈C ∧ IsOpen C ∧ IsCompact C) →
      (∀ x:G, ∀ C:Set G, x∈C → IsOpen C → ∀ m,
        ∃ A∈good, A≤U m ∧ ∀ a∈A, x*a∈C) →
      (∀ V∈good, ∀ d y z, z∈supp (e V d y) → y⁻¹*z∈V) →
      (∀ m, ∀ A∈good, A≤U m → ∀ V∈good, V≤A → ∀ d y, P m (e V d y)≠0 →
        ∃ g:G, fixed d {h | h∈V ∧ g⁻¹*h*g∈A}) →
      (loc → ∀ C:Set G, IsCompact C → IsOpen C → ∃ k, ∀ m≥k, eq C m) →
      (glob → ∃ k, ∀ m≥k, eq Set.univ m) →
      (loc ↔ (∀ C:Set G, IsCompact C → IsOpen C → ∃ k, ∀ m≥k, eq C m)) ∧
      (glob ↔ ∃ m, ∀ f, W f=P m f))) := by
  classical
  intro G _ _ _ X U good W P supp D e fixed hc eq loc glob hu ho hn hs hf hl hg
  refine ⟨⟨hl,?_⟩,⟨?_,?_⟩⟩
  · intro ht x
    obtain ⟨C,hx,hC,hk⟩ := ho x
    obtain ⟨m,hm⟩ := ht C hk hC
    obtain ⟨A,ha,hau,hac⟩ := hn x C hx hC m
    refine ⟨A,ha,?_⟩
    intro V hv hva d y hy hw
    apply hf m A ha hau V hv hva d y
    rw [← hm m le_rfl (e V d y) ?_]
    · exact hw
    intro z hz
    have hz' := A.mul_mem (show x⁻¹*y ∈ A from hy) (hva (hs V hv d y z hz))
    rw [mul_assoc,mul_inv_cancel_left] at hz'
    simpa using hac _ hz'
  · intro h
    obtain ⟨k,hk⟩ := hg h
    exact ⟨k,fun f => hk k le_rfl f (Set.subset_univ _)⟩
  · rintro ⟨m,hm⟩
    refine ⟨U m,hu m,?_⟩
    intro V hv hV d y _ hw
    apply hf m (U m) (hu m) le_rfl V hv hV d y
    rwa [← hm]
end

section
open scoped Classical in
private theorem hc47p2 : (∀ (G A:Type) [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [AddCommGroup A] [Module ℂ A]
      (μ:MeasureTheory.Measure G) (L R:G → Module.End ℂ A)
      (Z P D rev:Module.End ℂ A) (ev:A →ₗ[ℂ] (G → ℂ)) (Ω:Set G) (ε:ℝ),
      let W:=fun f => ev (Z (rev f)) 1
      let inner:=fun g f => L g (R g⁻¹ f)
      0<ε →
      (∀ g, Z*L g=L g*Z ∧ Z*R g=R g*Z) →
      (∀ g f, rev (inner g f)=inner g (rev f) ∧ ev (inner g f) 1=ev f 1) →
      (∀ f, D (P f)=D f ∧ Z (f-D f)=0 ∧ P (rev f)=rev (P f)) →
      let represents:=fun (T:A → ℂ) => ∃ f:G → ℂ,
        (∀ C:Set G, IsCompact C → MeasureTheory.IntegrableOn f C μ ∧
         MeasureTheory.IntegrableOn (fun x => ‖f x‖^(1+ε)) C μ) ∧
        (∀ x∈Ω, ∃ U:Set G, IsOpen U ∧ x∈U ∧ ∀ y∈U, f y=f x) ∧
        (∀ a, T a=∫ x, ev a x*f x ∂μ)
      (∀ T:A →ₗ[ℂ] ℂ, (∀ g f, T (inner g f)=T f) →
        represents (fun a => T (P a))) →
      Z*P=Z ∧ (∀ g f, W (inner g f)=W f) ∧ (∀ f, W (P f)=W f) ∧ represents W) := by
  classical
  intro G A _ _ _ _ _ μ L R Z P D rev ev Ω ε W inner _ hz hi hd represents hr
  have zD (f : A) : Z f = Z (D f) := by
    exact sub_eq_zero.mp ((map_sub Z f (D f)).symm.trans (hd f).2.1)
  have zp (f : A) : Z (P f) = Z f := by
    rw [zD (P f),(hd f).1,← zD f]
  have wi (g : G) (f : A) : W (inner g f) = W f := by
    have e : Z (inner g (rev f)) = inner g (Z (rev f)) := by
      unfold inner
      have ll (x : A) : Z (L g x) = L g (Z x) :=
        DFunLike.congr_fun (hz g).1 x
      have rr (x : A) : Z (R g⁻¹ x) = R g⁻¹ (Z x) :=
        DFunLike.congr_fun (hz g⁻¹).2 x
      rw [ll,rr]
    unfold W
    rw [(hi g f).1,e,(hi g _).2]
  have wp (f : A) : W (P f) = W f := by
    unfold W
    rw [← (hd f).2.2,zp]
  refine ⟨LinearMap.ext zp,wi,wp,?_⟩
  let T : A →ₗ[ℂ] ℂ := (LinearMap.proj (1:G)).comp (ev.comp (Z.comp rev))
  have eq : W = fun a => T (P a) := funext fun a => (wp a).symm
  rw [eq]
  exact hr T wi
end

theorem Conjectures.EdgePublic.HcFixedLevelCriteriaAndCentralDistributions : (by
  classical
  exact ((∀ (G E:Type) [Group G] [AddCommGroup E] [Module ℂ E]
      (r:Representation ℂ G E) (U V:Subgroup G) (P Q:Module.End ℂ E)
      (e:E) (y:G) (W:E →ₗ[ℂ] ℂ),
      let S:={w:E | ∃ (g:G) (v:E), (∀ u∈U, r u v=v) ∧ w=r g v}
      LinearMap.range P≤Submodule.span ℂ S → (∀ g, P*r g=r g*P) →
      (∀ g∈V, Q*r g=r g*Q) → Q (P e)=P e →
      W (r y e)=W (P (r y e)) → W (r y e)≠0 →
      P e≠0 ∧ ∃ g:G, ∃ v∈LinearMap.range Q, v≠0 ∧
        ∀ h∈V, g⁻¹*h*g∈U → r h v=v) ∧
    (∀ (G:Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (X:Type) (U:ℕ → Subgroup G) (good:Set (Subgroup G))
      (W:X → ℂ) (P:ℕ → X → ℂ) (supp:X → Set G)
      (D:Type) (e:Subgroup G → D → G → X) (fixed:D → Set G → Prop),
      let hc:=fun (A:Subgroup G) (Y:Set G) => ∀ V∈good, V≤A →
        ∀ d, ∀ y∈Y, W (e V d y)≠0 → ∃ g:G, fixed d {h | h∈V ∧ g⁻¹*h*g∈A}
      let eq:=fun (C:Set G) m => ∀ f, supp f⊆C → W f=P m f
      let loc:=∀ x:G, ∃ A∈good, hc A {y | x⁻¹*y∈A}
      let glob:=∃ A∈good, hc A Set.univ
      (∀ m, U m∈good) →
      (∀ x:G, ∃ C:Set G, x∈C ∧ IsOpen C ∧ IsCompact C) →
      (∀ x:G, ∀ C:Set G, x∈C → IsOpen C → ∀ m,
        ∃ A∈good, A≤U m ∧ ∀ a∈A, x*a∈C) →
      (∀ V∈good, ∀ d y z, z∈supp (e V d y) → y⁻¹*z∈V) →
      (∀ m, ∀ A∈good, A≤U m → ∀ V∈good, V≤A → ∀ d y, P m (e V d y)≠0 →
        ∃ g:G, fixed d {h | h∈V ∧ g⁻¹*h*g∈A}) →
      (loc → ∀ C:Set G, IsCompact C → IsOpen C → ∃ k, ∀ m≥k, eq C m) →
      (glob → ∃ k, ∀ m≥k, eq Set.univ m) →
      (loc ↔ (∀ C:Set G, IsCompact C → IsOpen C → ∃ k, ∀ m≥k, eq C m)) ∧
      (glob ↔ ∃ m, ∀ f, W f=P m f)) ∧
    ∀ (G A:Type) [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [AddCommGroup A] [Module ℂ A]
      (μ:MeasureTheory.Measure G) (L R:G → Module.End ℂ A)
      (Z P D rev:Module.End ℂ A) (ev:A →ₗ[ℂ] (G → ℂ)) (Ω:Set G) (ε:ℝ),
      let W:=fun f => ev (Z (rev f)) 1
      let inner:=fun g f => L g (R g⁻¹ f)
      0<ε →
      (∀ g, Z*L g=L g*Z ∧ Z*R g=R g*Z) →
      (∀ g f, rev (inner g f)=inner g (rev f) ∧ ev (inner g f) 1=ev f 1) →
      (∀ f, D (P f)=D f ∧ Z (f-D f)=0 ∧ P (rev f)=rev (P f)) →
      let represents:=fun (T:A → ℂ) => ∃ f:G → ℂ,
        (∀ C:Set G, IsCompact C → MeasureTheory.IntegrableOn f C μ ∧
         MeasureTheory.IntegrableOn (fun x => ‖f x‖^(1+ε)) C μ) ∧
        (∀ x∈Ω, ∃ U:Set G, IsOpen U ∧ x∈U ∧ ∀ y∈U, f y=f x) ∧
        (∀ a, T a=∫ x, ev a x*f x ∂μ)
      (∀ T:A →ₗ[ℂ] ℂ, (∀ g f, T (inner g f)=T f) →
        represents (fun a => T (P a))) →
      Z*P=Z ∧ (∀ g f, W (inner g f)=W f) ∧ (∀ f, W (P f)=W f) ∧ represents W)) := by
  exact ⟨hc47p0, hc47p1, hc47p2⟩
