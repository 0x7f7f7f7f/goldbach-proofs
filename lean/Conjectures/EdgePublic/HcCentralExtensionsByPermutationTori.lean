import Conjectures.EdgePublic.HcCentralExtensionsByPermutationTori.Split
import Conjectures.EdgePublic.HcCentralExtensionsByPermutationTori.Formal
import Conjectures.EdgePublic.HcCentralExtensionsByPermutationTori.Gen
import Conjectures.EdgePublic.HcCentralExtensionsByPermutationTori.Perm
import Conjectures.EdgePublic.HcCentralExtensionsByPermutationTori.Tensor

theorem Conjectures.EdgePublic.HcCentralExtensionsByPermutationTori : (by
  classical
  exact ((∀ (n:ℕ) (A:Matrix (Fin n) (Fin n) ℤ) (Λ:AddSubgroup (Fin n → ℤ)),
 Matrix.det A≠0 → (∀ x:Fin n → ℤ, A.mulVec x∈Λ) →
 Finite ((Fin n → ℤ)⧸Λ) ∧
 ∀ (F:Type) [Field F],Module.Finite F (AddMonoidAlgebra F ((Fin n → ℤ)⧸Λ))) ∧
(∀ (Γ M:Type) [Group Γ] [Fintype Γ] [DecidableEq Γ]
 [AddCommGroup M] [Fintype M] [DecidableEq M] [DistribMulAction Γ M],
 ∃ φ:((Γ×M) → ℤ) →+ M,
 (∀ x,φ x=∑ γ:Γ,∑ m:M,x (γ,m) • (γ • m)) ∧ Function.Surjective φ ∧
 (∀ γ x,φ (fun gm => x (γ⁻¹*gm.1,gm.2))=γ • φ x) ∧
 ∀ (R:Type) [CommRing R],
 Function.Injective (fun f:M →+ Additive Rˣ => f.comp φ) ∧
 ∀ (F:Type) [Field F],
 ∃ ψ:AddMonoidAlgebra F ((Γ×M) → ℤ) →ₐ[F] AddMonoidAlgebra F M,
 (∀ x,ψ (AddMonoidAlgebra.single x (1:F))=AddMonoidAlgebra.single (φ x) (1:F)) ∧
 Function.Surjective ψ ∧ Algebra.Smooth F (AddMonoidAlgebra F ((Γ×M) → ℤ))) ∧
(∀ (n c q:ℕ) (M Γ:Type) [AddCommGroup M] [Fintype M] [Group Γ]
 [DistribMulAction Γ M]
 (h:((Fin n → ℤ)×(Fin c → ℤ)) →+ M)
 (e:(Fin q → ℤ) →+ M)
 (a:Γ → (((Fin n → ℤ)×(Fin c → ℤ)) ≃+ ((Fin n → ℤ)×(Fin c → ℤ))))
 (b:Γ → ((Fin q → ℤ) ≃+ (Fin q → ℤ))),
 let X:=(Fin n → ℤ)×(Fin c → ℤ)
 let Q:=Fin q → ℤ
 let L₀:=h.ker
 let δ:X×Q →+ M:=h.comp (AddMonoidHom.fst X Q)-e.comp (AddMonoidHom.snd X Q)
 let L:=δ.ker
 Function.Surjective h → Function.Surjective e →
 (∀ γ x,h (a γ x)=γ • h x) → (∀ γ x,e (b γ x)=γ • e x) →
 (∀ γ z,z∈L → (a γ z.1,b γ z.2)∈L) ∧
 ∃ (ι:L₀ →+ L) (π:L →+ Q) (s:L →+ (Fin n → ℤ)),
 (∀ x,(ι x).val=(x.val,0)) ∧ (∀ x,π x=x.val.2) ∧
 (∀ x,s x=x.val.1.1) ∧ Function.Injective ι ∧
 Function.Surjective π ∧ Function.Surjective s ∧ π.ker=ι.range ∧
 (∃ f:(L⧸ι.range) ≃+ Q,∀ x,f (QuotientAddGroup.mk x)=x.val.2) ∧
 ∀ A:AddSubgroup L₀,
 ∃ f:(L⧸A.map ι) ≃+ ((L₀⧸A)×Q),
 (∀ x:L₀,f (QuotientAddGroup.mk (ι x))=(QuotientAddGroup.mk x,0)) ∧
 (∀ x:L,(f (QuotientAddGroup.mk x)).2=x.val.2) ∧
 (∀ (R:Type) [CommRing R] (χ:L →+ Additive Rˣ),
   (∀ x∈A.map ι,χ x=0) ↔ (∀ x∈A,(χ.comp ι) x=0)) ∧
 ∀ (F:Type) [Field F],
 Algebra.Smooth F (AddMonoidAlgebra F (L₀⧸A)) →
 Algebra.Smooth F (AddMonoidAlgebra F (L⧸A.map ι))))) := by
  classical
  have smooth (F I:Type) [Field F] [Fintype I] :
      Algebra.Smooth F (AddMonoidAlgebra F (I → ℤ)) :=
    ⟨TorExt.formal F I, TorExt.gen F I⟩
  refine ⟨TorExt.detFin, TorExt.perm smooth, ?_⟩
  intro n c q M Γ _ _ _ _ h e a b X Q L₀ δ L hh he ha hb
  have mem (x:X) (y:Q) : (x,y) ∈ L ↔ h x = e y := sub_eq_zero
  constructor
  · intro γ z hz
    rw [mem,ha,hb,(mem _ _).mp hz]
  let ι : L₀ →+ L := {
    toFun x := ⟨(x.val,0),(mem _ _).mpr ((show h x.val = 0 from x.property).trans (map_zero e).symm)⟩
    map_zero' := rfl
    map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero _).symm) }
  let π : L →+ Q := (AddMonoidHom.snd X Q).comp L.subtype
  let s : L →+ (Fin n → ℤ) :=
    (AddMonoidHom.fst _ _).comp ((AddMonoidHom.fst X Q).comp L.subtype)
  have hinj : Function.Injective ι := fun x y hxy =>
    Subtype.ext (congrArg (fun z : L => z.val.1) hxy)
  have hπ : Function.Surjective π := by
    intro y
    obtain ⟨x,hx⟩ := hh (e y)
    exact ⟨⟨(x,y),(mem _ _).mpr hx⟩,rfl⟩
  have hsur : Function.Surjective s := by
    intro x
    obtain ⟨y,hy⟩ := he (h (x,0))
    exact ⟨⟨((x,0),y),(mem _ _).mpr hy.symm⟩,rfl⟩
  have hk : π.ker = ι.range := by
    ext x
    constructor
    · intro hx
      change x.val.2 = 0 at hx
      have hv : h x.val.1 = 0 := ((mem _ _).mp x.property).trans (by rw [hx,map_zero])
      exact ⟨⟨x.val.1,hv⟩,Subtype.ext (Prod.ext rfl hx.symm)⟩
    · rintro ⟨y,rfl⟩
      rfl
  obtain ⟨equ,sectionA⟩ := TorExt.splitMap q ι π hinj hπ hk
  refine ⟨ι,π,s,fun _ => rfl,fun _ => rfl,fun _ => rfl,hinj,hπ,hsur,hk,equ,fun A => ?_⟩
  obtain ⟨f,hf,hf'⟩ := sectionA A
  refine ⟨f,hf,hf',?_,fun F _ hsm => ?_⟩
  · intro R _ χ
    exact ⟨fun hχ x hx => hχ _ ⟨x,hx,rfl⟩,by
      rintro hχ _ ⟨x,hx,rfl⟩
      exact hχ x hx⟩
  exact TorExt.transport _ _ _ f (TorExt.prodSmooth _ _ _ hsm (smooth F (Fin q)))
