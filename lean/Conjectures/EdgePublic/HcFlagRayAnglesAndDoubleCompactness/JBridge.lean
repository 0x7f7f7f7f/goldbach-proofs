import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.Jordan
import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.Lattice
import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.Grade
import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.Split
import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.Pair
import Conjectures.EdgePublic.HcFlagRayAnglesAndDoubleCompactness.Totals

-- Reused from the verified Jordan flags proof by allezgavin (GPT-6.3-Astra, Codex).
theorem RayComp.flag_pair : (by
  classical
  exact ((∀ (F:Type*) [Field F] (a:ℕ) (E:Matrix (Fin a) (Fin a) F), E^a=0 →
 ∃ (r:ℕ) (len:Fin r → ℕ) (e:(Σ c:Fin r,Fin (len c)) ≃ Fin a)
   (b:Module.Basis (Fin a) F (Fin a → F)),
 (∀ c, 0<len c) ∧ (∑ c,len c)=a ∧
 (∀ (c:Fin r) (k:Fin (len c)), E.mulVec (b (e ⟨c,k⟩))=
   if h:k.val+1<len c then b (e ⟨c,⟨k.val+1,h⟩⟩) else 0) ∧
 let w := fun i:Fin a => (1:ℤ)-(len (e.symm i).1:ℤ)+2*(e.symm i).2.val
 let fil := fun k:ℤ => Submodule.span F {v | ∃ i, k≤w i ∧ v=b i}
 let gr := fun k:ℤ => (fil k) ⧸ Submodule.comap (fil k).subtype (fil (k+1))
 (∑ i,w i)=0 ∧
 (∀ (s:ℕ), 0<s → ∃ u:gr (-(s:ℤ)) ≃ₗ[F] gr s,
   ∀ v:fil (-(s:ℤ)), ∃ z:fil s,
     z.val=(E^s).mulVec v.val ∧ u (Submodule.Quotient.mk v)=Submodule.Quotient.mk z) ∧
 (∀ Z:Matrix (Fin a) (Fin a) F, Z*E=E*Z → ∀ k v, v∈fil k → Z.mulVec v∈fil k) ∧
 ∀ l l':ℕ, 0<l → 0<l' →
   (1:ℤ)-(l:ℤ) ≤ 1-(l':ℤ)+2*max 0 ((l':ℤ)-(l:ℤ))) ∧
(∀ (F:Type*) [NontriviallyNormedField F] [IsUltrametricDist F] [ProperSpace F]
 (O:Subring F) (π:F), (∀ x:F, x∈O ↔ ‖x‖≤1) →
 0<‖π‖ → ‖π‖<1 → (∀ x:F, x≠0 → ∃ k:ℤ, ‖x‖=‖π‖^k) →
 ∀ (a:ℕ) (b:Module.Basis (Fin a) F (Fin a → F)) (w:Fin a → ℤ),
 let M := Matrix (Fin a) (Fin a) F
 let fil := fun k:ℤ => Submodule.span F {v | ∃ i, k≤w i ∧ v=b i}
 let L := {v:Fin a → F | ∀ i,v i∈O}
 (∀ (k:ℤ) (c:O) (v:Fin a → F), c≠0 → v∈L → (c:F) • v∈fil k → v∈fil k) ∧
 ∃ (A:Mˣ) (p:Equiv.Perm (Fin a)),
 (∀ i j, (A:M) i j∈O ∧ (↑A⁻¹:M) i j∈O) ∧
 (∀ k, fil k=Submodule.span F {v | ∃ i, k≤w (p i) ∧ v=fun j => (A:M) j i}) ∧
 ∀ (Z:M) (m:ℕ), (∀ i j, ‖Z i j‖≤‖π‖^(-(m:ℤ))) →
 (∀ k v, v∈fil k → Z.mulVec v∈fil k) →
 (∀ i j, ((↑A⁻¹:M)*Z*(A:M)) i j≠0 → w (p j)≤w (p i)) ∧
 ∀ s:ℝ, 0≤ s → ∀ i j,
 ‖((↑A⁻¹:M)*Z*(A:M)) i j‖*‖π‖^(s*(w (p i):ℝ)-s*(w (p j):ℝ))≤‖π‖^(-(m:ℤ))) ∧
(∀ (F:Type*) [Field F] (a r:ℕ) (len:Fin r → ℕ)
 (e:(Σ c:Fin r,Fin (len c)) ≃ Fin a)
 (b:Module.Basis (Fin a) F (Fin a → F)) (E:Matrix (Fin a) (Fin a) F),
 E≠0 → (∀ c,0<len c) →
 (∀ (c:Fin r) (k:Fin (len c)), E.mulVec (b (e ⟨c,k⟩))=
   if h:k.val+1<len c then b (e ⟨c,⟨k.val+1,h⟩⟩) else 0) →
 let w := fun i:Fin a => (1:ℤ)-(len (e.symm i).1:ℤ)+2*(e.symm i).2.val
 let fil := fun k:ℤ => Submodule.span F {v | ∃ i, k≤w i ∧ v=b i}
 let S := ∑ n:Fin a, (n.val:ℝ)^2*(Finset.univ.filter (fun i => w i=(n.val:ℤ))).card
 ∀ (lam:ℕ → Fin a → ℤ) (δ:ℕ → ℤ),
 (∀ j i l, lam j i≤lam j l ↔ lam 0 i≤lam 0 l) →
 (∀ j, (∀ i l, E i l≠0 → δ j≤lam j i-lam j l) ∧
   ∃ i l, E i l≠0 ∧ δ j=lam j i-lam j l) →
 (∀ i l, E i l≠0 → Filter.Tendsto (fun j => lam j i-lam j l) Filter.atTop Filter.atTop) →
 ∃ (C:(Matrix (Fin a) (Fin a) F)ˣ) (p q:Equiv.Perm (Fin a)),
 (∀ k, fil k=Submodule.span F {v | ∃ i, k≤w (p i) ∧ v=fun l => (C:Matrix (Fin a) (Fin a) F) l i}) ∧
 (∀ j k, Submodule.span F {v | ∃ i, k≤lam j i ∧ v=Pi.single i (1:F)}=
   Submodule.span F {v | ∃ i, k≤lam j (q i) ∧ v=fun l => (C:Matrix (Fin a) (Fin a) F) l i}) ∧
 0<S ∧ Filter.Tendsto δ Filter.atTop Filter.atTop ∧
 (∀ j, (δ j:ℝ)*S≤∑ i,(lam j (q i):ℝ)*(w (p i):ℝ)) ∧
 (∀ j, (∑ i,∑ l, ((lam j (q i):ℝ)-lam j (q l))*((w (p i):ℝ)-w (p l)))=
   2*a*(∑ i,(lam j (q i):ℝ)*(w (p i):ℝ))) ∧
 Filter.Tendsto (fun j => ∑ i,(lam j (q i):ℝ)*(w (p i):ℝ)) Filter.atTop Filter.atTop))) := by
  classical
  refine ⟨?_, RayJFlag.lattice, ?_⟩
  · intro F _ a E hz
    obtain ⟨r,len,e,b,hl,ha,h⟩ := RayJFlag.jordan F a E hz
    obtain ⟨hs,hg,hc⟩ := RayJFlag.grade F a r len e b E hl h
    refine ⟨r,len,e,b,hl,ha,h,hs,hg,hc,?_⟩
    intro l l' _ _
    omega
  intro F _ a r len e b E he hl h w fil S lam δ hp hd ht
  obtain ⟨C,q,hw,hq⟩ := RayJFlag.split_bases b w lam hp
  obtain ⟨hs,hg,_⟩ := RayJFlag.grade F a r len e b E hl h
  obtain ⟨ha,hS⟩ := RayJFlag.dims len e b E he h
  have hd' := RayJFlag.diverge E lam δ (fun j => (hd j).2) ht
  let P := fun f : ℤ → Submodule F (Fin a → F) =>
    let gr := fun k : ℤ => (f k) ⧸ Submodule.comap (f k).subtype (f (k+1))
    ∀ s : ℕ, 0 < s → ∃ u : gr (-(s:ℤ)) ≃ₗ[F] gr s,
      ∀ v : f (-(s:ℤ)), ∃ z : f s, z.val = (E^s).mulVec v.val ∧
        u (Submodule.Quotient.mk v) = Submodule.Quotient.mk z
  have hg' : P (RayJFlag.flagSpan (fun i j => C.val j i) w) := by
    rw [← funext hw]
    exact hg
  have bound (j : ℕ) : (δ j:ℝ) * S ≤ ∑ i, (lam j (q i):ℝ) * (w i:ℝ) := by
    exact RayJFlag.total w (fun i => lam j (q i)) (δ j) ha
      (RayJFlag.pair F a E C w (fun i => lam j (q i)) (δ j) hg'
        (RayJFlag.raise_weight C _ (lam j) E (δ j) (hq j) (hd j).1))
  refine ⟨C, Equiv.refl _, q, hw, ?_, hS, hd', bound, ?_, ?_⟩
  · intro j k
    simpa only [RayJFlag.flagSpan, Pi.basisFun_apply] using hq j k
  · exact fun j => RayJFlag.double_sum w (fun i => lam j (q i)) hs
  · exact Filter.tendsto_atTop_mono bound
      (Filter.Tendsto.atTop_mul_const hS (tendsto_intCast_atTop_atTop.comp hd'))
