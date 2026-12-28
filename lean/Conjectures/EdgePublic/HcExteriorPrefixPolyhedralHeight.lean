import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Align
import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Apart
import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Exterior
import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Affine
import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Cap
import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Maxim
import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Opt
import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Persist
import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Poly
import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Sort
import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Wall

theorem Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight : (by
  classical
  exact ((∀ (G X P : Type) [Group G] [MulAction G P]
      (N I : Subgroup G) [MulAction N X] (a : X → P) (C V : Set X),
      (∀ (n : N) x, a (n • x)=n.val • a x) →
      (∀ i ∈ I, ∀ x ∈ C, i • a x=a x) →
      (∀ x, ∃ n : N, ∃ c ∈ C, x=n • c) →
      (∀ n : N, ∀ x, x ∈ V ↔ n • x ∈ V) →
      (∀ g : G, ∃ i ∈ I, ∃ n : N, ∃ j ∈ I, g=i*n.val*j) →
      (∀ (g h : G) (x y : X), ∃ k : G, ∃ s t : X,
        g • a x=k • a s ∧ h • a y=k • a t) ∧
      ∀ (g h : G) (x y : X), x ∈ V → y ∈ V → ∃ k : G, ∃ s ∈ V, ∃ t ∈ V,
        g • a x=k • a s ∧ h • a y=k • a t) ∧
    ∀ (F : Type) [Field F] (v : AddValuation F (WithTop ℝ)) (N d D : ℕ)
      (U : (Matrix (Fin N) (Fin N) F)ˣ) (b : Fin N → ℝ)
      (q : Fin N → (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : Fin N → ℝ)
      (β : Fin N → (Fin d → ℝ) →ₗ[ℝ] ℝ),
    let X := Fin d → ℝ
    let idx := fun j : Fin (N+1) => {s : Finset (Fin N) // s.card=j.val}
    let ext := fun (A : Matrix (Fin N) (Fin N) F) (j : Fin (N+1)) (I J : idx j) =>
      (A.submatrix (I.val.orderEmbOfFin I.property) (J.val.orderEmbOfFin J.property)).det
    let base := fun (j : Fin (N+1)) (z : idx j → F) =>
      Finset.univ.inf (fun I => v (z I)+((∑ i ∈ I.val, b i:ℝ):WithTop ℝ))
    let moved := fun (x : X) (j : Fin (N+1)) (z : idx j → F) =>
      Finset.univ.inf (fun I =>
        v (∑ J, ext (↑U⁻¹) j I J*z J)+((∑ i ∈ I.val, (c i+q i x):ℝ):WithTop ℝ))
    let lam := fun (j : Fin (N+1)) (I : idx j) => (base j (fun J => ext (↑U) j J I)).untopD 0
    let S := fun (j : Fin (N+1)) (x : X) =>
      (Finset.univ.sup (fun I : idx j =>
        (((∑ i : Fin N, if i ∈ I.val then (c i+q i x) else 0)-lam j I:ℝ):WithBot ℝ))).unbotD 0
    let u := fun (x : X) (i : Fin N) => S ⟨i.val+1,by omega⟩ x-S ⟨i.val,by omega⟩ x
    let phi := fun t : ℝ =>
      let k : ℤ := ⌊(D:ℝ)*t⌋
      ((k:ℝ)^2+(2*(k:ℝ)+1)*((D:ℝ)*t-k))/(D:ℝ)^2
    let h := fun x : X => ∑ i, phi (u x i)
    let cell := fun (k : Fin N → ℤ) => {x : X | ∀ i,
      (k i:ℝ)/(D:ℝ)≤β i x ∧ β i x≤((k i:ℝ)+1)/(D:ℝ)}
    0 < D →
    (∀ x : X, ((∑ i : Fin N, (c i+q i x):ℝ):WithTop ℝ)=v (↑U:Matrix (Fin N) (Fin N) F).det+
      ((∑ i, b i:ℝ):WithTop ℝ)) →
    (∀ x : X, (∀ i, β i x=0) → x=0) →
    (∀ k : Fin N → ℤ, (cell k).Nonempty →
      ∃ (A : X ≃ᵃ[ℝ] X) (p : Equiv.Perm (Fin N)) (z : Fin N → ℤ)
        (V W : (Matrix (Fin N) (Fin N) F)ˣ) (t : Equiv.Perm (Fin N)) (e : Fin N → Fˣ),
        (∀ i x, β i (A x)=β (p i) x+(z i:ℝ)/(D:ℝ)) ∧
        (↑U:Matrix (Fin N) (Fin N) F)=
          (↑V:Matrix (Fin N) (Fin N) F)*(Matrix.of (fun i j => if i=t j then (e j:F) else 0))*(↑W:Matrix (Fin N) (Fin N) F) ∧
        (∀ f : Fin N → F,
          Finset.univ.inf (fun i => v ((↑V:Matrix (Fin N) (Fin N) F).mulVec f i)+((b i:ℝ):WithTop ℝ))=
          Finset.univ.inf (fun i => v (f i)+((b i:ℝ):WithTop ℝ))) ∧
        (∀ x ∈ cell k, ∀ f : Fin N → F,
          Finset.univ.inf (fun i => v ((↑W:Matrix (Fin N) (Fin N) F).mulVec f i)+(((c i+q i x):ℝ):WithTop ℝ))=
          Finset.univ.inf (fun i => v (f i)+(((c i+q i x):ℝ):WithTop ℝ))) ∧
        ∀ x ∈ cell k, ∀ i,
          (((c i+q i x)-b (t i)-β i (A x):ℝ):WithTop ℝ)=v (e i:F)) →
    (∀ (j : Fin (N+1)) (x : X),
      (∀ z, moved x j z≤base j z+(S j x:WithTop ℝ)) ∧
      (∃ z, z≠0 ∧ moved x j z=base j z+(S j x:WithTop ℝ)) ∧
      ∀ t : ℝ, (∀ z, moved x j z≤base j z+(t:WithTop ℝ)) → S j x≤t) ∧
    (∀ x, Antitone (u x) ∧ ∑ i, u x i=0 ∧
      ∀ j : Fin (N+1), S j x=∑ i : Fin N, if i.val<j.val then u x i else 0) ∧
    (∀ j : Fin (N+1), ConvexOn ℝ Set.univ (S j)) ∧
    (∀ j : Fin (N+1), ∃ (T : Finset (idx j)) (ht : T.Nonempty), ∀ x,
      S j x=T.sup' ht (fun (I : idx j) => (∑ i : Fin N, if i ∈ I.val then (c i+q i x) else 0)-lam j I)) ∧
    (∀ k : ℤ, phi ((k:ℝ)/(D:ℝ))=((k:ℝ)/(D:ℝ))^2) ∧
    (∀ a b : ℝ, a≤b →
      ∃ (K : Finset ℤ) (A B : ℝ), ∀ t ∈ Set.Icc a b,
        phi t=A+B*t+(2/(D:ℝ))*∑ k ∈ K, max 0 (t-(k:ℝ)/(D:ℝ))) ∧
    (∀ k : Fin N → ℤ, (cell k).Nonempty →
      ∃ (A : X ≃ᵃ[ℝ] X) (p : Equiv.Perm (Fin N)) (z : Fin N → ℤ),
        (∀ i x, β i (A x)=β (p i) x+(z i:ℝ)/(D:ℝ)) ∧
        ∀ x ∈ cell k, ∃ e : Equiv.Perm (Fin N), ∀ i, u x i=β (e i) (A x)) ∧
    ConvexOn ℝ Set.univ h ∧
    (∀ k : Fin N → ℤ, ∀ x ∈ cell k, ∀ y ∈ cell k, ∀ t ∈ Set.Icc (0:ℝ) 1,
      h ((1-t) • x+t • y)=(1-t)*h x+t*h y) ∧
    (∀ a b : X, ∃ (K : Finset ℤ) (A B : ℝ), ∀ t ∈ Set.Icc (0:ℝ) 1,
      h ((1-t) • a+t • b)=A+B*t+(2/(D:ℝ))*∑ k ∈ K,
        Finset.univ.sup' (Finset.univ_nonempty) (fun j : Fin (N+1) =>
          S j ((1-t) • a+t • b)-(j.val:ℝ)*(k:ℝ)/(D:ℝ))) ∧
    (∀ x : X,
      (Set.ncard {i : Fin N | ∃ k : ℤ, u x i=(k:ℝ)/(D:ℝ)})=
      (Set.ncard {i : Fin N | ∃ k : ℤ, β i x=(k:ℝ)/(D:ℝ)})) ∧
    ∀ a b : X, (¬∃ k : Fin N → ℤ, a ∈ cell k ∧ b ∈ cell k) →
      ¬∀ t ∈ Set.Icc (0:ℝ) 1, h ((1-t) • a+t • b)=(1-t)*h a+t*h b)) := by
  classical
  refine ⟨PrefixH.apart, ?_⟩
  intro F _ v N d D U b q c β X idx ext base moved lam S u phi h cell hD hdet _ hfac
  have ho := PrefixH.opt F v N d U b q c (fun j => (PrefixH.exterior F N j).1)
    (fun j => (PrefixH.exterior F N j).2.1)
  obtain ⟨hz,hcv,hsup⟩ := PrefixH.cap F v N d U b q c hdet
  have hcell (k : Fin N → ℤ) (hk : (cell k).Nonempty) :
        ∃ (A : X ≃ᵃ[ℝ] X) (p : Equiv.Perm (Fin N)) (z : Fin N → ℤ),
        (∀ i x, β i (A x)=β (p i) x+(z i:ℝ)/(D:ℝ)) ∧
        ∀ x ∈ cell k, Antitone (u x) ∧
        (∀ j : Fin (N+1), S j x=∑ i : Fin N, if i.val<j.val then u x i else 0) ∧
        ∃ e : Equiv.Perm (Fin N), ∀ i, u x i=β (e i) (A x) := by
    obtain ⟨A,p,z,V,W,t,e,ha,hu,hv,hw,he⟩ := hfac k hk
    refine ⟨A,p,z,ha,?_⟩
    intro x hx
    have hh (j : Fin (N+1)) : S j x = PrefixH.topSum (fun i => β i (A x)) j :=
      PrefixH.align PrefixH.exterior v (PrefixH.wt q c x) b _ U V W t e hu hv
        (hw x hx) (he x hx) j _ (ho j x).1 (ho j x).2.2
    obtain ⟨hanti,_,hpre,hperm⟩ := PrefixH.sort N d S x _ hh
    exact ⟨hanti,hpre,hperm⟩
  have hlocal : (∀ k : Fin N → ℤ, (cell k).Nonempty →
        ∃ (A : X ≃ᵃ[ℝ] X) (p : Equiv.Perm (Fin N)) (z : Fin N → ℤ),
        (∀ i x, β i (A x)=β (p i) x+(z i:ℝ)/(D:ℝ)) ∧
        ∀ x ∈ cell k, ∃ e : Equiv.Perm (Fin N), ∀ i, u x i=β (e i) (A x)) := by
    intro k hk
    obtain ⟨A,p,z,ha,ht⟩ := hcell k hk
    exact ⟨A,p,z,ha,fun x hx => (ht x hx).2.2⟩
  have hreg : (∀ x, Antitone (u x) ∧ ∑ i, u x i=0 ∧
      ∀ j : Fin (N+1), S j x=∑ i : Fin N, if i.val<j.val then u x i else 0) := by
    intro x
    obtain ⟨k,hk⟩ := PrefixH.in_cell hD β x
    obtain ⟨_,_,_,_,ht⟩ := hcell k ⟨x,hk⟩
    refine ⟨(ht x hk).1,?_,(ht x hk).2.1⟩
    have he := (ht x hk).2.1 (Fin.last N)
    have hh : S (Fin.last N) x = 0 := hz x
    simpa only [Fin.val_last, Fin.isLt, ite_true, hh] using he.symm
  have hm := PrefixH.maxim N d S hreg
  obtain ⟨hgrid,hint,hconv,hseg,haff,hbin⟩ :=
    PrefixH.poly N d D S hD hreg hcv (fun x r => (hm x r).1)
  obtain ⟨ha,hcount⟩ := PrefixH.affine N d D S β hD hlocal hbin
  refine ⟨ho,hreg,hcv,hsup,hgrid,hint,hlocal,hconv,ha,hseg,hcount,?_⟩
  intro a b' hn ht
  have hp := PrefixH.persist N d D S hD hcv (fun x r => (hm x r).2)
    a b' (haff a b' ht)
  exact hn (PrefixH.shared hD β a b' (fun t => u ((1-t) • a + t • b'))
    (fun t => hcount _) hp)
