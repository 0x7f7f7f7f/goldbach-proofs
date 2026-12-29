import Conjectures.LanglandsBridges.CentralDegreeNormalization
import Conjectures.LanglandsBridges.WeilGeometricNormalizationPurity.Eigenvalues
import Conjectures.LanglandsBridges.WeilGeometricNormalizationPurity.Extension

/- 刘济豪，liuxiv:2612.0205v1，定理 3.4，第 18 至 20 页，选取辅助环面 T 之前的断言。将社区的中心次数归一化定理用于几何商群。 -/

section
noncomputable section
namespace WeilNormalization
variable {W J : Type} [Group W] [Group J]

/-- Apply the community degree-normalization theorem in the geometric quotient. -/
theorem quotient_normalization (d : W → ℤ) (z : W) (ρ : W →* J)
    (hd : ∀ u v, d (u * v) = d u + d v) (hz : d z = 1)
    {C S D N : Subgroup J} (hc : fi ⊤ C) (hDN : D ≤ N) (hder : der ⊤ ≤ N)
    (hker : ∀ w, d w = 0 → ρ w ∈ N) (hn : S.Normal)
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, Commute x y)
    (hdec : ∀ x ∈ C, ∃ a ∈ S, x*a⁻¹ ∈ D)
    (hdiv : ∀ m : ℕ, 0 < m → ∀ x ∈ S, ∃ y ∈ S, y ^ m = x)
    (hfin : Set.Finite ((S ⊓ N : Subgroup J) : Set J)) :
    (∀ a ∈ S, ∀ x : J, Commute a x) ∧
    ∃ (s : S) (ψ : W →* J),
      (∀ w, ψ w = (s : J) ^ (-d w) * ρ w) ∧
      (∀ w, d w = 0 → ψ w = ρ w) ∧
      ∀ η : W →* J, ∀ t ∈ S, (∀ w, η w = t ^ (-d w) * ρ w) →
        (fi η.range N ↔ ∃ m : ℕ, 0 < m ∧ (t * (s : J)⁻¹)^m = 1) := by
  have : N.Normal := normal_of_der hder
  let _ : CommGroup (J ⧸ N) :=
    { (inferInstance : Group (J ⧸ N)) with mul_comm := comm_quotient N hder }
  let q : J →* (J ⧸ N) := QuotientGroup.mk' N
  have hq : q.ker = N := QuotientGroup.ker_mk' N
  have hmem (x : J) : q x = 1 ↔ x ∈ N := (MonoidHom.mem_ker.symm.trans (by rw [hq]))
  obtain ⟨m,hm,hpow⟩ := fi_pow hc
  obtain ⟨a,ha,hxa⟩ := hdec _ (hpow (ρ z) (Subgroup.mem_top _))
  have he := (hmem _).mpr (hDN hxa)
  rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at he
  obtain ⟨hcen,s,hs,_,ψ,hψ,hgeo,_,_,ht⟩ :=
    Conjectures.LanglandsBridges.CentralDegreeNormalization W J (J ⧸ N) d z ρ q S m a hd hz
      (fun w hw => (hmem _).mpr (hker w hw)) hn (fun x hx y hy => (hcomm x hx y hy).eq)
      hdiv (hfin.subset fun x hx => ⟨hx.1, (hmem _).mp hx.2⟩) hm ha he
  refine ⟨fun a ha x => (hcen a ha x).symm, ⟨s,hs⟩,ψ,hψ,hgeo,?_⟩
  intro η t hts hη
  have hiff := fi_iff_finite η q
  rw [hq] at hiff
  simp only [hη] at hiff
  exact hiff.trans (ht t hts)

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization
variable {k W J : Type} [Field k] [Group W] [Group J] {n : ℕ}
  {A : J →* Mat k n} {d : W → ℤ}

def degreeHom (d : W → ℤ) (hd : ∀ u v, d (u*v) = d u + d v) (s : J) : W →* J where
  toFun w := s ^ d w
  map_one' := by rw [deg_one hd, zpow_zero]
  map_mul' u v := by rw [hd, zpow_add]

def twist (d : W → ℤ) (hd : ∀ u v, d (u*v) = d u + d v)
    (ρ : W →* J) (t : J) (ht : ∀ x : J, Commute t x) : W →* J where
  toFun w := t ^ (-d w) * ρ w
  map_one' := by rw [deg_one hd,neg_zero,zpow_zero,map_one,one_mul]
  map_mul' u v := by
    rw [hd,neg_add,zpow_add,map_mul,mul_assoc,mul_assoc,
      ← mul_assoc (ρ u), ((ht (ρ u)).zpow_left (-d v)).eq.symm, mul_assoc]

/-- Algebraic part of geometric normalization, including the full torsion ambiguity. -/
theorem choose_normalization (z : W) (ρ : W →* J)
    (hd : ∀ u v, d (u * v) = d u + d v) (hz : d z = 1)
    {C S D N : Subgroup J} (hc : fi ⊤ C) (hdc : D = der C) (hconn : conn D = D)
    (hclosed : zar A (D : Set J) = D) (hfin : HasFiniteComponents A)
    (hN : N = zar A (geo d hd ρ : Set J)) (hND : conn N = D)
    (hder : der ⊤ ≤ N) (hn : S.Normal)
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, Commute x y)
    (hdec : ∀ x ∈ C, ∃ a ∈ S, x*a⁻¹ ∈ D)
    (hdiv : ∀ m : ℕ, 0 < m → ∀ x ∈ S, ∃ y ∈ S, y ^ m = x)
    (hsmall : Set.Finite ((D ⊓ S : Subgroup J) : Set J)) :
    (∀ a ∈ S, ∀ x : J, Commute a x) ∧
    ∃ (s : S) (ψ : W →* J),
      (∀ w, ψ w = (s : J) ^ (-d w) * ρ w) ∧
      (∀ w, d w = 0 → ψ w = ρ w) ∧
      conn (zar A (Set.range ψ)) = D ∧
      ∀ t ∈ S, (conn (zar A (Set.range fun w => t ^ (-d w) * ρ w)) = D ↔
        ∃ m : ℕ, 0 < m ∧ (t * (s : J)⁻¹)^m = 1) := by
  have hDN := hND.ge.trans (conn_sub N)
  have hfi : fi N D := by
    have h := hfin.closed (G := N) (by rw [hN]; exact zar_zar _ _)
    rwa [hND] at h
  have hk : ∀ w, d w = 0 → ρ w ∈ N := by
    rw [hN]
    exact fun w hw => subset_zar _ _ ⟨w,hw,rfl⟩
  obtain ⟨hcen,s,ψ,hψ,hkψ,ht⟩ :=
    quotient_normalization d z ρ hd hz hc hDN hder hk hn hcomm hdec hdiv
      (finite_S_inter_N hfi hsmall)
  have he (η : W →* J) (t : J) (hts : t ∈ S) (hη : ∀ w, η w = t ^ (-d w) * ρ w) :
      conn (zar A (Set.range η)) = D ↔ ∃ m : ℕ, 0 < m ∧ (t * (s : J)⁻¹)^m = 1 := by
    have hle : N ≤ zar A (Set.range η) := by
      rw [hN]
      exact geo_le_zar_range hd ρ η (fun w hw => by rw [hη,hw,neg_zero,zpow_zero,one_mul])
    exact (conn_iff_fi hfin hc hdc hconn hclosed hDN hfi η hle).trans (ht η t hts hη)
  refine ⟨hcen,s,ψ,hψ,hkψ,(he ψ s s.property hψ).mpr ⟨1,Nat.zero_lt_one,?_⟩,?_⟩
  · rw [mul_inv_cancel, one_pow]
  · intro t hts
    exact he (twist d hd ρ t (hcen t hts)) t hts (fun _ => rfl)

end WeilNormalization
end
end

theorem Conjectures.LanglandsBridges.WeilGeometricNormalizationPurity : (by
  classical
  exact
    ∀ (k : Type) [NontriviallyNormedField k] [CharZero k] [IsAlgClosed k]
      (p : ℕ) (Γ J V : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [CompactSpace Γ] [TotallyDisconnectedSpace Γ] [T2Space Γ]
      [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
      (W : Subgroup Γ) (z : ↥W) (d : ↥W → ℤ) (Φ : V → ↥W)
      (ρ : ↥W →* J) (n : ℕ) (A : J →* Matrix (Fin n) (Fin n) k)
      (F : ℕ → Subfield k),
      let M := fun m => Matrix (Fin m) (Fin m) k
      let key := Bool × Fin n × Fin n
      let pts := fun x : J => fun t : key =>
        if t.1 then A x t.2.1 t.2.2 else A (x⁻¹) t.2.1 t.2.2
      let zar := fun S : Set J => Subgroup.closure {x : J |
        ∀ p : MvPolynomial key k,
          ((∀ y ∈ S, MvPolynomial.eval (pts y) p = 0) → MvPolynomial.eval (pts x) p = 0)}
      let fi := fun G H : Subgroup J =>
        ∃ C : Finset J, ∀ g ∈ G, ∃ c ∈ C, g*c⁻¹ ∈ H
      let conn := fun G : Subgroup J =>
        G ⊓ ⨅ H : {H : Subgroup J // fi G H}, H.val
      let cen := fun G : Subgroup J =>
        G ⊓ Subgroup.centralizer (G : Set J)
      let der := fun G : Subgroup J =>
        Subgroup.closure {x : J | ∃ a ∈ G, ∃ b ∈ G, x = a*b*a⁻¹*b⁻¹}
      let C := conn ⊤
      let S := conn (cen C)
      let D := der C
      let N := zar {x | ∃ g : ↥W, d g = 0 ∧ ρ g = x}
      let stable := fun m (r : J →* M m) (G : Subgroup J)
          (P : Submodule k (Fin m → k)) =>
        ∀ g ∈ G, ∀ x ∈ P, (r g).mulVec x ∈ P
      let alg := fun m (r : J →* M m) =>
        ∀ i j, ∃ P : MvPolynomial key k, ∀ g, r g i j = MvPolynomial.eval (pts g) P
      let pure := fun x : k =>
        IsAlgebraic ℚ x ∧ (∀ f : k →+* ℂ, ‖f x‖ = 1) ∧
        ∃ b : ℕ, IsIntegral ℤ ((p : k)^b*x) ∧ IsIntegral ℤ ((p : k)^b*x⁻¹)
      let irr := fun m (r : Γ →* M m) =>
        ∀ P : Submodule k (Fin m → k),
          ((∀ g x, (x ∈ P → (r g).mulVec x ∈ P)) → P = ⊥ ∨ P = ⊤)
      let fd := fun m (r : Γ →* M m) =>
        ∃ e : ℕ, 0 < e ∧ ∀ g, (r g).det ^ e = 1
      p.Prime → Dense (W : Set Γ) →
      (∀ g h, d (g*h) = d g + d h) → d z = 1 →
      IsClosed {g : Γ | ∃ x : ↥W, d x = 0 ∧ (x : Γ) = g} →
      (∀ m : ℕ, (0 < m → ∃ U : Set Γ, IsOpen U ∧ (1 : Γ) ∈ U ∧
        ∀ g : ↥W, ((g : Γ) ∈ U → (m : ℤ) ∣ d g))) →
      ContinuousOn ρ {x : ↥W | d x = 0} →
      Topology.IsClosedEmbedding pts →
      (∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖) →
      Monotone F → (∀ x : k, ∃ i, x ∈ F i) →
      (∀ i, IsClosed (F i : Set k) ∧
        ∀ t : ℝ, IsCompact {x : k | x ∈ F i ∧ ‖x‖ ≤ t}) →
      (∃ i, ∀ g a, pts (ρ g) a ∈ F i) →
      zar (Set.range ρ) = ⊤ →
      (∀ G : Subgroup J, fi G (conn G) ∨ zar (G : Set J) ≠ G) →
      S.Normal → D.Normal → D ≤ C → der D = D → conn D = D →
      zar (D : Set J) = D →
      (∀ x ∈ C, ∃ a ∈ S, x*a⁻¹ ∈ D) →
      (∀ m : ℕ, (0 < m → ∀ x ∈ S, ∃ y ∈ S, y ^ m = x)) →
      Set.Finite ((D ⊓ S : Subgroup J) : Set J) →
      (∃ m : ℕ, 0 < m ∧ ∀ g : ↥W, (d g = 0 → ρ g ^ m ∈ D)) →
      (∀ m r, (alg m r → ∀ P, (stable m r D P →
        ∃ Q, stable m r D Q ∧ IsCompl P Q))) →
      (∀ m (r : Γ →* M m), (Continuous r → irr m r → fd m r →
        ∀ v x, ((Matrix.charpoly (r (Φ v))).eval x = 0 → pure x))) →
      conn N = D ∧ Set.Finite (cen D : Set J) ∧
      (∀ a ∈ S, ∀ g : J, Commute a g) ∧
      ∃ (s : ↥S) (f : Γ →* J),
        Continuous f ∧ (∃ i, ∀ g a, pts (f g) a ∈ F i) ∧
        (∀ g : ↥W, ρ g = (s : J) ^ d g * f g) ∧
        (∀ g : ↥W, (d g = 0 → f g = ρ g)) ∧
        conn (zar (Set.range f)) = conn N ∧
        (∀ t ∈ S, (conn (zar (Set.range fun g : ↥W => t ^ (-d g) * ρ g)) = conn N ↔
          ∃ m : ℕ, 0 < m ∧ (t * (s : J)⁻¹)^m = 1)) ∧
        ((∃ r : Γ →* J, Continuous r ∧ ∀ g : ↥W, r g = ρ g) ↔
          ∀ x, ((Matrix.charpoly (A s)).eval x = 0 → ‖x‖ = 1)) ∧
        ∀ m (r : J →* M m), (alg m r →
          (∀ P, (stable m r f.range P → ∃ Q, stable m r f.range Q ∧ IsCompl P Q)) ∧
          (∀ l (u : Γ →* M l) (i : Matrix (Fin m) (Fin l) k),
            (irr l u → Function.Injective i.mulVec → (∀ g, i * u g = r (f g) * i) →
              fd l u)) ∧
          (∀ v x, ((Matrix.charpoly (r (f (Φ v)))).eval x = 0 → pure x)) ∧
          ∀ (χ : ↥S →* kˣ) (x : Fin m → k),
            ((∀ a : ↥S, (r a).mulVec x = (χ a : k) • x) →
              ∀ v, (r (ρ (Φ v))).mulVec x =
                ((χ s : k) ^ d (Φ v)) • (r (f (Φ v))).mulVec x))) := by
  classical
  intro k _ _ _ p Γ J V _ _ _ _ _ _ _ _ _ _ W z d Φ ρ n A F
    M key pts zar fi conn cen der C S D N stable alg pure irr fd
    _hp hW hd hz hker hnb hρ hemb hna hF hcov hclosed hcoeff hdense hcomp
    hsn _hdn hDC hperf hconn hDclosed hdec hdiv hsmall hpow hsemi hpure
  have hA : Topology.IsClosedEmbedding (WeilNormalization.pts A) := hemb
  have hfin : WeilNormalization.HasFiniteComponents A := hcomp
  have hc : WeilNormalization.fi ⊤ C := hfin.closed (WeilNormalization.zar_top A)
  have hD : WeilNormalization.zar A (D : Set J) = D := hDclosed
  have hN : N = WeilNormalization.zar A (WeilNormalization.geo d hd ρ : Set J) := rfl
  have hND : WeilNormalization.conn N = D :=
    WeilNormalization.conn_geo (A := A) hd ρ hdense hc rfl hconn hD hpow
  have hcenter : Set.Finite (WeilNormalization.cen D : Set J) :=
    WeilNormalization.finite_cen_D hDC hdec hsmall (hfin.closed (WeilNormalization.zar_cen hA.injective hD))
  have hder : WeilNormalization.der ⊤ ≤ N := WeilNormalization.der_geom (A := A) hd ρ hdense
  obtain ⟨hcen,s,ψ,hψ,hkψ,hψD,hunique⟩ :=
    WeilNormalization.choose_normalization z ρ hd hz hc rfl hconn hD hfin hN hND hder hsn
      (WeilNormalization.cen_comm C) hdec hdiv hsmall
  have hcψ : ContinuousOn ψ {w : W | d w = 0} :=
    hρ.congr fun w hw => hkψ w hw
  have hbψ : WeilNormalization.Based A F ψ := by
    have h := WeilNormalization.based_mul hF (WeilNormalization.based_zpow A F hF hcov (s : J) (fun w => -d w))
      (show WeilNormalization.Based A F ρ from hcoeff)
    obtain ⟨b,hb⟩ := h
    exact ⟨b,fun w a => by rw [hψ]; exact hb w a⟩
  have huψ := WeilNormalization.normalized_unit ψ d hd (WeilNormalization.degree_kernel_compact W d hker) hcψ
    hA.continuous hfin hperf hψD z
  obtain ⟨f,hf,hbf,hef⟩ :=
    WeilNormalization.extend_sigma W z d ψ A F hW hd hz hker hnb hcψ hA hna hclosed hbψ huψ
  have hfactor (w : W) : ρ w = (s : J) ^ d w * f (w : Γ) := by
    rw [hef,hψ,zpow_neg,mul_inv_cancel_left]
  have hfD : WeilNormalization.conn (WeilNormalization.zar A (Set.range f)) = D := by
    rw [WeilNormalization.zar_extension W f ψ hA.continuous hW hf hef]
    exact hψD
  refine ⟨hND,hcenter,hcen,s,f,hf,hbf,hfactor,
    fun w hw => (hef w).trans (hkψ w hw),hfD.trans hND.symm,?_,?_,?_⟩
  · intro t ht
    change WeilNormalization.conn (WeilNormalization.zar A (Set.range fun w => t ^ (-d w) * ρ w)) = WeilNormalization.conn N ↔ _
    rw [hND]
    exact hunique t ht
  · let τ := WeilNormalization.degreeHom d hd (s : J)
    rw [WeilNormalization.factor_extension W f ρ τ hW hf hfactor]
    constructor
    · exact WeilNormalization.unit_of_extension W z d A s hz hA
    · intro hu
      have hτ : ContinuousOn τ {w : W | d w = 0} := by
        refine (continuousOn_const (c := (1 : J))).congr ?_
        intro w hw
        change (s : J) ^ d w = 1
        rw [show d w = 0 from hw,zpow_zero]
      have he : τ z = (s : J) := by
        change (s : J) ^ d z = _
        rw [hz,zpow_one]
      have hunit : ∀ x, (A (τ z)).charpoly.eval x = 0 → ‖x‖ = 1 := by rwa [he]
      obtain ⟨u,hu,_,hew⟩ := WeilNormalization.extend_sigma W z d τ A F hW hd hz hker hnb hτ hA hna
        hclosed (WeilNormalization.based_zpow A F hF hcov (s : J) d) hunit
      exact ⟨u,hu,hew⟩
  · intro m r hr
    have har : WeilNormalization.alg A r := hr
    have hss := WeilNormalization.all_compl f r har hfin hfD (hsemi m r hr)
    have hfd := WeilNormalization.all_sub_fd f r har hfin hperf hfD
    have hct : Continuous (r.comp f) := (WeilNormalization.alg_continuous hA.continuous har).comp hf
    refine ⟨hss,fun l u i _ => hfd l u i,?_,?_⟩
    · intro v
      exact WeilNormalization.range_pure f r hss hfd hct (Φ v : Γ) pure
        (fun l u hu hi hdet => hpure l u hu hi hdet v)
    · intro χ x hx v
      exact WeilNormalization.weight_formula r f W ρ d s hcen hfactor χ x hx (Φ v)
