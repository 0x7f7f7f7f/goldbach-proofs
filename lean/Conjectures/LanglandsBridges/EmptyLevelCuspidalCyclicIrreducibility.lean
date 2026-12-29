import Mathlib
namespace CuspProof

lemma later {M : Type*} [AddCommGroup M] [Module ℂ M]
    {T : Module.End ℂ M} {x : M} {n m : ℕ} (h : (T^n) x = 0) (hle : n ≤ m) :
    (T^m) x = 0 := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm,pow_add,mul_apply_eq_comp,h,map_zero]

lemma nilSum {M I : Type*} [AddCommGroup M] [Module ℂ M]
    (A : I → Module.End ℂ M) (x : M) (s : Finset I)
    (hc : ∀ i j, Commute (A i) (A j)) (hx : ∀ i, ∃ n : ℕ, (A i ^ n) x = 0) :
    ∃ n : ℕ, ((∑ i ∈ s, A i) ^ n) x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨m,hm⟩ := hx i
    obtain ⟨n,hn⟩ := ih
    have h := Commute.sum_right s A (A i) (fun j _ => hc i j)
    refine ⟨m+n,?_⟩
    rw [Finset.sum_insert hi,h.add_pow,LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [(Nat.cast_commute _ _).symm.eq, mul_apply_eq_comp]
    have hh : (A i ^ j * (∑ i ∈ s, A i) ^ (m+n-j)) x = 0 := by
      by_cases hj : m ≤ j
      · rw [((h.pow_left j).pow_right _).eq, mul_apply_eq_comp, later hm hj, map_zero]
      · rw [mul_apply_eq_comp, later hn (show n ≤ m+n-j by omega), map_zero]
    rw [hh,map_zero]

end CuspProof

set_option maxHeartbeats 1400000 in
theorem Conjectures.LanglandsBridges.EmptyLevelCuspidalCyclicIrreducibility : (by
  classical
  exact
    ∀ (G I M V : Type*) [Group G] [AddCommGroup M] [Module ℂ M]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (K : Subgroup G) (ρ : G →* Module.End ℂ V)
      (ι : M →ₗ[ℂ] V) (cusp : Submodule ℂ V) (P : Module.End ℂ V)
      (T : I → Module.End ℂ M) (val : I → ℂ)
      (e : Module.End ℂ M) (sat : G → ℂ),
      let cyc := fun x : V => Submodule.span ℂ (Set.range fun g => ρ g x)
      let gen := fun x : M => ∀ i, ∃ n : ℕ,
        ((T i - val i • (1 : Module.End ℂ M)) ^ n) x = 0
      Function.Injective ι →
      (∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) →
      (∀ g x, (x ∈ cusp → ρ g x ∈ cusp)) →
      (∀ h, (h ∈ K → ∀ x, ρ h (ι x) = ι x)) →
      (∀ x, ∃ (s : Finset G) (b : G → ℂ),
        (∀ h, (h ∈ s → h ∈ K)) ∧ (∑ h ∈ s, b h) = 1 ∧
        P x = ∑ h ∈ s, b h • ρ h x) →
      (∀ i j, Commute (T i) (T j)) →
      (∃ (s : Finset I) (b : I → ℂ),
        e = ∑ i ∈ s, b i • T i ∧ (∑ i ∈ s, b i * val i) = 1) →
      (∀ i, T i * e = val i • e) →
      (∀ x, ι (e x) ∈ cusp) →
      (∀ g x, P (ρ g (ι (e x))) = sat g • ι (e x)) →
      e * e = e ∧
      (∀ x, (x ∈ LinearMap.range e ↔ ι x ∈ cusp ∧ gen x)) ∧
      (∀ x, (x ∈ LinearMap.range e →
        (∀ i, T i x = val i • x) ∧ (∀ g, P (ρ g (ι x)) = sat g • ι x))) ∧
      (∀ x, (x ∈ LinearMap.range e → x ≠ 0 →
        cyc (ι x) ≠ ⊥ ∧ cyc (ι x) ≤ cusp ∧
        (∀ g z, (z ∈ cyc (ι x) → ρ g z ∈ cyc (ι x))) ∧
        (∀ y, (y ∈ cyc (ι x) →
          ((∀ h, (h ∈ K → ρ h y = y)) ↔ ∃ c : ℂ, y = c • ι x))) ∧
        ∀ U : Submodule ℂ V, (U ≤ cyc (ι x) →
          (∀ g z, (z ∈ U → ρ g z ∈ U)) → U = ⊥ ∨ U = cyc (ι x))))) := by
  classical
  intro G I M V _ _ _ _ _ K ρ ι cusp P T val e sat cyc gen hi un stab fix avg comm data eig cus ret
  obtain ⟨s,b,he,hb⟩ := data
  have idem : e * e = e := calc
    _ = (∑ i ∈ s, b i • T i) * e := by conv => lhs; lhs; rw [he]
    _ = (∑ i ∈ s, b i * val i) • e := by
      rw [Finset.sum_mul,Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc,eig,mul_smul]
    _ = e := by rw [hb,one_smul]
  have act (x : M) (hx : x ∈ LinearMap.range e) :
      (∀ i, T i x = val i • x) ∧ (∀ g, P (ρ g (ι x)) = sat g • ι x) := by
    obtain ⟨y,rfl⟩ := hx
    exact ⟨fun i => DFunLike.congr_fun (eig i) y,fun g => ret g y⟩
  refine ⟨idem,?_,act,?_⟩
  · intro x
    constructor
    · intro hx
      have h := (act x hx).1
      constructor
      · obtain ⟨z,rfl⟩ := hx;exact cus z
      · intro i
        exact ⟨1,by simp [h]⟩
    · rintro ⟨_,hx⟩
      let A (i : I) := (-b i) • (T i - val i • (1 : Module.End ℂ M))
      have hh (i j : I) : Commute (A i) (A j) := by
        apply Commute.smul_left
        apply Commute.smul_right
        exact ((comm i j).sub_left ((Commute.one_left _).smul_left _)).sub_right
          ((Commute.one_right _).smul_right _)
      have hn (i : I) : ∃ n : ℕ, (A i ^ n) x = 0 := by
        obtain ⟨n,h⟩ := hx i
        refine ⟨n,?_⟩
        unfold A; rw [smul_pow,LinearMap.smul_apply,h,smul_zero]
      have sum : ∑ i ∈ s, A i = 1 - e := by
        have heq (i : I) : A i = (b i * val i) • (1 : Module.End ℂ M) - b i • T i := by
          unfold A; rw [neg_smul,smul_sub,neg_sub,mul_smul]
        simp only [heq,Finset.sum_sub_distrib,← Finset.sum_smul,hb,one_smul,he]
      obtain ⟨n,h⟩ := CuspProof.nilSum A x s hh hn
      rw [sum] at h
      have hp := CuspProof.later h (Nat.le_succ n)
      have hh' : IsIdempotentElem e := idem
      rw [hh'.one_sub.pow_succ_eq,LinearMap.sub_apply,one_apply_eq_self] at hp
      exact ⟨x,(sub_eq_zero.mp hp).symm⟩
  intro x hx hne
  let v := ι x
  have vn : v ≠ 0 := fun e => hne (hi (e.trans (map_zero ι).symm))
  have vm : v ∈ cyc v := Submodule.subset_span ⟨1,by simp⟩
  have vk (h : G) (hh : h ∈ K) : ρ h v = v := fix h hh x
  have vc : v ∈ cusp := by unfold v;obtain ⟨z,rfl⟩ := hx;exact cus _
  have stable (g : G) (w : V) (hw : w ∈ cyc v) : ρ g w ∈ cyc v := by
    have h : cyc v ≤ (cyc v).comap (ρ g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      exact Submodule.subset_span ⟨g*t,by simp only [map_mul,mul_apply_eq_comp]⟩
    exact h hw
  have projects (w : V) (hw : w ∈ cyc v) : ∃ c : ℂ, P w = c • v := by
    have h : cyc v ≤ (Submodule.span ℂ {v}).comap P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨sat g,((act x hx).2 g).symm⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (show P w ∈ Submodule.span ℂ {v} from h hw)
    exact ⟨c,hc.symm⟩
  refine ⟨fun h => vn (((cyc v).eq_bot_iff.mp h) v vm),?_,stable,?_,?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact stab g v vc
  · intro y hy
    constructor
    · intro h
      have py : P y = y := by
        obtain ⟨S,c,hS,hc,hP⟩ := avg y
        rw [hP]
        calc
          _ = ∑ g ∈ S, c g • y := Finset.sum_congr rfl fun g hg => by rw [h g (hS g hg)]
          _ = y := by rw [← Finset.sum_smul,hc,one_smul]
      exact py ▸ projects y hy
    · rintro ⟨c,rfl⟩ g hg
      rw [map_smul,fix g hg]
  intro U hu hu'
  by_cases h : U = ⊥
  · exact Or.inl h
  right
  obtain ⟨y,hy,yne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have good : ∃ g, inner ℂ v (ρ g y) ≠ 0 := by
    by_contra! hz
    apply yne
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have orth (w : V) (hw : w ∈ cyc v) : inner ℂ w y = 0 := by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨g,rfl⟩ := hw
        have ht := un g v (ρ g⁻¹ y)
        rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at ht
        exact ht.trans (hz _)
      | zero => exact inner_zero_left _
      | add u w _ _ a b => rw [inner_add_left,a,b,zero_add]
      | smul c u _ h => rw [inner_smul_left,h,mul_zero]
    exact orth y (hu hy)
  obtain ⟨g,hg⟩ := good
  have hgy := hu' g y hy
  obtain ⟨S,c,hS,hc,hP⟩ := avg (ρ g y)
  have hU : P (ρ g y) ∈ U := by
    rw [hP]
    exact U.sum_mem fun h _ => U.smul_mem _ (hu' h _ hgy)
  have pair : inner ℂ v (P (ρ g y)) = inner ℂ v (ρ g y) := by
    rw [hP,inner_sum]
    calc
      _ = ∑ h ∈ S, c h * inner ℂ v (ρ g y) := by
        apply Finset.sum_congr rfl
        intro h hh
        have t := un h v (ρ g y)
        rw [vk h (hS h hh)] at t
        rw [inner_smul_right,t]
      _ = _ := by rw [← Finset.sum_mul,hc,one_mul]
  obtain ⟨a,ha⟩ := projects _ (hu hgy)
  have an : a ≠ 0 := by
    rintro rfl
    rw [ha,zero_smul,inner_zero_right] at pair
    exact hg pair.symm
  rw [ha] at hU
  have hv := (U.smul_mem_iff an).mp hU
  refine le_antisymm hu (Submodule.span_le.mpr ?_)
  rintro _ ⟨t,rfl⟩
  exact hu' t _ hv
