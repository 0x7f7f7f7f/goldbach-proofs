import Mathlib

noncomputable section
namespace DegreeX
open scoped Classical
open Finset

abbrev Vec (r : ℕ) := Fin r → ℤ
variable {A V : Type} [AddCommGroup A] {r : ℕ}
variable (w : V → ℕ) (ν : A →+ (V →₀ Vec r)) (d : A →+ Vec r) (Γ : AddSubgroup A)

def effective := ∃ b : A, ∀ a : A, d a = 0 → ∃ γ ∈ Γ, ∀ v i, 0 ≤ ν (a - γ + b) v i
def finiteRep := ∃ S : Set (V →₀ Vec r), S.Finite ∧
  ∀ a : A, d a = 0 → ∃ γ ∈ Γ, ν (a - γ) ∈ S
def normOne [TopologicalSpace A] := ∃ C : Set A, IsCompact C ∧ C ⊆ d.ker ∧
  ∀ a : A, d a = 0 → ∃ γ ∈ Γ, a - γ ∈ C
def compactMod [TopologicalSpace A] := ∃ C : Set A, IsCompact C ∧
  ∀ a : A, ∃ l ∈ Γ, a - l ∈ C
def formula := ∀ a i, d a i = (ν a).sum (fun v z => (w v : ℤ) * z i)
abbrev small := (Γ ⊔ ν.ker).addSubgroupOf d.ker
abbrev matHom (M : Matrix (Fin r) (Fin r) ℤ) : Vec r →+ Vec r := M.mulVecLin.toAddMonoidHom

theorem needed (M : Matrix (Fin r) (Fin r) ℤ)
    (hf : Finite (Vec r ⧸ (matHom M).range)) : M.det ≠ 0 := by
  let J := (matHom M).range
  have h0 : J.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  have h (j : Fin r) : ∃ v : Vec r, M.mulVec v = J.index • (Pi.single j 1 : Vec r) :=
    J.nsmul_index_mem _
  choose v hv using h
  let P := Matrix.of (fun i j => v j i)
  have he : M * P = (J.index : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    ext i j
    have hh := congrFun (hv j) i
    simpa only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.mulVec, dotProduct,
      Pi.smul_apply, Pi.single_apply, nsmul_eq_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply] using hh
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hd
  intro hz
  rw [hz,zero_mul] at hd
  exact (pow_ne_zero _ (Int.natCast_ne_zero.mpr h0)) hd.symm

theorem idx (M : Matrix (Fin r) (Fin r) ℤ) (hm : M.det ≠ 0) :
    (matHom M).range.index = M.det.natAbs := by
  let e := LinearEquiv.ofInjective M.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hm)
  have h := Submodule.natAbs_det_equiv (LinearMap.range M.mulVecLin) e
  have he : LinearMap.det M.mulVecLin = M.det := LinearMap.det_toLin' M
  rw [← he]
  exact h.symm

theorem kerSub (he : formula w ν d) : ν.ker ≤ d.ker := by
  intro a ha
  change ν a = 0 at ha
  change d a = 0
  ext i
  rw [he, ha]
  simp

theorem isolated [TopologicalSpace A] [IsTopologicalAddGroup A]
    (ho : IsOpen (ν.ker : Set A)) (hk : ν.ker ≤ d.ker) (s : Vec r →+ A)
    (M : Matrix (Fin r) (Fin r) ℤ) (he : ∀ z, d (s z) = M.mulVec z)
    (hi : Function.Injective (matHom M)) : Function.Injective s ∧ DiscreteTopology s.range := by
  constructor
  · intro a b hab
    apply hi
    change M.mulVec a = M.mulVec b
    rw [← he, ← he, hab]
  · rw [discreteTopology_iff_isOpen_singleton_zero]
    have hh : (Subtype.val : s.range → A) ⁻¹' (ν.ker : Set A) = {0} := by
      ext ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := hy
      change s z ∈ ν.ker ↔ _
      constructor
      · intro hz
        have heq : d (s z) = 0 := hk hz
        rw [he] at heq
        have hzero : z = 0 := hi (heq.trans (map_zero (matHom M)).symm)
        exact Subtype.ext (by simp [hzero])
      · intro hh
        have : s z = 0 := congrArg Subtype.val (Set.mem_singleton_iff.mp hh)
        rw [this]
        exact ν.ker.zero_mem
    rw [← hh]
    exact ho.preimage continuous_subtype_val

section

def ocFinite (D : AddSubgroup A) := ∃ S : Set (V →₀ Vec r), S.Finite ∧
  ∀ a ∈ D, ∃ γ ∈ Γ, ν (a - γ) ∈ S

theorem ocDiff (a b : A) : a - b ∈ Γ ⊔ ν.ker ↔ ∃ γ ∈ Γ, ν (a - γ) = ν b := by
  constructor
  · intro h
    obtain ⟨γ, hγ, u, hu, he⟩ := AddSubgroup.mem_sup.mp h
    have h : a - γ = u + b := by
      rw [show a = γ + u + b from (eq_sub_iff_add_eq.mp he).symm]
      abel
    rw [AddMonoidHom.mem_ker] at hu
    exact ⟨γ, hγ, by rw [h, map_add, hu, zero_add]⟩
  · rintro ⟨γ,hγ,h⟩
    exact AddSubgroup.mem_sup.mpr ⟨γ,hγ,a-γ-b,
      AddMonoidHom.mem_ker.mpr (by rw [map_sub,h,sub_self]), by abel⟩

theorem ocIndex {B : Type} [AddCommGroup B] (D : AddSubgroup A) (p : B →+ A)
    (hp : ∀ a, a ∈ D ↔ ∃ b, p b = a) (hg : Γ ≤ D) :
    ocFinite ν Γ D ↔ Finite (B ⧸ (Γ ⊔ ν.ker).comap p) := by
  let N := (Γ ⊔ ν.ker).comap p
  constructor
  · rintro ⟨S,hS,h⟩
    let U := S ∩ Set.range (fun b => ν (p b))
    have hU : U.Finite := hS.subset Set.inter_subset_left
    have hex (u : ↥U) : ∃ b, ν (p b) = u.val := u.property.2
    choose f hf using hex
    let F (u : ↥U) : B ⧸ N := (f u : B ⧸ N)
    let _ : Finite ↥U := hU.to_subtype
    apply Finite.of_surjective F
    intro z
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective z
    have hb := (hp (p b)).mpr ⟨b,rfl⟩
    obtain ⟨γ,hγ,hval⟩ := h (p b) hb
    obtain ⟨t,ht⟩ := (hp _).mp (D.sub_mem hb (hg hγ))
    let u : ↥U := ⟨ν (p b - γ), hval, t, congrArg ν ht⟩
    refine ⟨u, ?_⟩
    change (f u : B ⧸ N) = (b : B ⧸ N)
    symm
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_comap, map_sub, ocDiff]
    exact ⟨γ, hγ, (hf u).symm⟩
  · intro h
    let _ : Finite (B ⧸ N) := h
    have hex (z : B ⧸ N) : ∃ b : B, (b : B ⧸ N) = z := QuotientAddGroup.mk_surjective z
    choose f hf using hex
    let S (z : B ⧸ N) := ν (p (f z))
    refine ⟨Set.range S, Set.finite_range _, ?_⟩
    intro a ha
    obtain ⟨b,rfl⟩ := (hp a).mp ha
    let z := (b : B ⧸ N)
    have heq : (b : B ⧸ N) = (f z : B ⧸ N) := (hf z).symm
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_comap, map_sub, ocDiff] at heq
    obtain ⟨γ,hγ,he⟩ := heq
    exact ⟨γ, hγ, z, he.symm⟩

variable [TopologicalSpace A] [IsTopologicalAddGroup A]

def ocCompact (D : AddSubgroup A) := ∃ C : Set A, IsCompact C ∧ C ⊆ D ∧
  ∀ a ∈ D, ∃ γ ∈ Γ, a - γ ∈ C

theorem ocTopology (D : AddSubgroup A)
    (hc : IsCompact (ν.ker : Set A)) (ho : IsOpen (ν.ker : Set A))
    (hk : ν.ker ≤ D) (hg : Γ ≤ D) :
    ocFinite ν Γ D ↔ ocCompact Γ D := by
  constructor
  · rintro ⟨S,hS,h⟩
    let M (t : V →₀ Vec r) := {a : A | a ∈ D ∧ ν a = t}
    have hm (t) : IsCompact (M t) := by
      rcases (M t).eq_empty_or_nonempty with ht | ⟨a,ha⟩
      · rw [ht]
        exact isCompact_empty
      have he : M t = (fun b => b + a) '' (ν.ker : Set A) := by
        ext b
        constructor
        · intro hb
          exact ⟨b-a, AddMonoidHom.mem_ker.mpr (by rw [map_sub, hb.2, ha.2, sub_self]),
            sub_add_cancel b a⟩
        · rintro ⟨x,hx,rfl⟩
          exact ⟨D.add_mem (hk hx) ha.1, by rw [map_add, AddMonoidHom.mem_ker.mp hx,
            zero_add, ha.2]⟩
      rw [he]
      exact hc.image (continuous_id.add continuous_const)
    refine ⟨⋃ t ∈ S, M t, hS.isCompact_biUnion (fun t _ => hm t), ?_, ?_⟩
    · intro a ha
      obtain ⟨t,_,ht⟩ := Set.mem_iUnion₂.mp ha
      exact ht.1
    · intro a ha
      obtain ⟨γ,hγ,he⟩ := h a ha
      exact ⟨γ,hγ,Set.mem_iUnion₂.mpr ⟨_,he,D.sub_mem ha (hg hγ),rfl⟩⟩
  · rintro ⟨C,hC,_,h⟩
    let U (a : A) := (fun b => b-a) ⁻¹' (ν.ker : Set A)
    have hu (a : A) : IsOpen (U a) := ho.preimage (continuous_id.sub continuous_const)
    have hs : C ⊆ ⋃ a, U a := by
      intro b _
      exact Set.mem_iUnion.mpr ⟨b, show b-b ∈ ν.ker by simp⟩
    obtain ⟨s,hs⟩ := hC.elim_finite_subcover U hu hs
    refine ⟨ν '' (s : Set A), s.finite_toSet.image ν, ?_⟩
    intro a ha
    obtain ⟨γ,hγ,hc⟩ := h a ha
    obtain ⟨b,hb,he⟩ := Set.mem_iUnion₂.mp (hs hc)
    have h0 : ν (a-γ-b) = 0 := AddMonoidHom.mem_ker.mp he
    rw [map_sub, sub_eq_zero] at h0
    exact ⟨γ,hγ,b,hb,h0.symm⟩

variable [t₂ : T2Space A]
include t₂

theorem ocNorm (hc : IsCompact (ν.ker : Set A)) (ho : IsOpen (ν.ker : Set A))
    (hk : ν.ker ≤ d.ker) (hg : Γ ≤ d.ker) :
    (finiteRep ν d Γ ↔ normOne d Γ) ∧
      (normOne d Γ ↔ Finite (d.ker ⧸ small ν d Γ)) := by
  have ht : finiteRep ν d Γ ↔ normOne d Γ := ocTopology ν Γ d.ker hc ho hk hg
  refine ⟨ht, ht.symm.trans ?_⟩
  have he (a : A) : a ∈ d.ker ↔ ∃ b, d.ker.subtype b = a := by
    constructor
    · exact fun ha => ⟨⟨a,ha⟩, rfl⟩
    · rintro ⟨b,rfl⟩
      exact b.property
  exact ocIndex ν Γ d.ker d.ker.subtype he hg

theorem ocFull (hc : IsCompact (ν.ker : Set A)) (ho : IsOpen (ν.ker : Set A)) :
    compactMod Γ ↔ Finite (A ⧸ (Γ ⊔ ν.ker)) := by
  have he (a : A) : a ∈ (⊤ : AddSubgroup A) ↔ ∃ b, (AddMonoidHom.id A) b = a := by
    exact ⟨fun _ => ⟨a,rfl⟩, fun _ => AddSubgroup.mem_top _⟩
  have hi := ocIndex ν Γ ⊤ (AddMonoidHom.id A) he le_top
  have ht := ocTopology ν Γ ⊤ hc ho le_top le_top
  have hz : compactMod Γ ↔ ocCompact Γ ⊤ := by
    constructor
    · rintro ⟨C,hC,h⟩
      exact ⟨C,hC,fun _ _ => AddSubgroup.mem_top _,fun a _ => h a⟩
    · rintro ⟨C,hC,_,h⟩
      exact ⟨C,hC,fun a => h a (AddSubgroup.mem_top _)⟩
  exact (hz.trans ht.symm).trans hi

end

section avPositive

theorem avEffective (hw : ∀ v, 0 < w v) (hf : ∀ b, {v | w v ≤ b}.Finite)
    (he : formula w ν d) (hs : Function.Surjective ν) (hg : Γ ≤ d.ker) :
    effective ν d Γ ↔ finiteRep ν d Γ := by
  constructor
  · rintro ⟨b,hb⟩
    let N := ∑ i, (d b i).toNat
    let T := (hf N).toFinset
    let z : Vec r := fun _ => (N : ℤ)
    let F : V →₀ Vec r := ∑ v ∈ T, Finsupp.single v z
    have hz (v : V) : 0 ≤ Finsupp.single v z :=
      Finsupp.single_nonneg.mpr (fun _ => Int.natCast_nonneg _)
    have hF : 0 ≤ F := sum_nonneg fun v _ => hz v
    refine ⟨(fun y => y - ν b) '' Set.Icc 0 F,
      (Set.finite_Icc 0 F).image _, ?_⟩
    intro a ha
    obtain ⟨γ,hγ,hpos⟩ := hb a ha
    let x := a - γ + b
    have hx : d x = d b := by
      dsimp only [x]
      rw [map_add,map_sub,ha,AddMonoidHom.mem_ker.mp (hg hγ),sub_zero,zero_add]
    refine ⟨γ,hγ,ν x,⟨hpos,?_⟩,by dsimp only [x]; rw [map_add, add_sub_cancel_right]⟩
    intro v i
    by_cases h0 : ν x v i = 0
    · rw [h0]; exact hF v i
    have hvi : 0 < ν x v i := lt_of_le_of_ne (hpos v i) (Ne.symm h0)
    have hv : v ∈ (ν x).support := Finsupp.mem_support_iff.mpr fun h =>
      h0 (by rw [h]; rfl)
    have hh : (w v : ℤ) * ν x v i ≤ d b i := by
      rw [← hx,he]
      exact single_le_sum (f := fun u => (w u : ℤ) * ν x u i)
        (fun u _ => mul_nonneg (Int.natCast_nonneg _) (hpos u i)) hv
    have hN : (d b i).toNat ≤ N := single_le_sum (f := fun j => (d b j).toNat)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hmul : (w v : ℤ) * ν x v i ≤ N := by omega
    have hw' : (1 : ℤ) ≤ w v := by exact_mod_cast hw v
    have hvi' : 1 ≤ ν x v i := by omega
    have hle : w v ≤ N := by
      have hh' : (w v : ℤ) ≤ N := by nlinarith
      exact_mod_cast hh'
    have hT : v ∈ T := (hf N).mem_toFinset.mpr hle
    have hsub : Finsupp.single v z ≤ F := single_le_sum (fun u _ => hz u) hT
    refine le_trans ?_ (hsub v i)
    rw [Finsupp.single_eq_same]
    change ν x v i ≤ (N : ℤ)
    nlinarith
  · rintro ⟨S,hS,hrep⟩
    let F := ∑ x ∈ hS.toFinset, |x|
    obtain ⟨b,hb⟩ := hs F
    refine ⟨b,?_⟩
    intro a ha
    obtain ⟨γ,hγ,hx⟩ := hrep a ha
    have hle : |ν (a - γ)| ≤ F :=
      single_le_sum (f := fun x => |x|) (fun _ _ => abs_nonneg _) (hS.mem_toFinset.mpr hx)
    have hpos : 0 ≤ ν (a - γ + b) := by
      rw [map_add,hb,← neg_le_iff_add_nonneg']
      exact (neg_le_abs _).trans hle
    exact ⟨γ,hγ,fun v i => hpos v i⟩

end avPositive

section

theorem wsIndex (hk : ν.ker ≤ d.ker) (hg : Γ ≤ d.ker) (hd : Function.Surjective d)
    (s : Vec r →+ A) (M : Matrix (Fin r) (Fin r) ℤ)
    (he : ∀ z, d (s z) = M.mulVec z) :
    let J := Γ ⊔ s.range ⊔ ν.ker
    (Finite (A ⧸ J) → Finite (Vec r ⧸ (matHom M).range)) ∧
    (Function.Injective (matHom M) → Nat.card (A ⧸ J) =
      (matHom M).range.index * Nat.card (d.ker ⧸ small ν d Γ)) := by
  intro J
  let K := Γ ⊔ ν.ker
  have hK : K ≤ d.ker := sup_le hg hk
  have hJ : J = K ⊔ s.range := sup_right_comm Γ s.range ν.ker
  have hM (z : Vec r) : d (s z) = matHom M z := he z
  have hmap : J.map d = (matHom M).range := by
    rw [hJ]
    ext y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := AddSubgroup.mem_map.mp hy
      obtain ⟨b,hb,c,hc,rfl⟩ := AddSubgroup.mem_sup.mp ha
      obtain ⟨z,rfl⟩ := AddMonoidHom.mem_range.mp hc
      exact ⟨z, by rw [map_add, AddMonoidHom.mem_ker.mp (hK hb), zero_add, hM]⟩
    · intro hy
      obtain ⟨z,rfl⟩ := AddMonoidHom.mem_range.mp hy
      exact AddSubgroup.mem_map.mpr
        ⟨s z, (show s.range ≤ K ⊔ s.range from le_sup_right) ⟨z,rfl⟩, hM z⟩
  constructor
  · intro hf
    apply Nat.finite_of_card_ne_zero
    rw [← AddSubgroup.index_eq_card, ← hmap]
    exact ne_zero_of_dvd_ne_zero (show J.index ≠ 0 by
      rw [AddSubgroup.index_eq_card]
      exact Nat.card_pos.ne') (J.index_map_dvd hd)
  intro hinj
  have hi : J ⊓ d.ker = K := by
    rw [hJ]
    refine le_antisymm ?_ (le_inf le_sup_left hK)
    intro a ha
    obtain ⟨ha,hzero⟩ := ha
    obtain ⟨b,hb,c,hc,rfl⟩ := AddSubgroup.mem_sup.mp ha
    obtain ⟨z,rfl⟩ := AddMonoidHom.mem_range.mp hc
    change d (b + s z) = 0 at hzero
    rw [map_add,AddMonoidHom.mem_ker.mp (hK hb),zero_add,hM] at hzero
    have hz : z = 0 := hinj (hzero.trans (map_zero _).symm)
    rwa [hz,map_zero,add_zero]
  have hv : (matHom M).range.index = (J ⊔ d.ker).index := by
    rw [← hmap, AddSubgroup.index_map, d.range_eq_top_of_surjective hd, AddSubgroup.index_top, mul_one]
  rw [← AddSubgroup.index_eq_card,hv,← AddSubgroup.relIndex_mul_index (show J ≤ J ⊔ d.ker from le_sup_left),
    AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right J d.ker, hi, Nat.mul_comm]
  rfl

end

theorem combine [TopologicalSpace A] [IsTopologicalAddGroup A]
    (ho : IsOpen (ν.ker : Set A)) (hk : ν.ker ≤ d.ker)
    (hs : effective ν d Γ ↔ Finite (d.ker ⧸ small ν d Γ))
    (s : Vec r →+ A) (M : Matrix (Fin r) (Fin r) ℤ) (he : ∀ z, d (s z) = M.mulVec z)
    (hf : compactMod (Γ ⊔ s.range) ↔ Finite (A ⧸ (Γ ⊔ s.range ⊔ ν.ker)))
    (h1 : Finite (A ⧸ (Γ ⊔ s.range ⊔ ν.ker)) → Finite (Vec r ⧸ (matHom M).range))
    (h2 : Function.Injective (matHom M) →
      Nat.card (A ⧸ (Γ ⊔ s.range ⊔ ν.ker)) =
        (matHom M).range.index * Nat.card (d.ker ⧸ small ν d Γ)) :
    (compactMod (Γ ⊔ s.range) ↔ effective ν d Γ ∧ M.det ≠ 0) ∧
      (effective ν d Γ → M.det ≠ 0 → Function.Injective s ∧ DiscreteTopology s.range ∧
        Finite (A ⧸ (Γ ⊔ s.range ⊔ ν.ker)) ∧
        Nat.card (A ⧸ (Γ ⊔ s.range ⊔ ν.ker)) = M.det.natAbs *
          Nat.card (d.ker ⧸ small ν d Γ)) := by
  have inj (hn : M.det ≠ 0) : Function.Injective (matHom M) :=
    Matrix.mulVec_injective_of_det_ne_zero hn
  have fin (hc : effective ν d Γ) (hn : M.det ≠ 0) :
      Finite (A ⧸ (Γ ⊔ s.range ⊔ ν.ker)) := by
    have hi := hs.mp hc
    apply Nat.finite_of_card_ne_zero
    rw [h2 (inj hn), idx M hn]
    exact mul_ne_zero (Int.natAbs_ne_zero.mpr hn) Nat.card_pos.ne'
  refine ⟨⟨?_,fun h => hf.mpr (fin h.1 h.2)⟩,?_⟩
  · intro h
    have hJ := hf.mp h
    have hn := needed M (h1 hJ)
    have hc : Nat.card (A ⧸ (Γ ⊔ s.range ⊔ ν.ker)) ≠ 0 := Nat.card_pos.ne'
    rw [h2 (inj hn)] at hc
    exact ⟨hs.mpr (Nat.finite_of_card_ne_zero (right_ne_zero_of_mul hc)),hn⟩
  · intro h hn
    obtain ⟨hi,hd⟩ := isolated ν d ho hk s M he (inj hn)
    exact ⟨hi,hd,fin h hn,by rw [h2 (inj hn), idx M hn]⟩

end DegreeX
end

theorem Conjectures.Liuxiv.FujisakiDegreeLattice : (∀ (A V : Type) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [T2Space A] (r : ℕ) (w : V → ℕ),
  let D := Fin r → ℤ
  ∀ (ν : A →+ (V →₀ D)) (d : A →+ D) (Γ : AddSubgroup A),
    (∀ v, 0 < w v) → (∀ b, {v | w v ≤ b}.Finite) →
    IsCompact (ν.ker : Set A) → IsOpen (ν.ker : Set A) →
    (∀ a i, d a i = (ν a).sum (fun v z => (w v : ℤ) * z i)) →
    Function.Surjective d → Function.Surjective ν → Γ ≤ d.ker →
    let rr := ∃ b : A, ∀ a : A, d a = 0 → ∃ γ ∈ Γ,
      ∀ v i, 0 ≤ ν (a - γ + b) v i
    let normOne := ∃ C : Set A, IsCompact C ∧ C ⊆ d.ker ∧
      ∀ a : A, d a = 0 → ∃ γ ∈ Γ, a - γ ∈ C
    (rr ↔ normOne) ∧
    (normOne ↔ Finite (d.ker ⧸ (Γ ⊔ ν.ker).addSubgroupOf d.ker)) ∧
    ∀ (s : D →+ A) (M : Matrix (Fin r) (Fin r) ℤ),
      (∀ z, d (s z) = M.mulVec z) →
      let L := Γ ⊔ s.range
      ((∃ C : Set A, IsCompact C ∧ ∀ a : A, ∃ l ∈ L, a - l ∈ C) ↔
        rr ∧ M.det ≠ 0) ∧
      (rr → M.det ≠ 0 → Function.Injective s ∧ DiscreteTopology s.range ∧
        Finite (A ⧸ (L ⊔ ν.ker)) ∧
        Nat.card (A ⧸ (L ⊔ ν.ker)) = M.det.natAbs *
          Nat.card (d.ker ⧸ (Γ ⊔ ν.ker).addSubgroupOf d.ker))) := by
  intro A V _ _ _ _ r w D ν d Γ hw hf hc ho he hd hs hg rr normOne
  have hk := DegreeX.kerSub w ν d he
  have h0 := DegreeX.avEffective w ν d Γ hw hf he hs hg
  obtain ⟨h1,h2⟩ := DegreeX.ocNorm ν d Γ hc ho hk hg
  have eq := h0.trans h1
  refine ⟨eq, h2, ?_⟩
  intro s M hM L
  obtain ⟨ha,hb⟩ := DegreeX.wsIndex ν d Γ hk hg hd s M hM
  exact DegreeX.combine ν d Γ ho hk (eq.trans h2) s M hM
    (DegreeX.ocFull ν L hc ho) ha hb
