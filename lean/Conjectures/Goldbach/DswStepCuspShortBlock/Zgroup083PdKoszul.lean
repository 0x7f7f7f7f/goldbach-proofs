import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup081PdForms
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup082PdGaugeSet

section zPdKoszul

/- Adapted from Auxiliary, Relative, Reduction, F3bgcWeilTwoFullModulusMoment by @zhengjieji,
   Goldbach 5827b4f858 (Apache-2.0). Generalized to arbitrary odd primes. -/
open FullMoment
noncomputable section
open scoped Classical
variable [DSWBlock.Phase.BasePrime]
namespace DSWBlock.Phase.Forms.Koszul
open Dwork Finset DSWBlock.Phase.Germ
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {A : Finset I} {i : I}
    {D : I → Module.End K V} {E : I → Module.End K W} {e : Order I} {d : ℕ}

abbrev Sheet (I V : Type) := Finset I → V

def delta (e : Order I) (D : I → Module.End K V) : Module.End K (Sheet I V) where
  toFun x s := ∑ i ∈ s, sign e (s.erase i) i • D i (x (s.erase i))
  map_add' _ _ := by funext s; simp [smul_add,sum_add_distrib]
  map_smul' c x := by
    funext s
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm ..

lemma delta_apply (e : Order I) (D : I → Module.End K V) (x : Sheet I V) (s : Finset I) :
    delta e D x s = ∑ i ∈ s, sign e (s.erase i) i • D i (x (s.erase i)) := rfl

def Closed (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ)
    (x : Sheet I V) : Prop := ∀ s ⊆ A, s.card = d + 1 → delta e D x s = 0

def Boundary (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ)
    (x : Sheet I V) : Prop := ∃ y, ∀ s ⊆ A, s.card = d → delta e D y s = x s

def Exact (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ) : Prop :=
  ∀ x, Closed e A D d x → Boundary e A D d x

def Clear (e : Order I) (A : Finset I) (D : I → Module.End K V) (m : ℕ) : Prop :=
  ∀ d < m, Exact e A D d

def Flat (e : Order I) (A : Finset I) (D : I → Module.End K V) : Prop :=
  ∀ x s, s ⊆ A → delta e D (delta e D x) s = 0

structure Step (A : Finset I) (i : I) (D : I → Module.End K V) (E : I → Module.End K W)
    (p : V →ₗ[K] W) : Prop where
  mem : i ∈ A
  inj : Function.Injective (D i)
  surj : Function.Surjective p
  exact : ∀ x, p x = 0 ↔ ∃ y, D i y = x
  commute : ∀ j ∈ A.erase i, ∀ x, p (D j x) = E j (p x)

lemma sign_sq (e : Order I) (s : Finset I) (i : I) : sign e s i * sign e s i = 1 := by
  rw [sign,← mul_pow]
  simp

lemma sign_cross (e : Order I) {s : Finset I} {i j : I} (hi : i ∉ s) (hj : j ∈ s) :
    sign e s i * sign e ((insert i s).erase j) j =
      -(sign e (s.erase j) j * sign e (s.erase j) i) := by
  have hn : i ≠ j := ne_of_mem_of_not_mem hj hi |>.symm
  have h := sign_swap e (show i ∉ s.erase j from fun h => hi (mem_of_mem_erase h))
    (notMem_erase j s) hn
  rw [insert_erase hj] at h
  rw [erase_insert_of_ne hn]
  apply mul_right_cancel₀ (show sign e (s.erase j) i ≠ 0 from
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [mul_assoc,h,neg_mul,mul_assoc (sign e (s.erase j) j),sign_sq,mul_one,mul_neg,
    ← mul_assoc,sign_sq,one_mul]

def project (e : Order I) (i : I) (p : V →ₗ[K] W) : Sheet I V →ₗ[K] Sheet I W where
  toFun x s := sign e s i • p (x (insert i s))
  map_add' _ _ := by funext s; simp [smul_add]
  map_smul' c x := by funext s; simp [smul_comm c]

lemma project_apply (e : Order I) (i : I) (p : V →ₗ[K] W) (x : Sheet I V) (s : Finset I) :
    project e i p x s = sign e s i • p (x (insert i s)) := rfl

variable {p : V →ₗ[K] W}

lemma Step.project_delta (h : Step A i D E p) (e : Order I) (x : Sheet I V)
    {s : Finset I} (hs : s ⊆ A.erase i) :
    project e i p (delta e D x) s = -delta e E (project e i p x) s := by
  have hi : i ∉ s := fun hm => notMem_erase _ _ (hs hm)
  rw [project_apply,delta_apply,sum_insert hi,map_add,map_smul,
    (h.exact _).mpr ⟨_,rfl⟩,smul_zero,zero_add,map_sum,smul_sum,
    delta_apply,← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hn : i ≠ j := (ne_of_mem_of_not_mem hj hi).symm
  rw [map_smul,h.commute j (hs hj),project_apply,map_smul,
    smul_smul,smul_smul,sign_cross e hi hj,neg_smul,erase_insert_of_ne hn]

lemma Step.closed (h : Step A i D E p) {x : Sheet I V}
    (hx : Closed e A D (d+1) x) : Closed e (A.erase i) E d (project e i p x) := by
  intro s hs hd
  have hi : i ∉ s := fun hm => notMem_erase _ _ (hs hm)
  have hm := hx (insert i s) (insert_subset h.mem (hs.trans (erase_subset ..)))
    (by rw [card_insert_of_notMem hi,hd])
  rw [← neg_eq_zero,← h.project_delta e x hs,project_apply,hm,map_zero,smul_zero]

lemma Step.onto (h : Step A i D E p) (e : Order I) (y : Sheet I W) :
    ∃ x : Sheet I V, ∀ s ⊆ A.erase i, project e i p x s = y s := by
  choose g hg using h.surj
  refine ⟨fun s => g (sign e (s.erase i) i • y (s.erase i)),fun s hs => ?_⟩
  have hi : i ∉ s := fun hm => notMem_erase _ _ (hs hm)
  rw [project_apply,hg,erase_insert hi,smul_smul,sign_sq,one_smul]

lemma delta_congr (e : Order I) (D : I → Module.End K V)
    {s : Finset I} {x y : Sheet I V}
    (h : ∀ j ∈ s, x (s.erase j) = y (s.erase j)) :
    delta e D x s = delta e D y s :=
  sum_congr rfl fun j hj => by rw [h j hj]

lemma Step.flat (h : Step A i D E p) (hf : Flat e A D) : Flat e (A.erase i) E := by
  intro y s hs
  obtain ⟨x,hx⟩ := h.onto e y
  have h1 : project e i p (delta e D (delta e D x)) s = 0 := by
    rw [project_apply,hf _ _ (insert_subset h.mem (hs.trans (erase_subset ..))),map_zero,smul_zero]
  have h2 : delta e E (project e i p (delta e D x)) s = delta e E (-delta e E y) s := by
    refine delta_congr e E fun j _ => ?_
    have hs' := (erase_subset j s).trans hs
    rw [h.project_delta e x hs',Pi.neg_apply]
    exact congrArg Neg.neg (delta_congr e E fun l _ => hx _ ((erase_subset l _).trans hs'))
  rwa [h.project_delta e _ hs,h2,map_neg,Pi.neg_apply,neg_neg] at h1

lemma Step.clean (h : Step A i D E p) {x : Sheet I V} (hx : Closed e A D d x)
    (ht : ∀ s ⊆ A, s.card = d → i ∈ s → x s = 0) :
    ∀ s ⊆ A, s.card = d → x s = 0 := by
  intro s hs hd
  by_cases hi : i ∈ s
  · exact ht s hs hd hi
  have hz := hx (insert i s) (insert_subset h.mem hs) (by rw [card_insert_of_notMem hi,hd])
  rw [delta_apply,sum_insert hi,erase_insert hi] at hz
  have hm (j : I) (hj : j ∈ s) : x ((insert i s).erase j) = 0 := by
    have he : j ∈ insert i s := mem_insert_of_mem hj
    refine ht _ ((erase_subset j _).trans (insert_subset h.mem hs)) ?_
      (mem_erase.mpr ⟨(ne_of_mem_of_not_mem hj hi).symm,mem_insert_self ..⟩)
    rw [card_erase_of_mem he,card_insert_of_notMem hi,Nat.add_sub_cancel,hd]
  rw [sum_eq_zero (fun j hj => by rw [hm j hj,map_zero,smul_zero]),add_zero] at hz
  have hn : sign e s i ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact h.inj (((smul_eq_zero.mp hz).resolve_left hn).trans (map_zero _).symm)

lemma Step.exact_zero (h : Step A i D E p) (e : Order I) : Exact e A D 0 := by
  intro x hx
  have hv := h.clean hx (fun s _ hd hi =>
    (Nat.ne_of_gt (card_pos.mpr ⟨i,hi⟩) hd).elim)
  exact ⟨0,fun s hs hd => by rw [hv s hs hd,map_zero,Pi.zero_apply]⟩

lemma Step.kernel (h : Step A i D E p) (hf : Flat e A D) {x : Sheet I V}
    (hx : Closed e A D (d+1) x)
    (hr : ∀ s ⊆ A.erase i, s.card = d → project e i p x s = 0) :
    Boundary e A D (d+1) x := by
  let v : Sheet I V := fun s =>
    if i ∈ s then 0 else sign e s i • Function.invFun (D i) (x (insert i s))
  have hv {s : Finset I} (hs : s ⊆ A.erase i) (hd : s.card = d) :
      delta e D v (insert i s) = x (insert i s) := by
    have hi : i ∉ s := fun hm => notMem_erase _ _ (hs hm)
    have hz := hr s hs hd
    rw [project_apply] at hz
    have hn : sign e s i ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have he := (h.exact _).mp ((smul_eq_zero.mp hz).resolve_left hn)
    have hk : D i (Function.invFun (D i) (x (insert i s))) = x (insert i s) :=
      Function.invFun_eq he
    rw [delta_apply,sum_insert hi,erase_insert hi,sum_eq_zero,add_zero]
    · dsimp only [v]
      rw [ite_eq_right hi,map_smul,hk,smul_smul,sign_sq,one_smul]
    · intro j hj
      have ht : i ∈ (insert i s).erase j :=
        mem_erase.mpr ⟨(ne_of_mem_of_not_mem hj hi).symm,mem_insert_self ..⟩
      have he' : v ((insert i s).erase j) = 0 := ite_eq_left ht
      rw [he',map_zero,smul_zero]
  have hc : Closed e A D (d+1) (x - delta e D v) := by
    intro s hs hd
    rw [map_sub,Pi.sub_apply,hx s hs hd,hf v s hs,sub_self]
  have hz : ∀ s ⊆ A, s.card = d+1 → i ∈ s → (x - delta e D v) s = 0 := by
    intro s hs hd hi
    have h₁ : s.erase i ⊆ A.erase i := erase_subset_erase i hs
    have h₂ : (s.erase i).card = d := by rw [card_erase_of_mem hi,hd,Nat.add_sub_cancel]
    have hh := hv h₁ h₂
    rw [insert_erase hi] at hh
    exact sub_eq_zero.mpr hh.symm
  exact ⟨v,fun s hs hd => (sub_eq_zero.mp (h.clean hc hz s hs hd)).symm⟩

theorem Step.reflect (h : Step A i D E p) (hf : Flat e A D) {x : Sheet I V}
    (hx : Closed e A D (d+1) x)
    (hp : Boundary e (A.erase i) E d (project e i p x)) :
    Boundary e A D (d+1) x := by
  obtain ⟨y,hy⟩ := hp
  obtain ⟨z,hz⟩ := h.onto e y
  have hc : Closed e A D (d+1) (x + delta e D z) := by
    intro s hs hd
    rw [map_add,Pi.add_apply,hx s hs hd,hf z s hs,zero_add]
  have hr : ∀ s ⊆ A.erase i, s.card = d → project e i p (x + delta e D z) s = 0 := by
    intro s hs hd
    have hh : delta e E (project e i p z) s = delta e E y s :=
      delta_congr e E fun j _ => hz _ ((erase_subset j s).trans hs)
    rw [map_add,Pi.add_apply,h.project_delta e z hs,hh,hy s hs hd,add_neg_cancel]
  obtain ⟨w,hw⟩ := h.kernel hf hc hr
  exact ⟨w-z,fun s hs hd => by rw [map_sub,Pi.sub_apply,hw s hs hd,Pi.add_apply,add_sub_cancel_right]⟩

theorem Step.clear (h : Step A i D E p) (hf : Flat e A D) {m : ℕ}
    (he : Clear e (A.erase i) E m) : Clear e A D (m+1) := by
  intro n hn
  cases n with
  | zero => exact h.exact_zero e
  | succ n =>
    exact fun x hx => h.reflect hf hx (he n (Nat.lt_of_succ_lt_succ hn) _ (h.closed hx))

end
end DSWBlock.Phase.Forms.Koszul
namespace DSWBlock.Phase.Forms.Koszul
open Dwork Finset DSWBlock.Phase.Germ
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {A : Finset I} {i j : I} {D : I → Module.End K V} {E : I → Module.End K W}
    {p : V →ₗ[K] W} {e : Order I}

lemma Flat.commute (h : Flat e A D) (hi : i ∈ A) (hj : j ∈ A) (x : V) :
    D i (D j x) = D j (D i x) := by
  by_cases hn : i = j
  · rw [hn]
  have hn' : i ∉ ({j} : Finset I) := by simpa using hn
  have hh := h (fun _ => x) {i,j} (insert_subset hi (singleton_subset_iff.mpr hj))
  have hs := sign_cross e hn' (mem_singleton_self j)
  rw [erase_insert_of_ne hn,erase_singleton] at hs
  have hz (i : I) : sign e ∅ i = 1 := by simp [sign]
  rw [hz,hz,one_mul,Finset.insert_empty] at hs
  have hsgn : sign e {i} j = -sign e {j} i := by
    rw [← one_mul (sign e {i} j),← sign_sq e {j} i,mul_assoc,hs,mul_neg_one]
  rw [delta_apply,sum_insert hn',sum_singleton,erase_insert hn',erase_insert_of_ne hn,
    erase_singleton,Finset.insert_empty,delta_apply,sum_singleton,erase_singleton,delta_apply,sum_singleton,
    erase_singleton,hz,hz,one_smul,one_smul,hsgn,neg_smul,← sub_eq_add_neg,← smul_sub] at hh
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

end
end DSWBlock.Phase.Forms.Koszul
namespace DSWBlock.Phase.Forms.Koszul
open Dwork Finset DSWBlock.Phase.Germ
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {A : Finset I} {i : I}
    {D : I → Module.End K V} {E : I → Module.End K W} {e : Order I} {d : ℕ}
    {p : V →ₗ[K] W}

def cyc (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ) :
    Submodule K (Sheet I V) where
  carrier := {x | Closed e A D d x}; add_mem' {x y} hx hy s hs hd := by
    rw [map_add,Pi.add_apply,hx s hs hd,hy s hs hd,zero_add]
  zero_mem' := fun s _ _ => by rw [map_zero,Pi.zero_apply]
  smul_mem' a x hx s hs hd := by rw [map_smul,Pi.smul_apply,hx s hs hd,smul_zero]

def bnd (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ) :
    Submodule K (Sheet I V) where
  carrier := {x | Boundary e A D d x}; add_mem' {x y} hx hy := by
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,fun s hs hd => by rw [map_add,Pi.add_apply,hu s hs hd,hv s hs hd,Pi.add_apply]⟩
  zero_mem' := ⟨0,fun s _ _ => by rw [map_zero]⟩
  smul_mem' a x hx := by
    obtain ⟨u,hu⟩ := hx
    exact ⟨a • u,fun s hs hd => by rw [map_smul,Pi.smul_apply,hu s hs hd,Pi.smul_apply]⟩

abbrev H (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ) :=
  cyc e A D d ⧸ (bnd e A D d).comap (cyc e A D d).subtype

def mkH (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ) :
    cyc e A D d →ₗ[K] H e A D d :=
  ((bnd e A D d).comap (cyc e A D d).subtype).mkQ

lemma mkH_surj : Function.Surjective (mkH e A D d) :=
  Submodule.mkQ_surjective _

lemma mkH_zero (x : cyc e A D d) : mkH e A D d x = 0 ↔ Boundary e A D d x.val := by
  rw [mkH,← LinearMap.mem_ker,Submodule.ker_mkQ]
  rfl

lemma Step.boundary (h : Step A i D E p) {x : Sheet I V}
    (hx : Boundary e A D (d+1) x) : Boundary e (A.erase i) E d (project e i p x) := by
  obtain ⟨y,hy⟩ := hx
  refine ⟨-project e i p y,fun s hs hd => ?_⟩
  have hi : i ∉ s := fun hm => notMem_erase _ _ (hs hm)
  rw [map_neg,Pi.neg_apply,← h.project_delta e _ hs,project_apply,project_apply,
    hy _ (insert_subset h.mem (hs.trans (erase_subset ..))) (by rw [card_insert_of_notMem hi,hd])]

def Step.projectCycle (h : Step A i D E p) (e : Order I) (d : ℕ) :
    cyc e A D (d+1) →ₗ[K] cyc e (A.erase i) E d :=
  ((project e i p).domRestrict _).codRestrict _ (fun x => h.closed x.property)

def Step.mapH (h : Step A i D E p) (e : Order I) (d : ℕ) :
    H e A D (d+1) →ₗ[K] H e (A.erase i) E d :=
  Submodule.liftQ _ ((mkH e (A.erase i) E d).comp (h.projectCycle e d))
    (fun _ hx => LinearMap.mem_ker.mpr ((mkH_zero _).mpr (h.boundary hx)))

lemma Step.mapH_mkH (h : Step A i D E p) (x : cyc e A D (d+1)) :
    h.mapH e d (mkH e A D (d+1) x) = mkH e (A.erase i) E d (h.projectCycle e d x) := rfl

theorem Step.mapH_inj (h : Step A i D E p) (hf : Flat e A D) (d : ℕ) :
    Function.Injective (h.mapH e d) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨y,rfl⟩ := mkH_surj x
  rw [h.mapH_mkH,mkH_zero] at hx
  exact (mkH_zero _).mpr (h.reflect hf y.property hx)

theorem Step.dim (h : Step A i D E p) (hf : Flat e A D)
    [FiniteDimensional K (H e (A.erase i) E d)] :
    FiniteDimensional K (H e A D (d+1)) ∧
      Module.finrank K (H e A D (d+1)) ≤ Module.finrank K (H e (A.erase i) E d) :=
  ⟨FiniteDimensional.of_injective _ (h.mapH_inj hf d),
    LinearMap.finrank_le_finrank_of_injective (h.mapH_inj hf d)⟩

end
end DSWBlock.Phase.Forms.Koszul

end

end zPdKoszul

section zPdStep

/-! One controlled step in the Koszul complex. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}
variable {a b : Set Ω} {D M L : Module.End K (Rows w s)}
namespace Leading
variable [Nonempty J] {F : Pivot w s a} (H : Leading F D)

open Forms Forms.Koszul
variable {I : Type} [Fintype I] {e : Order I} {A : Finset I} {i : I}
  {U : I → Module.End K (Rows w s)}

def push (H : Leading F (U i)) (t : I) : Module.End K (Rows w (s ∩ a)) :=
  H.project.comp ((U t).comp (embed w Set.inter_subset_left))

lemma step (H : Leading F (U i)) (hi : i ∈ A) (hf : Flat e A U) :
    Step A i U H.push H.project := by
  refine ⟨hi,H.injective,fun x => ⟨_,H.project_left x⟩,?_,?_⟩
  · intro x
    constructor
    · intro hx
      refine ⟨H.quotient x,?_⟩
      have he := H.project_embed x
      rw [hx,map_zero,H.rem_eq] at he
      exact sub_eq_zero.mp he.symm |>.symm
    · rintro ⟨y,rfl⟩
      apply embed_injective w Set.inter_subset_left
      rw [map_zero,H.project_embed,H.kill]
  intro t ht x
  change H.project (U t x) =
    H.project (U t (embed w Set.inter_subset_left (H.project x)))
  rw [H.project_embed,H.rem_eq,map_sub,hf.commute (mem_of_mem_erase ht) hi,map_sub]
  have hz (y) : H.project (U i y)=0 := by
    apply embed_injective w Set.inter_subset_left
    rw [map_zero,H.project_embed,H.kill]
  rw [hz,sub_zero]

lemma same (H : Leading F D) (x : Rows w s) :
    x - embed w Set.inter_subset_left (H.project x) = D (H.quotient x) := by
  rw [H.project_embed,H.rem_eq,sub_sub_cancel]

lemma size_project (j : J) (x : Rows w s) : size j (H.project x) ≤ size j x :=
  H.rem_size j x

end Leading

end DSWBlock.Phase.Dense

end

end zPdStep

section zPdStage

/-! Projection of the original differential after a set of eliminations. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}
variable {a b : Set Ω} {D M L : Module.End K (Rows w s)}
open Forms Forms.Koszul
variable {I : Type} [Fintype I] {A B₀ : Finset I} {e : Order I} {i : I}
  {U : I → Module.End K (Rows w Set.univ)}

structure Stage (U : I → Module.End K (Rows w Set.univ)) (e : Order I) (A : Finset I)
    (s : Set Ω) where
  op : I → Module.End K (Rows w s)
  proj : Rows w Set.univ →ₗ[K] Rows w s
  fixes : ∀ x, proj (embed w (Set.subset_univ _) x) = x
  small : ∀ j x, size j (proj x) ≤ size j x
  flat : Flat e A op
  move : ∀ i ∈ A, ∀ x, proj (U i x) = op i (proj x)
  vanish : ∀ i ∉ A, ∀ x, proj (U i x) = 0

abbrev enter (w : Weights J Ω) (s : Set Ω) := embed w (Set.subset_univ s)

namespace Stage
variable (P : Stage U e A s)

def first (hf : Flat e univ U) : Stage U e univ Set.univ where
  op := U
  proj := LinearMap.id
  fixes _ := rfl
  small _ _ := le_rfl
  flat := hf
  move _ _ _ := rfl
  vanish _ h := (h (mem_univ _)).elim

lemma compression (hi : i ∈ A) (x : Rows w s) :
    P.proj (U i (enter w s x)) = P.op i x := by
  rw [P.move i hi,enter,P.fixes]

lemma recover (x : Rows w Set.univ) (hx : Supported s x) :
    enter w s (P.proj x) = x := by
  let v : Rows w s := ⟨x.val,hx,x.property.2⟩
  change enter w s (P.proj (embed w (Set.subset_univ s) v)) = _
  rw [P.fixes]
  rfl

variable [Nonempty J] {F : Pivot w s a}

def shift (hi : i ∈ A) (h : Leading F (P.op i)) : Stage U e (A.erase i) (s∩a) where
  op := h.push
  proj := h.project.comp P.proj
  fixes x := by
    change h.project (P.proj (embed w (Set.subset_univ _)
      (embed w Set.inter_subset_left x))) = _
    rw [P.fixes,h.project_left]
  small j x := (h.size_project ..).trans (P.small j x)
  flat := (h.step hi P.flat).flat P.flat
  move t ht x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,P.move t (mem_of_mem_erase ht)]
    exact (h.step hi P.flat).commute t ht (P.proj x)
  vanish t ht x := by
    rw [LinearMap.comp_apply]
    by_cases he : t=i
    · subst t
      rw [P.move i hi]
      exact ((h.step hi P.flat).exact _).mpr ⟨_,rfl⟩
    rw [P.vanish t (fun hm => ht (mem_erase.mpr ⟨he,hm⟩)),map_zero]

end Stage

end DSWBlock.Phase.Dense

end

end zPdStage

section zPdEliminate

/-! Successive division, with the first potentially nonzero cohomology kept. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}
variable {a b : Set Ω} {D M L : Module.End K (Rows w s)}
open Forms Forms.Koszul
variable {I : Type} [Fintype I] {A B₀ : Finset I} {e : Order I} {i : I}
  {U : I → Module.End K (Rows w Set.univ)}

def region (cut : I → Set Ω) (A : Finset I) := {u | ∀ i ∉ A, u ∈ cut i}

omit [BasePrime] [Fintype I] in
lemma region_erase (cut : I → Set Ω) (A : Finset I) (i : I) :
    region cut (A.erase i) = region cut A ∩ cut i := by
  ext u
  constructor
  · intro h
    exact ⟨fun k hk => h k (mt mem_of_mem_erase hk),h i (notMem_erase _ _)⟩
  rintro ⟨h,h₁⟩ j hj
  by_cases he : j=i
  · exact he.symm ▸ h₁
  exact h j (fun hm => hj (mem_erase.mpr ⟨he,hm⟩))

def Available (U : I → Module.End K (Rows w Set.univ)) (e : Order I)
    (B : Finset I) (cut : I → Set Ω) : Prop :=
  ∀ (A : Finset I), B ⊆ A → ∀ (P : Stage U e A (region cut A)), ∀ i ∈ A, i ∉ B →
    ∃ F : Pivot w (region cut A) (cut i), Nonempty (Leading F (P.op i))

variable {cut : I → Set Ω} [Nonempty J]

lemma Available.reduce (g : Available U e B₀ cut)
    (h : B₀ ⊆ A) (P : Stage U e A (region cut A)) {n : ℕ} (hn : #A = #B₀+n) :
    ∃ Q : Stage U e B₀ (region cut B₀), Clear e A P.op n ∧
      ∃ f : H e A P.op n →ₗ[K] H e B₀ Q.op 0, Function.Injective f := by
  induction n generalizing A with
  | zero =>
    have ha := eq_of_subset_of_card_le h hn.le
    subst A
    exact ⟨P,fun d hd => False.elim (Nat.not_lt_zero d hd),LinearMap.id,fun _ _ h => h⟩
  | succ n ih =>
    obtain ⟨i,hi,h₀⟩ := exists_mem_notMem_of_card_lt_card (by omega : #B₀ < #A)
    obtain ⟨F,⟨H₁⟩⟩ := g A h P i hi h₀
    have hs := H₁.step hi P.flat
    let P' : Stage U e (A.erase i) (region cut A ∩ cut i) := P.shift hi H₁
    have hb : B₀ ⊆ A.erase i := subset_erase.mpr ⟨h,h₀⟩
    have ha : #(A.erase i) = #B₀+n := by rw [card_erase_of_mem hi];omega
    have hh : ∀ Q' : Stage U e (A.erase i) (region cut A ∩ cut i),
        ∃ Q : Stage U e B₀ (region cut B₀), Clear e (A.erase i) Q'.op n ∧
        ∃ f : H e (A.erase i) Q'.op n →ₗ[K] H e B₀ Q.op 0, Function.Injective f := by
      rw [← region_erase]
      exact fun t => ih hb t ha
    obtain ⟨Q,hc,f,hf⟩ := hh P'
    exact ⟨Q,hs.clear P.flat hc,f.comp (hs.mapH e n),hf.comp (hs.mapH_inj P.flat n)⟩

end DSWBlock.Phase.Dense

end

end zPdEliminate

section zPdRestrict

/-! Leading shifts pass unchanged through the preceding remainders. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}
variable {a b : Set Ω} {D M L : Module.End K (Rows w s)}
open Forms Forms.Koszul
variable {I : Type} [Fintype I] {A B₀ : Finset I} {e : Order I} {i : I}
  {U : I → Module.End K (Rows w Set.univ)}

def Respects (D : Module.End K (Rows w Set.univ)) (s : Set Ω) :=
  ∀ x, Supported s x → Supported s (D x)

def compress {D' : Module.End K (Rows w Set.univ)} (H : Respects D' s) : Module.End K (Rows w s) where
  toFun x := ⟨(D' (enter w s x)).val,H _ x.property.1,(D' (enter w s x)).property.2⟩
  map_add' x y := Subtype.ext (congrArg (fun t : Rows w Set.univ => t.val)
    (show D' (enter w s (x+y)) = _ by rw [map_add,map_add]))
  map_smul' c x := Subtype.ext (congrArg (fun t : Rows w Set.univ => t.val)
    (show D' (enter w s (c • x)) = _ by rw [map_smul,map_smul]))

def Pivot.slice (F : Pivot w Set.univ a) (hu : Respects F.up s) (hd : Respects F.down s) :
    Pivot w s a where
  up := compress hu
  down := compress hd
  μ := F.μ
  inv x := embed_injective w (Set.subset_univ s) (F.inv (enter w s x))
  drop x := by
    rw [← (embed_injective w (Set.subset_univ s)).eq_iff,map_zero]
    exact F.drop (enter w s x)
  rise j x := F.rise j (enter w s x)
  fall j x := F.fall j (enter w s x)

def Leading.slice {F : Pivot w Set.univ a} (P : Stage U e A s) (hi : i ∈ A)
    (H : Leading F (U i)) (hu : Respects F.up s) (hd : Respects F.down s) :
    Leading (F.slice hu hd) (P.op i) where
  c := H.c
  lo := H.lo
  hi := H.hi
  err j x := by
    refine le_trans ?_ (H.err j (enter w s x))
    refine le_trans ?_ (P.small j _)
    rw [map_sub,P.compression hi]
    have he : (F.slice hu hd).up x = P.proj (F.up (enter w s x)) := by
      apply embed_injective w (Set.subset_univ s)
      exact (P.recover _ (hu (enter w s x) x.property.1)).symm
    rw [he]

end DSWBlock.Phase.Dense

end

end zPdRestrict

section zPdShift

/-! Weighted shifts of coefficient indices. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}
variable {a b : Set Ω} {D M L : Module.End K (Rows w s)}
open Forms Forms.Koszul
variable {I : Type} [Fintype I] {A B₀ : Finset I} {e : Order I} {i : I}
  {U : I → Module.End K (Rows w Set.univ)}

structure Shift (w : Weights J Ω) where
  σ : Ω → Ω
  inj : Function.Injective σ
  v : J → PosReal
  scale : ∀ j m, (w j (σ m)).val = (v j).val * (w j m).val

abbrev Bank (w : Weights J Ω) := Rows w Set.univ

def loadRow (w : Weights J Ω) (f : Ω → K) (B : J → ℝ)
    (hn : ∀ j, 0≤B j) (hb : ∀ j i, ‖f i‖*(w j i).1 ≤ B j) : Bank w :=
  ⟨f,by simp,fun j => ⟨B j, hn j,hb j⟩⟩

namespace Shift
variable (r : Shift w)

def pre (f : Ω → K) : Ω → K := Function.extend r.σ f (fun _ => 0)

lemma hit (f : Ω → K) (i : Ω) : r.pre f (r.σ i)=f i := r.inj.extend_apply .. 

lemma other (f : Ω → K) {i : Ω} (h : i ∉ Set.range r.σ) : r.pre f i=0 := by
  rw [pre,Function.extend,dite_eq_right (show ¬∃ x, r.σ x = i from h)]

def up (f : Bank w) : Bank w :=
  loadRow w (r.pre f.val) (fun j => (r.v j).1 * size j f)
    (fun j => mul_nonneg (r.v j).2.le (size_nonneg ..)) fun j i => by
      by_cases hi : i ∈ Set.range r.σ
      · obtain ⟨u,rfl⟩ := hi
        rw [r.hit,r.scale,mul_left_comm]
        exact mul_le_mul_of_nonneg_left (digit_le ..) (r.v j).2.le
      rw [r.other _ hi,norm_zero,zero_mul]
      exact mul_nonneg (r.v j).2.le (size_nonneg ..)

lemma up_le (j : J) (f : Bank w) : size j (r.up f) ≤ (r.v j).1 * size j f := by
  refine size_le (mul_nonneg (r.v j).2.le (size_nonneg ..)) fun i => ?_
  change ‖r.pre f.val i‖ * _ ≤ _
  by_cases hi : i ∈ Set.range r.σ
  · obtain ⟨u,rfl⟩ := hi
    rw [r.hit,r.scale,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (digit_le ..) (r.v j).2.le
  rw [r.other _ hi,norm_zero,zero_mul]
  exact mul_nonneg (r.v j).2.le (size_nonneg ..)

def liftRow : Module.End K (Bank w) where
  toFun := r.up
  map_add' f g := by
    refine Subtype.ext (funext fun i => ?_)
    change r.pre (f+g).val i = r.pre f.val i + r.pre g.val i
    by_cases hi : i ∈ Set.range r.σ
    · obtain ⟨a,rfl⟩ := hi
      rw [r.hit,r.hit,r.hit];rfl
    rw [r.other _ hi,r.other _ hi,r.other _ hi,zero_add]
  map_smul' c f := by
    refine Subtype.ext (funext fun i => ?_)
    change r.pre (c • f).val i = c • r.pre f.val i
    by_cases hi : i ∈ Set.range r.σ
    · obtain ⟨a,rfl⟩ := hi
      rw [r.hit,r.hit];rfl
    rw [r.other _ hi,r.other _ hi,smul_zero]

end Shift

end DSWBlock.Phase.Dense

end

end zPdShift

section zPdPivot

/-! Monomial leading terms give controlled pivots. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}
variable {a b : Set Ω} {D M L : Module.End K (Rows w s)}
open Forms Forms.Koszul
variable {I : Type} [Fintype I] {A B₀ : Finset I} {e : Order I} {i : I}
  {U : I → Module.End K (Rows w Set.univ)}
namespace Shift
variable (r : Shift w) {c : K}

def lower : Module.End K (Bank w) where
  toFun f := loadRow w (fun i => f.val (r.σ i)) (fun j => size j f / (r.v j).1)
    (fun j => div_nonneg (size_nonneg ..) (r.v j).2.le) fun j i => by
      rw [le_div_iff₀ (r.v j).2, mul_assoc,mul_comm (w j i).val,← r.scale]
      exact digit_le ..
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma lower_le (j : J) (f : Bank w) : (r.v j).val * size j (r.lower f) ≤ size j f := by
  rw [mul_comm,← le_div_iff₀ (r.v j).2]
  refine size_le (div_nonneg (size_nonneg ..) (r.v j).2.le) fun i => ?_
  rw [le_div_iff₀ (r.v j).2, mul_assoc,mul_comm (w j i).val,← r.scale]
  exact digit_le j f (r.σ i)

def pivot (hc : c ≠ 0) : Pivot w Set.univ (Set.range r.σ)ᶜ where
  up := c • r.liftRow
  down := c⁻¹ • r.lower
  μ j := ⟨‖c‖ * (r.v j).val,mul_pos (norm_pos_iff.mpr hc) (r.v j).2⟩
  inv x := by
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,inv_smul_smul₀ hc]
    exact Subtype.ext (funext (r.hit x.val))
  drop x := by
    rw [LinearMap.smul_apply,smul_eq_zero,or_iff_right (inv_ne_zero hc)]
    constructor
    · intro h i hi
      obtain ⟨k,rfl⟩ := not_not.mp hi
      exact congrFun (congrArg Subtype.val h) k
    · intro h
      exact Subtype.ext (funext fun i => h (r.σ i) fun he => he ⟨i,rfl⟩)
  rise j x := by
    rw [LinearMap.smul_apply]
    refine (size_smul ..).trans ?_
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left (r.up_le ..) (norm_nonneg _)
  fall j x := by
    rw [LinearMap.smul_apply]
    refine (mul_le_mul_of_nonneg_left (size_smul j c⁻¹ (r.lower x))
      (mul_nonneg (norm_nonneg c) (r.v j).2.le)).trans ?_
    rw [norm_inv,mul_mul_mul_comm,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc),one_mul]
    exact r.lower_le ..

end Shift

end DSWBlock.Phase.Dense

end

end zPdPivot
