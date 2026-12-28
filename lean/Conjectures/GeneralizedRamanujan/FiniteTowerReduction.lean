import Mathlib
-- Auxiliary finite reduction for the coefficient tower in EDGE IV C3.
namespace ResearchSupport.Defs.Ramanujan.C3.AdicReduction
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace FiniteTower
variable {ℓ : ℕ} [Fact ℓ.Prime] (D : ℕᵒᵖ ⥤ ModuleCat.{2} ℤ_[ℓ]) {d : ℕ}
    (x : Fin (d+1) → ↥(limit D))

def Witness (m : ℕᵒᵖ) :=
  {t : Fin (d+1) × Fin (d+1) × ↥(D.obj m) //
    t.1 ≠ t.2.1 ∧ (limit.π D m).hom (x t.1 - x t.2.1) = (ℓ : ℤ_[ℓ]) • t.2.2}

def restrict {m k : ℕᵒᵖ} (f : m ⟶ k) (t : Witness D x m) : Witness D x k :=
  ⟨(t.val.1,t.val.2.1,(D.map f).hom t.val.2.2),t.property.1,by
    change (limit.π D k).hom (x t.val.1 - x t.val.2.1) = (ℓ : ℤ_[ℓ]) • (D.map f).hom _
    rw [← map_smul,← t.property.2]
    exact (ConcreteCategory.congr_hom (limit.w D f) _).symm⟩

def witnesses : ℕᵒᵖ ⥤ Type 2 where
  obj m := Witness D x m
  map f := TypeCat.ofHom (restrict D x f)
  map_id m := by
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    exact congrArg (fun a => (t.val.1,t.val.2.1,a))
      (ConcreteCategory.congr_hom (D.map_id m) t.val.2.2)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    exact congrArg (fun a => (t.val.1,t.val.2.1,a))
      (ConcreteCategory.congr_hom (D.map_comp f g) t.val.2.2)

end FiniteTower
end
end ResearchSupport.Defs.Ramanujan.C3.AdicReduction

namespace ResearchSupport.Defs.Ramanujan.C3.AdicReduction
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace FiniteTower
variable {ℓ : ℕ} [Fact ℓ.Prime] (D : ℕᵒᵖ ⥤ ModuleCat.{2} ℤ_[ℓ]) {d : ℕ}
    (x : Fin (d+1) → ↥(limit D))

theorem compatible_collision (h : (witnesses D x).sections.Nonempty) :
    ∃ i j, i ≠ j ∧ ∃ y : ↥(limit D), x i - x j = (ℓ : ℤ_[ℓ]) • y := by
  obtain ⟨t,ht⟩ := h
  let u (m : ℕᵒᵖ) : Witness D x m := t m
  have hr {m k : ℕᵒᵖ} (f : m ⟶ k) : restrict D x f (u m) = u k := ht f
  let z : (D ⋙ forget _).sections := ⟨fun m => (u m).val.2.2,by
    intro m k f
    exact congrArg (fun a : Witness D x k => a.val.2.2) (hr f)⟩
  let e := Types.isLimitEquivSections (isLimitOfPreserves (forget _) (limit.isLimit D))
  let y : ↥(limit D) := e.symm z
  have hy (m : ℕᵒᵖ) : (limit.π D m).hom y = (u m).val.2.2 :=
    congrFun (congrArg Subtype.val (e.apply_symm_apply z)) m
  refine ⟨(u (op 0)).val.1,(u (op 0)).val.2.1,(u (op 0)).property.1,y,?_⟩
  apply Concrete.limit_ext D
  intro m
  let f : m ⟶ op 0 := (homOfLE (Nat.zero_le m.unop)).op
  have hi : (u m).val.1 = (u (op 0)).val.1 :=
    congrArg (fun a : Witness D x (op 0) => a.val.1) (hr f)
  have hj : (u m).val.2.1 = (u (op 0)).val.2.1 :=
    congrArg (fun a : Witness D x (op 0) => a.val.2.1) (hr f)
  change (limit.π D m).hom _ = (limit.π D m).hom ((ℓ : ℤ_[ℓ]) • y)
  rw [← hi,← hj,map_smul,hy]
  exact (u m).property.2

end FiniteTower
end
end ResearchSupport.Defs.Ramanujan.C3.AdicReduction

namespace ResearchSupport.Defs.Ramanujan.C3.AdicReduction
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace FiniteTower
variable {ℓ : ℕ} [Fact ℓ.Prime] (D : ℕᵒᵖ ⥤ ModuleCat.{2} ℤ_[ℓ]) {d : ℕ}
    (x : Fin (d+1) → ↥(limit D))

abbrev ellRange (A : ModuleCat.{2} ℤ_[ℓ]) :=
  LinearMap.range ((ℓ : ℤ_[ℓ]) • (LinearMap.id : Module.End ℤ_[ℓ] A))

abbrev reduction (A : ModuleCat.{2} ℤ_[ℓ]) := A ⧸ ellRange A

end FiniteTower
end
end ResearchSupport.Defs.Ramanujan.C3.AdicReduction

namespace ResearchSupport.Defs.Ramanujan.C3.AdicReduction
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace FiniteTower
variable {ℓ : ℕ} [Fact ℓ.Prime] (D : ℕᵒᵖ ⥤ ModuleCat.{2} ℤ_[ℓ]) {d : ℕ}
    (x : Fin (d+1) → ↥(limit D))

abbrev stage (m : ℕ) := D.obj (op m)
abbrev firstMap (m : ℕ) : stage D (m+1) ⟶ stage D 1 :=
  D.map (homOfLE (Nat.succ_le_succ (Nat.zero_le m))).op
abbrev down (m : ℕ) : stage D (m+1) ⟶ stage D m :=
  D.map (homOfLE (Nat.le_succ m)).op

structure ExactSteps : Prop where
  first : Finite (stage D 1)
  steps : ∀ m, ∃ i : stage D m ⟶ stage D (m+1),
    LinearMap.range i.hom = LinearMap.ker (firstMap D m).hom ∧
    ∀ y, (down D m).hom (i.hom y) = (ℓ : ℤ_[ℓ]) • y

theorem finite_middle {A B C : ModuleCat.{2} ℤ_[ℓ]} [Finite A] [Finite C]
    (i : A ⟶ B) (p : B ⟶ C) (he : LinearMap.range i.hom = LinearMap.ker p.hom) :
    Finite B := by
  choose r hr using p.hom.surjective_rangeRestrict
  apply Finite.of_surjective (fun z : (LinearMap.range p.hom) × A => r z.1 + i.hom z.2)
  intro y
  have h : y - r (p.hom.rangeRestrict y) ∈ LinearMap.range i.hom := by
    rw [he,LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact (congrArg Subtype.val (hr (p.hom.rangeRestrict y))).symm
  obtain ⟨a,ha⟩ := h
  exact ⟨(p.hom.rangeRestrict y,a),by dsimp only; rw [ha,add_sub_cancel]⟩

theorem finite_stages (h : ExactSteps D) [Finite (stage D 0)] (m : ℕ) :
    Finite (stage D m) := by
  induction m with
  | zero => infer_instance
  | succ m ih =>
    obtain ⟨i,he,_⟩ := h.steps m
    have := h.first
    exact finite_middle i (firstMap D m) he

end FiniteTower
end
end ResearchSupport.Defs.Ramanujan.C3.AdicReduction

namespace ResearchSupport.Defs.Ramanujan.C3.AdicReduction
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace FiniteTower
variable {ℓ : ℕ} [Fact ℓ.Prime] (D : ℕᵒᵖ ⥤ ModuleCat.{2} ℤ_[ℓ]) {d : ℕ}
    (x : Fin (d+1) → ↥(limit D))

theorem divide_stage (h : ExactSteps D) (z : ↥(limit D))
    (hz : (limit.π D (op 1)).hom z = 0) (m : ℕ) :
    ∃ y : ↥(stage D m), (limit.π D (op m)).hom z = (ℓ : ℤ_[ℓ]) • y := by
  obtain ⟨i,he,hd⟩ := h.steps m
  have hx : (limit.π D (op (m+1))).hom z ∈ LinearMap.range i.hom := by
    rw [he,LinearMap.mem_ker]
    exact (ConcreteCategory.congr_hom (limit.w D
      (homOfLE (Nat.succ_le_succ (Nat.zero_le m))).op) z).trans hz
  obtain ⟨y,hy⟩ := hx
  refine ⟨y,?_⟩
  rw [← hd,hy]
  exact (ConcreteCategory.congr_hom (limit.w D (homOfLE (Nat.le_succ m)).op) z).symm

theorem exact_collision (h : ExactSteps D) [Finite (stage D 0)]
    (hd : Nat.card (stage D 1) ≤ d) :
    ∃ i j, i ≠ j ∧ ∃ y : ↥(limit D), x i - x j = (ℓ : ℤ_[ℓ]) • y := by
  have := h.first
  let f (i : Fin (d+1)) := (limit.π D (op 1)).hom (x i)
  have hn : ¬ Function.Injective f := by
    intro hi
    have hh := (Nat.card_le_card_of_injective f hi).trans hd
    rw [Nat.card_fin] at hh
    omega
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hn
  have hz : (limit.π D (op 1)).hom (x i - x j) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact hij
  have hh (m : ℕᵒᵖ) : Nonempty ((witnesses D x).obj m) := by
    obtain ⟨z,hz'⟩ := divide_stage D h _ hz m.unop
    exact ⟨⟨(i,j,z),hne,hz'⟩⟩
  have hf (m : ℕᵒᵖ) : Finite ((witnesses D x).obj m) := by
    have : Finite (D.obj m) := finite_stages D h m.unop
    change Finite (Witness D x m)
    unfold Witness
    infer_instance
  exact compatible_collision D x (nonempty_sections_of_finite_inverse_system _)

end FiniteTower
end
end ResearchSupport.Defs.Ramanujan.C3.AdicReduction

namespace ResearchSupport.Defs.Ramanujan.C3.AdicReduction
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace FiniteTower
variable {ℓ : ℕ} [Fact ℓ.Prime] (D : ℕᵒᵖ ⥤ ModuleCat.{2} ℤ_[ℓ]) {d : ℕ}
    (x : Fin (d+1) → ↥(limit D))

theorem exact_reduction (h : ExactSteps D) [Finite (stage D 0)] :
    Finite (reduction (limit D)) := by
  by_contra hn
  have : Infinite (reduction (limit D)) := ⟨hn⟩
  let e := Infinite.natEmbedding (reduction (limit D))
  let m := Nat.card (stage D 1)
  choose y hy using fun i : Fin (m+1) =>
    (ellRange (limit D)).mkQ_surjective (e i.val)
  obtain ⟨i,j,hij,z,hz⟩ := exact_collision D y h le_rfl
  have he : y i - y j ∈ ellRange (limit D) := ⟨z,hz.symm⟩
  rw [← Submodule.ker_mkQ (ellRange (limit D)),LinearMap.mem_ker,map_sub,sub_eq_zero] at he
  exact hij (Fin.ext (e.injective ((hy i).symm.trans (he.trans (hy j)))))

end FiniteTower
end
end ResearchSupport.Defs.Ramanujan.C3.AdicReduction

namespace ResearchSupport.Defs.Ramanujan.C3.AdicReduction
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace FiniteTower
variable {ℓ : ℕ} [Fact ℓ.Prime] (D : ℕᵒᵖ ⥤ ModuleCat.{2} ℤ_[ℓ]) {d : ℕ}
    (x : Fin (d+1) → ↥(limit D))

theorem exact_bound (h : ExactSteps D) [Finite (stage D 0)] :
    Nat.card (reduction (limit D)) ≤ Nat.card (stage D 1) := by
  have := exact_reduction D h
  let m := Nat.card (stage D 1)
  by_contra! hn
  have hc : Nat.card (Fin (m+1)) ≤ Nat.card (reduction (limit D)) := by
    rw [Nat.card_fin]
    exact hn
  let _ := Fintype.ofFinite (reduction (limit D))
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  choose y hy using fun i : Fin (m+1) => (ellRange (limit D)).mkQ_surjective (e i)
  obtain ⟨i,j,hij,z,hz⟩ := exact_collision D y h le_rfl
  have he : y i - y j ∈ ellRange (limit D) := ⟨z,hz.symm⟩
  rw [← Submodule.ker_mkQ (ellRange (limit D)),LinearMap.mem_ker,map_sub,sub_eq_zero] at he
  exact hij (e.injective ((hy i).symm.trans (he.trans (hy j))))

end FiniteTower
end
end ResearchSupport.Defs.Ramanujan.C3.AdicReduction

theorem Conjectures.GeneralizedRamanujan.FiniteTowerReduction : (by
  classical
  exact ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : CategoryTheory.Functor (Opposite ℕ) (ModuleCat.{2} ℤ_[ℓ]))
    [Finite (D.obj (Opposite.op 0))] [Finite (D.obj (Opposite.op 1))],
    (∀ m : ℕ, ∃ i : Quiver.Hom (D.obj (Opposite.op m)) (D.obj (Opposite.op (m+1))),
      LinearMap.range i.hom = LinearMap.ker (D.map (CategoryTheory.homOfLE (Nat.succ_le_succ (Nat.zero_le m))).op).hom ∧
      ∀ y, (D.map (CategoryTheory.homOfLE (Nat.le_succ m)).op).hom (i.hom y) = (ℓ : ℤ_[ℓ]) • y) →
    let M := CategoryTheory.Limits.limit D
    let Q := (↥M) ⧸ (LinearMap.range ((ℓ : ℤ_[ℓ]) • (LinearMap.id : Module.End ℤ_[ℓ] M)))
    Finite Q ∧ Nat.card Q ≤ Nat.card (D.obj (Opposite.op 1))) := by
  intro ℓ _ D _ _ hs
  have h : ResearchSupport.Defs.Ramanujan.C3.AdicReduction.FiniteTower.ExactSteps D := ⟨inferInstance, hs⟩
  exact ⟨ResearchSupport.Defs.Ramanujan.C3.AdicReduction.FiniteTower.exact_reduction D h, ResearchSupport.Defs.Ramanujan.C3.AdicReduction.FiniteTower.exact_bound D h⟩
