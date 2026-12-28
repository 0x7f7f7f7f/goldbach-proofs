import YesMetaZFC.SetTheory.Replacement
import YesMetaZFC.SetTheory.Ord.Natural
import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Family
import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Verify

theorem Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley :
∀ (M : YesMetaZFC.SetTheory.Structure.{0}),
  M.Models YesMetaZFC.SetTheory.ZF →
  let transitive := fun s : M.Domain =>
    ∀ y, M.mem y s → ∀ x, M.mem x y → M.mem x s
  let ordinal := fun s : M.Domain =>
    transitive s ∧ ∀ y, M.mem y s → transitive y
  let pair := fun p x y : M.Domain =>
    ∀ z, M.mem z p ↔ z = x ∨ z = y
  let orderedPair := fun p x y : M.Domain =>
    ∃ a b, pair a x x ∧ pair b x y ∧ pair p a b
  let top := fun s x : M.Domain => ∀ y, M.mem y s → ¬ M.mem x y
  ¬ ∃ δ : M.Domain, ordinal δ ∧
    ∀ s, transitive s → M.mem δ s →
      ∃ (g c : M.Domain) (f : M.Domain → M.Domain),
        (∀ z, M.mem z g ↔ ∃ x, M.mem x s ∧ orderedPair z x (f x)) ∧
        (∀ x, M.mem x s → M.mem (f x) s) ∧
        (∀ x y, M.mem x s → M.mem y s →
          (M.mem x y ↔ M.mem (f x) (f y))) ∧
        (∀ x y, M.mem x s → M.mem y s → (x = y ↔ f x = f y)) ∧
        (∀ x, M.mem x s → top s x → top s (f x)) ∧
        (∀ p x y, M.mem p s → pair p x y → pair (f p) (f x) (f y)) ∧
        ordinal c ∧ f c ≠ c ∧ (∀ x, M.mem x c → f x = x) ∧ M.mem c δ
:= by
  intro M hZF
  dsimp only
  rintro ⟨δ, hδ, witnesses⟩
  letI := Reinhardt.Logic.BerkeleyZF.model hZF
  apply Bk.no_weak_proto δ
  refine ⟨hδ, ?_⟩
  intro s hs hδs
  obtain ⟨g, c, f, hg, hf, hmem, heq, htop, hpair, hc, hmove, hfix, hcδ⟩ :=
    witnesses s hs hδs
  have pair_eq {p x y : M.Domain}
      (hp : ∀ z, M.mem z p ↔ z = x ∨ z = y) : p = Bk.up x y :=
    Bk.ext fun z => (hp z).trans Bk.mem_up.symm
  have hg' (z : M.Domain) : z ∈ g ↔ ∃ x, x ∈ s ∧ z = Bk.op x (f x) := by
    change M.mem z g ↔ _
    rw [hg z]
    apply exists_congr
    intro x
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨a, b, ha, hb, hz⟩
      rw [pair_eq hz, pair_eq ha, pair_eq hb]
      rfl
    · intro hz
      subst z
      exact ⟨Bk.up x x, Bk.up x (f x), fun z => @Bk.mem_up _ _ _ _ z,
        fun z => @Bk.mem_up _ _ _ _ z, fun z => @Bk.mem_up _ _ _ _ z⟩
  have eval {x : M.Domain} (hx : x ∈ s) : Bk.app g x = f x := by
    unfold Bk.app
    apply Bk.desc_eq
    · exact (hg' _).mpr ⟨x, hx, rfl⟩
    · intro y hy
      obtain ⟨x', _, h⟩ := (hg' _).mp hy
      obtain ⟨hx', hy'⟩ := Bk.op_inj h
      exact hy'.trans (congrArg f hx'.symm)
  have hFun : Bk.IsFun g s s := by
    refine ⟨Bk.ext (fun z => ?_), fun x hx => ?_⟩
    · have df : Bk.T₁ (Bk.app g) := fun h => Bk.app_df (Bk.DT.par g) h
      rw [hg' z, Bk.mem_graph df]
      apply exists_congr
      intro x
      exact and_congr_right fun hx => by rw [eval hx]
    · rw [eval hx]
      exact hf x hx
  have hFrag : Bk.Fragment s g := by
    refine ⟨hFun, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      rw [eval hx, eval hy]
      exact hmem x y hx hy
    · intro x y hx hy
      rw [eval hx, eval hy]
      exact heq x y hx hy
    · intro x hx ht
      rw [eval hx]
      exact htop x hx ht
    · intro x y hp
      obtain ⟨hx, hy⟩ := Bk.up_parts hs hp
      rw [eval hp, eval hx, eval hy]
      exact pair_eq (hpair _ x y hp fun z => @Bk.mem_up _ _ _ _ z)
  have hcs : c ∈ s := hs δ hδs c hcδ
  refine ⟨g, c, hFrag, ⟨hc, ?_, ?_⟩, hcδ, trivial⟩
  · rwa [eval hcs]
  · intro x hx
    rw [eval (hs c hcs x hx)]
    exact hfix x hx
