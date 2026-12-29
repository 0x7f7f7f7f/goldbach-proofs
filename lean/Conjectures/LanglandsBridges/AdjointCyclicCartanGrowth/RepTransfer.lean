import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RepHead
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RepRotate
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RepEquiv
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Primitive
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.DefMembership

noncomputable section
open scoped Classical
namespace ACG

variable {A K V : Type} [Fintype A] [Field K] [AddCommGroup V] [Module K V]

theorem good_iff_head {X : Type} {q : A → X → K} {g : List A → K}
    {n : ℕ} (hs : sing n g) : good q g ↔ head0 q g := by
  refine ⟨fun h r => h [] r, ?_⟩
  intro h l r
  let u := sgn K n ^ l.length
  have hu : u ≠ 0 := by unfold u sgn; exact pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  suffices hu' : u • formAt q g l r = 0 from (smul_eq_zero.mp hu').resolve_left hu
  rw [← h (r++l)]
  simp only [formAt, Finset.smul_sum, smul_smul, List.nil_append]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have he := hs.rotate (l ++ i :: j :: r) l.length
  rw [List.rotate_append_length_eq] at he
  rw [← show g ((i::j::r) ++ l) = u * g (l ++ i :: j :: r) from he]
  rfl

theorem rep_T {n : ℕ} {B : Module.Basis A K V} (X : Set V) {f : W K V (n+2)}
    {g : List A → K} (h : Rep B f g) : f ∈ T K X (n+2) ↔ g ∈ DefTrace (ax B X) (n+2) := by
  rw [mem_T_iff,mem_defTrace]
  constructor
  · rintro ⟨hs,he⟩
    have sg := (rep_sing h).mp hs
    exact ⟨h.1,(good_iff_head sg).mpr ((rep_head X h).mp ((adj0_iff X hs).mpr he)),sg⟩
  · rintro ⟨_,hg,sg⟩
    have hs := (rep_sing h).mpr sg
    exact ⟨hs,(adj0_iff X hs).mp ((rep_head X h).mpr ((good_iff_head sg).mp hg))⟩

theorem finrank_T (B : Module.Basis A K V) (X : Set V) (n : ℕ) (hn : 2 ≤ n) :
    Module.finrank K (T K X n) = Module.finrank K (DefTrace (ax B X) n) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  obtain ⟨L,hL,hi,hs⟩ := rep_equiv B (m+2)
  have he : (T K X (m+2)).map L = DefTrace (ax B X) (m+2) := by
    ext g
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact (rep_T X (hL f)).mp hf
    · intro hg
      obtain ⟨f,rfl⟩ := hs g (mem_defTrace.mp hg).1
      exact ⟨f,(rep_T X (hL f)).mpr hg,rfl⟩
  rw [← he]
  exact (Submodule.equivMapOfInjective L hi (T K X (m+2))).finrank_eq

end ACG
