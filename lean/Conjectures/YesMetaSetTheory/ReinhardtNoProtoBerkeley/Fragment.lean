import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Models
import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Conclusion

namespace Bk
namespace Test
open Formula
variable {α V : Type} [ZF V]
private abbrev s2 (i : α) := some (some i)
private abbrev s3 (i : α) := some (s2 i)

def subsetF (x y : α) : Formula α :=
  all (imp (mem none (some x)) (mem none (some y)))
def transF (x : α) : Formula α :=
  all (imp (mem none (some x)) (subsetF none (some x)))
def ordinalF (x : α) : Formula α :=
  and (transF x) (all (imp (mem none (some x)) (transF none)))

def pairF (x y z : α) : Formula α :=
  all (equiv (mem none (some z)) ((eq none (some x)).or (eq none (some y))))

def orderedF (x y z : α) : Formula α :=
  ex (ex (and (pairF (s2 x) (s2 x) (some none))
    (and (pairF (s2 x) (s2 y) none) (pairF (some none) none (s2 z)))))

def valueF (j x y : α) : Formula α :=
  ex (and (mem none (some j)) (orderedF (some x) (some y) none))

def selfF (M j : α) : Formula α :=
  and
    (all (imp (mem none (some j))
      (ex (ex (and (mem (some none) (s3 M))
        (and (mem none (s3 M)) (orderedF (some none) none (s2 none))))))))
    (all (imp (mem none (some M)) (ex (and (mem none (s2 M))
      (all (equiv (valueF (s3 j) (s2 none) none) (eq none (some none))))))))

theorem holds_subsetF {v : α → V} {x y : α} :
    (subsetF x y).holds v ↔ v x ⊆ v y := by
  simp only [subsetF,holds,holds_imp,extendEnv]
  rfl
theorem holds_transF {v : α → V} {x : α} :
    (transF x).holds v ↔ TransSet (v x) := by
  simp only [transF,holds,holds_imp,holds_subsetF,extendEnv,TransSet]
theorem holds_ordinalF {v : α → V} {x : α} :
    (ordinalF x).holds v ↔ Ord (v x) := by
  simp only [ordinalF,holds,holds_imp,holds_transF,extendEnv,Ord]
theorem holds_pairF {v : α → V} {x y z : α} :
    (pairF x y z).holds v ↔ v z = up (v x) (v y) := by
  simp only [pairF,holds,holds_equiv,holds_or,extendEnv]
  exact elem_iff fun _ => mem_up
theorem holds_orderedF {v : α → V} {x y z : α} :
    (orderedF x y z).holds v ↔ v z = op (v x) (v y) := by
  simp [orderedF,holds_ex,holds,holds_pairF,extendEnv,s2,op]
theorem holds_valueF {v : α → V} {j x y : α} :
    (valueF j x y).holds v ↔ op (v x) (v y) ∈ v j := by
  simp [valueF,holds_ex,holds,holds_orderedF,extendEnv]

theorem holds_selfF {v : α → V} {M j : α} :
    (selfF M j).holds v ↔ IsFun (v j) (v M) (v M) := by
  simp only [selfF,holds,holds_imp,holds_ex,holds_orderedF,holds_equiv,holds_valueF,
    extendEnv,s2,s3]
  constructor
  · rintro ⟨h₁,h₂⟩
    have E : ∀ x, x ∈ v M → app (v j) x ∈ v M ∧
        ∀ z, op x z ∈ v j ↔ z = app (v j) x := by
      intro x hx
      obtain ⟨y,hy,e⟩ := h₂ x hx
      have eq : app (v j) x = y :=
        desc_eq (p := fun z => op x z ∈ v j) ((e y).mpr rfl) (fun _ => (e _).mp)
      rw [eq]
      exact ⟨hy,e⟩
    refine ⟨ext fun z => ?_,fun x hx => (E x hx).1⟩
    rw [mem_graph (by exact (fun {Γ} {x} a => app_df (DT.par (v j)) a))]
    constructor
    · intro hz
      obtain ⟨x,y,hx,_,rfl⟩ := h₁ z hz
      exact ⟨x,hx,congrArg (op x) (((E x hx).2 y).mp hz)⟩
    · rintro ⟨x,hx,rfl⟩
      exact ((E x hx).2 _).mpr rfl
  · intro h
    constructor
    · intro z hz
      obtain ⟨x,hx,eq⟩ := h.mem.mp hz
      exact ⟨x,_,hx,h.app hx,eq⟩
    · exact fun _ hx => ⟨_,h.app hx,fun _ => h.op_mem.trans (and_iff_right hx)⟩

def with1 (j x : α) (p : Formula (Option α)) :=
  ex (and (valueF (some j) (some x) none) p)
def with2 (j x y : α) (p : Formula (Option (Option α))) :=
  with1 j x (with1 (some j) (some y) p)
def with3 (j x y z : α) (p : Formula (Option (Option (Option α)))) :=
  with1 j x (with2 (some j) (some y) (some z) p)

def topF (M x : α) :=
  all (imp (mem none (some M)) (mem (some x) none).neg)
def keepTop (M j : α) :=
  all (imp (and (mem none (some M)) (topF (some M) none))
    (with1 (some j) none (topF (s2 M) none)))
def keepAtoms (M j : α) :=
  all (all (imp (and (mem (some none) (s2 M)) (mem none (s2 M)))
    (with2 (s2 j) (some none) none
      (and (equiv (mem (s3 none) (s2 none)) (mem (some none) none))
           (equiv (eq (s3 none) (s2 none)) (eq (some none) none))))))
def keepPairs (M j : α) :=
  all (all (all (imp (and (mem none (s3 M)) (pairF (s2 none) (some none) none))
    (with3 (s3 j) (s2 none) (some none) none (pairF (s2 none) (some none) none)))))

def fragmentF (M j : α) :=
  and (selfF M j) (and (keepTop M j) (and (keepAtoms M j) (keepPairs M j)))

theorem holds_topF {v : α → V} {M x : α} :
    (topF M x).holds v ↔ Top (v M) (v x) := by
  simp only [topF,holds,holds_imp,extendEnv,Top]

theorem holds_keepTop {v : α → V} {M j : α}
    (f : IsFun (v j) (v M) (v M)) :
    (keepTop M j).holds v ↔ (∀ x, x ∈ v M → Top (v M) x → Top (v M) (app (v j) x)) := by
  simp only [keepTop,holds,holds_imp,holds_topF,extendEnv,s2,and_imp]
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro hx
  simp [with1,holds_ex,holds,holds_valueF,holds_topF,extendEnv,f.op_mem,hx]

theorem holds_keepAtoms {v : α → V} {M j : α}
    (f : IsFun (v j) (v M) (v M)) :
    (keepAtoms M j).holds v ↔ (∀ x y, x ∈ v M → y ∈ v M →
      (x ∈ y ↔ app (v j) x ∈ app (v j) y) ∧
      (x = y ↔ app (v j) x = app (v j) y)) := by
  simp only [keepAtoms,holds,holds_imp,extendEnv,s2,and_imp]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro hx
  apply imp_congr_right
  intro hy
  simp [s3,s2,with2,with1,holds_ex,holds,holds_valueF,holds_equiv,extendEnv,f.op_mem,hx,hy]

theorem holds_keepPairs {v : α → V} {M j : α}
    (tr : TransSet (v M)) (f : IsFun (v j) (v M) (v M)) :
    (keepPairs M j).holds v ↔ (∀ x y, up x y ∈ v M →
      app (v j) (up x y) = up (app (v j) x) (app (v j) y)) := by
  simp only [keepPairs,holds,holds_imp,holds_pairF,extendEnv,s2,s3,and_imp]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  have aux : ∀ z, z ∈ v M → z = up x y →
      ((with3 (s3 j) (s2 none) (some none) none (pairF (s2 none) (some none) none)).holds
        (extendEnv (extendEnv (extendEnv v x) y) z) ↔
          app (v j) z = up (app (v j) x) (app (v j) y)) := by
    rintro z hz rfl
    obtain ⟨hx,hy⟩ := up_parts tr hz
    simp [s3,s2,with3,with2,with1,holds_ex,holds,holds_valueF,holds_pairF,extendEnv,
      f.op_mem,hx,hy,hz]
  constructor
  · exact fun h hz => (aux _ hz rfl).mp (h _ hz rfl)
  · rintro h z hz rfl
    exact (aux _ hz rfl).mpr (h hz)

theorem holds_fragmentF {v : α → V} {M j : α} (tr : TransSet (v M)) :
    (fragmentF M j).holds v ↔ Fragment (v M) (v j) := by
  simp only [fragmentF,holds,holds_selfF]
  constructor
  · rintro ⟨f,a,b,c⟩
    have b' := (holds_keepAtoms f).mp b
    exact ⟨f, fun hx hy => (b' _ _ hx hy).1,fun hx hy => (b' _ _ hx hy).2,
      fun hx => (holds_keepTop f).mp a _ hx,fun hx => (holds_keepPairs tr f).mp c _ _ hx⟩
  · intro h
    exact ⟨h.selfMap,(holds_keepTop h.selfMap).mpr (fun _ hx => h.top hx),
      (holds_keepAtoms h.selfMap).mpr
        (fun _ _ hx hy => ⟨h.preserves hx hy,h.injective hx hy⟩),
      (holds_keepPairs tr h.selfMap).mpr (fun _ _ hx => h.unordered hx)⟩

end Test
end Bk
