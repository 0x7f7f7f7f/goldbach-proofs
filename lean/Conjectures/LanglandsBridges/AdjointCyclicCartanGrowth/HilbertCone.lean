import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Coords
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Counts

noncomputable section
open scoped Classical
namespace ACG
namespace HilbertCone

variable {A K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {N : A → A → Prop} {b : A → ℕ} {B : Module.Basis A K V} {X : Set V}

private theorem mon_ofFn {n : ℕ} (u : Fin n → A) (x : ↥X) :
    mon (ax B X) (List.ofFn u) x = ∏ i, ax B X (u i) x := by
  rw [mon, List.map_ofFn, List.prod_ofFn]
  rfl

private theorem coord_product (l : List A) :
    (fun x : ↥X => ∏ i, B.coord (l.get i) x.val) = mon (ax B X) l := by
  funext x
  have he := mon_ofFn (B := B) l.get x
  rw [List.ofFn_get] at he
  simpa only [ax, Module.Basis.coord_apply] using he.symm

private theorem mon_mem_standard (hb : BasisOK N b (ax B X)) {n : ℕ} (l : List A)
    (hl : l.length = n) : mon (ax B X) l ∈ Submodule.span K
      (Set.range fun w : standards N n => mon (ax B X) w.val) := by
  refine Submodule.span_mono ?_ (hb.2 l)
  rintro _ ⟨u, hu, hs, _, rfl⟩
  exact ⟨⟨u, hu.trans hl, hs⟩, rfl⟩

variable [Fintype A]

private theorem dual_expand (B : Module.Basis A K V) (p : Module.Dual K V) (x : ↥X) :
    p x.val = ∑ a, p (B a) * ax B X a x := by
  calc
    p x.val = p (∑ a, B.repr x.val a • B a) := congrArg p (B.sum_repr x.val).symm
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [map_smul, smul_eq_mul, mul_comm, ax]

/-- Expand a product of arbitrary duals into coordinate monomials. -/
private theorem expand (B : Module.Basis A K V) (X : Set V) {n : ℕ}
    (p : Fin n → Module.Dual K V) :
    (fun x : ↥X => ∏ i, p i x.val) =
      ∑ u : Fin n → A, (∏ i, p i (B (u i))) • mon (ax B X) (List.ofFn u) := by
  funext x
  simp_rw [dual_expand B (X := X)]
  rw [Fintype.prod_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro u _
  rw [Finset.prod_mul_distrib, Pi.smul_apply, smul_eq_mul, mon_ofFn]

private theorem span_eq (hb : BasisOK N b (ax B X)) (n : ℕ) :
    Submodule.span K (Set.range fun p : Fin n → Module.Dual K V =>
      fun x : ↥X => ∏ i, p i x.val) =
    Submodule.span K (Set.range fun w : standards N n => mon (ax B X) w.val) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    change (fun x : ↥X => ∏ i, p i x.val) ∈ Submodule.span K _
    rw [expand B X p]
    apply Submodule.sum_mem
    intro u _
    exact Submodule.smul_mem _ _ (mon_mem_standard hb _ List.length_ofFn)
  · apply Submodule.span_mono
    rintro _ ⟨⟨l, hl, _⟩, rfl⟩
    subst n
    exact ⟨fun i => B.coord (l.get i), coord_product l⟩

end HilbertCone

theorem h_eq_numH {A K V : Type} [Fintype A] [DecidableEq A] [Field K]
    [AddCommGroup V] [Module K V] {B : Module.Basis A K V} {X : Set V}
    {N : A → A → Prop} {b : A → ℕ} (hb : BasisOK N b (ax B X)) :
    h K X = numH N := by
  funext n
  have hf : {l : List A | l.length = n ∧ standard N l}.Finite :=
    (List.finite_length_eq A n).subset (fun _ hl => hl.1)
  let _ : Finite (standards N n) := hf.to_subtype
  let _ := Fintype.ofFinite (standards N n)
  rw [h, HilbertCone.span_eq hb n, finrank_span_eq_card (hb.1 n)]
  exact (Nat.card_eq_fintype_card (α := standards N n)).symm

end ACG
