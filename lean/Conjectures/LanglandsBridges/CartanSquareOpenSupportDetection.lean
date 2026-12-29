import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Submodule.Ker

theorem Conjectures.LanglandsBridges.CartanSquareOpenSupportDetection : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharP k 2] [Field E] [CharZero E]
      (H M D A B C V : Type)
      [AddCommGroup H] [Module E H] [AddCommGroup M] [Module E M]
      [AddCommGroup D] [Module E D] [AddCommGroup A] [Module E A]
      [AddCommGroup B] [Module E B] [AddCommGroup C] [Module E C]
      [AddCommGroup V] [Module E V],
      let L := Option k
      let Q := (k × k) ⊕ L
      let i : L → Q := Sum.inr
      let z : L := none
      let e : L := some 0
      ∀ (ext : H →ₗ[E] M) (out : M →ₗ[E] D) (f : M)
        (act : M →ₗ[E] Module.End E A) (mapL : H →ₗ[E] C →ₗ[E] B)
        (r : A →ₗ[E] C) (forget : B →ₗ[E] A)
        (pt : L → A →ₗ[E] V)
        (sQ : Q → Submodule E A) (sL : L → Submodule E C),
        let P := act f
        let N := LinearMap.range P
        LinearMap.range ext = LinearMap.ker out → out f = 0 →
        P.comp P = P →
        (∀ h, act (ext h) = forget.comp ((mapL h).comp r)) →
        (∀ g x, ∀ a ∈ sQ x, act g a ∈ sQ x) →
        (∀ h y, ∀ c ∈ sL y, forget (mapL h c) ∈ sQ (i y)) →
        (∀ x y, (x ≠ i y → sQ x ≤ LinearMap.ker (pt y))) →
        Set.InjOn (pt z) (N : Set A) → Set.InjOn (pt e) (N : Set A) →
        (∃ h : H, ext h = f ∧
          ∃ lift : ↥N →ₗ[E] B,
            forget.comp lift = N.subtype ∧ ∀ a : ↥N, lift a = mapL h (r a.val)) ∧
        (∀ T : Finset Q, (⨆ x ∈ T, sQ x) ≤ LinearMap.ker P) ∧
        (∀ (T : Finset L) (W : Type) [AddCommGroup W] [Module E W]
          (res : C →ₗ[E] W),
          (LinearMap.ker res = (⨆ y ∈ T, sL y) →
            Set.InjOn (res.comp r) (N : Set A)))) := by
  classical
  intro k E _ _ _ _ _ H M D A B C V _ _ _ _ _ _ _ _ _ _ _ _ _ _
    L Q i z e ext out f act mapL r forget pt sQ sL P N
    hex hout hproj hact hstable hline hdisj hz he
  have hf : f ∈ LinearMap.range ext := by
    rw [hex]
    exact hout
  obtain ⟨h, hh⟩ := hf
  have fact : P = forget.comp ((mapL h).comp r) := by
    change act f = _
    rw [← hh, hact]
  have fixed : ∀ a ∈ N, P a = a := by
    rintro _ ⟨a, rfl⟩
    exact DFunLike.congr_fun hproj a
  have kill : ∀ x, sQ x ≤ LinearMap.ker P := by
    intro x a ha
    have hp : P a ∈ N := ⟨a, rfl⟩
    have hs : P a ∈ sQ x := hstable f x a ha
    change P a = 0
    by_cases hx : x = i z
    · have hne : x ≠ i e := by
        rw [hx]
        intro hn
        have bad : (none : Option k) = some 0 := Sum.inr.inj hn
        cases bad
      exact he hp N.zero_mem ((LinearMap.mem_ker.mp (hdisj x e hne hs)).trans (map_zero _).symm)
    · exact hz hp N.zero_mem ((LinearMap.mem_ker.mp (hdisj x z hx hs)).trans (map_zero _).symm)
  refine ⟨⟨h, hh, (mapL h).comp (r.comp N.subtype), ?_, fun _ => rfl⟩,
          fun _ => iSup_le fun x => iSup_le fun _ => kill x, ?_⟩
  · apply LinearMap.ext
    intro a
    change forget (mapL h (r a.val)) = a.val
    exact (DFunLike.congr_fun fact a.val).symm.trans (fixed a.val a.property)
  · intro T W _ _ res hres a ha b hb hab
    have hl : LinearMap.ker res ≤ LinearMap.ker (P.comp (forget.comp (mapL h))) := by
      rw [hres]
      exact iSup_le fun y => iSup_le fun _ => fun c hc => kill (i y) (hline h y c hc)
    have hm : r (a-b) ∈ LinearMap.ker res := by
      rw [LinearMap.mem_ker, map_sub, map_sub]
      exact sub_eq_zero.mpr hab
    have hk : P (P (a-b)) = 0 := by
      have hval : forget (mapL h (r (a-b))) = P (a-b) := (DFunLike.congr_fun fact _).symm
      rw [← hval]
      exact hl hm
    have eq := fixed (a-b) (N.sub_mem ha hb)
    rw [eq, eq] at hk
    exact sub_eq_zero.mp hk
