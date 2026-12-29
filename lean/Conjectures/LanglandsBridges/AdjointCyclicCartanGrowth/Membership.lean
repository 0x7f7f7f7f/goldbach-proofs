import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Spaces

noncomputable section
open scoped Classical
namespace ACG

variable {A K : Type} [Field K] {N : A → A → Prop} {n : ℕ} {f : List A → K}

def linearCond (P : (List A → K) → Prop) : Prop :=
  P 0 ∧ (∀ u v, P u → P v → P (u + v)) ∧ (∀ t : K, ∀ u, P u → P (t • u))

theorem linearCond.both {P Q : (List A → K) → Prop}
    (hp : linearCond P) (hq : linearCond Q) : linearCond (fun u => P u ∧ Q u) :=
  ⟨⟨hp.1, hq.1⟩,
    fun u v hu hv => ⟨hp.2.1 u v hu.1 hv.1, hq.2.1 u v hu.2 hv.2⟩,
    fun t u hu => ⟨hp.2.2 t u hu.1, hq.2.2 t u hu.2⟩⟩

theorem linearCond.mem_span {P : (List A → K) → Prop} (hp : linearCond P) :
    f ∈ Submodule.span K {u | P u} ↔ P f := by
  refine ⟨fun hf => ?_, fun h => Submodule.subset_span h⟩
  exact Submodule.span_induction (p := fun u _ => P u) (fun _ h => h) hp.1
    (fun u v _ _ => hp.2.1 u v) (fun t u _ => hp.2.2 t u) hf

private theorem support_cond (P : List A → Prop) :
    linearCond (fun u : List A → K => ∀ w, u w ≠ 0 → P w) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro u v hu hv w hw
    by_cases h : u w = 0
    · exact hv w (by simpa [h] using hw)
    · exact hu w h
  · intro t u hu w hw
    apply hu w
    intro h
    exact hw (by simp [h])

private theorem graph_cond (N : A → A → Prop) : linearCond (graph (K := K) N) := by
  refine ⟨by simp [graph], ?_, ?_⟩
  · intro u v hu hv l a b r h
    rw [Pi.add_apply, Pi.add_apply, add_add_add_comm, hu l a b r h, hv l a b r h, add_zero]
  · intro t u hu l a b r h
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_add, hu l a b r h, smul_zero]

private theorem tail_cond (N : A → A → Prop) : linearCond (tail (K := K) N) := by
  have hg := graph_cond (K := K) N
  exact ⟨fun _ => hg.1, fun _ _ hu hv x => hg.2.1 _ _ (hu x) (hv x),
    fun t _ hu x => hg.2.2 t _ (hu x)⟩

theorem sing_cond (n : ℕ) : linearCond (sing (A := A) (K := K) n) := by
  refine ⟨by simp [sing], ?_, ?_⟩
  · intro u v hu hv w
    rw [Pi.add_apply, Pi.add_apply, hu w, hv w, mul_add]
  · intro t u hu w
    rw [Pi.smul_apply, Pi.smul_apply, hu w, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem cyc_cond (n : ℕ) : linearCond (cycsum (A := A) K n) := by
  refine ⟨by simp [cycsum], ?_, ?_⟩
  · intro u v hu hv w hw
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu w hw, hv w hw, add_zero]
  · intro t u hu w hw
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, ← Finset.mul_sum, hu w hw, mul_zero]

theorem deg_cond (n : ℕ) : linearCond (deg (A := A) (K := K) n) :=
  support_cond (fun w => w.length = n)

theorem mem_graphFns : f ∈ GraphFns K N n ↔ deg n f ∧ graph N f :=
  ((deg_cond n).both (graph_cond N)).mem_span

theorem mem_graphTrace : f ∈ GraphTrace K N n ↔ deg n f ∧ graph N f ∧ sing n f :=
  ((deg_cond n).both ((graph_cond N).both (sing_cond n))).mem_span

theorem mem_cocycle : f ∈ Cocycle K N n ↔ deg n f ∧ tail N f ∧ cycsum K n f :=
  ((deg_cond n).both ((tail_cond N).both (cyc_cond n))).mem_span

theorem finite_deg [Fintype A] {U : Submodule K (List A → K)} (hu : ∀ f ∈ U, deg n f) :
    FiniteDimensional K U := by
  let r : U →ₗ[K] ((Fin n → A) → K) :=
    { toFun := fun u v => u.val (List.ofFn v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective r
  intro u v he
  apply Subtype.ext
  funext w
  by_cases hw : w.length = n
  · subst n
    have h := congrFun he w.get
    change u.val (List.ofFn w.get) = v.val (List.ofFn w.get) at h
    rwa [List.ofFn_get] at h
  · have hz (z : U) : z.val w = 0 := by
      by_contra h
      exact hw (hu z.val z.property w h)
    exact (hz u).trans (hz v).symm

instance finite_graphFns [Fintype A] : FiniteDimensional K (GraphFns K N n) :=
  finite_deg (n := n) fun _ h => (mem_graphFns.mp h).1

instance finite_graphTrace [Fintype A] : FiniteDimensional K (GraphTrace K N n) :=
  finite_deg (n := n) fun _ h => (mem_graphTrace.mp h).1

instance finite_cocycle [Fintype A] : FiniteDimensional K (Cocycle K N n) :=
  finite_deg (n := n) fun _ h => (mem_cocycle.mp h).1

variable [DecidableEq A] {S : Finset A}

theorem mem_coreTrace :
    f ∈ CoreTrace K N S n ↔ exactSupport n S f ∧ graph N f ∧ sing n f :=
  ((support_cond (fun w => w.length = n ∧ w.toFinset = S)).both
    ((graph_cond N).both (sing_cond n))).mem_span

theorem mem_fullCocycle : f ∈ FullCocycle K N S n ↔
    (∀ w, f w ≠ 0 → S ⊆ w.toFinset) ∧ deg n f ∧ tail N f ∧ cycsum K n f :=
  ((support_cond (fun w => S ⊆ w.toFinset)).both
    ((deg_cond n).both ((tail_cond N).both (cyc_cond n)))).mem_span

instance finite_coreTrace [Fintype A] : FiniteDimensional K (CoreTrace K N S n) :=
  finite_deg (n := n) fun _ h w hw => ((mem_coreTrace.mp h).1 w hw).1

instance finite_fullCocycle [Fintype A] : FiniteDimensional K (FullCocycle K N S n) :=
  finite_deg (n := n) fun _ h => (mem_fullCocycle.mp h).2.1

end ACG
