import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Fixed
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Match
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Frames

/- The span of brackets is used at a single degree. No ideal closure
   appears in the choice of the complement. -/
noncomputable section
open scoped Classical
open ACG EIC Module
namespace ABEG.Representation

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}
  (hf : Model K f) (S : Alg K →ₐ[K] Alg K)

def stable (n : ℕ) : Submodule K (Alg K) :=
  graded hf n ⊓ LinearMap.ker (S.toLinearMap - LinearMap.id)

theorem stable_iff {n : ℕ} {z : Alg K} :
    z ∈ stable hf S n ↔ z ∈ graded hf n ∧ S z = z := by
  simp [stable,sub_eq_zero]

theorem stable_finite (n : ℕ) : FiniteDimensional K (stable hf S n) := by
  let _ := graded_finite hf n
  exact Submodule.finiteDimensional_of_le (show stable hf S n ≤ graded hf n from inf_le_left)

theorem stable_one : (1 : Alg K) ∈ stable hf S 0 := by
  rw [stable_iff]
  exact ⟨Submodule.subset_span ⟨[],rfl,rfl⟩,map_one _⟩

theorem stable_mul {i j : ℕ} {x u : Alg K} (hx : x ∈ layers K i) (he : S x = x)
    (hu : u ∈ stable hf S j) : x*u ∈ stable hf S (i+1+j) := by
  rw [stable_iff] at hu ⊢
  exact ⟨graded_mul (layer_le hf i hx) hu.1,by rw [map_mul,he,hu.2]⟩

abbrev NS (n : ℕ) := Fin (finrank K (stable hf S n))

omit [CharZero K] in
private def finiteFrame {V : Type} [AddCommGroup V] [Module K V] (U : Submodule K V)
    [FiniteDimensional K U] : Basis (Fin (finrank K U)) K U := Module.finBasis K U

def sBasis (n : ℕ) : Basis (NS hf S n) K (stable hf S n) :=
  let _ := stable_finite hf S n
  finiteFrame (stable hf S n)

abbrev NI (j : ℕ) := Fin (residue (fun z => S z = z) (j+1))

theorem exists_survivors (j : ℕ) :
    ∃ r : NI S j → Idx K j, Function.Injective r ∧
      layers K j ≤ denom (fun z => S z = z) (j+1) ⊔
        Submodule.span K (Set.range fun a => basisLetter hf j (r a)) := by
  let _ := layer_finite K j
  exact supplement (layers K j) (denom (fun z => S z = z) (j+1))
    (denom_le (fun z => S z = z) (j+1)) (lBasis hf j)

def selectIndex (j : ℕ) : NI S j → Idx K j := (exists_survivors hf S j).choose

def survivor (j : ℕ) (a : NI S j) := basisLetter hf j (selectIndex hf S j a)

theorem survivor_mem (j : ℕ) (a : NI S j) : survivor hf S j a ∈ layers K j :=
  basisLetter_mem hf j _

abbrev Source (n : ℕ) :=
  Σ j : Fin (n+1), NS hf S (n-j.val) × NI S j.val

def source (n : ℕ) (a : Source hf S n) : Alg K :=
  operate (n+1) (sBasis hf S (n-a.1.val) a.2.1).val (survivor hf S a.1.val a.2.2)

theorem source_mem (n : ℕ) (a : Source hf S n) : source hf S n a ∈ layers K n := by
  obtain ⟨j,i,b⟩ := a
  have hi := (stable_iff hf S).mp (sBasis hf S (n-j.val) i).property
  have he := operate_mem hi.1 (survivor_mem hf S j.val b)
  rw [Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)] at he
  exact he

def generated (n : ℕ) : Submodule K (Alg K) :=
  Submodule.span K (Set.range (source hf S n))

theorem arbitrary_stable {n j : ℕ} (hj : j ≤ n) {u : Alg K} (hu : u ∈ stable hf S (n-j))
    (a : NI S j) : operate (n+1) u (survivor hf S j a) ∈ generated hf S n := by
  let P := stable hf S (n-j)
  let B := sBasis hf S (n-j)
  let L := withInput (n+1) (survivor hf S j a)
  have h : L u = ∑ i, B.repr ⟨u,hu⟩ i • L (B i).val := by
    have he := congrArg (L.comp P.subtype) (B.sum_repr ⟨u,hu⟩)
    simp only [map_sum,map_smul,LinearMap.comp_apply,Submodule.subtype_apply] at he
    exact he.symm
  change L u ∈ _
  rw [h]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨⟨j,Nat.lt_succ_of_le hj⟩,i,a⟩,rfl⟩)

theorem survivor_generated (n : ℕ) (a : NI S n) :
    survivor hf S n a ∈ generated hf S n := by
  have hu : (1 : Alg K) ∈ stable hf S (n-n) := by rw [Nat.sub_self]; exact stable_one hf S
  simpa only [operate_one] using arbitrary_stable hf S (le_refl n) hu a

theorem closed_generated {i j : ℕ} {x y : Alg K} (hx : x ∈ layers K i)
    (he : S x = x) (hy : y ∈ generated hf S j) :
    comm ((i+1)*(j+1)) x y ∈ generated hf S (i+1+j) := by
  apply (show generated hf S j ≤ (generated hf S (i+1+j)).comap
    (comm ((i+1)*(j+1)) x) from ?_) hy
  unfold generated
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨k,b,c⟩,rfl⟩
  let u := (sBasis hf S (j-k.val) b).val
  have hu : u ∈ stable hf S (j-k.val) := (sBasis hf S (j-k.val) b).property
  have hx' := stable_mul hf S hx he hu
  rw [show i+1+(j-k.val)=i+1+j-k.val by omega] at hx'
  have hz := arbitrary_stable hf S (by omega : k.val ≤ i+1+j) hx' c
  rw [show i+1+j+1=i+1+(j+1) by omega,operate_mul hx] at hz
  exact hz

theorem generated_all (n : ℕ) : layers K n ≤ generated hf S n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine (exists_survivors hf S n).choose_spec.2.trans (sup_le ?_ ?_)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,j,x,y,h,hx,he,hy,rfl⟩
      have hz := closed_generated hf S hx he (ih j (by omega) hy)
      rwa [show i+1+j=n by omega] at hz
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact survivor_generated hf S n a

def generator (n : ℕ) (a : Source hf S n) : layers K n :=
  ⟨source hf S n a,source_mem hf S n a⟩

theorem generator_span (n : ℕ) :
    ⊤ ≤ Submodule.span K (Set.range (generator hf S n)) := by
  rw [← Submodule.map_le_map_iff_of_injective (layers K n).injective_subtype,
    Submodule.map_subtype_top,Submodule.map_span,← Set.range_comp]
  exact generated_all hf S n

end ABEG.Representation
