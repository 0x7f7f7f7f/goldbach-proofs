import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastPairwise
import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastOrbitMass

/-!
整数测量按势差作用分组。在已有连通图上加一条边，等价类只多一个自由整数坐标。
-/
noncomputable section
namespace ContrastFrames

open ContrastTensor ContrastAtoms ContrastDescent ContrastRegular ContrastPairwise
open scoped Classical

abbrev Row (m : ℕ) := Fin m → ℤ

variable {V C : Type} {m : ℕ} {a b : Fin m → V}

/-- 连通性以整数势表述。 -/
def Connected (a b : Fin m → V) :=
  ∀ g : V → ℤ, (∀ i, g (b i) = g (a i)) → ∀ u v, g u = g v

def res (a b : Fin m → V) (z : Row m) (g : V → ℤ) : Row m :=
  fun i => z i - (g (b i) - g (a i))

structure Frame (a b : Fin m → V) (z : C → Row m) : Prop where
  cover (x : Row m) : ∃ c g, x = res a b (z c) g
  unique (c d : C) (g h : V → ℤ) : res a b (z c) g = res a b (z d) h → c = d

def orbit (a b : Fin m → V) (x : Row m) := Set.range (res a b x)

theorem translate (x : Row m) (g : V → ℤ) :
    orbit a b (res a b x g) = orbit a b x := by
  ext y
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨g+h,by ext i; simp [res]; ring⟩
  · rintro ⟨h,rfl⟩
    exact ⟨h-g,by ext i; simp [res]; ring⟩

theorem representatives (a b : Fin m → V) :
    ∃ z : Set.range (orbit a b) → Row m, Frame a b z := by
  choose z hz using fun c : Set.range (orbit a b) => c.property
  refine ⟨z,?_,?_⟩
  · intro x
    let c : Set.range (orbit a b) := ⟨orbit a b x,x,rfl⟩
    have hx : x ∈ orbit a b (z c) := by
      rw [hz c]
      exact ⟨0, by ext i; simp [res]⟩
    obtain ⟨g,hg⟩ := hx
    exact ⟨c,g,hg.symm⟩
  · intro c d g k he
    apply Subtype.ext
    rw [← hz c, ← hz d, ← translate (z c) g, ← translate (z d) k, he]

theorem connected_add (con : Connected a b) (s t : V) :
    Connected (put s a) (put t b) := by
  intro g hg
  exact con g (fun i => by simpa [put] using hg i.succ)

theorem fixed (con : Connected a b) {z : Row m} {g h : V → ℤ}
    (e : res a b z g = res a b z h) (u v : V) :
    g v-g u = h v-h u := by
  have step (i) : (g-h) (b i) = (g-h) (a i) := by
    have p := congrFun e i
    simp only [Pi.sub_apply,res] at *
    omega
  have f := con _ step u v
  simp only [Pi.sub_apply] at f
  omega

theorem prepend (con : Connected a b) {z : C → Row m} (R : Frame a b z) (u v : V) :
    Frame (put u a) (put v b) (fun p : C × ℤ => put p.2 (z p.1)) := by
  constructor
  · intro x
    obtain ⟨c,g,h⟩ := R.cover (fun i => x i.succ)
    refine ⟨(c,x 0+(g v-g u)),g,?_⟩
    ext i
    cases i using Fin.cases with
    | zero => simp [put,res]
    | succ j => simpa [put,res] using congrFun h j
  · rintro ⟨c,s⟩ ⟨d,t⟩ g h he
    have k : res a b (z c) g = res a b (z d) h := by
      ext i
      simpa [put,res] using congrFun he i.succ
    have eq := R.unique c d g h k
    subst d
    have ee := fixed con k u v
    have e := congrFun he 0
    simp [put,res] at e
    exact Prod.ext rfl (show s = t by omega)

/-- 获得分组编号函数，保留任意候选的势表示。 -/
theorem classify {z : C → Row m} (R : Frame a b z) :
    ∃ code : Row m → C, (∀ x, ∃ g, x = res a b (z (code x)) g) ∧
    ∀ c g, code (res a b (z c) g) = c := by
  choose f hf using R.cover
  refine ⟨f,hf,?_⟩
  intro c g
  obtain ⟨h,e⟩ := hf (res a b (z c) g)
  exact R.unique _ _ _ _ e.symm

theorem same_code [Fintype V] {z : C → Row m} (code : Row m → C)
    (repr : ∀ x, ∃ g, x = res a b (z (code x)) g)
    (key : ∀ c g, code (res a b (z c) g) = c)
    (x d : Row m) (hd : d ∈ directions a b) : code (x+d) = code x := by
  obtain ⟨g,hg⟩ := repr x
  obtain ⟨s,_,_,rfl⟩ := hd
  let h : V → ℤ := fun i => if i ∈ s then 1 else 0
  have e : x + cut a b s = res a b (z (code x)) (g-h) := by
    ext i
    rw [Pi.add_apply,congrFun hg i]
    simp only [res, cut, Pi.sub_apply,h]
    ring
  rw [e,key]

theorem equal_reading {z : C → Row m} (code : Row m → C)
    (repr : ∀ x, ∃ g, x = res a b (z (code x)) g) (x y : Row m) (he : code x = code y) :
    observations (LinearMap.range (grad a b)) x = observations (LinearMap.range (grad a b)) y := by
  obtain ⟨g,hg⟩ := repr x
  obtain ⟨h,hh⟩ := repr y
  have hr : ContrastDescent.cast x - ContrastDescent.cast y ∈ LinearMap.range (grad a b) := by
    refine ⟨fun i => (h i : ℝ)-g i,?_⟩
    ext i
    change (h (b i) : ℝ)-g (b i)-((h (a i) : ℝ)-g (a i)) = (x i : ℝ)-y i
    rw [congrFun hg i,congrFun hh i,he]
    simp only [res,Int.cast_sub]
    ring
  ext v
  change v-ContrastDescent.cast x ∈ LinearMap.range (grad a b) ↔ v-ContrastDescent.cast y ∈ LinearMap.range (grad a b)
  rw [show v-ContrastDescent.cast y = v-ContrastDescent.cast x +
        (ContrastDescent.cast x - ContrastDescent.cast y) by abel]
  exact (Submodule.add_mem_iff_left _ hr).symm

end ContrastFrames
