import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Adjoint

noncomputable section
open scoped Classical
open ACG EIC
namespace ATQ.Representation

variable {K : Type} [Field K]

def withInput (n : ℕ) (y : Alg K) : Module.End K (Alg K) where
  toFun u := operate n u y
  map_add' u v := by rw [operate,operate,operate,map_add]; rfl
  map_smul' c u := by rw [operate,operate,map_smul]; rfl

def byElement (n : ℕ) (u : Alg K) : Module.End K (Alg K) where
  toFun y := operate n u y
  map_add' x y := by
    change action K u ((fun _ => x) + (fun _ => y)) n = _
    rw [map_add]; rfl
  map_smul' c x := by
    change action K u (c • (fun _ => x)) n = _
    rw [map_smul]; rfl

theorem operate_letter (v : V8 K) (u y : Alg K) (n : ℕ) :
    operate (n+1) (letter K v * u) y = comm n (letter K v) (operate n u y) := by
  rw [operate,map_mul,mul_apply_eq_comp,action_letter]
  rfl

theorem map_comm (S : Alg K →ₐ[K] Alg K) (d : ℕ) (x y : Alg K) :
    S (comm d x y) = comm d (S x) (S y) := by
  rw [comm_apply,map_sub,map_mul,map_smul,map_mul,comm_apply]

theorem preserve_layers (S : Alg K →ₐ[K] Alg K)
    (hS : ∀ v : V8 K, ∃ w, S (letter K v) = letter K w)
    {n : ℕ} {y : Alg K} (hy : y ∈ layers K n) : S y ∈ layers K n := by
  induction n generalizing y with
  | zero =>
    obtain ⟨v,rfl⟩ := hy
    obtain ⟨w,hw⟩ := hS v
    exact ⟨w,hw.symm⟩
  | succ n ih =>
    rw [layers_succ] at hy
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨v,b,hb,rfl⟩ := h
      obtain ⟨w,hw⟩ := hS v
      rw [map_comm,hw]
      exact comm_layer _ _ (ih hb)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

variable [CharZero K] {f : V8 K →ₗ[K] Space K} {hf : Model K f}

theorem operate_mem {n j : ℕ} {u y : Alg K}
    (hu : u ∈ graded hf n) (hy : y ∈ layers K j) :
    operate (n+j+1) u y ∈ layers K (n+j) := by
  apply (show graded hf n ≤ (layers K (n+j)).comap (withInput (n+j+1) y) from ?_) hu
  clear hu
  apply Submodule.span_le.mpr
  rintro z ⟨w,rfl,rfl⟩
  change operate (w.length+j+1) (valWord hf w) y ∈ layers K (w.length+j)
  induction w with
  | nil => simpa [valWord_nil,operate_one] using hy
  | cons a w ih =>
    rw [List.length_cons,Nat.succ_add,valWord_cons,operate_letter]
    exact comm_layer _ _ ih

theorem operate_map (S : Alg K →ₐ[K] Alg K)
    (hS : ∀ v : V8 K, ∃ w, S (letter K v) = letter K w)
    {n : ℕ} {u : Alg K} (hu : u ∈ graded hf n) (y : Alg K) (d : ℕ) :
    S (operate (n+d) u y) = operate (n+d) (S u) (S y) := by
  let A := S.toLinearMap.comp (withInput (n+d) y)
  let B := (withInput (n+d) (S y)).comp S.toLinearMap
  change A u = B u
  rw [← sub_eq_zero,← LinearMap.sub_apply,← LinearMap.mem_ker]
  apply (show graded hf n ≤ LinearMap.ker (A-B) from ?_) hu
  clear hu
  apply Submodule.span_le.mpr
  rintro z ⟨w,rfl,rfl⟩
  change (A - B) (valWord hf w) = 0
  rw [LinearMap.sub_apply,sub_eq_zero]
  change S (operate (w.length+d) (valWord hf w) y) =
    operate (w.length+d) (S (valWord hf w)) (S y)
  induction w with
  | nil => rw [valWord_nil,map_one,operate_one,operate_one]
  | cons a w ih =>
    obtain ⟨x,hx⟩ := hS (rootVec hf a)
    rw [List.length_cons,Nat.succ_add,valWord_cons,operate_letter,map_mul,hx,operate_letter,
      map_comm,hx,ih]

end ATQ.Representation
