import Mathlib

namespace Procesi
open Module
open scoped Classical

abbrev Vtwo := Fin 2 → ℂ
abbrev Mtwo := Matrix (Fin 2) (Fin 2) ℂ
abbrev Gtwo := Matrix.GeneralLinearGroup (Fin 2) ℂ

variable {m : ℕ}

def invTwo (S : Fin m → Mtwo) (U : Submodule ℂ Vtwo) : Prop :=
  ∀ i, ∀ x ∈ U, (S i).mulVec x ∈ U

def semTwo (S : Fin m → Mtwo) : Prop :=
  ∀ U, invTwo S U → ∃ V, IsCompl U V ∧ invTwo S V

def irTwo (S : Fin m → Mtwo) : Prop :=
  ∀ U, invTwo S U → U = ⊥ ∨ U = ⊤

def sameTwo (S T : Fin m → Mtwo) : Prop :=
  ∃ g : Gtwo, ∀ i, g.val * S i = T i * g.val

def wordsTwo (S : Fin m → Mtwo) (l : List (Fin m)) : ℂ := (l.map S).prod.trace

theorem sameTwo.rev {S T : Fin m → Mtwo} (h : sameTwo S T) : sameTwo T S := by
  obtain ⟨g, h⟩ := h
  refine ⟨g⁻¹, fun i => ?_⟩
  change g.inv * T i = S i * g.inv
  calc
    _ = g.inv * (T i * g.val) * g.inv := by rw [Matrix.mul_assoc, Matrix.mul_assoc,
      g.val_inv, Matrix.mul_one]
    _ = _ := by rw [← h, ← Matrix.mul_assoc, g.inv_val, Matrix.one_mul]

theorem sameTwo.trans {S T U : Fin m → Mtwo} (h : sameTwo S T) (k : sameTwo T U) :
    sameTwo S U := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨f, hf⟩ := k
  refine ⟨f*g, fun i => ?_⟩
  change f.val * g.val * S i = U i * (f.val * g.val)
  rw [Matrix.mul_assoc, hg, ← Matrix.mul_assoc, hf, Matrix.mul_assoc]

theorem sameTwo.words {S T : Fin m → Mtwo} (h : sameTwo S T) :
    ∀ l, wordsTwo S l = wordsTwo T l := by
  obtain ⟨g, hg⟩ := h
  intro l
  have hf : g.val * (l.map S).prod = (l.map T).prod * g.val := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← Matrix.mul_assoc, hg, Matrix.mul_assoc, ih, Matrix.mul_assoc]
  unfold wordsTwo
  calc
    _ = Matrix.trace (g.inv * (g.val * (l.map S).prod)) := by
      rw [← Matrix.mul_assoc, g.inv_val, Matrix.one_mul]
    _ = _ := by rw [hf, Matrix.trace_mul_comm, Matrix.mul_assoc, g.val_inv, Matrix.mul_one]

section
variable {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

structure linkedTwo (S : Fin m → U → U) (T : Fin m → W → W) (R : U → W → Prop) : Prop where
  z : R 0 0
  ad : ∀ {x y u v}, R x y → R u v → R (x+u) (y+v)
  su : ∀ {x y u v}, R x y → R u v → R (x-u) (y-v)
  sc : ∀ (c : ℂ) {x y}, R x y → R (c • x) (c • y)
  ac : ∀ (i : Fin m) {x y}, R x y → R (S i x) (T i y)

def splitTwo (S : Fin m → U → U) (T : Fin m → W → W) : Prop :=
  ∀ R, linkedTwo S T R → ∀ x y, R x y → R x 0

theorem splitTwo.flip {S : Fin m → U → U} {T : Fin m → W → W} (h : splitTwo S T) :
    splitTwo T S := by
  intro R hr x y hh
  have h' : linkedTwo S T (fun a b => R b a) :=
    ⟨hr.z, fun h1 h2 => hr.ad h1 h2, fun h1 h2 => hr.su h1 h2,
      fun c {_ _} hx => hr.sc c hx, fun i {_ _} hx => hr.ac i hx⟩
  have he : R 0 y := h _ h' y x hh
  simpa only [sub_zero, sub_self] using hr.su hh he

theorem splitTwo.cols {S : Fin m → Mtwo} {T : Fin m → W → W}
    (h : splitTwo (fun i => (S i).mulVec) T) :
    splitTwo (fun i M => S i * M) T := by
  intro R hr X y hX
  let P := fun (a : Vtwo) (b : W) => ∃ A : Mtwo, R A b ∧ A.col 0 = a
  have hp : linkedTwo (fun i => (S i).mulVec) T P := by
    refine ⟨⟨0, hr.z, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      exact ⟨_, hr.ad hA hB, rfl⟩
    · rintro _ _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      exact ⟨_, hr.su hA hB, rfl⟩
    · rintro c _ _ ⟨A, hA, rfl⟩
      exact ⟨_, hr.sc c hA, rfl⟩
    · rintro i _ _ ⟨A, hA, rfl⟩
      exact ⟨_, hr.ac i hA, rfl⟩
  obtain ⟨A, hA, ha⟩ := h _ hp _ y ⟨X, hX, rfl⟩
  let Q := fun (a : Vtwo) (b : W) => ∃ B : Mtwo, R B b ∧ B.col 0 = 0 ∧ B.col 1 = a
  have hq : linkedTwo (fun i => (S i).mulVec) T Q := by
    refine ⟨⟨0, hr.z, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro _ _ _ _ ⟨B, hB, hb, rfl⟩ ⟨C, hC, hc, rfl⟩
      exact ⟨_, hr.ad hB hC, by change B.col 0 + C.col 0 = 0; rw [hb, hc, add_zero], rfl⟩
    · rintro _ _ _ _ ⟨B, hB, hb, rfl⟩ ⟨C, hC, hc, rfl⟩
      exact ⟨_, hr.su hB hC, by change B.col 0 - C.col 0 = 0; rw [hb, hc, sub_zero], rfl⟩
    · rintro c _ _ ⟨B, hB, hb, rfl⟩
      exact ⟨_, hr.sc c hB, by change c • B.col 0 = 0; rw [hb, smul_zero], rfl⟩
    · rintro i _ _ ⟨B, hB, hb, rfl⟩
      exact ⟨_, hr.ac i hB, by change (S i).mulVec (B.col 0) = 0; rw [hb, Matrix.mulVec_zero], rfl⟩
  have hh : R (X-A) y := by simpa only [sub_zero] using hr.su hX hA
  have hz : (X-A).col 0 = 0 := by change X.col 0 - A.col 0 = 0; rw [ha, sub_self]
  obtain ⟨B, hB, hb, hc⟩ := h _ hq _ y ⟨X-A, hh, hz, rfl⟩
  have he : B = X-A := by
    ext i j
    change B.col j i = (X-A).col j i
    fin_cases j
    · exact congrFun (hb.trans hz.symm) i
    · exact congrFun hc i
  rw [he] at hB
  simpa only [sub_add_cancel, add_zero] using hr.ad hB hA

end

theorem simpleSplit {S T : Fin m → Mtwo} (hs : irTwo S) (ht : semTwo T)
    (hne : ¬ sameTwo T S) : splitTwo (fun i => (S i).mulVec) (fun i => (T i).mulVec) := by
  intro R hr x y hxy
  let K : Submodule ℂ Vtwo := ⟨⟨⟨{x | R x 0}, fun h1 h2 => by
    simpa only [Set.mem_ofPred_eq, add_zero] using hr.ad h1 h2⟩, hr.z⟩,
    fun c _ h => by simpa only [Set.mem_ofPred_eq, smul_zero] using hr.sc c h⟩
  have hK : invTwo S K := by
    intro i v hv
    have h : R v 0 := hv
    change R ((S i).mulVec v) 0
    simpa only [Matrix.mulVec_zero] using hr.ac i h
  rcases hs K hK with hk|hk
  case inr =>
    change x ∈ K
    rw [hk]
    exact Submodule.mem_top
  let D : Submodule ℂ Vtwo := ⟨⟨⟨{v | ∃ u, R u v}, by
    rintro _ _ ⟨u,hu⟩ ⟨v,hv⟩; exact ⟨_, hr.ad hu hv⟩⟩, ⟨0, hr.z⟩⟩,
    by rintro c _ ⟨u,hu⟩; exact ⟨_, hr.sc c hu⟩⟩
  have hD : invTwo T D := by
    rintro i v ⟨u,hu⟩
    exact ⟨_,hr.ac i hu⟩
  obtain ⟨C, hc, hC⟩ := ht D hD
  let P := fun (v u : Vtwo) => ∃ w, R u w ∧ v-w ∈ C
  have hex (v : Vtwo) : ∃ u, P v u := by
    obtain ⟨d, hd, c, hc', he⟩ := Submodule.mem_sup.mp
      (show v ∈ D ⊔ C by rw [hc.sup_eq_top]; exact Submodule.mem_top)
    obtain ⟨u,hu⟩ := (show ∃ u, R u d from hd)
    exact ⟨u,d,hu,by rw [← he, add_sub_cancel_left]; exact hc'⟩
  have uniq {v a b} (h1 : P v a) (h2 : P v b) : a = b := by
    obtain ⟨c,hac,hvc⟩ := h1
    obtain ⟨d,hbd,hvd⟩ := h2
    have hcd := hr.su hac hbd
    have hdc : c-d ∈ D := show ∃ z, R z (c-d) from ⟨_, hcd⟩
    have hz : c-d = 0 := Submodule.disjoint_def.mp hc.disjoint _ hdc
      (by simpa only [sub_sub_sub_cancel_left] using C.sub_mem hvd hvc)
    rw [hz] at hcd
    have hh : a-b ∈ K := hcd
    rw [hk] at hh
    exact sub_eq_zero.mp hh
  choose f hf using hex
  let F : Vtwo →ₗ[ℂ] Vtwo := {
    toFun := f
    map_add' := by
      intro a b
      obtain ⟨u, hu, hau⟩ := hf a
      obtain ⟨v, hv, hbv⟩ := hf b
      exact uniq (hf (a+b)) ⟨u+v, hr.ad hu hv, by
        rw [add_sub_add_comm, ← sub_neg_eq_add]; exact C.sub_mem hau (C.neg_mem hbv)⟩
    map_smul' := by
      intro c a
      obtain ⟨u,hu,hau⟩ := hf a
      exact uniq (hf (c • a)) ⟨c • u, hr.sc c hu, by
        rw [← smul_sub]; exact C.smul_mem c hau⟩ }
  have co (i : Fin m) (v : Vtwo) : F ((T i).mulVec v) = (S i).mulVec (F v) := by
    obtain ⟨w, hw, hcw⟩ := hf v
    exact uniq (hf _) ⟨_, hr.ac i hw, by rw [← Matrix.mulVec_sub]; exact hC i _ hcw⟩
  have hiv : invTwo S F.range := by
    rintro i _ ⟨w,rfl⟩
    exact ⟨_, co i w⟩
  have hfy : F y = x := uniq (hf y) ⟨y,hxy,by rw [sub_self]; exact C.zero_mem⟩
  rcases hs F.range hiv with h|h
  · have hx : x ∈ F.range := ⟨y, hfy⟩
    rw [h] at hx
    rw [show x = 0 from hx]
    exact hr.z
  · have hsur : Function.Surjective (LinearMap.toMatrix' F).mulVec := by
      intro v
      obtain ⟨u,hu⟩ := LinearMap.range_eq_top.mp h v
      exact ⟨u, (LinearMap.toMatrix'_mulVec F u).trans hu⟩
    have hu := Matrix.mulVec_surjective_iff_isUnit.mp hsur
    apply (hne ?_).elim
    refine ⟨hu.unit, fun i => Matrix.mulVec_injective ?_⟩
    change (LinearMap.toMatrix' F * T i).mulVec = (S i * LinearMap.toMatrix' F).mulVec
    funext v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec, co]

theorem simpleSame {S T : Fin m → Mtwo} (hs : irTwo S) (ht : semTwo T)
    (htr : ∀ l, wordsTwo S l = wordsTwo T l) : sameTwo S T := by
  by_contra hne
  have hsep := simpleSplit hs ht (fun h => hne h.rev)
  have hboth := hsep.cols.flip.cols.flip
  let R := fun X Y : Mtwo => ∀ l : List (Fin m),
    Matrix.trace ((l.map S).prod * X) = Matrix.trace ((l.map T).prod * Y)
  have hr : linkedTwo (fun i M => S i * M) (fun i M => T i * M) R := by
    refine ⟨fun _ => by simp, ?_, ?_, ?_, ?_⟩
    · intro x y u v h h' l
      rw [mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, h, h']
    · intro x y u v h h' l
      rw [mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, h, h']
    · intro c x y h l
      rw [mul_smul_comm, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul, h]
    · intro i x y h l
      simpa only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        Matrix.mul_assoc] using h (l ++ [i])
  have ho : R 1 1 := fun l => by rw [mul_one, mul_one]; exact htr l
  have hh := hboth R hr _ _ ho []
  norm_num [Matrix.trace_fin_two] at hh

theorem rankOneTwo {U : Submodule ℂ Vtwo} (h0 : U ≠ ⊥) (h1 : U ≠ ⊤) :
    finrank ℂ U = 1 := by
  have h := Submodule.finrank_lt h1
  have hn : finrank ℂ U ≠ 0 := fun h' => h0 (Submodule.finrank_eq_zero.mp h')
  have he : finrank ℂ Vtwo = 2 := by simp [Vtwo]
  omega

theorem easySemTwo {S : Fin m → Mtwo} (h : irTwo S) : semTwo S := by
  intro U hu
  rcases h U hu with rfl|rfl
  · exact ⟨⊤, isCompl_bot_top, fun _ _ _ => Submodule.mem_top⟩
  · exact ⟨⊥, isCompl_top_bot, fun i x hx => by
      rw [show x = 0 from hx, Matrix.mulVec_zero]; exact Submodule.zero_mem _⟩

theorem basisTwo {U V : Submodule ℂ Vtwo} (hc : IsCompl U V)
    (h0 : U ≠ ⊥) (h1 : U ≠ ⊤) :
    ∃ g : Gtwo, U = Submodule.span ℂ {g.val.col 0} ∧ V = Submodule.span ℂ {g.val.col 1} := by
  have hu := rankOneTwo h0 h1
  have hv : finrank ℂ V = 1 := by
    have he := Submodule.finrank_add_eq_of_isCompl hc
    have h2 : finrank ℂ Vtwo = 2 := by simp [Vtwo]
    omega
  have hv0 : V ≠ ⊥ := fun h => by
    have := Submodule.finrank_eq_zero.mpr h
    omega
  obtain ⟨a, ha, hna⟩ := U.ne_bot_iff.mp h0
  obtain ⟨b, hb, hnb⟩ := V.ne_bot_iff.mp hv0
  have hua := eq_span_singleton_of_mem_of_finrank_eq_one hu ha hna
  have hvb := eq_span_singleton_of_mem_of_finrank_eq_one hv hb hnb
  let M : Mtwo := Matrix.of fun i j => if j = 0 then a i else b i
  have hm : IsUnit M := by
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro v
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp
      (show v ∈ U ⊔ V by rw [hc.sup_eq_top]; exact Submodule.mem_top)
    rw [hua, Submodule.mem_span_singleton] at hx
    rw [hvb, Submodule.mem_span_singleton] at hy
    obtain ⟨c,rfl⟩ := hx
    obtain ⟨d,rfl⟩ := hy
    refine ⟨![c,d], ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, mul_comm]
  exact ⟨hm.unit, hua, hvb⟩

theorem zeroOffTwo (S : Fin m → Mtwo) (g : Gtwo) (j k : Fin 2) (hne : k ≠ j)
    (hs : invTwo S (Submodule.span ℂ {g.val.col j})) (i : Fin m) :
    (g.inv * S i * g.val) k j = 0 := by
  have hx := hs i (g.val.col j) (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
  change ((g.inv * S i).mulVec (g.val.col j)) k = 0
  rw [← Matrix.mulVec_mulVec, ← hc, Matrix.mulVec_smul, Pi.smul_apply]
  change c • ((g.inv * g.val) k j) = 0
  rw [g.inv_val, Matrix.one_apply_ne hne, smul_zero]

theorem triangularTwo {S : Fin m → Mtwo} (hn : ¬ irTwo S) :
    ∃ T, sameTwo T S ∧ (∀ i, T i 1 0 = 0) ∧ (semTwo S → ∀ i, T i 0 1 = 0) := by
  unfold irTwo at hn
  push Not at hn
  obtain ⟨U, hu, h0, h1⟩ := hn
  obtain ⟨V,hc,hv⟩ : ∃ V, IsCompl U V ∧ (semTwo S → invTwo S V) := by
    by_cases h : semTwo S
    · obtain ⟨V,hc,hv⟩ := h U hu
      exact ⟨V,hc,fun _ => hv⟩
    · obtain ⟨V,hc⟩ := U.exists_isCompl
      exact ⟨V,hc,fun hs => (h hs).elim⟩
  obtain ⟨g, hg, hg'⟩ := basisTwo hc h0 h1
  rw [hg] at hu
  rw [hg'] at hv
  refine ⟨fun i => g.inv * S i * g.val, ⟨g, fun i => ?_⟩,
    zeroOffTwo S g 0 1 (by decide) hu, fun h => zeroOffTwo S g 1 0 (by decide) (hv h)⟩
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, g.val_inv, Matrix.one_mul]

theorem lowerDiagTwo {S : Fin m → Mtwo} (hs : ∀ i, S i 1 0 = 0) (l : List (Fin m)) :
    (l.map S).prod 1 0 = 0 ∧ ∀ j, (l.map S).prod j j = (l.map fun i => S i j j).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    constructor
    · rw [Matrix.mul_apply, Fin.sum_univ_two, hs, ih.1, zero_mul, mul_zero, add_zero]
    · intro j
      fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hs, ih.1, ih.2]

theorem diagSemTwo (d : Fin m → Fin 2 → ℂ) : semTwo (fun i => Matrix.diagonal (d i)) := by
  intro U _
  by_cases h0 : U = ⊥
  · subst U
    exact ⟨⊤, isCompl_bot_top, fun _ _ _ => Submodule.mem_top⟩
  by_cases h1 : U = ⊤
  · subst U
    exact ⟨⊥, isCompl_top_bot, fun i x hx => by
      rw [show x = 0 from hx, Matrix.mulVec_zero]; exact Submodule.zero_mem _⟩
  let e := fun j : Fin 2 => (Pi.single j (1:ℂ) : Vtwo)
  obtain ⟨j,hj⟩ : ∃ j, e j ∉ U := by
    by_contra! h
    apply h1
    apply top_unique
    intro x _
    have he : x = x 0 • e 0 + x 1 • e 1 := by
      funext i
      fin_cases i <;> simp [e]
    rw [he]
    rw [← sub_neg_eq_add]
    exact U.sub_mem (U.smul_mem _ (h 0)) (U.neg_mem (U.smul_mem _ (h 1)))
  let V := Submodule.span ℂ {e j}
  have hv : e j ≠ 0 := fun h => hj (h.symm ▸ U.zero_mem)
  have hv1 : finrank ℂ V = 1 := finrank_span_singleton hv
  have hu1 := rankOneTwo h0 h1
  refine ⟨V, ?_, ?_⟩
  · apply (Submodule.isCompl_iff_disjoint U V (by
      rw [hu1, hv1]; simp [Vtwo])).mpr
    apply Submodule.disjoint_def.mpr
    intro z hz hz'
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz'
    by_cases h : c = 0
    · rw [h, zero_smul]
    · exact (hj ((U.smul_mem_iff h).mp hz)).elim
  · intro i z hz
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [Matrix.mulVec_smul]
    apply V.smul_mem
    apply Submodule.mem_span_singleton.mpr
    refine ⟨d i j, ?_⟩
    unfold e
    rw [Matrix.diagonal_mulVec_single]
    funext k
    simp [Pi.single_apply, mul_ite]

theorem semExistsTwo (S : Fin m → Mtwo) :
    ∃ T, (∀ l, wordsTwo S l = wordsTwo T l) ∧ semTwo T := by
  by_cases h : irTwo S
  · exact ⟨S,fun _ => rfl,easySemTwo h⟩
  obtain ⟨T,ht,hT,_⟩ := triangularTwo h
  let d := fun i => (T i).diag
  let U := fun i => Matrix.diagonal (d i)
  refine ⟨U, ?_, diagSemTwo d⟩
  intro l
  have hu (i : Fin m) : U i 1 0 = 0 := Matrix.diagonal_apply_ne _ (by decide)
  rw [← ht.words]
  unfold wordsTwo
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, (lowerDiagTwo hT l).2,
    (lowerDiagTwo hT l).2, (lowerDiagTwo hu l).2, (lowerDiagTwo hu l).2]
  simp only [U, d, Matrix.diagonal_apply_eq, Matrix.diag_apply]

theorem jointlyTwo (a b c d : Fin m → ℂ) (h : ∀ i, a i + b i = c i + d i)
    (h2 : ∀ i j, a i*a j+b i*b j = c i*c j+d i*d j) :
    (∀ i, a i = c i ∧ b i = d i) ∨ (∀ i, a i = d i ∧ b i = c i) := by
  let x := fun i => a i - b i
  let y := fun i => c i - d i
  have hd (i j : Fin m) : x i * x j = y i * y j := by
    have he : (a i + b i) * (a j + b j) = (c i + d i) * (c j + d j) := by rw [h, h]
    unfold x y
    linear_combination 2 * h2 i j - he
  have ht : (2:ℂ) ≠ 0 := by norm_num
  by_cases he : ∀ i, x i = y i
  · left
    intro i
    have he' : a i - b i = c i - d i := he i
    constructor <;> apply mul_left_cancel₀ ht
    · linear_combination h i + he'
    · linear_combination h i - he'
  push Not at he
  obtain ⟨k, hk⟩ := he
  have hn : x k - y k ≠ 0 := sub_ne_zero.mpr hk
  have hp : x k + y k = 0 := by
    apply (mul_eq_zero.mp (show (x k-y k)*(x k+y k) = 0 by linear_combination hd k k)).resolve_left hn
  right
  intro i
  have hi : a i - b i + (c i - d i) = 0 := by
    change x i + y i = 0
    apply mul_left_cancel₀ hn
    linear_combination 2 * hd k i - (x i - y i) * hp
  constructor <;> apply mul_left_cancel₀ ht
  · linear_combination h i + hi
  · linear_combination h i - hi

theorem diagSameTwo {S T : Fin m → Mtwo}
    (hs : ∀ i, S i 1 0 = 0) (hs' : ∀ i, S i 0 1 = 0)
    (ht : ∀ i, T i 1 0 = 0) (ht' : ∀ i, T i 0 1 = 0)
    (hw : ∀ l, wordsTwo S l = wordsTwo T l) : sameTwo S T := by
  have h1 (i) : S i 0 0 + S i 1 1 = T i 0 0 + T i 1 1 := by
    simpa [wordsTwo, Matrix.trace_fin_two] using hw [i]
  have h2 (i j) : S i 0 0 * S j 0 0 + S i 1 1 * S j 1 1 =
      T i 0 0 * T j 0 0 + T i 1 1 * T j 1 1 := by
    simpa [wordsTwo, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hs, ht]
      using hw [i,j]
  rcases jointlyTwo (fun i => S i 0 0) (fun i => S i 1 1) (fun i => T i 0 0)
      (fun i => T i 1 1) h1 h2 with he|he
  · refine ⟨1, fun i => ?_⟩
    change (1:Mtwo) * S i = T i * 1
    rw [one_mul, mul_one]
    ext j k
    fin_cases j <;> fin_cases k <;> simp [hs, hs', ht, ht', (he i).1, (he i).2]
  · let P : Mtwo := !![0,1;1,0]
    have hp : P*P=1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    refine ⟨⟨P,P,hp,hp⟩, fun i => ?_⟩
    change P * S i = T i * P
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two, hs, hs', ht, ht', (he i).1, (he i).2]

theorem semUniqueTwo {S T : Fin m → Mtwo} (hs : semTwo S) (ht : semTwo T)
    (hw : ∀ l, wordsTwo S l = wordsTwo T l) : sameTwo S T := by
  by_cases h : irTwo S
  · exact simpleSame h ht hw
  by_cases h' : irTwo T
  · exact (simpleSame h' hs (fun l => (hw l).symm)).rev
  obtain ⟨S', hS, hs1, hs2⟩ := triangularTwo h
  obtain ⟨T', hT, ht1, ht2⟩ := triangularTwo h'
  have hw' (l) : wordsTwo S' l = wordsTwo T' l :=
    (hS.words l).trans ((hw l).trans (hT.words l).symm)
  exact hS.rev.trans ((diagSameTwo hs1 (hs2 hs) ht1 (ht2 ht) hw').trans hT)

theorem ssfull (m : ℕ) :
  let I := Fin 2
  let tr := fun (B : Fin m → Matrix I I ℂ) (l : List (Fin m)) => (l.map B).prod.trace
  let ss := fun (B : Fin m → Matrix I I ℂ) (S : Fin m → Matrix I I ℂ) =>
    (∀ l, tr B l = tr S l) ∧
    (∀ U : Submodule ℂ (I → ℂ), (∀ i, ∀ x ∈ U, (S i).mulVec x ∈ U) →
      ∃ V : Submodule ℂ (I → ℂ), IsCompl U V ∧ ∀ i, ∀ x ∈ V, (S i).mulVec x ∈ V)
  ∀ B C, (∀ l, tr B l = tr C l) →
    (∃ S, ss B S) ∧ (∃ T, ss C T) ∧
    ∀ S T, ss B S → ss C T → ∃ g : Matrix.GeneralLinearGroup I ℂ,
      ∀ i, g.val * S i = T i * g.val := by
  intro I tr ss B C he
  refine ⟨semExistsTwo B, semExistsTwo C, ?_⟩
  intro S T hS hT
  exact semUniqueTwo hS.2 hT.2 fun l => (hS.1 l).symm.trans ((he l).trans (hT.1 l))

end Procesi

namespace Procesi
open Finset
open scoped Classical

theorem expandSupport {α : Type} [Fintype α] [DecidableEq α] {S T : Finset ℕ}
    (hst : S ⊆ T) (c : (n : ℕ) → (Fin n → α) → ℂ) (x : α → ℂ) :
    (∑ n ∈ S, ∑ w : Fin n → α, c n w * ∏ i, x (w i)) =
      ∑ n ∈ T, ∑ w : Fin n → α, (if n ∈ S then c n w else 0) * ∏ i, x (w i) := by
  rw [← sum_subset hst (f := fun n => ∑ w : Fin n → α,
    (if n ∈ S then c n w else 0) * ∏ i, x (w i)) (by intro n _ hn; simp [hn])]
  apply sum_congr rfl
  intro n hn
  simp only [ite_eq_left hn]

theorem appendVariable {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (c : (Fin n → α) → ℂ) (x : α → ℂ) (a : α) :
    (∑ w : Fin n → α, c w * ∏ i, x (w i)) * x a =
      ∑ w : Fin (n+1) → α, (if w 0 = a then c (fun i => w i.succ) else 0) *
        ∏ i, x (w i) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => α)), Fintype.sum_prod_type,
    sum_mul]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ,
    ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq']
  apply sum_congr rfl
  intro w _
  rw [mul_assoc, mul_comm _ (x a)]

theorem splitPower {α : Type} [Fintype α] [DecidableEq α] (f : MvPolynomial α ℂ) :
    ∃ (S : Finset ℕ) (c : (n : ℕ) → (Fin n → α) → ℂ),
      ∀ x : α → ℂ, MvPolynomial.eval x f = ∑ n ∈ S, ∑ w : Fin n → α,
        c n w * ∏ i, x (w i) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨{0}, fun _ _ => a, ?_⟩
    intro x
    rw [MvPolynomial.eval_C, sum_singleton, Fintype.sum_unique, Fintype.prod_empty, mul_one]
  | add f g hf hg =>
    obtain ⟨S, c, hc⟩ := hf
    obtain ⟨T, d, hd⟩ := hg
    refine ⟨S ∪ T, fun n w =>
      (if n ∈ S then c n w else 0) + (if n ∈ T then d n w else 0), ?_⟩
    intro x
    rw [map_add, hc x, hd x, expandSupport (subset_union_left (s₂ := T)) c x,
      expandSupport (subset_union_right (s₁ := S)) d x]
    simp only [add_mul, sum_add_distrib]
  | mul_X f a hf =>
    obtain ⟨S, c, hc⟩ := hf
    let d : (n : ℕ) → (Fin n → α) → ℂ := fun n =>
      Nat.casesOn (motive := fun k => (Fin k → α) → ℂ) n (fun _ => 0)
        (fun k w => if w 0 = a then c k (fun i => w i.succ) else 0)
    refine ⟨S.image Nat.succ, d, ?_⟩
    intro x
    rw [map_mul, MvPolynomial.eval_X, hc x, sum_mul, sum_image Nat.succ_injective.injOn]
    apply sum_congr rfl
    intro n _
    exact appendVariable (c n) x a

theorem splitEqual (S : Finset ℕ) (a b : ℕ → ℂ)
    (h : ∀ t : ℂ, ∑ n ∈ S, t^n * a n = ∑ n ∈ S, t^n * b n) :
    ∀ n ∈ S, a n = b n := by
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  let P := fun c : ℕ → ℂ => ∑ i ∈ S, Polynomial.X ^ i * Polynomial.C (c i)
  have he : P a = P b := by
    apply Polynomial.funext
    intro t
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    exact h t
  intro n hn
  have hcoeff (c : ℕ → ℂ) : (P c).coeff n = c n := by
    unfold P
    rw [Polynomial.finsetSum_coeff, sum_eq_single_of_mem n hn]
    · simp only [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_true, one_mul]
    · intro i _ hi
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ite_eq_right hi.symm, zero_mul]
  rw [← hcoeff a, he, hcoeff b]

end Procesi


namespace Procesi
open Finset
variable {I G : Type} [Fintype I] [DecidableEq I] [Group G]

private theorem splitColumn (A : Matrix I I ℂ) (j t : I) :
    A * Matrix.single j t 1 = ∑ k, A k j • Matrix.single k t (1 : ℂ) := by
  ext i u
  by_cases hu : u = t
  · subst u
    rw [Matrix.mul_single_apply_same]
    simp [Matrix.sum_apply, Matrix.single_apply]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hu]
    simp [Matrix.sum_apply, Ne.symm hu]

-- Each input-column to output-column block of Q commutes with the group.
private theorem transferColumn
    (ρ : G →* Matrix I I ℂ) (L : Matrix I I ℂ)
    (h : ∀ B : Matrix I I ℂ, (∀ g, B * ρ g = ρ g * B) → L * B = B * L)
    (Q : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hQ : ∀ g X, Q (ρ g * X) = ρ g * Q X) (t : I) :
    Q (L * Matrix.single t t 1) = L * Q (Matrix.single t t 1) := by
  ext i u
  let B : Matrix I I ℂ := Matrix.of fun r s => Q (Matrix.single s t 1) r u
  have hB (A : Matrix I I ℂ) (r s : I) :
      (B * A) r s = Q (A * Matrix.single s t 1) r u := by
    rw [splitColumn, map_sum, Matrix.mul_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hA (A : Matrix I I ℂ) (r s : I) :
      (A * B) r s = (A * Q (Matrix.single s t 1)) r u := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have hcomm (g : G) : B * ρ g = ρ g * B := by
    ext r s
    rw [hB, hA, hQ]
  rw [← hB, ← h B hcomm, hA]

private theorem transferAtOne
    (ρ : G →* Matrix I I ℂ) (L : Matrix I I ℂ)
    (h : ∀ B : Matrix I I ℂ, (∀ g, B * ρ g = ρ g * B) → L * B = B * L)
    (Q : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hQ : ∀ g X, Q (ρ g * X) = ρ g * Q X) :
    Q L = L * Q 1 := by
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun t _ => transferColumn ρ L h Q hQ t)
  rw [← map_sum, ← Finset.mul_sum, Matrix.sum_single_one, mul_one,
    ← Finset.mul_sum, ← map_sum, Matrix.sum_single_one] at hsum
  exact hsum

private theorem leftMulSpan (ρ : G →* Matrix I I ℂ) (g : G)
    (X : Matrix I I ℂ) (hX : X ∈ Submodule.span ℂ (Set.range ρ)) :
    ρ g * X ∈ Submodule.span ℂ (Set.range ρ) := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    exact Submodule.subset_span ⟨g * t, map_mul ρ g t⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

variable [Fintype G]

-- The unnormalized Reynolds sum avoids division until the final cancellation.
private noncomputable def sumProject (ρ : G →* Matrix I I ℂ)
    (P : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) :
    Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun X := ∑ g, ρ g⁻¹ * P (ρ g * X)
  map_add' X Y := by simp only [mul_add, map_add, Finset.sum_add_distrib]
  map_smul' c X := by simp only [mul_smul_comm, map_smul, RingHom.id_apply, Finset.smul_sum]

private theorem sumProject_equivariant (ρ : G →* Matrix I I ℂ)
    (P : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (s : G) (X : Matrix I I ℂ) :
    sumProject ρ P (ρ s * X) = ρ s * sumProject ρ P X := by
  change (∑ g, ρ g⁻¹ * P (ρ g * (ρ s * X))) = ρ s * ∑ g, ρ g⁻¹ * P (ρ g * X)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight s) _ _ ?_
  intro g
  change ρ g⁻¹ * P (ρ g * (ρ s * X)) = ρ s * (ρ (g*s)⁻¹ * P (ρ (g*s) * X))
  rw [← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, mul_inv_rev, mul_inv_cancel_left]

private theorem sumProject_one (ρ : G →* Matrix I I ℂ)
    (P : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (hP : ∀ g, P (ρ g) = ρ g) :
    sumProject ρ P 1 = (Fintype.card G : ℂ) • (1 : Matrix I I ℂ) := by
  change (∑ g, ρ g⁻¹ * P (ρ g * 1)) = _
  simp only [mul_one, hP, ← map_mul, inv_mul_cancel, map_one, Finset.sum_const,
    Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- The bicommutant of the image of a finite group is its complex linear span. -/
theorem finiteBicommutant (ρ : G →* Matrix I I ℂ) (L : Matrix I I ℂ)
    (h : ∀ B : Matrix I I ℂ, (∀ g, B * ρ g = ρ g * B) → L * B = B * L) :
    L ∈ Submodule.span ℂ (Set.range ρ) := by
  let S := Submodule.span ℂ (Set.range ρ)
  obtain ⟨p, hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let P := S.subtype.comp p
  have hP (g : G) : P (ρ g) = ρ g := by
    let x : S := ⟨ρ g, Submodule.subset_span (Set.mem_range_self g)⟩
    exact congrArg S.subtype (LinearMap.congr_fun hp x)
  have hm : sumProject ρ P L ∈ S := by
    change (∑ g, ρ g⁻¹ * P (ρ g * L)) ∈ S
    exact S.sum_mem (fun g _ => leftMulSpan ρ g⁻¹ _ (p (ρ g * L)).property)
  rw [transferAtOne ρ L h _ (sumProject_equivariant ρ P), sumProject_one ρ P hP,
    mul_smul_comm, mul_one] at hm
  exact (S.smul_mem_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card G : ℂ) ≠ 0)).mp hm

end Procesi

namespace Procesi
open Finset
open scoped Classical

theorem traceFour {R : Type} [CommRing R]
    (A B C D : Matrix (Fin 2) (Fin 2) R) :
    2 * (A * (B * (C * D))).trace =
      A.trace * (B * (C * D)).trace + B.trace * (A * (C * D)).trace +
      C.trace * (A * (B * D)).trace +
      ((B * C).trace - B.trace * C.trace) * (A * D).trace -
      (A * C).trace * (B * D).trace +
      ((A * B).trace - A.trace * B.trace) * (C * D).trace +
      ((A * (B * C)).trace - C.trace * (A * B).trace -
        A.trace * (B * C).trace + A.trace * B.trace * C.trace) * D.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem reduceTrace {R : Type} [CommRing R] [Algebra ℂ R] {m : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) R) (l : List (Fin m)) :
    (l.map A).prod.trace ∈ Algebra.adjoin ℂ
      {t : R | ∃ w : List (Fin m), w.length ≤ 3 ∧ t = (w.map A).prod.trace} := by
  let S := Algebra.adjoin ℂ {t : R | ∃ w : List (Fin m), w.length ≤ 3 ∧ t = (w.map A).prod.trace}
  have short (w : List (Fin m)) (hw : w.length ≤ 3) : (w.map A).prod.trace ∈ S :=
    Algebra.subset_adjoin ⟨w, hw, rfl⟩
  have h1 (i : Fin m) : (A i).trace ∈ S := by simpa using short [i] (by simp)
  have h2 (i j : Fin m) : (A i * A j).trace ∈ S := by simpa using short [i,j] (by simp)
  have h3 (i j k : Fin m) : (A i * (A j * A k)).trace ∈ S := by
    simpa using short [i,j,k] (by simp)
  change (l.map A).prod.trace ∈ S
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases hle : l.length ≤ 3
    · exact short l hle
    match l with
    | [] | [_] | [_,_] => simp at hle
    | i :: j :: k :: t =>
      simp only [List.length_cons] at hlen
      have ht := ih _ (show t.length < n by omega) t rfl
      have ht1 (v : Fin m) : (A v * (t.map A).prod).trace ∈ S := by
        simpa using ih _ (show (v :: t).length < n by simp; omega) (v :: t) rfl
      have ht2 (u v : Fin m) : (A u * (A v * (t.map A).prod)).trace ∈ S := by
        simpa using ih _ (show (u :: v :: t).length < n by simp; omega) (u :: v :: t) rfl
      have hdouble : 2 * (A i * (A j * (A k * (t.map A).prod))).trace ∈ S := by
        rw [traceFour]
        exact S.add_mem (S.add_mem (S.sub_mem (S.add_mem (S.add_mem (S.add_mem
          (S.mul_mem (h1 i) (ht2 j k)) (S.mul_mem (h1 j) (ht2 i k)))
          (S.mul_mem (h1 k) (ht2 i j)))
          (S.mul_mem (S.sub_mem (h2 j k) (S.mul_mem (h1 j) (h1 k))) (ht1 i)))
          (S.mul_mem (h2 i k) (ht1 j)))
          (S.mul_mem (S.sub_mem (h2 i j) (S.mul_mem (h1 i) (h1 j))) (ht1 k)))
          (S.mul_mem (S.add_mem (S.sub_mem (S.sub_mem (h3 i j k) (S.mul_mem (h1 k) (h2 i j)))
            (S.mul_mem (h1 i) (h2 j k))) (S.mul_mem (S.mul_mem (h1 i) (h1 j)) (h1 k))) ht)
      rw [two_mul, ← two_smul ℂ] at hdouble
      have hh := S.smul_mem hdouble ((2:ℂ)⁻¹)
      rw [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] at hh
      exact hh

def contract {R : Type} [CommRing R] {n : ℕ}
    (B : Fin n → Matrix (Fin 2) (Fin 2) R) (σ : Equiv.Perm (Fin n)) : R :=
  ∑ u : Fin n → Fin 2, ∏ i, B i (u i) (u (σ i))

theorem contractSplit {R : Type} [CommRing R] {n : ℕ}
    (B : Fin (n+1) → Matrix (Fin 2) (Fin 2) R) (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    contract B (Equiv.Perm.decomposeFin.symm (p, σ)) =
      ∑ v : Fin n → Fin 2, ∑ x : Fin 2,
        B 0 x (Fin.cons (α := fun _ => Fin 2) x v p) *
          ∏ i, B i.succ (v i)
            (Fin.cons (α := fun _ => Fin 2) x v (Equiv.swap 0 p (σ i).succ)) := by
  unfold contract
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)),
    Fintype.sum_prod_type, sum_comm]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, Fin.cons_zero, Fin.cons_succ]

theorem contractFixed {R : Type} [CommRing R] {n : ℕ}
    (B : Fin (n+1) → Matrix (Fin 2) (Fin 2) R) (σ : Equiv.Perm (Fin n)) :
    contract B (Equiv.Perm.decomposeFin.symm (0, σ)) =
      (B 0).trace * contract (fun i => B i.succ) σ := by
  rw [contractSplit]
  simp only [Fin.cons_zero, Equiv.swap_self, Equiv.refl_apply, Fin.cons_succ,
    ← sum_mul, ← mul_sum, Matrix.trace, Matrix.diag_apply, contract]

theorem contractJoin {R : Type} [CommRing R] {n : ℕ}
    (B : Fin (n+1) → Matrix (Fin 2) (Fin 2) R) (σ : Equiv.Perm (Fin n)) (t : Fin n) :
    contract B (Equiv.Perm.decomposeFin.symm ((σ t).succ, σ)) =
      contract (fun i => if i = t then B i.succ * B 0 else B i.succ) σ := by
  rw [contractSplit]
  unfold contract
  apply sum_congr rfl
  intro v _
  have peel (x : Fin 2) :
      (∏ i, B i.succ (v i)
        (Fin.cons (α := fun _ => Fin 2) x v (Equiv.swap 0 (σ t).succ (σ i).succ))) =
      B t.succ (v t) x * (∏ i ∈ univ.erase t, B i.succ (v i) (v (σ i))) := by
    rw [← mul_prod_erase _ _ (mem_univ t), Equiv.swap_apply_right, Fin.cons_zero]
    congr 1
    apply prod_congr rfl
    intro i hi
    have hne : (σ i).succ ≠ (σ t).succ :=
      fun e => (mem_erase.mp hi).1 (σ.injective (Fin.succ_injective _ e))
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne, Fin.cons_succ]
  rw [← mul_prod_erase _ _ (mem_univ t)]
  have tail :
      (∏ i ∈ univ.erase t, (if i = t then B i.succ * B 0 else B i.succ) (v i) (v (σ i))) =
      ∏ i ∈ univ.erase t, B i.succ (v i) (v (σ i)) := by
    apply prod_congr rfl
    intro i hi
    rw [ite_eq_right (mem_erase.mp hi).1]
  rw [tail]
  simp only [ite_true]
  rw [Matrix.mul_apply, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [peel, Fin.cons_succ]
  ring

theorem contractMem {R : Type} [CommRing R] [Algebra ℂ R] {m n : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) R)
    (B : Fin n → Matrix (Fin 2) (Fin 2) R) (σ : Equiv.Perm (Fin n))
    (hb : ∀ i, ∃ l : List (Fin m), B i = (l.map A).prod) :
    contract B σ ∈ Algebra.adjoin ℂ
      {t : R | ∃ w : List (Fin m), w.length ≤ 3 ∧ t = (w.map A).prod.trace} := by
  induction n with
  | zero =>
    rw [contract, Fintype.sum_unique, Fintype.prod_empty]
    exact one_mem _
  | succ n ih =>
    obtain ⟨⟨p, τ⟩, hσ⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
    rw [← hσ]
    cases p using Fin.cases with
    | zero =>
      rw [contractFixed]
      apply mul_mem
      · obtain ⟨l, hl⟩ := hb 0
        rw [hl]
        exact reduceTrace A l
      · exact ih _ τ (fun i => hb i.succ)
    | succ j =>
      let t := τ.symm j
      have ht : τ t = j := τ.apply_symm_apply j
      rw [← ht, contractJoin]
      apply ih
      intro i
      split
      · obtain ⟨l, hl⟩ := hb i.succ
        obtain ⟨r, hr⟩ := hb 0
        exact ⟨l ++ r, by rw [List.map_append, List.prod_append, hl, hr]⟩
      · exact hb i.succ

theorem cycleTrace {R : Type} [CommRing R] [Algebra ℂ R] {m n : ℕ}
    (A : Fin m → Matrix (Fin 2) (Fin 2) R) (b : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) :
    (∑ u : Fin n → Fin 2, ∏ i, A (b i) (u i) (u (σ i))) ∈ Algebra.adjoin ℂ
      {t : R | ∃ w : List (Fin m), w.length ≤ 3 ∧ t = (w.map A).prod.trace} := by
  exact contractMem A (fun i => A (b i)) σ (fun i => ⟨[b i], by simp⟩)

end Procesi


namespace Procesi
open Finset
open scoped Classical
noncomputable section
variable {α β : Type} {n m : ℕ}


def expo (x : Fin n → α) : α →₀ ℕ := ∑ i, Finsupp.single (x i) 1

theorem expo_same (x y : Fin n → α) (h : expo x = expo y) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, y (σ i) = x i := by
  have cnt (f : Fin n → α) (a : α) :
      expo f a = Fintype.card {i // f i = a} := by
    rw [Fintype.card_subtype]
    simp only [expo, Finsupp.finsetSum_apply, Finsupp.single_apply, sum_boole, Nat.cast_id]
  let e (a : α) : {i // x i = a} ≃ {i // y i = a} :=
    Fintype.equivOfCardEq (by rw [← cnt, ← cnt, h])
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

open MvPolynomial in
theorem transferTensor [Fintype β] (x : β → Fin n → α) (c : β → ℂ)
    (hz : ∀ v : α → ℂ, (∑ b, c b * ∏ i, v (x b i)) = 0)
    (w : β → ℂ) (hw : ∀ a b, ∀ σ : Equiv.Perm (Fin n),
      (∀ i, x b (σ i) = x a i) → w a = w b) : ∑ b, c b * w b = 0 := by
  let e := fun b => expo (x b)
  have h : ∑ b, monomial (e b) (c b) = (0 : MvPolynomial α ℂ) := by
    apply MvPolynomial.funext
    intro v
    rw [map_sum, map_zero, ← hz v]
    refine sum_congr rfl fun b _ => ?_
    have hm : monomial (e b) (c b) = C (c b) * ∏ i, X (x b i) := by
      change _ = monomial 0 (c b) * ∏ i, monomial (Finsupp.single (x b i) 1) 1
      rw [← monomial_sum_one, monomial_mul_monomial, zero_add, mul_one]
      rfl
    rw [hm, map_mul, eval_C, map_prod]
    simp only [eval_X]
  have he (d : α →₀ ℕ) : (∑ b with e b = d, c b) = 0 := by
    have hc := congrArg (fun q : MvPolynomial α ℂ => q.coeff d) h
    simpa [coeff_sum, coeff_monomial, sum_filter] using hc
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image e) (g := e)
    (fun b hb => mem_image_of_mem e hb)]
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨a, _, rfl⟩ := mem_image.mp hd
  rw [← zero_mul (w a), ← he (e a), sum_mul]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨σ, hs⟩ := expo_same (x b) (x a) (mem_filter.mp hb).2
  rw [hw b a σ hs]



abbrev Ix := Fin 2
abbrev MX := Matrix Ix Ix ℂ
abbrev Idx (n : ℕ) := Fin n → Ix
abbrev TC (n : ℕ) := Matrix (Idx n) (Idx n) ℂ

def pos (n : ℕ) : Equiv.Perm (Fin n) →* TC n where
  toFun σ := Matrix.of fun i j => if i ∘ σ = j then 1 else 0
  map_one' := by
    ext i j
    simp [Matrix.one_apply]
  map_mul' σ τ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, one_mul,
      sum_ite_eq, mem_univ, ite_true]
    rfl

theorem shiftPair (B : TC n) (h : ∀ σ, B * pos n σ = pos n σ * B)
    (σ : Equiv.Perm (Fin n)) (i j : Idx n) :
    B (i ∘ σ) (j ∘ σ) = B i j := by
  have e := congrArg (fun M : TC n => M i (j ∘ σ)) (h σ).symm
  have hs (k : Idx n) : k ∘ σ = j ∘ σ ↔ k = j := by
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    funext a
    obtain ⟨b, rfl⟩ := σ.surjective a
    exact congrFun e b
  simpa only [Matrix.mul_apply, pos, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
    hs, ite_mul, mul_ite, zero_mul, mul_zero, mul_one, one_mul, sum_ite_eq, sum_ite_eq',
    mem_univ, ite_true] using e

def kr (B : Fin n → MX) : TC n :=
  Matrix.of fun i j => ∏ a, B a (i a) (j a)

theorem kr_mul (B C : Fin n → MX) :
    kr (fun i => B i * C i) = kr B * kr C := by
  ext i j
  simp only [kr, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]



open MvPolynomial in
theorem extendGL (f : MX → ℂ) (p : MvPolynomial (Ix × Ix) ℂ)
    (hp : ∀ A : MX, eval (fun z => A z.1 z.2) p = f A)
    (h : ∀ g : Matrix.GeneralLinearGroup Ix ℂ, f g.val = 0) (B : MX) : f B = 0 := by
  let D : MvPolynomial (Ix × Ix) ℂ := X (0,0) * X (1,1) - X (0,1) * X (1,0)
  have detE (A : MX) : eval (fun z => A z.1 z.2) D = A.det := by
    simp [D, Matrix.det_fin_two]
  have hn : D ≠ 0 := by
    intro he
    have hf := detE 1
    simp [he] at hf
  have he : p * D = 0 := by
    apply MvPolynomial.funext
    intro v
    let A : MX := Matrix.of fun i j => v (i,j)
    have hv : v = fun z => A z.1 z.2 := by funext z; rfl
    rw [hv, map_mul, hp A, detE A, map_zero]
    by_cases e : A.det = 0
    · exact mul_eq_zero_of_right _ e
    have e' : f A = 0 := h (Matrix.GeneralLinearGroup.mkOfDetNeZero A e)
    rw [e', zero_mul]
  rw [← hp, (mul_eq_zero.mp he).resolve_right hn, map_zero]



theorem commEntry (L M : TC n) (i j : Idx n) :
    (∑ t : Idx n × Idx n, ((if t.2 = j then L i t.1 else 0) -
      (if t.1 = i then L t.2 j else 0)) * M t.1 t.2) =
    (L*M) i j - (M*L) i j := by
  rw [Fintype.sum_prod_type]
  simp only [sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true,
    Matrix.mul_apply]
  congr 1
  rw [sum_comm]
  simp [mul_comm]

theorem spanPerm (L : TC n) (h : ∀ g : Matrix.GeneralLinearGroup Ix ℂ,
    L * kr (fun _ => g.val) = kr (fun _ => g.val) * L) :
    L ∈ Submodule.span ℂ (Set.range (pos n)) := by
  apply finiteBicommutant
  intro B hb
  ext i j
  apply sub_eq_zero.mp
  rw [← commEntry]
  let c := fun t : Idx n × Idx n =>
    (if t.2 = j then L i t.1 else 0) - (if t.1 = i then L t.2 j else 0)
  let x := fun (t : Idx n × Idx n) (a : Fin n) => (t.1 a, t.2 a)
  change ∑ t, c t * B t.1 t.2 = 0
  refine transferTensor x c ?_ (fun t => B t.1 t.2) ?_
  · intro v
    let f := fun A : MX => ∑ t, c t * ∏ a, A (t.1 a) (t.2 a)
    let P : MvPolynomial (Ix × Ix) ℂ :=
      ∑ t, MvPolynomial.C (c t) * ∏ a, MvPolynomial.X (x t a)
    have hp (A : MX) : MvPolynomial.eval (fun z => A z.1 z.2) P = f A := by
      simp only [P, f, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, x]
    have hz (g : Matrix.GeneralLinearGroup Ix ℂ) : f g.val = 0 := by
      change (∑ t, c t * kr (fun _ : Fin n => g.val) t.1 t.2) = 0
      unfold c
      rw [commEntry, h g, sub_self]
    exact extendGL f P hp hz (Matrix.of fun k l => v (k,l))
  · intro a b σ e
    have e₁ : a.1 = b.1 ∘ σ := funext fun k => (congrArg Prod.fst (e k)).symm
    have e₂ : a.2 = b.2 ∘ σ := funext fun k => (congrArg Prod.snd (e k)).symm
    rw [e₁, e₂]
    exact shiftPair B hb σ b.1 b.2



abbrev Color (m n : ℕ) := Fin n → Fin m
abbrev Letter (m : ℕ) := Fin m × Ix × Ix
abbrev Trip (m n : ℕ) := Color m n × Idx n × Idx n
abbrev Tuple (m : ℕ) := Fin m → MX
abbrev Coefs (m n : ℕ) := Color m n → TC n

def pack (m n : ℕ) : Trip m n ≃ (Fin n → Letter m) where
  toFun z := fun a => (z.1 a, z.2.2 a, z.2.1 a)
  invFun w := (fun a => (w a).1, fun a => (w a).2.2, fun a => (w a).2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def entries (A : Tuple m) (x : Letter m) := A x.1 x.2.1 x.2.2

def wp (c : (Fin n → Letter m) → ℂ) (A : Tuple m) : ℂ :=
  ∑ w, c w * ∏ i, entries A (w i)

def pair (D : Coefs m n) (A : Tuple m) : ℂ :=
  ∑ b, (D b * kr (A ∘ b)).trace

def flat (D : Coefs m n) (t : Trip m n) : ℂ := D t.1 t.2.1 t.2.2

theorem pair_exp (D : Coefs m n) (A : Tuple m) :
    pair D A = ∑ t, flat D t * ∏ i, entries A (pack m n t i) := by
  simp only [pair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kr,
    Matrix.of_apply, flat, entries, pack, Equiv.coe_fn_mk, Fintype.sum_prod_type,
    Function.comp_apply]

def symCoef (c : (Fin n → Letter m) → ℂ) (w : Fin n → Letter m) : ℂ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), c (w ∘ σ)

theorem sym_wp (c : (Fin n → Letter m) → ℂ) (A : Tuple m) :
    wp (symCoef c) A = wp c A := by
  have hs (σ : Equiv.Perm (Fin n)) :
      (∑ w : Fin n → Letter m, c (w ∘ σ) * ∏ i, entries A (w i)) = wp c A := by
    let E : (Fin n → Letter m) ≃ (Fin n → Letter m) :=
      ⟨fun w => w ∘ σ, fun w => w ∘ σ.symm, by intro w; ext <;> simp,
        by intro w; ext <;> simp⟩
    unfold wp
    rw [← Equiv.sum_comp E (fun w => c w * ∏ i, entries A (w i))]
    refine sum_congr rfl fun w _ => ?_
    exact congrArg (c (w ∘ σ) * ·) (Equiv.prod_comp σ (fun i => entries A (w i))).symm
  unfold wp symCoef
  simp_rw [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, sum_comm]
  simp_rw [hs]
  rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀]
  · rfl
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

def isSym (D : Coefs m n) : Prop :=
  ∀ (b : Color m n) (i j : Idx n) (σ : Equiv.Perm (Fin n)),
    D (b ∘ σ) (i ∘ σ) (j ∘ σ) = D b i j

theorem getSym (c : (Fin n → Letter m) → ℂ) :
    ∃ D : Coefs m n, isSym D ∧ ∀ A, pair D A = wp c A := by
  let D : Coefs m n := fun b => Matrix.of fun i j => symCoef c (pack m n (b,i,j))
  refine ⟨D, ?_, ?_⟩
  · intro b i j σ
    simp only [D, Matrix.of_apply, symCoef]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft σ)
      (fun τ => c (pack m n (b,i,j) ∘ τ))
  · intro A
    rw [pair_exp, ← sym_wp c]
    exact Equiv.sum_comp (pack m n) (fun w => symCoef c w * ∏ i, entries A (w i))



theorem symZero (D : Coefs m n) (h : isSym D)
    (hd : ∀ A, pair D A = 0) : D = 0 := by
  have hs (a b : Trip m n) (σ : Equiv.Perm (Fin n))
      (he : ∀ i, pack m n b (σ i) = pack m n a i) : flat D a = flat D b := by
    have e : a = (b.1 ∘ σ, b.2.1 ∘ σ, b.2.2 ∘ σ) := by
      apply (pack m n).injective
      exact funext fun i => (he i).symm
    rw [e]
    exact h b.1 b.2.1 b.2.2 σ
  have hz (v : Letter m → ℂ) : ∑ b, flat D b * ∏ i, v (pack m n b i) = 0 := by
    let A : Tuple m := fun a => Matrix.of fun i j => v (a,i,j)
    have hev : v = entries A := by funext z; rfl
    rw [hev, ← pair_exp, hd]
  have hc (u : Trip m n) : flat D u = 0 := by
    let S := univ.filter (fun a => flat D a = flat D u)
    have H := transferTensor (pack m n) (flat D) hz
      (fun a => if flat D a = flat D u then 1 else 0) (by
        intro a b σ he
        rw [hs a b σ he])
    have hf : ∑ t ∈ S, flat D t = 0 := by
      simpa only [S, sum_filter, mul_ite, mul_one, mul_zero] using H
    have hp : 0 < S.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    rw [sum_congr (s₂ := S) (g := fun _ => flat D u) rfl
      (fun _ ht => (mem_filter.mp ht).2), sum_const, nsmul_eq_mul] at hf
    exact (mul_eq_zero.mp hf).resolve_left (Nat.cast_ne_zero.mpr hp.ne')
  funext b
  ext i j
  exact hc (b,i,j)

theorem kr_one : kr (n := n) (fun _ => 1) = 1 := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [kr]
  rw [Matrix.one_apply_ne e]
  obtain ⟨a, h⟩ := Function.ne_iff.mp e
  exact prod_eq_zero (mem_univ a) (Matrix.one_apply_ne h)

theorem symMul (A B : Coefs m n) (ha : isSym A) (hb : isSym B) :
    isSym (fun b => A b * B b) := by
  intro b i j σ
  simp only [Matrix.mul_apply]
  let E : Idx n ≃ Idx n :=
    ⟨fun w => w ∘ σ, fun w => w ∘ σ.symm,
      by intro w; funext a; simp, by intro w; funext a; simp⟩
  rw [← Equiv.sum_comp E (fun k => A (b ∘ σ) (i ∘ σ) k * B (b ∘ σ) k (j ∘ σ))]
  refine sum_congr rfl fun k _ => ?_
  exact congrArg₂ (· * ·) (ha b i k σ) (hb b k j σ)

theorem symKr (A : MX) : isSym (m := m) (n := n) (fun _ => kr (fun _ => A)) := by
  intro b i j σ
  exact Equiv.prod_comp σ (fun a => A (i a) (j a))



abbrev GL2 := Matrix.GeneralLinearGroup Ix ℂ

def conjT (g : GL2) (A : Tuple m) : Tuple m :=
  fun b => g.val * A b * (g⁻¹).val

theorem reduceSym (D : Coefs m n) (h : isSym D)
    (hi : ∀ A g, pair D (conjT g A) = pair D A) (b : Color m n) :
    D b ∈ Submodule.span ℂ (Set.range (pos n)) := by
  apply spanPerm
  intro g
  let G : TC n := kr (fun _ => g.val)
  let H : TC n := kr (fun _ => (g⁻¹).val)
  have gh : G * H = 1 := by
    unfold G H
    rw [← kr_mul]
    simp only [Units.mul_inv, kr_one]
  let D' : Coefs m n := fun a => H * D a * G
  have s' : isSym D' := symMul (fun a => H * D a) (fun _ => G)
    (symMul (fun _ => H) D (symKr _) h) (symKr _)
  have e' (A : Tuple m) : pair D' A = pair D A := by
    rw [← hi A g]
    unfold pair
    refine sum_congr rfl fun a _ => ?_
    have ht : kr (conjT g A ∘ a) = G * kr (A ∘ a) * H := by
      unfold G H
      rw [← kr_mul, ← kr_mul]
      rfl
    rw [ht]
    dsimp only [D']
    rw [Matrix.mul_assoc H, Matrix.mul_assoc H, Matrix.trace_mul_comm H]
    simp only [Matrix.mul_assoc]
  have e : D' - D = 0 := by
    apply symZero
    · intro a i j σ
      simp only [Pi.sub_apply, Matrix.sub_apply, s' a i j σ, h a i j σ]
    · intro A
      rw [pair_exp]
      simp only [flat, Pi.sub_apply, Matrix.sub_apply, sub_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr (by simpa only [pair_exp, flat] using e' A)
  have e₁ : H * D b * G = D b := congrFun (sub_eq_zero.mp e) b
  change D b * G = G * D b
  have e₂ := congrArg (G * ·) e₁
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, gh, Matrix.one_mul] at e₂



abbrev RP (m : ℕ) := MvPolynomial (Letter m) ℂ

def genM (m : ℕ) : Fin m → Matrix Ix Ix (RP m) :=
  fun i => Matrix.of fun j k => MvPolynomial.X (i,j,k)

def shortAlg (m : ℕ) : Subalgebra ℂ (RP m) :=
  Algebra.adjoin ℂ {t : RP m | ∃ w : List (Fin m), w.length ≤ 3 ∧
    t = (w.map (genM m)).prod.trace}

def realized (F : Tuple m → ℂ) : Prop :=
  ∃ p ∈ shortAlg m, ∀ A, MvPolynomial.eval (entries A) p = F A

theorem realSum {T : Type} (s : Finset T) (F : T → Tuple m → ℂ)
    (h : ∀ t ∈ s, realized (F t)) : realized (fun A => ∑ t ∈ s, F t A) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | @insert t s ht ih =>
    obtain ⟨p, hp, ep⟩ := h t (mem_insert_self t s)
    obtain ⟨q, hq, eq⟩ := ih (fun a ha => h a (mem_insert_of_mem ha))
    exact ⟨p+q, add_mem hp hq, fun A => by simp only [map_add, ep, eq, sum_insert ht]⟩

theorem realPos (b : Color m n) (σ : Equiv.Perm (Fin n)) :
    realized (fun A => (pos n σ * kr (A ∘ b)).trace) := by
  refine ⟨_, cycleTrace (genM m) b σ.symm, ?_⟩
  intro A
  simp only [map_sum, map_prod, genM, Matrix.of_apply, MvPolynomial.eval_X, entries,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pos, MonoidHom.coe_mk, OneHom.coe_mk,
    ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, ite_true, kr, Function.comp_apply]
  let E : Idx n ≃ Idx n :=
    ⟨fun w => w ∘ σ, fun w => w ∘ σ.symm,
      by intro w; funext a; simp, by intro w; funext a; simp⟩
  rw [← Equiv.sum_comp E (fun i => ∏ a, A (b a) (i a) (i (σ.symm a)))]
  refine sum_congr rfl fun i _ => ?_
  simp [E]

theorem realSpan (b : Color m n) (L : TC n)
    (h : L ∈ Submodule.span ℂ (Set.range (pos n))) :
    realized (fun A => (L * kr (A ∘ b)).trace) := by
  induction h using Submodule.span_induction with
  | mem L h =>
    obtain ⟨σ, rfl⟩ := h
    exact realPos b σ
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add X Y _ _ hx hy =>
    obtain ⟨p, hp, ep⟩ := hx
    obtain ⟨q, hq, eq⟩ := hy
    exact ⟨p+q, add_mem hp hq, fun A => by simp only [map_add, ep, eq, add_mul, Matrix.trace_add]⟩
  | smul a X _ hx =>
    obtain ⟨p, hp, ep⟩ := hx
    refine ⟨MvPolynomial.C a * p, mul_mem ((shortAlg m).algebraMap_mem a) hp, ?_⟩
    intro A
    simp only [map_mul, MvPolynomial.eval_C, ep, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem realInv (c : (Fin n → Letter m) → ℂ)
    (hi : ∀ A g, wp c (conjT g A) = wp c A) : realized (wp c) := by
  obtain ⟨D,h,e⟩ := getSym c
  have h' (A : Tuple m) (g : GL2) : pair D (conjT g A) = pair D A := by rw [e, e, hi]
  rw [← funext e]
  exact realSum univ (fun b A => (D b * kr (A ∘ b)).trace)
    (fun b _ => realSpan b (D b) (reduceSym D h h' b))



theorem wp_smul (t : ℂ) (c : (Fin n → Letter m) → ℂ) (B : Tuple m) :
    wp c (t • B) = t^n * wp c B := by
  unfold wp
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [entries, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  exact mul_left_comm _ _ _

theorem genbyTrace (f : RP m) (hi : ∀ A g, MvPolynomial.eval (entries (conjT g A)) f =
    MvPolynomial.eval (entries A) f) : f ∈ shortAlg m := by
  obtain ⟨S,c,hc⟩ := splitPower f
  have hd (A : Tuple m) (g : GL2) : ∀ n ∈ S, wp (c n) (conjT g A) = wp (c n) A := by
    apply splitEqual
    intro t
    have e : conjT g (t • A) = t • conjT g A := by
      funext i
      simp only [conjT, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
    have ht := hi (t • A) g
    rw [e, hc, hc] at ht
    simp_rw [← wp_smul]
    exact ht
  have h (n : ℕ) (hn : n ∈ S) : realized (wp (c n)) :=
    realInv _ (fun A g => hd A g n hn)
  obtain ⟨q, hq, eq⟩ := realSum S (fun n => wp (c n)) h
  have e : f = q := by
    apply MvPolynomial.funext
    intro v
    let A : Tuple m := fun a => Matrix.of fun i j => v (a,i,j)
    have hev : v = entries A := by funext z; rfl
    rw [hev, eq, hc]
    rfl
  exact e.symm ▸ hq

theorem evalTrace (A : Tuple m) (l : List (Fin m)) :
    MvPolynomial.eval (entries A) (l.map (genM m)).prod.trace = (l.map A).prod.trace := by
  let φ := MvPolynomial.eval (entries A)
  have h : φ.mapMatrix (l.map (genM m)).prod = (l.map A).prod := by
    rw [map_list_prod, List.map_map]
    have h₁ : φ.mapMatrix ∘ genM m = A := by
      funext i
      ext a b
      simp [φ, genM, RingHom.mapMatrix_apply, entries]
    rw [h₁]
  rw [← h]
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, RingHom.mapMatrix_apply, Matrix.map_apply, φ]

theorem extendWords (A B : Tuple m)
    (h : ∀ l : List (Fin m), l.length ≤ 3 → (l.map A).prod.trace = (l.map B).prod.trace)
    (l : List (Fin m)) : (l.map A).prod.trace = (l.map B).prod.trace := by
  have hp (p : RP m) (e : p ∈ shortAlg m) :
      MvPolynomial.eval (entries A) p = MvPolynomial.eval (entries B) p := by
    unfold shortAlg at e
    induction e using Algebra.adjoin_induction with
    | mem x e =>
      obtain ⟨w, hw, rfl⟩ := e
      rw [evalTrace, evalTrace, h w hw]
    | algebraMap r =>
      change MvPolynomial.eval _ (MvPolynomial.C r) = MvPolynomial.eval _ (MvPolynomial.C r)
      rw [MvPolynomial.eval_C, MvPolynomial.eval_C]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  simpa only [evalTrace] using hp _ (reduceTrace (genM m) l)

end
end Procesi

theorem Conjectures.Liuxiv.ProcesiGl2TraceInvariants : (∀ m : ℕ,
  let I := Fin 2
  let R := MvPolynomial (Fin m × I × I) ℂ
  let A : Fin m → Matrix I I R := fun i => Matrix.of fun j k => MvPolynomial.X (i,j,k)
  let tr := fun (B : Fin m → Matrix I I ℂ) (l : List (Fin m)) => (l.map B).prod.trace
  let ev := fun (B : Fin m → Matrix I I ℂ) => MvPolynomial.eval (fun x : Fin m × I × I => B x.1 x.2.1 x.2.2)
  let ss := fun (B : Fin m → Matrix I I ℂ) (S : Fin m → Matrix I I ℂ) =>
    (∀ l, tr B l = tr S l) ∧
    (∀ U : Submodule ℂ (I → ℂ), (∀ i, ∀ x ∈ U, (S i).mulVec x ∈ U) →
      ∃ V : Submodule ℂ (I → ℂ), IsCompl U V ∧ ∀ i, ∀ x ∈ V, (S i).mulVec x ∈ V)
  (∀ f : R, (∀ (B : Fin m → Matrix I I ℂ) (g : Matrix.GeneralLinearGroup I ℂ),
    ev (fun i => g.val * B i * (g⁻¹).val) f = ev B f) →
    f ∈ Algebra.adjoin ℂ {t : R | ∃ l : List (Fin m), l.length ≤ 3 ∧ t = (l.map A).prod.trace}) ∧
  (∀ B C, (∀ l : List (Fin m), l.length ≤ 3 → tr B l = tr C l) →
    (∃ S, ss B S) ∧ (∃ T, ss C T) ∧
    ∀ S T, ss B S → ss C T → ∃ g : Matrix.GeneralLinearGroup I ℂ,
      ∀ i, g.val * S i = T i * g.val)) := by
  intro m
  refine ⟨?_, ?_⟩
  · intro f h
    exact Procesi.genbyTrace f h
  · intro B C h
    exact Procesi.ssfull m B C (Procesi.extendWords B C h)

