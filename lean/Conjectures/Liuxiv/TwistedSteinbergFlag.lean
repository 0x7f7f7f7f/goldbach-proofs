import Mathlib

namespace SesameTwist
noncomputable section
open scoped Classical
open Module Module.End Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def Generates (f : Module.End K V) :=
  ∀ U : Submodule K V, (∀ x (a : K), f x = a • x → x ∈ U) → U = ⊤

theorem Generates.ss {f : Module.End K V} (hf : Generates f) : f.IsSemisimple := by
  rw [Module.End.isSemisimple_iff]
  intro W hW
  let S : Set (Submodule K V) := {Q | Q ∈ f.invtSubmodule ∧ Disjoint W Q}
  have hs : S.Nonempty := ⟨⊥, (mem_invtSubmodule f).mpr bot_le, disjoint_bot_right⟩
  obtain ⟨Q, ⟨hin,hdis⟩, hmax⟩ := IsNoetherian.wellFoundedGT.exists_maximal S hs
  refine ⟨Q,hin, hdis, codisjoint_iff.mpr (hf _ ?_)⟩
  intro x a ha
  by_contra hx
  have hd := (disjoint_span_singleton (s := W ⊔ Q) (x := x)).mpr fun he => (hx he).elim
  have hmem : Q ⊔ K ∙ x ∈ S := by
    constructor
    · rw [mem_invtSubmodule, sup_le_iff, span_singleton_le_iff_mem]
      exact ⟨fun z hz => mem_sup_left ((mem_invtSubmodule f).mp hin hz), show f x ∈ Q ⊔ K ∙ x by
        rw [ha]
        exact mem_sup_right (smul_mem _ _ (mem_span_singleton_self x))⟩
    · rw [Submodule.disjoint_def]
      intro y hy hz
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hz
      have hv' : v ∈ W ⊔ Q := by
        simpa using (W ⊔ Q).sub_mem (mem_sup_left hy) (mem_sup_right hu)
      have v0 := Submodule.disjoint_def.mp hd v hv' hv
      rw [v0, add_zero] at hy ⊢
      exact Submodule.disjoint_def.mp hdis u hy hu
  exact hx (mem_sup_right (hmax hmem le_sup_left (mem_sup_right (mem_span_singleton_self x))))

theorem restricted [IsAlgClosed K] {f : Module.End K V} (hf : Generates f)
    {W : Submodule K V} (hs : W ∈ f.invtSubmodule)
    {U : Submodule K V} (h : ∀ x ∈ W, ∀ a : K, f x = a • x → x ∈ U) : W ≤ U := by
  have ht : (⊤ : Submodule K W) ≤ U.comap W.subtype := by
    rw [← (hf.ss.restrict hs).iSup_eigenspace_eq_top]
    apply iSup_le
    intro a x hx
    exact h x x.property a (congrArg Subtype.val (mem_eigenspace_iff.mp hx))
  exact fun x hx => ht (show (⟨x,hx⟩ : W) ∈ (⊤ : Submodule K W) from mem_top)
end
end SesameTwist

open Finset
noncomputable section
namespace SesameTwist
open scoped Classical
open Module Module.End Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [IsAlgClosed K]

structure Data (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  s : Module.End K V
  t : Module.End K V
  B : LinearMap.BilinForm K V
  flip : ∀ x y : V, B x (t y) = B y x
  fixed : ∀ x y : V, B (s x) (s y) = B x y
  comm : ∀ x : V, s (t x) = t (s x)
  genS : Generates s
  genT : Generates t

structure Part (D : Data K V) (W : Submodule K V) : Prop where
  s : W ∈ D.s.invtSubmodule
  t : W ∈ D.t.invtSubmodule
  nd : ∀ x ∈ W, (∀ y ∈ W, D.B x y = 0) → x = 0

structure Eig (D : Data K V) (x : V) (a b : K) : Prop where
  s : D.s x = a • x
  t : D.t x = b • x

variable {D : Data K V} {W : Submodule K V} {x y z : V} {a b c d : K}

theorem Part.spanAll (hw : Part D W) (U : Submodule K V)
    (hU : ∀ x ∈ W, ∀ a b, Eig D x a b → x ∈ U) : W ≤ U := by
  apply restricted D.genS hw.s
  intro x hx a he
  let E := W ⊓ D.s.eigenspace a
  have ht : E ∈ D.t.invtSubmodule := by
    rw [mem_invtSubmodule]
    intro y hy
    have e : D.s y = a • y := mem_eigenspace_iff.mp hy.2
    exact ⟨(mem_invtSubmodule D.t).mp hw.t hy.1,
      mem_eigenspace_iff.mpr (by rw [D.comm,e,map_smul])⟩
  have hu : E ≤ U := restricted D.genT ht (fun y hy b hb =>
    hU _ hy.1 a b ⟨mem_eigenspace_iff.mp hy.2, hb⟩)
  exact hu ⟨hx,mem_eigenspace_iff.mpr he⟩

theorem Part.outside (hw : Part D W) (U : Submodule K V) (h : ¬W ≤ U) :
    ∃ x ∈ W, ∃ a b, Eig D x a b ∧ x ∉ U := by
  by_contra! hn
  exact h (hw.spanAll U hn)

theorem Part.start (hw : Part D W) (h : W ≠ ⊥) :
    ∃ x ∈ W, ∃ a b, Eig D x a b ∧ x ≠ 0 := by
  simpa only [mem_bot] using hw.outside ⊥ (fun hh => h (le_bot_iff.mp hh))

theorem Part.pair (hw : Part D W) (hx : x ∈ W) (hn : x ≠ 0) :
    ∃ y ∈ W, ∃ c d, Eig D y c d ∧ D.B x y ≠ 0 := by
  simpa only [LinearMap.mem_ker] using hw.outside (LinearMap.ker (D.B x))
    (fun hh => hn (hw.nd _ hx (fun y hy => hh hy)))

omit [IsAlgClosed K] [FiniteDimensional K V] in
theorem Eig.mul (hx : Eig D x a b) (hy : Eig D y c d) (h : D.B x y ≠ 0) :
    a*c = 1 ∧ b*d = 1 := by
  have es := D.fixed x y
  have et : D.B (D.t x) (D.t y) = D.B x y := (D.flip _ _).trans (D.flip _ _)
  rw [hx.s,hy.s,map_smul D.B,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc] at es
  rw [hx.t,hy.t,map_smul D.B,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc] at et
  exact ⟨mul_right_cancel₀ h (es.trans (one_mul _).symm),
    mul_right_cancel₀ h (et.trans (one_mul _).symm)⟩

omit [IsAlgClosed K] [FiniteDimensional K V] in
theorem Eig.rev (hx : Eig D x a b) (y : V) : D.B x y = b * D.B y x := by
  rw [← D.flip y x, hx.t, map_smul, smul_eq_mul]

omit [IsAlgClosed K] [FiniteDimensional K V] in
theorem Eig.self (hx : Eig D x a b) (h : D.B x x ≠ 0) : a*a = 1 ∧ b = 1 :=
  ⟨(hx.mul hx h).1, mul_right_cancel₀ h ((hx.rev x).symm.trans (one_mul _).symm)⟩

end SesameTwist
end

open Finset
noncomputable section
namespace SesameTwist
open scoped Classical
open Module Module.End Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [IsAlgClosed K] [CharZero K]
variable {D : Data K V} {W : Submodule K V} {x y z : V} {a b c d : K}

def Covers {n : ℕ} (W : Submodule K V) (v : Fin n → V) :=
  ∀ U : Submodule K V, (∀ i, v i ∈ U) → W ≤ U

def Vol (D : Data K V) (W : Submodule K V) :=
  ∀ n, finrank K W = n → ∀ (v : Fin n → V) (f : Fin n → K),
    Covers W v → (∀ i, D.s (v i) = f i • v i) → ∏ i, f i = 1

omit [IsAlgClosed K] [FiniteDimensional K V] [CharZero K] in
theorem Eig.add (hx : Eig D x a b) (hy : Eig D y a b) (r : K) :
    Eig D (y + r • x) a b := by
  constructor
  · rw [map_add,map_smul,hx.s,hy.s,smul_add,smul_comm r]
  · rw [map_add,map_smul,hx.t,hy.t,smul_add,smul_comm r]

omit [FiniteDimensional K V] in
theorem mix (B : LinearMap.BilinForm K V) (x y : V) (hx : B x x ≠ 0) :
    ∃ r : K, B (y + r • x) (y + r • x) = 0 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
    ((B x y + B y x)^2 - 4 * B x x * B y y) (n := 2) (by decide)
  refine ⟨(z - (B x y + B y x)) / (2 * B x x), ?_⟩
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  field_simp
  linear_combination hz

def Anis (D : Data K V) (W : Submodule K V) :=
  ∀ x ∈ W, ∀ a b, Eig D x a b → x ≠ 0 → D.B x x ≠ 0

omit [FiniteDimensional K V] in
theorem Anis.line (h : Anis D W)
    (hx : x ∈ W) (ex : Eig D x a b) (nx : x ≠ 0)
    (hy : y ∈ W) (ey : Eig D y a b) : y ∈ K ∙ x := by
  obtain ⟨r,hr⟩ := mix D.B x y (h x hx _ _ ex nx)
  have e : y + r • x = 0 := by
    by_contra hn
    exact h _ (W.add_mem hy (W.smul_mem r hx)) _ _ (ex.add ey r) hn hr
  exact mem_span_singleton.mpr ⟨-r, by rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left e).symm⟩

theorem Part.iso (hw : Part D W) (vol : Vol D W) (h2 : 2 ≤ finrank K W) :
    ∃ x ∈ W, ∃ a b, Eig D x a b ∧ x ≠ 0 ∧ D.B x x = 0 := by
  by_contra! nh
  have hn : Anis D W := nh
  obtain ⟨x,hx,a,b,ex,nx⟩ := hw.start (by intro e; rw [e,finrank_bot] at h2; omega)
  have lx := finrank_span_singleton (K := K) nx
  obtain ⟨aa,rfl⟩ := ex.self (hn x hx _ _ ex nx)
  obtain ⟨y,hy,c,d,ey,oy⟩ := hw.outside (K ∙ x) (fun hc => by
    have := Submodule.finrank_mono hc
    omega)
  have ny : y ≠ 0 := fun e => oy (e.symm ▸ zero_mem _)
  obtain ⟨cc,rfl⟩ := ey.self (hn y hy _ _ ey ny)
  have ne : c ≠ a := by
    rintro rfl
    exact oy (hn.line hx ex nx hy ey)
  have cover : W = (K ∙ x) ⊔ (K ∙ y) := by
    apply le_antisymm _ (sup_le ((span_singleton_le_iff_mem _ _).mpr hx)
      ((span_singleton_le_iff_mem _ _).mpr hy))
    apply hw.spanAll
    intro z hz e f ez
    by_cases z0 : z = 0
    · rw [z0]; exact zero_mem _
    obtain ⟨ee,rfl⟩ := ez.self (hn z hz _ _ ez z0)
    rcases eq_or_ne e a with rfl|he
    · exact mem_sup_left (hn.line hx ex nx hz ez)
    have hce : e = c := by
      have m1 : (c-a)*(c+a) = 0 := by linear_combination cc - aa
      have m2 : (e-a)*(e+a) = 0 := by linear_combination ee - aa
      exact add_right_cancel (((mul_eq_zero.mp m2).resolve_left (sub_ne_zero.mpr he)).trans
        ((mul_eq_zero.mp m1).resolve_left (sub_ne_zero.mpr ne)).symm)
    subst e
    exact mem_sup_right (hn.line hy ey ny hz ez)
  have dim : finrank K W = 2 := by rw [cover,finrank_sup_span_singleton oy,lx]
  have pr := vol 2 dim ![x,y] ![a,c] (by
    intro U hU
    rw [cover]
    exact sup_le ((span_singleton_le_iff_mem _ _).mpr (hU 0)) ((span_singleton_le_iff_mem _ _).mpr (hU 1)))
    (by intro i; fin_cases i; exact ex.s; exact ey.s)
  rw [Fin.prod_univ_two] at pr
  have an : a ≠ 0 := left_ne_zero_of_mul_eq_one aa
  exact ne (mul_left_cancel₀ an ((show a*c = 1 from pr).trans aa.symm))

end SesameTwist
end

open Finset
noncomputable section
namespace SesameTwist
open scoped Classical
open Module Module.End Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [IsAlgClosed K] [CharZero K]
variable {D : Data K V} {W : Submodule K V} {x y z : V} {a b c d : K}

structure Pair (D : Data K V) (W : Submodule K V) (x y : V) (a b c d : K) : Prop where
  hx : x ∈ W
  hy : y ∈ W
  ex : Eig D x a b
  ey : Eig D y c d
  xx : D.B x x = 0
  yy : D.B y y = 0
  xy : D.B x y ≠ 0

omit [IsAlgClosed K] [FiniteDimensional K V] [CharZero K] in
theorem Pair.yx (h : Pair D W x y a b c d) : D.B y x ≠ 0 := by
  intro e
  exact h.xy (by rw [h.ex.rev y,e,mul_zero])

theorem Part.make_pair (hw : Part D W) (vol : Vol D W) (h2 : 2 ≤ finrank K W) :
    ∃ x y a b c d, Pair D W x y a b c d := by
  obtain ⟨x,hx,a,b,ex,nx,xx⟩ := hw.iso vol h2
  obtain ⟨y,hy,c,d,ey,hxy⟩ := hw.pair hx nx
  by_cases yy : D.B y y = 0
  · exact ⟨x,y,a,b,c,d,⟨hx,hy,ex,ey,xx,yy,hxy⟩⟩
  obtain ⟨ac,bd⟩ := ex.mul ey hxy
  obtain ⟨cc,dd⟩ := ey.self yy
  have ea := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one cc) (ac.trans cc.symm)
  have eb : b = d := by simpa only [dd,mul_one] using bd
  subst a b
  let r := -D.B y y / (2 * D.B x y)
  have hsym : D.B y x = D.B x y := by rw [ey.rev x,dd,one_mul]
  refine ⟨x,y + r • x,c,d,c,d,hx,W.add_mem hy (W.smul_mem _ hx),ex,ex.add ey r,xx,?_,?_⟩
  · simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      xx,hsym,mul_zero,add_zero]
    unfold r
    field_simp
    ring
  · simpa only [map_add,map_smul,xx,smul_zero,add_zero] using hxy

def cut (D : Data K V) (W : Submodule K V) (x y : V) :=
  (W ⊓ LinearMap.ker (D.B x)) ⊓ LinearMap.ker (D.B y)
omit [IsAlgClosed K] [FiniteDimensional K V] [CharZero K] in
theorem in_cut : z ∈ cut D W x y ↔ z ∈ W ∧ D.B x z = 0 ∧ D.B y z = 0 := by
  simp only [cut,Submodule.mem_inf,LinearMap.mem_ker,and_assoc]

omit [IsAlgClosed K] [FiniteDimensional K V] [CharZero K] in
theorem Pair.expand (h : Pair D W x y a b c d) (hz : z ∈ W) :
    ∃ w ∈ cut D W x y, ∃ r s : K, z = w + r • x + s • y := by
  let r := D.B y z / D.B y x
  let s := D.B x z / D.B x y
  refine ⟨z - s • y - r • x, in_cut.mpr ⟨W.sub_mem
    (W.sub_mem hz (W.smul_mem _ h.hy)) (W.smul_mem _ h.hx), ?_, ?_⟩, r,s, ?_⟩
  · simp only [map_sub,map_smul,h.xx,mul_zero,smul_eq_mul,s,
      div_mul_cancel₀ _ h.xy,sub_self]
  · simp only [map_sub,map_smul,h.yy,mul_zero,sub_zero,smul_eq_mul,r,
      div_mul_cancel₀ _ h.yx,sub_self]
  · simp

end SesameTwist
end

open Finset
noncomputable section
namespace SesameTwist
open scoped Classical
open Module Module.End Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] 

variable {D : Data K V} {W : Submodule K V} {x y z : V} {a b c d : K}

theorem Eig.perp (e : Eig D x a b) (ha : a ≠ 0) (hb : b ≠ 0) (h : D.B x z = 0) :
    D.B z x = 0 ∧ D.B x (D.s z) = 0 ∧ D.B x (D.t z) = 0 := by
  have e' : D.B z x = 0 := (mul_eq_zero.mp ((e.rev z).symm.trans h)).resolve_left hb
  have eq := D.fixed x z
  rw [e.s, map_smul D.B, LinearMap.smul_apply, smul_eq_mul,h] at eq
  exact ⟨e',(mul_eq_zero.mp eq).resolve_left ha,(D.flip x z).trans e'⟩

theorem Pair.part (h : Pair D W x y a b c d) (hw : Part D W) : Part D (cut D W x y) := by
  obtain ⟨ac,bd⟩ := h.ex.mul h.ey h.xy
  have px := fun {z : V} => h.ex.perp (z:=z) (left_ne_zero_of_mul_eq_one ac)
    (left_ne_zero_of_mul_eq_one bd)
  have py := fun {z : V} => h.ey.perp (z:=z) (right_ne_zero_of_mul_eq_one ac)
    (right_ne_zero_of_mul_eq_one bd)
  constructor
  · rw [mem_invtSubmodule]
    intro z hz
    obtain ⟨m,hx,hy⟩ := in_cut.mp hz
    exact in_cut.mpr ⟨(mem_invtSubmodule D.s).mp hw.s m,(px hx).2.1,(py hy).2.1⟩
  · rw [mem_invtSubmodule]
    intro z hz
    obtain ⟨m,hx,hy⟩ := in_cut.mp hz
    exact in_cut.mpr ⟨(mem_invtSubmodule D.t).mp hw.t m,(px hx).2.2,(py hy).2.2⟩
  · intro z hz he
    obtain ⟨m,hx,hy⟩ := in_cut.mp hz
    apply hw.nd z m
    intro v hv
    obtain ⟨w,hw',r,s,rfl⟩ := h.expand hv
    rw [map_add,map_add,map_smul,map_smul,he w hw',(px hx).1,(py hy).1]
    simp

theorem Pair.span (h : Pair D W x y a b c d) :
    W = (cut D W x y ⊔ K ∙ x) ⊔ K ∙ y := by
  apply le_antisymm
  · intro z hz
    obtain ⟨w,hw,r,s,rfl⟩ := h.expand hz
    exact mem_sup.mpr ⟨_,mem_sup.mpr ⟨w,hw,_,smul_mem _ r (mem_span_singleton_self _),rfl⟩,
      _,smul_mem _ s (mem_span_singleton_self _),rfl⟩
  · exact sup_le (sup_le (fun _ hz => (in_cut.mp hz).1)
      ((span_singleton_le_iff_mem _ _).mpr h.hx)) ((span_singleton_le_iff_mem _ _).mpr h.hy)

theorem Pair.dim [FiniteDimensional K V] (h : Pair D W x y a b c d) :
    finrank K W = finrank K (cut D W x y) + 2 := by
  have hx : x ∉ cut D W x y := fun m => h.yx (in_cut.mp m).2.2
  have hy : y ∉ cut D W x y ⊔ K ∙ x := by
    intro m
    obtain ⟨w,hw,v,hv,e⟩ := mem_sup.mp m
    obtain ⟨r,rfl⟩ := mem_span_singleton.mp hv
    apply h.xy
    rw [← e,map_add,map_smul,h.xx,(in_cut.mp hw).2.1,smul_zero,zero_add]
  have e := congrArg (fun A : Submodule K V => finrank K A) h.span
  rw [finrank_sup_span_singleton hy,finrank_sup_span_singleton hx] at e
  exact e

variable {n : ℕ}

def pads {α : Type} (x : α) (v : Fin n → α) (y : α) : Fin (n+2) → α :=
  Fin.cons x (Fin.snoc v y)

theorem coverPads {v : Fin n → V} (h : Pair D W x y a b c d)
    (hv : Covers (cut D W x y) v) : Covers W (pads x v y) := by
  intro U hu
  rw [h.span]
  apply sup_le
  · refine sup_le (hv U ?_) ((span_singleton_le_iff_mem _ _).mpr ?_)
    · intro i
      simpa [pads] using hu i.castSucc.succ
    · simpa [pads] using hu 0
  · rw [span_singleton_le_iff_mem]
    simpa [pads] using hu (Fin.last n).succ

theorem eigenPads {v : Fin n → V} {f : Fin n → K} (h : Pair D W x y a b c d)
    (hf : ∀ i, D.s (v i) = f i • v i) :
    ∀ i, D.s (pads x v y i) = pads a f c i • pads x v y i := by
  intro i
  cases i using Fin.cases with
  | zero => simpa [pads] using h.ex.s
  | succ i =>
    cases i using Fin.lastCases with
    | last => simpa [pads] using h.ey.s
    | cast i => simpa [pads] using hf i

theorem Pair.vol [FiniteDimensional K V] (h : Pair D W x y a b c d) (vol : Vol D W) :
    Vol D (cut D W x y) := by
  intro n hn v f hv hf
  have eq := vol (n+2) (h.dim.trans (congrArg (· + 2) hn)) _ _
    (coverPads h hv) (eigenPads h hf)
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc] at eq
  simpa only [pads,Fin.cons_zero,Fin.cons_succ,Fin.snoc_castSucc,Fin.snoc_last,
    mul_left_comm a, (h.ex.mul h.ey h.xy).1,mul_one] using eq

end SesameTwist
end

open Finset
noncomputable section
namespace SesameTwist
open scoped Classical
open Module Module.End Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] 

variable {D : Data K V} {W : Submodule K V} {x y z : V} {a b c d : K}

variable {n : ℕ} {v : Fin n → V}

theorem regions (i : Fin (n+2)) :
    i = 0 ∨ (∃ j : Fin n, i = j.castSucc.succ) ∨ i = (Fin.last n).succ := by
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i =>
    cases i using Fin.lastCases with
    | last => exact Or.inr (Or.inr rfl)
    | cast i => exact Or.inr (Or.inl ⟨i,rfl⟩)

theorem midPads (h : Pair D W x y a b c d) (hv : ∀ i, v i ∈ cut D W x y) :
    ∀ i, pads x v y i ∈ W := by
  intro i
  rcases regions i with rfl|⟨j,rfl⟩|rfl
  · simpa [pads] using h.hx
  · simpa [pads] using (in_cut.mp (hv j)).1
  · simpa [pads] using h.hy

theorem antiPads (h : Pair D W x y a b c d) (hv : ∀ i, v i ∈ cut D W x y)
    (ha : ∀ i j, i.val + j.val + 1 ≠ n → D.B (v i) (v j) = 0) :
    ∀ i j, i.val + j.val + 1 ≠ n+2 → D.B (pads x v y i) (pads x v y j) = 0 := by
  obtain ⟨ac,bd⟩ := h.ex.mul h.ey h.xy
  intro i j hij
  rcases regions i with rfl|⟨u,rfl⟩|rfl <;>
    rcases regions j with rfl|⟨w,rfl⟩|rfl <;>
    simp only [pads, Fin.cons_zero,Fin.cons_succ,Fin.snoc_last,Fin.snoc_castSucc]
  · exact h.xx
  · exact (in_cut.mp (hv w)).2.1
  · simp at hij
  · exact (h.ex.perp (left_ne_zero_of_mul_eq_one ac) (left_ne_zero_of_mul_eq_one bd)
      (in_cut.mp (hv u)).2.1).1
  · exact ha u w (by simp at hij; omega)
  · exact (h.ey.perp (right_ne_zero_of_mul_eq_one ac) (right_ne_zero_of_mul_eq_one bd)
      (in_cut.mp (hv u)).2.2).1
  · simp at hij
  · exact (in_cut.mp (hv w)).2.2
  · exact h.yy

theorem frame [FiniteDimensional K V] [CharZero K] [IsAlgClosed K]
    (n : ℕ) {W : Submodule K V} (hw : Part D W) (vol : Vol D W) (hn : finrank K W = n) :
    ∃ (v : Fin n → V) (f : Fin n → K), Covers W v ∧ (∀ i, v i ∈ W) ∧
      (∀ i, D.s (v i) = f i • v i) ∧
      ∀ i j, i.val + j.val + 1 ≠ n → D.B (v i) (v j) = 0 := by
  match n with
  | 0 =>
    refine ⟨0,0,?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    intro U _
    rw [Submodule.finrank_eq_zero.mp hn]
    exact bot_le
  | 1 =>
    obtain ⟨x,hx,a,b,ex,nx⟩ := hw.start (by intro e; rw [e,finrank_bot] at hn; omega)
    have eq := Submodule.eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).mpr hx)
      ((finrank_span_singleton nx).trans hn.symm)
    refine ⟨fun _ => x,fun _ => a, ?_,fun _ => hx,fun _ => ex.s, ?_⟩
    · intro U hU
      exact eq ▸ (span_singleton_le_iff_mem x U).mpr (hU 0)
    · intro i j h
      omega
  | n+2 =>
    obtain ⟨x,y,a,b,c,d,h⟩ := hw.make_pair vol (by omega)
    have dim : finrank K (cut D W x y) = n := Nat.add_right_cancel (h.dim.symm.trans hn)
    obtain ⟨v,f,hc,hm,he,ha⟩ := frame n (h.part hw) (h.vol vol) dim
    exact ⟨_,_,coverPads h hc,midPads h hm,eigenPads h he,antiPads h hm ha⟩

end SesameTwist
end

open Finset
noncomputable section
namespace SesameTwist
open scoped Classical
open Matrix Module
variable {K : Type} [Field K] {n : ℕ}

def Diag (A : (Matrix (Fin n) (Fin n) K)) := ∀ i j, i ≠ j → A i j = 0
def Anti (A : (Matrix (Fin n) (Fin n) K)) := ∀ i j, i.val + j.val + 1 ≠ n → A i j = 0
def SS (A : (Matrix (Fin n) (Fin n) K)) := ∃ P : (Matrix.GeneralLinearGroup (Fin n) K), Diag ((P⁻¹).val * A * P.val)
def cols (v : Fin n → Fin n → K) : (Matrix (Fin n) (Fin n) K) := Matrix.of fun i j => v j i

theorem cols_unit {v : Fin n → Fin n → K} (h : Covers (K:=K) ⊤ v) :
    IsUnit (cols v) := by
  rw [← mulVec_surjective_iff_isUnit]
  have z : (⊤ : Submodule K (Fin n → K)) ≤ LinearMap.range (cols v).mulVecLin :=
    h _ (by
      intro j
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      exact dotProduct_single_one (fun l => v l i) j)
  exact fun x => z (Submodule.mem_top : x ∈ (⊤ : Submodule K (Fin n → K)))

theorem inter {v : Fin n → Fin n → K} {f : Fin n → K} {A : (Matrix (Fin n) (Fin n) K)}
    (he : ∀ j, A.mulVec (v j) = f j • v j) : A * cols v = cols v * diagonal f := by
  ext i j
  rw [mul_diagonal, mul_comm (cols v i j)]
  exact congrFun (he j) i

theorem vols (D : Data K (Fin n → K)) (A : (Matrix (Fin n) (Fin n) K))
    (e : D.s = A.mulVecLin) (hd : A.det = 1) : Vol D ⊤ := by
  intro r hr
  simp only [finrank_top,finrank_pi,Fintype.card_fin] at hr
  subst r
  intro v f hv he
  rw [e] at he
  have d := congrArg Matrix.det (inter (A := A) (f := f) (v := v) he)
  rw [det_mul,det_mul,hd,one_mul,det_diagonal] at d
  exact mul_left_cancel₀ (((isUnit_iff_isUnit_det _).mp (cols_unit hv)).ne_zero)
    (d.symm.trans (mul_one _).symm)

theorem SS.gen {A : (Matrix (Fin n) (Fin n) K)} (h : SS A) : Generates A.mulVecLin := by
  obtain ⟨P,hP⟩ := h
  let X := (P⁻¹).val * A * P.val
  have eq : A * P.val = P.val * X := by
    unfold X
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,P.mul_inv,Matrix.one_mul]
  intro U hU
  have hv (j : Fin n) : (fun i => P.val i j) ∈ U := by
    apply hU _ (X j j)
    ext i
    change (A * P.val) i j = X j j * P.val i j
    rw [eq, Matrix.mul_apply, Finset.sum_eq_single j]
    · exact mul_comm _ _
    · intro u _ hu
      exact mul_eq_zero_of_right _ (hP u j hu)
    · simp
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨y,rfl⟩ := (mulVec_surjective_iff_isUnit.mpr P.isUnit) x
  have hsum : P.val.mulVec y = ∑ j, y j • (fun i => P.val i j) := by
    ext i
    simp [mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [hsum]
  exact U.sum_mem fun j _ => U.smul_mem _ (hv j)

end SesameTwist
end

open Finset
noncomputable section
namespace SesameTwist
open scoped Classical
open Matrix Module
variable {K : Type} [Field K] {n : ℕ}

variable (A S : Matrix.GeneralLinearGroup (Fin n) K)

def sq : (Matrix (Fin n) (Fin n) K) := (A⁻¹).val * A.val.transpose

theorem sq_id : A.val * sq A = A.val.transpose := by
  rw [sq,← Matrix.mul_assoc,A.mul_inv,Matrix.one_mul]

theorem commute_sq (h : S.val.transpose * A.val * S.val = A.val) :
    S.val * sq A = sq A * S.val := by
  have ht := congrArg Matrix.transpose h
  rw [transpose_mul,transpose_mul,transpose_transpose,← Matrix.mul_assoc] at ht
  have hu : IsUnit S.val.transpose := (isUnit_iff_isUnit_det _).mpr (by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det _).mp S.isUnit)
  apply (hu.mul A.isUnit).mul_right_inj.mp
  rw [← Matrix.mul_assoc,h,sq_id,← Matrix.mul_assoc,Matrix.mul_assoc _ A.val,sq_id,ht]

theorem form_nonzero (x : Fin n → K)
    (he : ∀ y, A.val.toBilin' x y = 0) : x = 0 := by
  ext i
  obtain ⟨y,hy⟩ := (mulVec_surjective_iff_isUnit.mpr A.isUnit) (Pi.single i 1)
  have e := he y
  rw [toBilin'_apply',hy,dotProduct_single_one] at e
  exact e

theorem data_of_matrix (ht : SS (sq A)) (hs : SS S.val)
    (h : S.val.transpose * A.val * S.val = A.val) :
    ∃ D : Data K (Fin n → K), D.s = S.val.mulVecLin ∧ D.B = A.val.toBilin' := by
  refine ⟨⟨S.val.mulVecLin,(sq A).mulVecLin,A.val.toBilin',?_,?_,?_,hs.gen,ht.gen⟩,rfl,rfl⟩
  · intro x y
    rw [toBilin'_apply',toBilin'_apply',mulVecLin_apply,mulVec_mulVec,sq_id,mulVec_transpose,
      dotProduct_comm,dotProduct_mulVec]
  · intro x y
    rw [toBilin'_apply',toBilin'_apply',mulVecLin_apply,mulVecLin_apply]
    conv_rhs => rw [← h]
    rw [← mulVec_mulVec,← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  · intro x
    simp only [mulVecLin_apply,mulVec_mulVec,commute_sq A S h]

theorem obtain_basis [CharZero K] [IsAlgClosed K] (ht : SS (sq A)) (hs : SS S.val)
    (hd : S.val.det = 1) (h : S.val.transpose * A.val * S.val = A.val) :
    ∃ P : (Matrix.GeneralLinearGroup (Fin n) K), Anti (P.val.transpose * A.val * P.val) ∧ Diag ((P⁻¹).val * S.val * P.val) := by
  obtain ⟨D,e,f⟩ := data_of_matrix A S ht hs h
  have whole : Part D ⊤ := ⟨(Module.End.mem_invtSubmodule _).mpr (by simp),
    (Module.End.mem_invtSubmodule _).mpr (by simp),
    fun x _ h0 => form_nonzero A x fun y => by rw [← f]; exact h0 y Submodule.mem_top⟩
  obtain ⟨v,g,hv,_,he,ha⟩ := frame n whole (vols D S.val e hd) (by simp)
  obtain ⟨P,hP⟩ := cols_unit hv
  refine ⟨P, ?_, ?_⟩
  · intro i j hij
    rw [hP]
    have eq := ha i j hij
    rw [f,toBilin'_apply] at eq
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simpa only [cols,of_apply,transpose_apply,Matrix.mul_apply,Finset.mul_sum,mul_assoc] using eq
  · rw [e] at he
    have c := inter (A := S.val) (v:=v) (f:=g) he
    rw [← hP] at c
    intro i j hij
    rw [Matrix.mul_assoc,c,← Matrix.mul_assoc,P.inv_mul,Matrix.one_mul,diagonal_apply_ne _ hij]

end SesameTwist
end

open Finset
noncomputable section
namespace SesameTwist
open scoped Classical
open Matrix Module
variable {K : Type} [Field K] {n : ℕ}

theorem upper_inv (X : (Matrix.GeneralLinearGroup (Fin n) K)) {b : Fin n → Fin n} (h : X.val.BlockTriangular b) :
    (X⁻¹).val.BlockTriangular b := by
  have : Invertible X.val := X.isUnit.invertible
  rw [GeneralLinearGroup.coe_inv]
  exact blockTriangular_inv_of_blockTriangular h

theorem diag_inv (X : (Matrix.GeneralLinearGroup (Fin n) K)) (h : Diag X.val) : Diag (X⁻¹).val := by
  have p : X.val.BlockTriangular id := fun i j hij => h i j (ne_of_gt hij)
  have q : X.val.BlockTriangular Fin.rev := fun i j hij => h i j (ne_of_lt (Fin.rev_lt_rev.mp hij))
  intro i j hij
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact upper_inv X q (Fin.rev_lt_rev.mpr hl)
  · exact upper_inv X p hl

theorem Anti.conj {B : (Matrix (Fin n) (Fin n) K)} (hb : Anti B) (hu : IsUnit B) (X : (Matrix (Fin n) (Fin n) K))
    (i j : Fin n) (hx : X j.rev i.rev = 0) :
    (B⁻¹ * X.transpose * B) i j = 0 := by
  let Y := B⁻¹ * X.transpose * B
  have h : B * Y = X.transpose * B := by
    rw [show Y = B⁻¹ * X.transpose * B from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),Matrix.one_mul]
  have z (k : Fin n) (hne : k ≠ i) : B i.rev k = 0 := by
    refine hb _ _ ?_
    rw [Fin.val_rev]
    omega
  have nn : B i.rev i ≠ 0 := by
    intro e
    have q := congrArg (fun T : (Matrix (Fin n) (Fin n) K) => T i.rev i.rev)
      (Matrix.mul_nonsing_inv B ((isUnit_iff_isUnit_det _).mp hu))
    simp only [Matrix.mul_apply,Matrix.one_apply_eq] at q
    apply zero_ne_one (α:=K)
    rw [← q]
    symm
    apply Finset.sum_eq_zero
    intro k _
    exact mul_eq_zero_of_left (if hk : k = i then hk.symm ▸ e else z k hk) _
  have a := congrArg (fun T : (Matrix (Fin n) (Fin n) K) => T i.rev j) h
  change (B * Y) i.rev j = (X.transpose * B) i.rev j at a
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hne => mul_eq_zero_of_left (z k hne) _)
    (by simp),Matrix.mul_apply] at a
  have b : B i.rev i * Y i j = 0 := by
    rw [a]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = j.rev
    · subst k
      exact mul_eq_zero_of_left hx _
    apply mul_eq_zero_of_right
    apply hb
    have : k.val ≠ j.rev.val := fun he => hk (Fin.ext he)
    rw [Fin.val_rev] at this
    omega
  exact (mul_eq_zero.mp b).resolve_left nn

end SesameTwist
end

open Finset
noncomputable section
namespace SesameTwist
open scoped Classical
open Matrix Module
variable {K : Type} [Field K] {n : ℕ}

theorem anti_lie [CharZero K] (B D : (Matrix (Fin n) (Fin n) K)) (hb : Anti B) (hd : Diag D) (hn : 2 ≤ n) :
    ∃ Y : (Matrix (Fin n) (Fin n) K), Y ≠ 0 ∧ Y.trace = 0 ∧ Y * D = D * Y ∧ Y.transpose * B + B * Y = 0 := by
  let q : Fin n → K := fun j => j.val
  let w := fun i : Fin n => q i - q i.rev
  refine ⟨diagonal w,?_,?_,?_,?_⟩
  · intro e
    let i : Fin n := ⟨0,by omega⟩
    have z : w i = 0 := by simpa using congrArg (fun X : (Matrix (Fin n) (Fin n) K) => X i i) e
    have t := sub_eq_zero.mp z
    have h : i.val = i.rev.val := Nat.cast_injective (R:=K) t
    rw [Fin.val_rev] at h
    dsimp [i] at h
    omega
  · rw [trace_diagonal]
    simp only [w,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Fin.revPerm (n:=n)) q).symm
  · ext i j
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hij : i = j
    · subst i
      exact mul_comm _ _
    rw [hd i j hij,zero_mul,mul_zero]
  · ext i j
    rw [diagonal_transpose,Matrix.add_apply,diagonal_mul,mul_diagonal,Matrix.zero_apply]
    by_cases he : i.val+j.val+1=n
    · have eq : j = i.rev := by apply Fin.ext; rw [Fin.val_rev]; omega
      rw [eq]
      simp only [w,Fin.rev_rev]
      ring
    rw [hb i j he,zero_mul,mul_zero,add_zero]

theorem transport_lie [CharZero K] (A S : (Matrix (Fin n) (Fin n) K)) (P : (Matrix.GeneralLinearGroup (Fin n) K))
    (hb : Anti (P.val.transpose * A * P.val)) (hd : Diag ((P⁻¹).val * S * P.val))
    (hn : 2 ≤ n) :
    ∃ Z : (Matrix (Fin n) (Fin n) K), Z ≠ 0 ∧ Z.trace = 0 ∧ Z * S = S * Z ∧ Z.transpose * A + A * Z = 0 := by
  obtain ⟨Y,hy,tr,comm,skew⟩ := anti_lie _ _ hb hd hn
  let Z := P.val * Y * (P⁻¹).val
  have zp : Z * P.val = P.val * Y := by
    rw [show Z = _ from rfl,Matrix.mul_assoc _ (P⁻¹).val,P.inv_mul,Matrix.mul_one]
  refine ⟨Z,?_,?_,?_,?_⟩
  · intro ez
    apply hy
    apply P.isUnit.mul_right_inj.mp
    rw [← zp,ez,Matrix.zero_mul,Matrix.mul_zero]
  · unfold Z
    rw [trace_mul_cycle,P.inv_mul,Matrix.one_mul,tr]
  · have h := congrArg (fun X : (Matrix (Fin n) (Fin n) K) => P.val * X * (P⁻¹).val) comm
    change P.val * (Y * ((P⁻¹).val * S * P.val)) * (P⁻¹).val =
      P.val * ((P⁻¹).val * S * P.val * Y) * (P⁻¹).val at h
    rw [← Matrix.mul_assoc _ Y, ← Matrix.mul_assoc _ _ P.val, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ P.val (P⁻¹).val,P.mul_inv,Matrix.mul_one] at h
    simpa only [Z, ← Matrix.mul_assoc, P.mul_inv, Matrix.one_mul] using h
  · apply P.isUnit.mul_left_inj.mp
    apply ((Matrix.isUnit_transpose P.val).mpr P.isUnit).mul_right_inj.mp
    have pt : P.val.transpose * Z.transpose = Y.transpose * P.val.transpose := by
      rw [← transpose_mul,zp,transpose_mul]
    rw [Matrix.zero_mul,Matrix.mul_zero,Matrix.add_mul,Matrix.mul_add,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,pt,Matrix.mul_assoc A Z,zp]
    simpa only [Matrix.mul_assoc] using skew

end SesameTwist
end

open SesameTwist

theorem Conjectures.Liuxiv.TwistedSteinbergFlag : (∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (n : ℕ),
    let I := Fin n
    let M := Matrix I I K
    let G := Matrix.GeneralLinearGroup I K
    let diag := fun A : M => ∀ i j, i ≠ j → A i j = 0
    let ss := fun A : M => ∃ P : G, diag ((P⁻¹).val * A * P.val)
    let anti := fun A : M => ∀ i j : I, i.val + j.val + 1 ≠ n → A i j = 0
    let cosq := fun A : G => (A⁻¹).val * A.val.transpose
    ∀ A s : G, ss (cosq A) → ss s.val → s.val.det = 1 →
      s.val.transpose * A.val * s.val = A.val →
      ∃ P : G,
        let B := P.val.transpose * A.val * P.val
        let D := (P⁻¹).val * s.val * P.val
        anti B ∧ diag D ∧
        (∀ X : G, X.val.BlockTriangular id →
          (B⁻¹ * (X⁻¹).val.transpose * B).BlockTriangular id) ∧
        (∀ X : G, diag X.val → diag (B⁻¹ * (X⁻¹).val.transpose * B)) ∧
        (2 ≤ n → ∃ Z : M, Z ≠ 0 ∧ Z.trace = 0 ∧ Z * s.val = s.val * Z ∧
          Z.transpose * A.val + A.val * Z = 0)) := by
  intro K _ _ _ n I M G diag ss anti cosq A S hc hs he hi
  obtain ⟨P,hb,hd⟩ := obtain_basis A S hc hs he hi
  have hu : IsUnit (P.val.transpose * A.val * P.val) :=
    (((Matrix.isUnit_transpose P.val).mpr P.isUnit).mul A.isUnit).mul P.isUnit
  refine ⟨P, hb, hd, ?_, ?_, transport_lie A.val S.val P hb hd⟩
  · intro X hX i j hij
    exact hb.conj hu _ i j (upper_inv X hX (Fin.rev_lt_rev.mpr hij))
  · intro X hX i j hij
    exact hb.conj hu _ i j (diag_inv X hX _ _ (fun e => hij (Fin.rev_injective e.symm)))
