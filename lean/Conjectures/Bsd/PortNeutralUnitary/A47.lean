import Conjectures.Bsd.PortNeutralUnitary.A46

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- Cat.Abel.UpToIso.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Arr Ob
variable {B C D E : Sheet}

theorem spanning_induction (j : C.Map D) [j.Spans] (P : D.Ob → Prop)
    (base : ∀ X, j.Dom X → P (j.ob X))
    (sub : ∀ f : D.Arr, f.Mono → P f.tgt → P f.src)
    (quot : ∀ f : D.Arr, f.Epi → P f.src → P f.tgt)
    (A : D.Ob) : P A := by
  obtain ⟨X,d,V,i,p,hi,m,hp,e⟩ := j.presents A
  rw [← hp.tgt]
  apply quot p e
  rw [hp.src, ← hi.src]
  apply sub i m
  rw [hi.tgt]
  exact base X d
section TestOnGen
variable (H : D.Map E) [H.Total] [H.PP]

theorem reflects_of_generators (j : C.Map D) [j.Spans]
    (refl : ∀ X, j.Dom X → ∀ U V, U ≤ (j.ob X).full → V ≤ (j.ob X).full →
      H.cut U ≤ H.cut V → U ≤ V) : H.Reflects := by
  have h : ∀ A : D.Ob, ∀ U V, U ≤ A.full → V ≤ A.full →
      H.cut U ≤ H.cut V → U ≤ V := by
    refine spanning_induction j _ refl ?_ ?_
    · intro i m ih U V u v e
      apply (m.map_le_map_iff u).mp
      apply ih _ _ (by exact map_le_full i U) (by exact map_le_full i V)
      rw [H.cut_mapT u,H.cut_mapT v]
      exact map_mono _ e
    · intro p g ih U V u v e
      apply (g.comap_le_comap_iff u).mp
      apply ih _ _ (by exact comap_le_full p U) (by exact comap_le_full p V)
      rw [H.cut_comapT u,H.cut_comapT v]
      exact comap_mono _ e
  exact ⟨fun _ U V => h _ U V⟩

theorem cutSurj_of_generators (j : C.Map D) [j.Spans]
    (surj : ∀ X, j.Dom X → ∀ V, V ≤ (H.ob (j.ob X)).full →
      ∃ U, U ≤ (j.ob X).full ∧ H.cut U = V) : H.CutSurj := by
  have h : ∀ A : D.Ob, ∀ V, V ≤ (H.ob A).full → ∃ U, U ≤ A.full ∧ H.cut U = V := by
    refine spanning_induction j _ surj ?_ ?_
    · intro i m ih V v
      obtain ⟨U,u,e⟩ := ih ((H.arr i).map V) (by exact le_trans (map_le_full (H.arr i) V) (Eq.mpr (congrArg (fun x => x.full ≤ (H.ob i.tgt).full) (H.tgt_arr i)) (le_refl (H.ob i.tgt).full)))
      exact ⟨i.comap U, by exact comap_le_full i U,
        by (focus (rewrite [H.cut_comapT u,e,(H.mono_arrT m).comap_map]; rotate_left; exact le_trans v (Eq.mpr (congrArg (fun x => (H.ob i.src).full ≤ x.full) (H.src_arr i)) (le_refl (H.ob i.src).full)); try with_reducible rfl))⟩
    · intro p g ih V v
      obtain ⟨U,u,e⟩ := ih ((H.arr p).comap V) (by exact le_trans (comap_le_full (H.arr p) V) (Eq.mpr (congrArg (fun x => x.full ≤ (H.ob p.src).full) (H.src_arr p)) (le_refl (H.ob p.src).full)))
      exact ⟨p.map U, by exact map_le_full p U,
        by (focus (rewrite [H.cut_mapT u,e,(H.epi_arrT g).map_comap]; rotate_left; exact le_trans v (Eq.mpr (congrArg (fun x => (H.ob p.tgt).full ≤ x.full) (H.tgt_arr p)) (le_refl (H.ob p.tgt).full)); try with_reducible rfl))⟩
  exact ⟨fun A _ => h A⟩

theorem essSurj_of_generators [D.Ab] [H.CutSurj] (k : C.Map E) [k.Spans]
    (h : ∀ X, k.Dom X → ∃ l : H.Link, l.tgt = k.ob X) : H.EssSurj := by
  constructor
  refine spanning_induction k _ h ?_ ?_
  · rintro i m ⟨l,e⟩
    let f := (Sheet.Arr.comp l.iso.inv i)
    have t : (Sheet.Arr.On f i.src (H.ob l.src)) := by unfold f; exact on_iff.mpr ⟨src_comp l.iso.inv i, Eq.trans (tgt_comp l.iso.inv i) (Eq.trans (tgt_inv l.iso) (Link.src_iso l))⟩
    have mf : f.Mono := by unfold f; exact Mono.comp (Iso.mono (Iso.inv l.isIso)) m (Eq.symm (Eq.trans (src_inv l.iso) (Eq.trans (Link.tgt_iso l) e)))
    obtain ⟨U,u,d⟩ := H.cut_surj (H.dom_all l.src) (W := f.im) (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ (H.ob l.src).full) (Eq.trans (tgt_comp l.iso.inv i) (Eq.trans (tgt_inv l.iso) (Link.src_iso l)))) (le_refl (H.ob l.src).full)))
    refine ⟨⟨l.src.sub U,i.src,by exact dom_sub H l.dom U,(H.arr (l.src.incl U)).into f,by exact on_iff.mpr ⟨Eq.trans (src_into (H.arr (l.src.incl U)) f) (Eq.trans (H.src_arr (l.src.incl U)) (congrArg (fun x => H.5 x) (src_incl l.src U))), Eq.trans (tgt_into (H.arr (l.src.incl U)) f) (src_comp l.iso.inv i)⟩,
      iso_into (by exact mono_arr H (mono_incl l.src U) (dom_all H (l.src.incl U).src) (dom_all H (l.src.incl U).tgt)) mf (by exact Eq.trans (Eq.trans (H.tgt_arr (l.src.incl U)) (congrArg (fun x => H.5 x) (tgt_incl l.src U))) (Eq.symm (Eq.trans (tgt_comp l.iso.inv i) (Eq.trans (tgt_inv l.iso) (Link.src_iso l))))) ?_⟩,rfl⟩
    rw [← H.cut_imT, im_incl u, d]
  · rintro p m ⟨l,e⟩
    let f := (Sheet.Arr.comp p l.iso)
    have t : (Sheet.Arr.On f (H.ob l.src) p.tgt) := by unfold f; exact on_iff.mpr ⟨Eq.trans (src_comp p l.iso) (Link.src_iso l), tgt_comp p l.iso⟩
    have mf : f.Epi := by unfold f; exact Epi.comp m (Iso.epi l.isIso) (Eq.trans (Link.tgt_iso l) e)
    obtain ⟨U,u,d⟩ := H.cut_surj (H.dom_all l.src) (W := f.ker) (by exact le_trans (ker_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ (H.ob l.src).full) (Eq.trans (src_comp p l.iso) (Link.src_iso l))) (le_refl (H.ob l.src).full)))
    refine ⟨⟨l.src.quot U,p.tgt,by exact dom_quot H l.dom U,f.outOf (H.arr (l.src.proj U)),by exact on_iff.mpr ⟨Eq.trans (src_outOf f (H.arr (l.src.proj U))) (Eq.trans (H.tgt_arr (l.src.proj U)) (congrArg (fun x => H.5 x) (tgt_proj l.src U))), Eq.trans (tgt_outOf f (H.arr (l.src.proj U))) (tgt_comp p l.iso)⟩,
      iso_outOf mf (by exact epi_arr H (epi_proj l.src U) (dom_all H (l.src.proj U).src) (dom_all H (l.src.proj U).tgt)) (by exact Eq.trans (Eq.trans (src_comp p l.iso) (Link.src_iso l)) (Eq.symm (Eq.trans (H.src_arr (l.src.proj U)) (congrArg (fun x => H.5 x) (src_proj l.src U))))) ?_⟩,rfl⟩
    rw [← H.cut_kerT,ker_proj u,d]
end TestOnGen
namespace ExtendsAlong
variable {H : D.Map E} [H.Total] [H.PP] {j : C.Map D} [j.PP]
  {F : C.Map E} [F.PP]

theorem reflects [j.Spans] [j.CutSurj] [F.Reflects]
    (h : H.ExtendsAlong j F) : H.Reflects := by
  apply H.reflects_of_generators j
  intro X d U V u v
  obtain ⟨U,u',rfl⟩ := j.cut_surj d u
  obtain ⟨V,v',rfl⟩ := j.cut_surj d v
  rw [h.cut X d _ u',h.cut X d _ v', F.cut_le_cut (h.dom d) u' v']
  exact fun e => j.cut_mono e

theorem cutSurj [j.Spans] [F.CutSurj]
    (h : H.ExtendsAlong j F) : H.CutSurj := by
  apply H.cutSurj_of_generators j
  intro X d V v
  rw [h.ob X d] at v
  obtain ⟨U,u,rfl⟩ := F.cut_surj (h.dom d) v
  exact ⟨j.cut U,by exact cut_le_full j d u,h.cut X d _ u⟩

theorem isEquiv [D.Ab] [j.Total] [j.Spans] [j.CutSurj] [F.Embeds] [F.Spans]
    (h : H.ExtendsAlong j F) : H.IsEquiv := by
  have := h.cutSurj
  refine { toCutSurj := this, toReflects := h.reflects, toEssSurj := ?_ }
  apply H.essSurj_of_generators F
  intro X _
  rw [← h.ob X (by exact dom_all j X)]
  exact ⟨⟨j.ob X,_,by exact dom_all H (j.ob X),(H.ob (j.ob X)).id,by exact on_iff.mpr ⟨src_id (H.ob (j.ob X)), tgt_id (H.ob (j.ob X))⟩,by exact iso_id (H.ob (j.ob X))⟩,rfl⟩
end ExtendsAlong
section Sim
variable [B.Tensor] [C.Tensor] [D.Tensor] [E.Tensor]

def IsoCompatible (F G : C.Map D) [F.PP] [F.Sym] [G.PP] [G.Sym] : Prop :=
  ∃ η : F.Trans G, η.IsIso ∧ η.Monoidal ∧ η.Respects
namespace IsoCompatible
variable {F G H : C.Map D} [F.PP] [F.Sym] [G.PP] [G.Sym] [H.PP] [H.Sym]

theorem trans : F.IsoCompatible G → G.IsoCompatible H → F.IsoCompatible H := by
  rintro ⟨η,i,m,r⟩ ⟨θ,j,n,s⟩
  exact ⟨θ.comp η, j.comp i,n.comp m,s.comp r⟩

theorem symm [F.Total] : F.IsoCompatible G → G.IsoCompatible F := by
  rintro ⟨η,i,m,r⟩
  exact ⟨η.inv i (fun _ _ => by (expose_names; exact dom_all F x)), Trans.isIso_inv i _,m.inv i _,r.inv i _⟩

theorem pre (K : B.Map C) [K.PP] [K.Sym] :
    F.IsoCompatible G → (F.comp K).IsoCompatible (G.comp K) := by
  rintro ⟨η,i,m,r⟩
  exact ⟨η.pre K,i.pre K,m.pre K,r.pre K⟩

theorem post (K : D.Map E) [K.PP] [K.Sym] :
    F.IsoCompatible G → (K.comp F).IsoCompatible (K.comp G) := by
  rintro ⟨η,i,m,r⟩
  exact ⟨η.post K (i.postDom K),i.post _ _,m.post _ _,r.post _ _⟩

theorem of_matches
    (dom : ∀ X, F.Dom X → G.Dom X)
    (ob : ∀ X, F.Dom X → F.ob X = G.ob X)
    (arr : ∀ f : C.Arr, F.Dom f.src → F.Dom f.tgt → F.arr f = G.arr f)
    (cut : ∀ X, F.Dom X → ∀ U, U ≤ X.full → F.cut U = G.cut U)
    (unit : F.unit = G.unit)
    (split : ∀ X Y, F.Dom X → F.Dom Y → F.split X Y = G.split X Y) :
    F.IsoCompatible G := by
  have i := Trans.isId_ofEq dom ob arr
  exact ⟨_,i.isIso,i.monoidal unit split,i.respects cut⟩

theorem assoc (K : D.Map E) (G : C.Map D) (F : B.Map C)
    [K.PP] [K.Sym] [G.PP] [G.Sym] [F.PP] [F.Sym] :
    ((K.comp G).comp F).IsoCompatible (K.comp (G.comp F)) :=
  of_matches (fun _ => (assoc_dom K G F _).mp)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (assoc_unit ..) (fun _ _ => assoc_split K G F)

theorem id_comp (F : C.Map D) [F.PP] [F.Sym] :
    (D.idMap.comp F).IsoCompatible F :=
  of_matches (fun _ h => h.1)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (inclusion_comp_unit _ F) (fun _ _ _ _ => inclusion_comp_split _ F _ _)
end IsoCompatible

theorem ExtendsAlong.isoCompatible
    {H : D.Map E} [H.PP] [H.Sym] {j : C.Map D} [j.PP] [j.Sym]
    {F : C.Map E} [F.PP] [F.Sym] (h : H.ExtendsAlong j F) (s : H.ExtendsSymAlong j F) :
    (H.comp j).IsoCompatible F :=
  .of_matches (fun _ d => h.dom d.1) (fun _ d => h.ob _ d.1)
    (fun _ d e => h.arr _ d.1 e.1) (fun _ d => h.cut _ d.1) s.unit
    (fun _ _ d e => s.split _ _ d.1 e.1)

theorem IsoCompatible.quasi_comp {G : B.Map D} [G.Total] [G.PP] [G.Sym] [G.IsEquiv]
    {i : C.Map B} [i.Total] [i.PP] [i.Sym]
    {j : C.Map D} [j.PP] [j.Sym] (h : (G.comp i).IsoCompatible j) :
    (G.quasi.comp j).IsoCompatible i := by
  have q : (G.quasi.comp G).IsoCompatible B.idMap :=
    ⟨G.quasiSource,G.isIso_quasiSource,G.monoidal_quasiSource,G.respects_quasiSource⟩
  exact (h.symm.post G.quasi).trans <|
    (assoc G.quasi G i).symm.trans <| (q.pre i).trans (id_comp i)
end Sim
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.AbelTheory

theorem extendUpToIso [AbelTheory] {C D E : Sheet}
    [C.Tensor] [C.Rectangle] [C.FlatRects]
    [D.Ab] [D.Tensor] [D.Rectangle] [D.RightExact]
    [E.Ab] [E.Tensor] [E.Rectangle] [E.RightExact]
    (j : C.Map D) [j.Total] [j.PP] [j.Embeds] [j.Spans] [j.Sym] [j.Rect] [j.FlatImage]
    (F : C.Map E) [F.Total] [F.PP] [F.Sym] [F.Rect] [F.FlatImage] :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.PP) (_ : H.Sym) (η : (H.comp j).Trans F),
      η.IsIso ∧ η.Monoidal ∧ η.Respects := by
  obtain ⟨B,_,_,_,_,i,_,_,_,_,_,_,_,_,_,inj,_⟩ := tensor C
  obtain ⟨G,_,_,g⟩ := extend i j inj.injOn (by intros; (expose_names; exact Map.dom_all j X))
  obtain ⟨K,_,_,k⟩ := extend i F inj.injOn (by intros; (expose_names; exact Map.dom_all F X))
  obtain ⟨_,gs⟩ := extend_sym g
  obtain ⟨_,ks⟩ := extend_sym k
  have := g.isEquiv
  refine ⟨K.comp G.quasi,inferInstance,inferInstance,inferInstance,?_⟩
  exact (Map.IsoCompatible.assoc K G.quasi j).trans <|
    ((g.isoCompatible gs).quasi_comp.post K).trans (k.isoCompatible ks)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.AbelTheory
end
end

-- Cat.Abel.UpToService.lean
section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet

theorem abelUpToTheory [AbelTheory] : AbelUpToTheory where
  extend j _ _ _ _ _ _ k _ _ _ _ := AbelTheory.extendUpToIso j k
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end

-- Cat.Tensor.IsoFib.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D : Sheet}

class IsoFib (F : C.Map D) : Prop where
  lift {X : C.Ob} {f : D.Arr} : f.src = F.ob X → f.Iso →
    ∃ g : C.Arr, g.src = X ∧ g.Iso ∧ F.arr g = f

theorem lift_iso (F : C.Map D) [F.IsoFib] {X : C.Ob} {f : D.Arr}
    (s : f.src = F.ob X) (i : f.Iso) :
    ∃ g : C.Arr, g.src = X ∧ g.Iso ∧ F.arr g = f :=
  IsoFib.lift s i
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end

-- Cat.Tensor.FreeReplacement.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
namespace Map
variable {C D A : Sheet}
variable [C.Ab] [C.Tensor] [C.Tag]
variable [D.Ab] [D.Tensor] [D.Tag]
variable [A.Ab] [A.Tensor] [A.Tag]
variable {F : C.Map D} [F.Sym]
variable {P : A.Map C} [P.Sym]
variable {F' : A.Map D} [F'.Sym]

structure IsAliasing (α : (F.comp P).Trans F') : Prop where
  isIso : α.IsIso
  monoidal : α.Monoidal
  realize {X : C.Ob} {Y : D.Ob} {h : D.Arr} :
    ((Sheet.Arr.On h (F.ob X) Y)) → h.Iso →
    ∃ Z, P.ob Z = X ∧ F'.ob Z = Y ∧ α.app Z = h
  lift {E : Sheet} [E.Ab] [E.Tensor] [E.Tag] [E.StrictZero] [E.FreeShape]
    {G : E.Map C} [G.Total] [G.PP] [G.Sym] [G.Strict]
    {H : E.Map D} [H.Total] [H.PP] [H.Sym] [H.Strict]
    (η : (F.comp G).Trans H) : η.IsIso → η.Monoidal →
    ∃ (J : E.Map A) (_ : J.Total) (_ : J.PP) (_ : J.Sym) (_ : J.Strict),
      P.comp J = G ∧ F'.comp J = H ∧ ∀ X, α.app (J.ob X) = η.app X
end Map

class FreeReplacement : Prop where
  exists_free (C : Sheet) [C.Ab] [C.Tensor] :
    ∃ (A : Sheet) (_ : A.Ab) (_ : A.Tensor) (_ : A.Tag)
      (_ : A.StrictZero) (_ : A.FreeShape)
      (P : A.Map C) (_ : P.Total) (_ : P.PP) (_ : P.Sym),
      P.IsEquiv
  aliasing {C D : Sheet}
    [C.Ab] [C.Tensor] [C.Tag] [C.StrictZero]
    [D.Ab] [D.Tensor] [D.Tag] [D.StrictZero]
    (F : C.Map D) [F.Total] [F.PP] [F.Sym] :
    ∃ (A : Sheet) (_ : A.Ab) (_ : A.Tensor) (_ : A.Tag)
      (_ : A.StrictZero) (_ : A.FreeShape)
      (P : A.Map C) (_ : P.Total) (_ : P.PP) (_ : P.Sym)
      (_ : P.Strict) (_ : P.IsEquiv) (_ : P.IsoFib)
      (F' : A.Map D) (_ : F'.Total) (_ : F'.PP) (_ : F'.Sym)
      (_ : F'.Strict) (_ : F'.IsoFib)
      (α : (F.comp P).Trans F'),
      Map.IsAliasing α
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Tensor.ShapeFree.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Shape
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Shape
variable {C : Sheet} [C.Ab] [C.Tensor] [C.Tag]
variable {ι : Type 1}

structure IsHom (S T : C.Shape) (p : S.Lab → T.Lab) : Prop where
  obj (a) : T.obj (p a) = S.obj a
  one : p 1 = 1
  mul (a b) : p (a*b) = p a * p b
  zero : p S.zero = T.zero
  plus (a b) : p (S.plus a b) = T.plus (p a) (p b)
  tag (a r) : p (S.tag a r) = T.tag (p a) r
  sub (a u) : p (S.sub a u) = T.sub (p a) u
  quot (a u) : p (S.quot a u) = T.quot (p a) u

structure Projective (T : C.Shape) (gen : ι → T.Lab) : Prop where
  lift (S : C.Shape) (p : S.Lab → T.Lab) (l : ι → S.Lab) :
    S.IsHom T p → (∀ i, p (l i) = gen i) →
    ∃ f, T.IsHom S f ∧ (∀ a, p (f a) = a) ∧ ∀ i, f (gen i) = l i
namespace TermModel

inductive Word (C : Sheet) (ι : Type 1)
  | gen : ι → Word C ι
  | one
  | mul : Word C ι → Word C ι → Word C ι
  | zero
  | plus : Word C ι → Word C ι → Word C ι
  | tag : Word C ι → ℝ → Word C ι
  | sub : Word C ι → C.Cut → Word C ι
  | quot : Word C ι → C.Cut → Word C ι

structure Test (g : ι → C.Ob) where
  S : C.Shape
  val : ι → S.Lab
  obj (i) : S.obj (val i) = g i
variable {g : ι → C.Ob} (t : Test g)

def eval : Word C ι → t.S.Lab
  | .gen i => t.val i
  | .one => 1
  | .mul a b => eval a * eval b
  | .zero => t.S.zero
  | .plus a b => t.S.plus (eval a) (eval b)
  | .tag a r => t.S.tag (eval a) r
  | .sub a u => t.S.sub (eval a) u
  | .quot a u => t.S.quot (eval a) u

theorem obj_eval (s : Test g) (a : Word C ι) :
    t.S.obj (eval t a) = s.S.obj (eval s a) := by
  induction a <;> simp [eval, Test.obj, obj_one, obj_mul, obj_zero, obj_plus,
    obj_tag, obj_sub, obj_quot, *]

def Q (g : ι → C.Ob) := Quot (fun a b => ∀ t : Test g, eval t a = eval t b)

def cl (g : ι → C.Ob) (a : Word C ι) : Q g := Quot.mk _ a

def read : Q g → t.S.Lab := Quot.lift (eval t) (fun _ _ h => h t)

theorem ext {a b : Q g} (h : ∀ t : Test g, read t a = read t b) : a = b := by
  induction a using Quot.inductionOn
  induction b using Quot.inductionOn
  exact Quot.sound h

instance : One (Q g) := ⟨cl g .one⟩

instance : Mul (Q g) :=
  ⟨Quot.map₂ Word.mul (fun _ _ _ h t => by rw [eval, eval, h t])
    (fun _ _ _ h t => by rw [eval, eval, h t])⟩

def zero (g : ι → C.Ob) : Q g := cl g .zero

def plus : Q g → Q g → Q g :=
  Quot.map₂ Word.plus (fun _ _ _ h t => by rw [eval, eval, h t])
    (fun _ _ _ h t => by rw [eval, eval, h t])

def tag (a : Q g) (r : ℝ) : Q g :=
  Quot.map (fun b => b.tag r) (fun _ _ h t => by rw [eval, eval, h t]) a

def sub (a : Q g) (u : C.Cut) : Q g :=
  Quot.map (fun b => b.sub u) (fun _ _ h t => by rw [eval, eval, h t]) a

def quot (a : Q g) (u : C.Cut) : Q g :=
  Quot.map (fun b => b.quot u) (fun _ _ h t => by rw [eval, eval, h t]) a
variable (a b : Q g)

theorem read_one : read t 1 = 1 := rfl

theorem read_mul : read t (a*b) = read t a * read t b := by
  induction a using Quot.inductionOn
  induction b using Quot.inductionOn
  rfl

theorem read_zero : read t (zero g) = t.S.zero := rfl

theorem read_plus : read t (plus a b) = t.S.plus (read t a) (read t b) := by
  induction a using Quot.inductionOn
  induction b using Quot.inductionOn
  rfl

theorem read_tag (r) : read t (tag a r) = t.S.tag (read t a) r := by
  induction a using Quot.inductionOn; rfl

theorem read_sub (u) : read t (sub a u) = t.S.sub (read t a) u := by
  induction a using Quot.inductionOn; rfl

theorem read_quot (u) : read t (quot a u) = t.S.quot (read t a) u := by
  induction a using Quot.inductionOn; rfl

instance : Monoid (Q g) where
  one_mul _ := ext (fun t => by rw [read_mul, read_one, one_mul])
  mul_one _ := ext (fun t => by rw [read_mul, read_one, mul_one])
  mul_assoc _ _ _ := ext (fun t => by simp only [read_mul, mul_assoc])
variable [C.StrictZero]

def base (g : ι → C.Ob) : Test g where
  S := {
    Lab := C.Ob
    obj X := X
    zero := 0
    plus X Y := (Sheet.HasPlus.plus X Y)
    tag := Ob.tag
    sub := Ob.sub
    quot := Ob.quot
    obj_one := rfl
    obj_mul _ _ := rfl
    obj_zero := rfl
    obj_plus _ _ := rfl
    obj_tag _ _ := rfl
    obj_sub _ _ := rfl
    obj_quot _ _ := rfl
    eq_zero _ h := h
    commute_tag X Y _ _ h := (Ob.tag_apart X Y h).commute
    sub_inf := Ob.sub_inf
    quot_inf := Ob.quot_inf
    sub_full X := Ob.sub_full X
    quot_bot X := Ob.quot_bot X
  }
  val := g
  obj _ := rfl

def obj : C.Ob := read (base g) a

theorem obj_read : t.S.obj (read t a) = obj a := by
  induction a using Quot.inductionOn
  exact obj_eval t (base g) _

def shape (g : ι → C.Ob) : C.Shape where
  Lab := Q g
  obj a := TermModel.obj a
  zero := zero g
  plus := plus
  tag := tag
  sub := sub
  quot := quot
  obj_one := rfl
  obj_mul := read_mul (base g)
  obj_zero := rfl
  obj_plus := read_plus (base g)
  obj_tag := read_tag (base g)
  obj_sub := read_sub (base g)
  obj_quot := read_quot (base g)
  eq_zero _ h := ext (fun t => t.S.eq_zero _ ((obj_read t _).trans h))
  commute_tag a b _ _ h := by
    apply ext
    intro t
    simp only [read_mul, read_tag]
    exact (t.S.commute_tag _ _ h).eq
  sub_inf _ _ := ext (fun t => by rw [read_sub, read_sub, ← obj_read t, Shape.sub_inf])
  quot_inf _ _ := ext (fun t => by rw [read_quot, read_quot, ← obj_read t, quot_inf])
  sub_full _ := ext (fun t => by rw [read_sub, ← obj_read t, sub_full])
  quot_bot _ := ext (fun _ => by rw [read_quot, quot_bot])

theorem isHom : (shape g).IsHom t.S (read t) :=
  ⟨fun a => obj_read t a, read_one t, read_mul t, read_zero t, read_plus t,
    read_tag t, read_sub t, read_quot t⟩

theorem read_section (p : t.S.Lab → (shape g).Lab) (hp : t.S.IsHom (shape g) p)
    (hl : ∀ i, p (t.val i) = cl g (.gen i)) :
    p (read t a) = a := by
  induction a using Quot.inductionOn with
  | _ w =>
    change p (eval t w) = cl g w
    induction w <;>
      simp only [eval, hp.one, hp.mul, hp.zero, hp.plus, hp.tag, hp.sub, hp.quot, *] <;>
      rfl
end TermModel
open TermModel in
theorem exists_projective [C.StrictZero] (g : ι → C.Ob) :
    ∃ (S : C.Shape) (gen : ι → S.Lab), (∀ i, S.obj (gen i) = g i) ∧ S.Projective gen := by
  refine ⟨shape g, fun i => cl g (.gen i), fun _ => rfl, ⟨?_⟩⟩
  intro S p l hp hl
  have h (i : ι) : S.obj (l i) = g i := by rw [← hp.obj, hl]; rfl
  let t : Test g := ⟨S, l, h⟩
  exact ⟨read t, isHom t, fun a => read_section t a p hp hl, fun _ => rfl⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Shape
end
end

-- Cat.Tensor.TagLift.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
variable {D : Sheet} [D.Tensor]

structure TagData {ι : Type 1} [Monoid ι] (obj : ι → D.Ob) (split : ι → ι → D.Arr) where
  tag : ι → ℝ → ι
  enter : ι → ℝ → D.Arr
  enter_on (a r) : (Sheet.Arr.On (enter a r) (obj a) (obj (tag a r)))
  enter_iso (a r) : (enter a r).Iso
  comm (a b) {r s} : r ≠ s → tag a r * tag b s = tag b s * tag a r
  swap (a b) {r s} : r ≠ s →
    (Sheet.Arr.comp ((obj (tag a r)).swap (obj (tag b s))) (split (tag a r) (tag b s))) = split (tag b s) (tag a r)
namespace Map
variable {C : Sheet} [C.Tensor] (F : C.Map D) [F.Total] [F.PP] [F.Sym] [F.Embeds]
variable (t : TagData F.ob F.split)

abbrev liftTag (t : TagData F.ob F.split) : C.Tag where
  tagged := t.tag
  enter X r := F.liftArr X (t.tag X r) (t.enter X r)
  enter_on X r := by exact on_iff.mpr ⟨src_liftArr F X (t.tag X r) (t.enter X r), tgt_liftArr F X (t.tag X r) (t.enter X r)⟩
  enter_iso X r := by rw [← F.iso_arr_iffT, F.arr_liftArrT (t.enter_on X r)]; exact t.enter_iso X r
  apart X Y {r s} h := by
    have c := t.comm X Y h
    unfold Apart
    apply (F.arr_injT (by exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_swap (t.tag X r) (t.tag Y s)) c) (Eq.symm (Eq.trans (src_id (t.tag X r * t.tag Y s)) c)), Eq.trans (tgt_swap (t.tag X r) (t.tag Y s)) (Eq.symm (Eq.trans (tgt_id (t.tag X r * t.tag Y s)) c))⟩)).mp
    have hi : (F.split (t.tag Y s) (t.tag X r)).Iso := by exact iso_split F (dom_all F (t.tag Y s)) (dom_all F (t.tag X r))
    apply hi.mono.cancel (by exact Eq.trans (Eq.trans (F.tgt_arr ((t.tag X r).swap (t.tag Y s))) (congrArg (fun x => F.5 x) (tgt_swap (t.tag X r) (t.tag Y s)))) (Eq.symm (src_split F (t.tag Y s) (t.tag X r)))) (by exact Eq.trans (Eq.trans (F.tgt_arr (t.tag X r * t.tag Y s).id) (congrArg (fun x => F.5 x) (Eq.trans (tgt_id (t.tag X r * t.tag Y s)) c))) (Eq.symm (src_split F (t.tag Y s) (t.tag X r))))
    (focus (rewrite [← F.split_swap, t.swap X Y h, F.arr_idT, comp_id]; rotate_left; exact Eq.trans (src_split F (t.tag Y s) (t.tag X r)) (Eq.symm (congrArg (fun x => F.5 x) c)); exact dom_all F (t.tag X r); exact dom_all F (t.tag Y s); try with_reducible rfl))

theorem liftTag_enter (X r) : let := F.liftTag t; F.arr (X.enter r) = t.enter X r :=
  F.arr_liftArrT (t.enter_on X r)
end Map

theorem exists_tagged_of_labels [D.Ab]
    {ι : Type 1} [Monoid ι] (obj : ι → D.Ob)
    (s : Map.Splits (fun _ => True) obj)
    (t : TagData obj s.split)
    (ess : ∀ X : D.Ob, ∃ i f, ((Sheet.Arr.On f (obj i) X)) ∧ f.Iso)
    (z : ι) (hz : (obj z).full = ⊥) :
    ∃ (C : Sheet) (_ : C.Ab) (_ : C.Tensor) (_ : C.Tag)
      (F : C.Map D) (_ : F.Total) (_ : F.PP) (_ : F.Sym) (_ : F.IsEquiv),
      (∀ i, (obj i).full = ⊥ → i = z) → C.StrictZero := by
  choose idx f hf using ess
  let r : D.Relabel ι := {
    ob := obj, zero := z, full_zero := hz
    plus i j := idx ((Sheet.HasPlus.plus (obj i) (obj j)))
    split i j := f ((Sheet.HasPlus.plus (obj i) (obj j)))
    on_split _ _ := (hf _).1
    iso_split _ _ := (hf _).2
  }
  have he : r.F.IsEquiv := r.isEquiv (fun X => ⟨_, _, hf X⟩)
  obtain ⟨d,hd⟩ := r.F.exists_normal_subData
  obtain ⟨q,hq⟩ := r.F.exists_normal_quotData
  let : r.sheet.Ab := { toReg := d.reg, toCoker := q.coker }
  let : Monoid r.sheet.Ob := inferInstanceAs (Monoid ι)
  let S : Map.Splits r.F.Dom r.F.ob := s
  let := S.liftTensor
  let := S.liftSym
  refine ⟨r.sheet, inferInstance, inferInstance, r.F.liftTag t, r.F,
    inferInstance, inferInstance, inferInstance, he, fun h => ?_⟩
  refine ⟨fun X hX => h X ?_, fun X => d.incl_full X (hd X).1 (hd X).2,
    fun X => q.proj_bot X (hq X).1 (hq X).2⟩
  change (r.F.ob X).full = ⊥
  rw [← r.F.cut_fullT, hX, r.F.cut_bot]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- Cat.Tensor.ShapeRelabel.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Shape
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
variable {C : Sheet} [C.Ab] [C.Tensor] [C.Tag] {ι : Type 1}

structure HasGenerators (g : ι → C.Ob) : Prop where
  section_lift (S : C.Shape) (l : ι → S.Lab) : (∀ i, S.obj (l i) = g i) →
    ∃ f, S.IsSection f ∧ ∀ i, f (g i) = l i

theorem HasGenerators.freeShape {g : ι → C.Ob} (h : HasGenerators g) :
    C.FreeShape where
  split S surj := by
    choose l hl using fun i => surj (g i)
    obtain ⟨f,hf,_⟩ := h.section_lift S l hl
    exact ⟨f,hf⟩
namespace Shape
variable (S : C.Shape)

def r : C.Relabel S.Lab where
  ob := S.obj
  zero := S.zero
  plus := S.plus
  split a b := ((Sheet.HasPlus.plus (S.obj a) (S.obj b))).id
  full_zero := by rw [S.obj_zero, full_zero]
  on_split a b := by rw [S.obj_plus]; exact on_iff.mpr ⟨src_id (HasPlus.plus (S.obj a) (S.obj b)), tgt_id (HasPlus.plus (S.obj a) (S.obj b))⟩
  iso_split _ _ := by (expose_names; exact iso_id (HasPlus.plus (S.obj x) (S.obj x_1)))

def sd : S.r.F.SubData :=
  .ofStrict S.r.F S.sub (fun X u _ => S.obj_sub X u)

def qd : S.r.F.QuotData :=
  .ofStrict S.r.F S.quot (fun X u _ => S.obj_quot X u)

instance : S.r.sheet.Ab where
  toReg := S.sd.reg
  toCoker := S.qd.coker

instance [C.StrictZero] : S.r.sheet.StrictZero where
  eq_zero X h := by
    apply S.eq_zero
    apply Ob.full_eq_bot.mp
    change (S.r.F.ob X).full = ⊥
    rw [← S.r.F.cut_fullT, h, S.r.F.cut_bot]
  incl_full X := S.sd.incl_full X (S.sub_full X) (incl_full (S.r.F.ob X))
  proj_bot X := S.qd.proj_bot X (S.quot_bot X) (proj_bot (S.r.F.ob X))

local instance : Monoid S.r.sheet.Ob := S.monoid

def splits : Map.Splits S.r.F.Dom S.r.F.ob :=
  S.r.F.strictSplits S.obj_one S.obj_mul

instance : S.r.sheet.Tensor := S.splits.liftTensor

instance : S.r.F.Sym := S.splits.liftSym

def t : TagData S.obj S.r.F.split where
  tag := S.tag
  enter a r := (S.obj a).enter r
  enter_on _ _ := by rw [S.obj_tag]; (expose_names; exact on_iff.mpr ⟨src_enter (S.obj x) x_1, tgt_enter (S.obj x) x_1⟩)
  enter_iso _ _ := by (expose_names; exact iso_enter (S.obj x) x_1)
  comm a b _ _ h := (S.commute_tag a b h).eq
  swap a b r s h := by
    change (Sheet.Arr.comp _ ((S.obj _ * S.obj _).id)) = (S.obj _ * S.obj _).id
    (focus (rewrite [S.obj_tag, S.obj_tag, comp_id]; rotate_left; exact src_swap ((S.obj a).tag r) ((S.obj b).tag s); try with_reducible rfl))
    have ap := tag_apart (S.obj a) (S.obj b) h
    rw [ap, ap.commute.eq]

instance : S.r.sheet.Tag := S.r.F.liftTag S.t

instance : S.r.F.Strict where
  toStrictAdd := S.r.strictAdd S.obj_zero (fun _ _ => rfl)
  toStrictSub := S.sd.strictSub (fun _ _ _ => rfl)
  toStrictQuot := S.qd.strictQuot (fun _ _ _ => rfl)
  toStrictMul := S.r.F.strictSplits_strictMul S.obj_one S.obj_mul
  enter X r _ := S.r.F.liftTag_enter S.t X r
variable (X : S.r.sheet.Ob) (u : C.Cut)

def back : S.r.sheet.Cut :=
  S.r.F.liftCut X (u ⊓ (S.obj X).full)

theorem cut_back : S.r.F.cut (S.back X u) = u ⊓ (S.obj X).full :=
  S.r.F.cut_liftCutT inf_le_right

theorem back_inf : S.back X (u ⊓ (S.obj X).full) = S.back X u := by
  rw [back, back, inf_assoc, inf_idem]

theorem back_le : S.back X u ≤ X.full := by unfold back; exact Map.liftCut_le_full (r S).F X (u ⊓ (S.obj X).full)

theorem back_cut {v : S.r.sheet.Cut} (hv : v ≤ X.full) :
    S.back X (S.r.F.cut v) = v := by
  have h : _ ≤ (S.obj X).full := S.r.F.cut_le_fullT hv
  rw [back, inf_of_le_left h, S.r.F.liftCut_cutT hv]

theorem back_full : S.back X (S.obj X).full = X.full := by
  have := S.back_cut X le_rfl
  rw [S.r.F.cut_fullT] at this
  exact this

theorem back_bot : S.back X ⊥ = ⊥ := by
  have := S.back_cut X bot_le
  rwa [S.r.F.cut_bot] at this

theorem sub_back : X.sub (S.back X u) = S.sub X u :=
  (S.sd.sub_eq (S.back_le X u)).trans (by rw [S.cut_back]; exact S.sub_inf X u)

theorem quot_back : X.quot (S.back X u) = S.quot X u :=
  (S.qd.quot_eq (S.back_le X u)).trans (by rw [S.cut_back]; exact S.quot_inf X u)
variable (K : S.r.sheet.Shape)

def push : C.Shape where
  Lab := K.Lab
  obj a := S.obj (K.obj a)
  zero := K.zero
  plus := K.plus
  tag := K.tag
  sub a u := K.sub a (S.back (K.obj a) u)
  quot a u := K.quot a (S.back (K.obj a) u)
  obj_one := by rw [K.obj_one]; exact S.obj_one
  obj_mul _ _ := by rw [K.obj_mul]; exact S.obj_mul ..
  obj_zero := by rw [K.obj_zero]; exact S.obj_zero
  obj_plus _ _ := by rw [K.obj_plus]; exact S.obj_plus ..
  obj_tag _ _ := by rw [K.obj_tag]; exact S.obj_tag ..
  obj_sub _ _ := by erw [K.obj_sub, S.sub_back, S.obj_sub]
  obj_quot _ _ := by erw [K.obj_quot, S.quot_back, S.obj_quot]
  eq_zero a h := K.eq_zero a (S.eq_zero _ h)
  commute_tag a b _ _ h := K.commute_tag a b h
  sub_inf _ _ := by rw [S.back_inf]
  quot_inf _ _ := by rw [S.back_inf]
  sub_full _ := by rw [S.back_full, K.sub_full]
  quot_bot _ := by rw [S.back_bot, K.quot_bot]

theorem push_hom : (S.push K).IsHom S K.obj where
  obj _ := rfl
  one := K.obj_one
  mul := K.obj_mul
  zero := K.obj_zero
  plus := K.obj_plus
  tag := K.obj_tag
  sub _ _ := (K.obj_sub ..).trans (S.sub_back ..)
  quot _ _ := (K.obj_quot ..).trans (S.quot_back ..)

theorem section_of_push {f : S.r.sheet.Ob → K.Lab} (hf : S.IsHom (S.push K) f)
    (h : ∀ X, K.obj (f X) = X) : K.IsSection f where
  obj := h
  one := hf.one
  mul := hf.mul
  zero := hf.zero
  plus := hf.plus
  tag := hf.tag
  sub X v := by
    have e : f (S.sub X (S.r.F.cut (v ⊓ X.full))) =
      K.sub (f X) (S.back (K.obj (f X)) (S.r.F.cut (v ⊓ X.full))) := hf.sub ..
    rw [← S.sub_back, h, S.back_cut X inf_le_right, Ob.sub_inf] at e
    exact e.trans (by simpa only [h] using K.sub_inf (f X) v)
  quot X v := by
    have e : f (S.quot X (S.r.F.cut (v ⊓ X.full))) =
      K.quot (f X) (S.back (K.obj (f X)) (S.r.F.cut (v ⊓ X.full))) := hf.quot ..
    rw [← S.quot_back, h, S.back_cut X inf_le_right, Ob.quot_inf] at e
    exact e.trans (by simpa only [h] using K.quot_inf (f X) v)

theorem hasGenerators {gen : ι → S.r.sheet.Ob} (hp : S.Projective gen) :
    HasGenerators gen where
  section_lift L l hl := by
    obtain ⟨f,hf,h,g⟩ := hp.lift (S.push L) L.obj l (S.push_hom L) hl
    exact ⟨f, S.section_of_push L hf h, g⟩
end Shape

theorem exists_free_generators [C.StrictZero] (g : ι → C.Ob) (hg : Function.Surjective g) :
    ∃ (A : Sheet) (_ : A.Ab) (_ : A.Tensor) (_ : A.Tag) (_ : A.StrictZero)
      (P : A.Map C) (_ : P.Total) (_ : P.PP) (_ : P.Sym) (_ : P.Strict) (_ : P.IsEquiv)
      (gen : ι → A.Ob),
      (∀ i, P.ob (gen i) = g i) ∧ HasGenerators gen := by
  obtain ⟨S, gen, ho, hp⟩ := Shape.exists_projective g
  have he : S.r.F.IsEquiv := by
    apply S.r.isEquiv_of_surjective
    intro X
    obtain ⟨i, rfl⟩ := hg X
    exact ⟨gen i, ho i⟩
  exact ⟨S.r.sheet, inferInstance, inferInstance, inferInstance, inferInstance, S.r.F,
    inferInstance, inferInstance, inferInstance, inferInstance, he, gen, ho, S.hasGenerators hp⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Tensor.TagTuple.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

structure TagTuple (D : Sheet) [D.Tensor] where
  supp : Finset ℝ
  col : ℝ → D.Ob
  off {r} : r ∉ supp → col r = 1
namespace TagTuple
variable {D : Sheet} [D.Tensor] (a b : TagTuple D)
theorem ext {x y : TagTuple D} (hs : x.supp = y.supp) (hc : x.col = y.col) : x = y := by
  cases x
  cases y
  congr

instance : One (TagTuple D) := ⟨⟨∅, fun _ => 1, fun _ => rfl⟩⟩

instance : Mul (TagTuple D) where
  mul a b := ⟨a.supp ∪ b.supp, fun i => a.col i * b.col i, fun h => by
    obtain ⟨h₁,h₂⟩ := Finset.notMem_union.mp h
    rw [a.off h₁, b.off h₂, one_mul]⟩

@[simp] theorem supp_one : (1 : TagTuple D).supp = ∅ := rfl

@[simp] theorem supp_mul : (a*b).supp = a.supp ∪ b.supp := rfl

@[simp] theorem col_one : (1 : TagTuple D).col = fun _ => 1 := rfl

@[simp] theorem col_mul : (a*b).col = fun i => a.col i * b.col i := rfl

instance : Monoid (TagTuple D) where
  one_mul _ := by apply TagTuple.ext <;> simp
  mul_one _ := by apply TagTuple.ext <;> simp
  mul_assoc _ _ _ := by apply TagTuple.ext <;> simp [mul_assoc, Finset.union_assoc]

def obj : D.Ob := a.supp.sort.ten a.col

def split : D.Arr := unzipWord (a*b).supp.sort a.col b.col

theorem ten_filter (l : List ℝ) {s : Finset ℝ} (ha : a.supp ⊆ s) :
    (l.filter (· ∈ s)).ten a.col = l.ten a.col := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : i ∈ s
    · simp [h, ih]
    · simp [h, ih, a.off (mt (@ha i) h)]

theorem unzip_filter (l : List ℝ) {s : Finset ℝ}
    (ha : a.supp ⊆ s) (hb : b.supp ⊆ s) :
    unzipWord (l.filter (· ∈ s)) a.col b.col = unzipWord l a.col b.col := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : i ∈ s
    · simp [h, unzipWord_cons, ten_filter a l ha, ten_filter b l hb, ih]
    · simp [h, unzipWord_cons, ih, a.off (mt (@ha i) h), b.off (mt (@hb i) h), id_one]

theorem sort_sub {s t : Finset ℝ} (h : s ⊆ t) : s.sort = t.sort.filter (· ∈ s) := by
  apply s.sortedLT_sort.pairwise.eq_of_mem_iff (t.sortedLT_sort.pairwise.filter _)
  intro i
  simp only [Finset.mem_sort, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun hi => ⟨h hi, hi⟩, And.right⟩

theorem obj_eq {s : Finset ℝ} (ha : a.supp ⊆ s) :
    a.obj = s.sort.ten a.col := by
  rw [obj, sort_sub ha, ten_filter a _ (by exact fun _ h => h)]

theorem split_eq {s : Finset ℝ} (ha : a.supp ⊆ s) (hb : b.supp ⊆ s) :
    a.split b = unzipWord s.sort a.col b.col := by
  rw [split, supp_mul, sort_sub (Finset.union_subset ha hb)]
  exact unzip_filter a b _ Finset.subset_union_left Finset.subset_union_right

def splits : Map.Splits (fun _ => True) (obj (D := D)) where
  dom_one := trivial
  dom_mul _ _ := trivial
  unit := 1
  split := split
  unit_on := by simp [obj]
  split_on a b := by
    rw [a.obj_eq (s := a.supp ∪ b.supp) Finset.subset_union_left,
        b.obj_eq (s := a.supp ∪ b.supp) Finset.subset_union_right]
    exact unzipWord_on ..
  unit_iso := by exact iso_one
  split_iso _ _ _ _ := iso_unzipWord ..
  split_one_mul a _ := by simp [split, obj]
  split_mul_one a _ := by simp [split, obj]
  split_assoc a b c _ _ _ := by
    let s := a.supp ∪ b.supp ∪ c.supp
    have ha : a.supp ⊆ s := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
    have hb : b.supp ⊆ s := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
    have hc : c.supp ⊆ s := Finset.subset_union_right
    rw [a.obj_eq ha, c.obj_eq hc, a.split_eq b ha hb, b.split_eq c hb hc,
        (a*b).split_eq c (Finset.union_subset ha hb) hc,
        a.split_eq (b*c) ha (Finset.union_subset hb hc)]
    exact unzipWord_assoc ..

theorem comm (h : ∀ i, (a.col i).Apart (b.col i)) : a*b = b*a :=
  TagTuple.ext (Finset.union_comm ..) (funext fun i => (h i).commute.eq)

theorem swap (h : ∀ i, (a.col i).Apart (b.col i)) :
    (Sheet.Arr.comp (a.obj.swap b.obj) (a.split b)) = b.split a := by
  have key (l : List ℝ) :
      l.ten (fun i => (a.col i).swap (b.col i)) =
      (l.ten (fun i => b.col i * a.col i)).id := by
    induction l with
    | nil => simp [id_one]
    | cons i l ih =>
      rw [List.ten_cons, List.ten_cons, ih, h i, (h i).commute.eq, ← id_mul]
  have ha : a.supp ⊆ a.supp ∪ b.supp := Finset.subset_union_left
  have hb : b.supp ⊆ a.supp ∪ b.supp := Finset.subset_union_right
  (focus (rewrite [a.obj_eq ha, b.obj_eq hb, a.split_eq b ha hb, b.split_eq a hb ha, unzipWord_swap, key, comp_id]; rotate_left; exact src_unzipWord ((a.supp ∪ b.supp).sort fun a b => a ≤ b) b.col a.col; try with_reducible rfl))

def single (X : D.Ob) (r : ℝ) : TagTuple D where
  supp := {r}
  col i := if i = r then X else 1
  off h := ite_eq_right (by simpa using h)

theorem obj_single (X : D.Ob) (r : ℝ) : (single X r).obj = X := by
  simp [obj, single]

theorem apart_single (X Y : D.Ob) {r s : ℝ} (h : r ≠ s) (i : ℝ) :
    ((single X r).col i).Apart ((single Y s).col i) := by
  by_cases e : i = r
  · subst i; simp [single, h]
  · simp [single, e]

def t : TagData (obj (D := D)) splits.split where
  tag a r := single a.obj r
  enter a _ := a.obj.id
  enter_on _ _ := by rw [obj_single]; (expose_names; exact on_iff.mpr ⟨src_id x.obj, tgt_id x.obj⟩)
  enter_iso _ _ := by (expose_names; exact iso_id x.obj)
  comm _ _ _ _ h := comm _ _ (apart_single _ _ h)
  swap _ _ _ _ h := swap _ _ (apart_single _ _ h)
end TagTuple
open TagTuple in
theorem exists_tagged (D : Sheet) [D.Ab] [D.Tensor] :
    ∃ (C : Sheet) (_ : C.Ab) (_ : C.Tensor) (_ : C.Tag)
      (F : C.Map D) (_ : F.Total) (_ : F.PP) (_ : F.Sym),
      F.IsEquiv := by
  obtain ⟨C,ca,ct,cg,F,ft,fp,fs,e,_⟩ := D.exists_tagged_of_labels
    obj splits t
    (fun X => ⟨single X 0, X.id, by rw [obj_single]; exact on_iff.mpr ⟨src_id X, tgt_id X⟩, by exact iso_id X⟩)
    (single 0 0) (by rw [obj_single, full_zero])
  exact ⟨C,ca,ct,cg,F,ft,fp,fs,e⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Tensor.TagZero.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr

structure Keep (D : Sheet) where
  obj : D.Ob
  zero : obj.full = ⊥ → obj = 0
namespace Keep
variable {D : Sheet} (X Y : D.Ob) (a : Keep D)
theorem ext {x y : Keep D} (h : x.obj = y.obj) : x = y := by
  cases x
  cases y
  congr

instance : Zero (Keep D) := ⟨⟨0, fun _ => rfl⟩⟩
open Classical in
def q : Keep D := if h : X.full = ⊥ then 0 else ⟨X, fun e => (h e).elim⟩

theorem q_zero (h : X.full = ⊥) : q X = 0 := dite_eq_left h

theorem q_ne (h : X.full ≠ ⊥) : (q X).obj = X := by rw [q, dite_eq_right h]

theorem q_obj : q a.obj = a := by
  by_cases h : a.obj.full = ⊥
  · rw [q_zero _ h]; exact Keep.ext (a.zero h).symm
  · exact Keep.ext (q_ne _ h)
open Classical in
def π : D.Arr :=
  if (q X).obj = X then X.id else (q X).obj.zero X

theorem π_id (h : (q X).obj = X) : π X = X.id := ite_eq_left h

theorem π_obj : π a.obj = a.obj.id := π_id _ (by rw [q_obj])

theorem src_π : (π X).src = (q X).obj := by rw [π]; split <;> (first | (expose_names; exact Eq.trans (src_id X) (Eq.symm h)) | exact src_zero (q X).obj X)

theorem tgt_π : (π X).tgt = X := by rw [π]; split <;> (first | exact tgt_id X | exact tgt_zero (q X).obj X)

theorem iso_π : (π X).Iso := by
  by_cases h : X.full = ⊥
  · constructor
    · exact le_bot_iff.mp ((π X).ker_le_full.trans
        (by rw [src_π, q_zero _ h]; exact full_zero.le))
    · exact le_antisymm (π X).im_le_full (by rw [tgt_π, h]; exact bot_le)
  · rw [π_id _ (q_ne _ h)]; exact iso_id X

theorem eq_π {f : D.Arr} (h : X.full = ⊥) (t : f.Par (π X)) : f = π X := by
  apply Arr.ext t.src t.tgt
  intro x
  have hf := f.apply_mem x
  have hg := (π X).apply_mem x
  rw [t.tgt] at hf
  rw [tgt_π, h, Cut.mem_bot] at hf hg
  exact hf.trans hg.symm
variable [D.Tensor]

theorem q_left : q ((q X).obj * Y) = q (X * Y) := by
  by_cases h : X.full = ⊥
  · rw [q_zero _ h, q_zero _ (full_mul_of_bot_left h Y)]
    exact q_zero _ (full_mul_of_bot_left full_zero _)
  · rw [q_ne _ h]

theorem q_right : q (X * (q Y).obj) = q (X * Y) := by
  by_cases h : Y.full = ⊥
  · rw [q_zero _ h, q_zero _ (full_mul_of_bot_right X h)]
    exact q_zero _ (full_mul_of_bot_right _ full_zero)
  · rw [q_ne _ h]

instance : Monoid (Keep D) where
  one := q 1
  mul a b := q (a.obj * b.obj)
  one_mul a := (q_left 1 a.obj).trans (by rw [one_mul, q_obj])
  mul_one a := (q_right a.obj 1).trans (by rw [mul_one, q_obj])
  mul_assoc a b c := by
    refine (q_left (a.obj * b.obj) c.obj).trans ?_
    rw [mul_assoc, ← q_right]
    rfl

theorem q_mul : q (X * Y) = q X * q Y :=
  ((q_left ..).trans (q_right ..)).symm

theorem π_left : (Sheet.Arr.comp (π X * Y.id) (π ((q X).obj * Y))) = π (X * Y) := by
  by_cases h : X.full = ⊥
  · have := congrArg obj (q_left X Y)
    exact eq_π _ (full_mul_of_bot_left h Y) (by exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (π X * Y.id) (π ((q X).obj * Y))) (Eq.trans (src_π ((q X).obj * Y)) this)) (Eq.symm (src_π (X * Y))), Eq.trans (Eq.trans (tgt_comp (π X * Y.id) (π ((q X).obj * Y))) (Eq.trans (tgt_mul (π X) Y.id) (Eq.trans (congrArg (fun x => x * Y.id.tgt) (tgt_π X)) (congrArg (fun x => X * x) (tgt_id Y))))) (Eq.symm (tgt_π (X * Y)))⟩)
  · (focus (rewrite [π_id _ (q_ne _ h), q_ne _ h, ← id_mul, id_comp]; rotate_left; exact tgt_π (X * Y); try with_reducible rfl))

theorem π_right : (Sheet.Arr.comp (X.id * π Y) (π (X * (q Y).obj))) = π (X * Y) := by
  by_cases h : Y.full = ⊥
  · have := congrArg obj (q_right X Y)
    exact eq_π _ (full_mul_of_bot_right X h) (by exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (X.id * π Y) (π (X * (q Y).obj))) (Eq.trans (src_π (X * (q Y).obj)) this)) (Eq.symm (src_π (X * Y))), Eq.trans (Eq.trans (tgt_comp (X.id * π Y) (π (X * (q Y).obj))) (Eq.trans (tgt_mul X.id (π Y)) (Eq.trans (congrArg (fun x => x * (π Y).tgt) (tgt_id X)) (congrArg (fun x => X * x) (tgt_π Y))))) (Eq.symm (tgt_π (X * Y)))⟩)
  · (focus (rewrite [π_id _ (q_ne _ h), q_ne _ h, ← id_mul, id_comp]; rotate_left; exact tgt_π (X * Y); try with_reducible rfl))

theorem π_mul : (Sheet.Arr.comp (π X * π Y) (π ((q X).obj * (q Y).obj))) = π (X * Y) := by
  (focus (rewrite [← π_left X Y, ← π_right (q X).obj Y, ← comp_assoc, ← comp_mul_comp, comp_id, id_comp]; rotate_left; exact tgt_π Y; exact src_π X; exact Eq.trans (tgt_id (q X).obj) (Eq.symm (src_π X)); exact Eq.trans (tgt_π Y) (Eq.symm (src_id Y)); try with_reducible rfl))

def splits : Map.Splits (fun _ => True) (obj (D := D)) where
  dom_one := trivial
  dom_mul _ _ := trivial
  unit := π 1
  split a b := π (a.obj * b.obj)
  unit_on := ⟨src_π _, tgt_π _⟩
  split_on _ _ := ⟨src_π _, tgt_π _⟩
  unit_iso := iso_π _
  split_iso _ _ _ _ := iso_π _
  split_one_mul a _ := (π_left 1 a.obj).trans (by rw [one_mul, π_obj])
  split_mul_one a _ := (π_right a.obj 1).trans (by rw [mul_one, π_obj])
  split_assoc a b c _ _ _ := by
    refine (π_left (a.obj * b.obj) c.obj).trans ?_
    rw [mul_assoc, ← π_right]
    rfl

theorem swap (h : X.Apart Y) :
    (Sheet.Arr.comp ((q X).obj.swap (q Y).obj) (splits.split (q X) (q Y))) =
      splits.split (q Y) (q X) := by
  change (Sheet.Arr.comp _ (π ((q X).obj * (q Y).obj))) = π ((q Y).obj * (q X).obj)
  have hi : (π Y * π X).Iso := by exact Iso.mul (iso_π Y) (iso_π X)
  apply hi.mono.cancel (by exact Eq.trans (Eq.trans (tgt_comp ((q X).obj.swap (q Y).obj) (π ((q X).obj * (q Y).obj))) (tgt_swap (q X).obj (q Y).obj)) (Eq.symm (Eq.trans (src_mul (π Y) (π X)) (Eq.trans (congrArg (fun x => x * (π X).src) (src_π Y)) (congrArg (fun x => (q Y).obj * x) (src_π X)))))) (by exact Eq.trans (tgt_π ((q Y).obj * (q X).obj)) (Eq.symm (Eq.trans (src_mul (π Y) (π X)) (Eq.trans (congrArg (fun x => x * (π X).src) (src_π Y)) (congrArg (fun x => (q Y).obj * x) (src_π X))))))
  have hX : (Sheet.Arr.On (π X) ((q X).obj) X) := by exact on_iff.mpr ⟨src_π X, tgt_π X⟩
  have hY : (Sheet.Arr.On (π Y) ((q Y).obj) Y) := by exact on_iff.mpr ⟨src_π Y, tgt_π Y⟩
  (focus (rewrite [← comp_assoc, ← swap_nat_on hX hY, comp_assoc, π_mul, π_mul, h, id_comp, h.commute.eq]; rotate_left; exact tgt_π (X * Y); try with_reducible rfl))

def t [D.Tag] : TagData (obj (D := D)) splits.split where
  tag a r := q (a.obj.tag r)
  enter a r := (Sheet.Arr.comp ((π (a.obj.tag r)).inv) (a.obj.enter r))
  enter_on _ _ := by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_comp (π (x.obj.tag x_1)).inv (x.obj.enter x_1)) (src_enter x.obj x_1), Eq.trans (tgt_comp (π (x.obj.tag x_1)).inv (x.obj.enter x_1)) (Eq.trans (tgt_inv (π (x.obj.tag x_1))) (src_π (x.obj.tag x_1)))⟩)
  enter_iso _ _ := by (expose_names; exact Iso.comp (Iso.inv (iso_π (x.obj.tag x_1))) (iso_enter x.obj x_1) (Eq.trans (tgt_enter x.obj x_1) (Eq.symm (Eq.trans (src_inv (π (x.obj.tag x_1))) (tgt_π (x.obj.tag x_1))))))
  comm a b _ _ h := by
    rw [← q_mul, ← q_mul, (tag_apart a.obj b.obj h).commute.eq]
  swap _ _ _ _ h := swap _ _ (tag_apart _ _ h)
end Keep
open Keep in
theorem exists_tagged_strictZero (D : Sheet) [D.Ab] [D.Tensor] [D.Tag] :
    ∃ (C : Sheet) (_ : C.Ab) (_ : C.Tensor) (_ : C.Tag) (_ : C.StrictZero)
      (F : C.Map D) (_ : F.Total) (_ : F.PP) (_ : F.Sym),
      F.IsEquiv := by
  obtain ⟨C,ca,ct,cg,F,ft,fp,fs,e,h⟩ := D.exists_tagged_of_labels
    obj splits t
    (fun X => ⟨q X, π X, ⟨src_π _, tgt_π _⟩, iso_π _⟩)
    0 full_zero
  exact ⟨C,ca,ct,cg,h (fun i hi => Keep.ext (i.zero hi)),F,ft,fp,fs,e⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Tensor.FreeProvider.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr
namespace Map
variable {A C D : Sheet} {F : C.Map D} {P : A.Map C} {F' : A.Map D}

def Realizes (α : (F.comp P).Trans F') : Prop :=
  ∀ {X : C.Ob} {Y : D.Ob} {h : D.Arr},
    ((Sheet.Arr.On h (F.ob X) Y)) → h.Iso → ∃ Z, P.ob Z = X ∧ F'.ob Z = Y ∧ α.app Z = h
variable [P.Total] [P.PP] [P.IsEquiv]

theorem left_isoFib (α : (F.comp P).Trans F') (r : Realizes α) : P.IsoFib where
  lift {X f} s i := by
    obtain ⟨Y, h, _⟩ := r (h := (F.ob f.tgt).id) (X := f.tgt) (Y := F.ob f.tgt) (by exact on_iff.mpr ⟨src_id (F.ob f.tgt), tgt_id (F.ob f.tgt)⟩) (by exact iso_id (F.ob f.tgt))
    have on : (Sheet.Arr.On f (P.ob X) (P.ob Y)) := by exact on_iff.mpr ⟨s, Eq.symm h⟩
    obtain ⟨g, w, e⟩ := P.arr_surjT on
    exact ⟨g, w.src, (P.iso_arr_iffT g).mp (e.symm ▸ i), e⟩
variable [F.Total]

theorem right_isoFib (α : (F.comp P).Trans F') (r : Realizes α) (ai : α.IsIso) :
    F'.IsoFib where
  lift {X f} s i := by
    obtain ⟨Y, h, k, p⟩ := r (X := P.ob X) (h := (Sheet.Arr.comp f (α.app X))) (Y := f.tgt) (by exact on_iff.mpr ⟨Eq.trans (src_comp f (α.app X)) (Eq.trans (Trans.src_app α X) (comp_ob F P X)), tgt_comp f (α.app X)⟩) (by exact Iso.comp i (Trans.IsIso.iso_app ai ((comp_dom F P X).mpr ⟨dom_all P X, dom_all F (P.ob X)⟩)) (Eq.trans (Trans.tgt_app α X) (Eq.symm s)))
    have on : (Sheet.Arr.On ((P.ob X).id) (P.ob X) (P.ob Y)) := by exact on_iff.mpr ⟨src_id (P.ob X), Eq.trans (tgt_id (P.ob X)) (Eq.symm h)⟩
    obtain ⟨g, w, e⟩ := P.arr_surjT on
    refine ⟨g, w.src, (P.iso_arr_iffT g).mp (by rw [e]; exact iso_id (P.ob X)), ?_⟩
    have hi : (α.app X).Iso := by exact Trans.IsIso.iso_app ai ((comp_dom F P X).mpr ⟨dom_all P X, dom_all F (P.ob X)⟩)
    apply hi.epi.cancel (by exact Eq.trans (Trans.tgt_app α X) (Eq.symm (Eq.trans (F'.src_arr g) (congrArg (fun x => F'.5 x) (on_iff.mp w).left)))) (by exact Eq.trans (Trans.tgt_app α X) (Eq.symm s))
    (focus (rewrite [α.natural_on w, comp_arr, e, F.arr_idT, p, comp_id]; rotate_left; exact Eq.trans (src_comp f (α.app X)) (Eq.trans (Trans.src_app α X) (comp_ob F P X)); exact (comp_dom F P X).mpr ⟨dom_all P X, dom_all F (P.ob X)⟩; exact (comp_dom F P Y).mpr ⟨dom_all P Y, dom_all F (P.ob Y)⟩; try with_reducible rfl))
variable [A.Tensor] [C.Tensor] [D.Tensor]
variable [F.Sym] [P.Sym] [F'.Sym] [F'.Total]

theorem isAliasing
    [A.Ab] [A.Tag] [A.StrictZero] [C.Ab] [C.Tag] [D.Ab] [D.Tag]
    [P.Strict] [F'.PP] [F'.Strict]
    (α : (F.comp P).Trans F') (r : Realizes α) (ai : α.IsIso) (am : α.Monoidal) :
    IsAliasing α where
  isIso := ai
  monoidal := am
  realize s i := r s i
  lift := by
    intro E _ _ _ _ _ G _ _ _ _ H _ _ _ _ η i m
    obtain ⟨J, jt, jp, js, u, ui, um, e⟩ :
        ∃ (J : E.Map A) (_ : J.Total) (_ : J.PP) (_ : J.Sym)
          (u : (P.comp J).Trans G),
          u.IsId ∧ u.Monoidal ∧ ∀ X, α.app (J.ob X) = η.app X := by
      choose z h k p using fun X =>
        r (X := G.ob X) (Y := H.ob X) (η.on X) (by exact Trans.IsIso.iso_app i ((comp_dom F G X).mpr ⟨dom_all G X, dom_all F (G.ob X)⟩))
      let d : G.LiftData P :=
        ⟨fun X => ⟨z X, G.ob X, by exact dom_all P (z X), (P.ob (z X)).id, by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_id (P.ob (z X))) (h X)) (Eq.symm (h X)), Eq.trans (tgt_id (P.ob (z X))) (h X)⟩, by exact iso_id (P.ob (z X))⟩, fun _ => rfl⟩
      refine ⟨d.lift, inferInstance, inferInstance, inferInstance, d.compare,
        ?_, d.monoidal_compare, p⟩
      intro X _
      (focus (rewrite [LiftData.compare_app]; rotate_left; (expose_names; exact (LiftData.dom_lift d X).mp ((comp_dom P d.lift X).mp h_1).left); try with_reducible rfl)); rfl
    obtain ⟨v, vi, vm⟩ : ∃ v : (F'.comp J).Trans H, v.IsId ∧ v.Monoidal := by
      let a : ((F.comp P).comp J).Trans (F.comp (P.comp J)) :=
        .ofEq (fun _ _ => by (expose_names; exact (comp_dom F (comp P J) x).mpr ⟨(comp_dom P J x).mpr ⟨((comp_dom (comp F P) J x).mp h).left, ((comp_dom F P (J.ob x)).mp ((comp_dom (comp F P) J x).mp h).right).left⟩, dom_all F ((comp P J).ob x)⟩)) (fun _ _ => rfl) (fun _ _ _ => rfl)
      have a₀ : a.IsId := Trans.isId_ofEq _ _ _
      have a₁ := a₀.monoidal (assoc_unit ..) (fun _ _ => assoc_split _ _ _)
      let d := (u.post F (fun _ _ => by (expose_names; exact dom_all F (G.ob x)))).comp a
      have d₀ : d.IsId := (ui.post _ _).comp a₀
      have d₁ : d.Monoidal := (um.post ..).comp a₁
      refine ⟨(η.comp d).comp ((α.pre J).inv (ai.pre J) (fun _ _ => by (expose_names; exact (comp_dom (comp F P) J x).mpr ⟨((comp_dom F' J x).mp h).left, (comp_dom F P (J.ob x)).mpr ⟨dom_all P (J.ob x), dom_all F (P.ob (J.ob x))⟩⟩))), ?_,
        (m.comp d₁).comp ((am.pre J).inv ..)⟩
      intro X _
      (focus (rewrite [Trans.comp_app, Trans.inv_app, Trans.pre_app, Trans.comp_app, ← e, d₀.app, comp_id, Iso.comp_inv, Trans.tgt_app, comp_ob]; rotate_left; exact Trans.IsIso.iso_app ai ((comp_dom F P (J.ob X)).mpr ⟨dom_all P (J.ob X), dom_all F (P.ob (J.ob X))⟩); exact Eq.trans (Eq.trans (Trans.src_app α (J.ob X)) (comp_ob F P (J.ob X))) (Eq.symm (Eq.trans (comp_ob (comp F P) J X) (comp_ob F P (J.ob X)))); (expose_names; exact (comp_dom (comp F P) J X).mpr ⟨((comp_dom F' J X).mp h).left, (comp_dom F P (J.ob X)).mpr ⟨dom_all P (J.ob X), dom_all F (P.ob (J.ob X))⟩⟩); try with_reducible rfl))
    obtain ⟨K, kt, kp, ks, k,ε, ii, _, h⟩ := J.strictify _
      (Shape.Closed.and (u.constraint_closed ui.isIso um) (v.constraint_closed vi.isIso vm))
      (fun X => ⟨J.link X, by exact src_link J (dom_all J X),
        by (focus (rewrite [Trans.Constraint, iso_link, P.arr_idT, ui.app, src_link, comp_ob]; rotate_left; exact dom_all J X; exact (comp_dom P J (link J X).src).mpr ⟨(link J X).dom, dom_all P (J.ob (link J X).src)⟩; exact dom_all J X; try with_reducible rfl)),
        by (focus (rewrite [Trans.Constraint, iso_link, F'.arr_idT, vi.app, src_link, comp_ob]; rotate_left; exact dom_all J X; exact (comp_dom F' J (link J X).src).mpr ⟨(link J X).dom, dom_all F' (J.ob (link J X).src)⟩; exact dom_all J X; try with_reducible rfl))⟩)
    obtain ⟨left, l⟩ := u.square ii (fun X => (h X).1)
    obtain ⟨right, q⟩ := v.square ii (fun X => (h X).2)
    refine ⟨K, kt, kp, ks, k, left, right, fun X => ?_⟩
    have p : P.ob (K.ob X) = G.ob X := congrArg (fun T => T.ob X) left
    have n := α.natural_on (ε.on X) (by exact (comp_dom F P (J.ob X)).mpr ⟨dom_all P (J.ob X), dom_all F (P.ob (J.ob X))⟩) (by exact (comp_dom F P (K.ob X)).mpr ⟨dom_all P (K.ob X), dom_all F (P.ob (K.ob X))⟩)
    (focus (rewrite [q, vi.app, id_comp, comp_arr, l, ui.app', F.arr_idT, comp_id, e] at n; rotate_left; exact Eq.trans (Trans.src_app α (K.ob X)) (Eq.trans (comp_ob F P (K.ob X)) (congrArg (fun x => F.5 x) p)); exact (comp_dom P J X).mpr ⟨dom_all J X, dom_all P (J.ob X)⟩; exact Eq.trans (Trans.tgt_app α (J.ob X)) (Eq.symm (comp_ob F' J X)); exact (comp_dom F' J X).mpr ⟨dom_all J X, dom_all F' (J.ob X)⟩; try with_reducible rfl))
    exact n.symm
end Map

theorem freeReplacement : FreeReplacement where
  exists_free C _ _ := by
    obtain ⟨D, da, dt, dg, F, ft, fp, fs, fe⟩ := exists_tagged C
    obtain ⟨E, ea, et, eg, ez, G, gt, gp, gs, ge⟩ := exists_tagged_strictZero D
    obtain ⟨A, aa, at', ag, az, P, pt, pp, ps, pk, pe, _, _, h⟩ :=
      exists_free_generators (fun X : E.Ob => X) (fun X => ⟨X, rfl⟩)
    exact ⟨A, aa, at', ag, az, h.freeShape, (F.comp G).comp P,
      inferInstance, inferInstance, inferInstance, inferInstance⟩
  aliasing := by
    intro C D _ _ _ _ _ _ _ _ F _ _ _
    obtain ⟨A, aa, at', ag, az, P, pt, pp, ps, pk, pe, gen, hg, h⟩ :=
      exists_free_generators (fun k : F.Link => k.src) (fun X => ⟨F.link X, by exact Map.src_link F (Map.dom_all F X)⟩)
    let onGen : F.Link → (F.comp P).Link := fun k =>
      ⟨gen k, k.tgt, by exact (Map.comp_dom F P (gen k)).mpr ⟨Map.dom_all P (gen k), Map.dom_all F (P.ob (gen k))⟩, k.iso, by rw [Map.comp_ob, hg]; exact k.iso_on, k.isIso⟩
    obtain ⟨s, hs, w⟩ : ∃ s : (F.comp P).Section, s.IsStrict ∧ ∀ k, s.l (gen k) = onGen k := by
      obtain ⟨l, hl, w⟩ := h.section_lift (F.comp P).linkShape onGen (fun _ => rfl)
      exact ⟨_, (F.comp P).isStrict_of_shape hl, w⟩
    have r : Map.Realizes s.compare := by
      intro X Y f t i
      let k : F.Link := ⟨X, Y, by exact Map.dom_all F X, f, t, i⟩
      exact ⟨gen k, hg k,
        by rw [s.ob_replace, w],
        by (focus (rewrite [s.compare_app, w]; rotate_left; exact (Map.comp_dom F P (gen k)).mpr ⟨Map.dom_all P (gen k), Map.dom_all F (P.ob (gen k))⟩; try with_reducible rfl))⟩
    have k := s.strict hs
    exact ⟨A, aa, at', ag, az, h.freeShape, P, pt, pp, ps, pk, pe, Map.left_isoFib _ r,
      s.replace, inferInstance, inferInstance, inferInstance, k,
      Map.right_isoFib _ r s.isIso_compare,
      s.compare, Map.isAliasing _ r s.isIso_compare s.monoidal_compare⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Hub.Compare.GenericSpec.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log
variable {I : Type 1} {W V : Coh} {A : W.Anchors I} {B : V.Anchors I}

structure Comparison.GenericVia (P : Comparison A B) (g : W.G.Map V.G) [g.PP] where
  iso : Expr I → V.G.Arr
  on (x) : (Sheet.Arr.On (iso x) (g.ob (A.host x)) (B.host x))
  isIso (x) : (iso x).Iso
  one : iso 1 = 1
  plus (x y) : iso ((Sheet.HasPlus.plus x y)) = (Sheet.HasPlus.plus (iso x) (iso y))
  mul (x y) : iso (x * y) = iso x * iso y
  cut {x U} : U ≤ A.top x → (iso x).map (g.cut U) = P.cut x U

class GenericViaTheory : Prop where
  generic {I : Type 1} {W V : Coh} [W.Strict] [W.Metric] [W.Trimmed] [W.G.FreeShape]
      [V.Strict] [V.Metric]
      {A : W.Anchors I} {B : V.Anchors I}
      (P : Comparison A B) :
    A.Covers →
    ∃ (g : W.G.Map V.G) (_ : g.Total) (_ : g.PP) (_ : g.Sym) (_ : g.Strict),
      (∀ X, (g.ob X).rk = X.rk) ∧ Nonempty (P.GenericVia g)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- Cat.Builder.Display.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
namespace Seed
open Sheet
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]

structure Display (s : Seed P Cut) (C : Sheet) where
  obj : O → C.Ob
  arr {A B} : Hom A B → C.Arr
  cut {A} : Cut A → C.Cut
  arr_on {A B} (f : Hom A B) : (Sheet.Arr.On (arr f) (obj A) (obj B))
  arr_id (A) : arr (P.id A) = (obj A).id
  arr_comp {A B D} (g : Hom B D) (f : Hom A B) : arr (P.comp g f) = (Sheet.Arr.comp (arr g) (arr f))
  arr_add {A B} (f g : Hom A B) : arr (f + g) = arr f + arr g
  cut_top (A) : cut (⊤ : Cut A) = (obj A).full
  cut_bot (A) : cut (⊥ : Cut A) = ⊥
  cut_inf {A} (u v : Cut A) : cut (u ⊓ v) = cut u ⊓ cut v
  cut_map {A B} (f : Hom A B) (u) : cut (s.map f u) = (arr f).map (cut u)
  cut_comap {A B} (f : Hom A B) (v) : cut (s.comap f v) = (arr f).comap (cut v)
namespace Display
variable {s : Seed P Cut} {C : Sheet} (F : Display s C)

structure Strict : Prop where
  obj_plus (A B) : F.obj (P.plus A B) = (Sheet.HasPlus.plus (F.obj A) (F.obj B))
  arr_inl (A B) : F.arr (P.inl A B) = (F.obj A).inl (F.obj B)
  arr_inr (A B) : F.arr (P.inr A B) = (F.obj A).inr (F.obj B)
  arr_fst (A B) : F.arr (P.fst A B) = (F.obj A).fst (F.obj B)
  arr_snd (A B) : F.arr (P.snd A B) = (F.obj A).snd (F.obj B)

structure ExactCopy : Prop where
  cut_le {A} (u v : Cut A) : F.cut u ≤ F.cut v ↔ u ≤ v
  cut_surj {A} {U} (h : U ≤ (F.obj A).full) : ∃ u : Cut A, F.cut u = U

structure Simulation : Prop extends F.Strict, F.ExactCopy where
  obj_bij : Function.Bijective F.obj

def Intersection : Prop :=
  ∀ ⦃A⦄ (v : Cut A) (S : Set (Cut A)),
    (∀ u, (∀ w ∈ S, u ≤ w) → u ≤ v) →
      ∀ x ∈ (F.obj A).full, (∀ w ∈ S, x ∈ F.cut w) → x ∈ F.cut v
end Display
end Seed
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- Cat.Builder.Relates.lean
section
section
noncomputable section
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
namespace Seed.Display
universe u v w
variable {O : Type u} {Hom : O → O → Type v} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type w}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}
  {C D : Sheet} (F : Display s C)
  (G : Display s D)

structure Relates (H : C.Map D) [H.PP] : Prop where
  ob (A) : H.ob (F.obj A) = G.obj A
  arr {A B} (f : Hom A B) : H.arr (F.arr f) = G.arr f
  cut {A} (u : Cut A) : H.cut (F.cut u) = G.cut u
variable {F G} {H : C.Map D} [H.PP]

theorem Relates.ob_zero (h : F.Relates G H) {Z} (f : F.obj Z = 0) (g : G.obj Z = 0) :
    H.ob 0 = 0 := by rw [← f, h.ob, g]

theorem Relates.strictAdd (h : F.Relates G H) (f : F.Simulation) (g : G.Strict)
    (z : H.ob 0 = 0) : H.StrictAdd where
  zero := z
  fst X Y _ _ := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    obtain ⟨B,rfl⟩ := f.obj_bij.2 Y
    rw [← f.arr_fst, h.arr, g.arr_fst, h.ob, h.ob]
  snd X Y _ _ := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    obtain ⟨B,rfl⟩ := f.obj_bij.2 Y
    rw [← f.arr_snd, h.arr, g.arr_snd, h.ob, h.ob]

theorem Relates.embeds (h : F.Relates G H) (f : F.Simulation) (g : G.ExactCopy) :
    H.Embeds where
  le_of {X} _ _ _ hu hv := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    obtain ⟨u,rfl⟩ := f.cut_surj hu
    obtain ⟨v,rfl⟩ := f.cut_surj hv
    rw [h.cut, h.cut, g.cut_le, f.cut_le]
    exact id
  cut_surj X _ V hv := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    rw [h.ob] at hv
    obtain ⟨v,rfl⟩ := g.cut_surj hv
    refine ⟨_, ?_, h.cut v⟩
    rw [← F.cut_top, f.cut_le]
    exact le_top
end Seed.Display
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Builder
end
end
end

-- C03.Carpet.Simulate.Spec.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
open Builder Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet
variable {S : Studio} (P : Carpet S)
  {C D : Sheet}

structure Realizes (F : P.toSeed.Display C) [C.Tensor] [C.Rectangle] : Prop where
  obj_one : F.obj 1 = 1
  obj_mul (A B) : F.obj (A * B) = F.obj A * F.obj B
  arr_braid (A B) : F.arr (S.braid A B) = (F.obj A).swap (F.obj B)
  arr_tensor {A B C D} (f : S.Hom A B) (g : S.Hom C D) :
    F.arr (S.tensor f g) = F.arr f * F.arr g
  cut_right {A} (x : P.Cut A) (B) :
    F.cut (P.right x B) = F.cut x * (F.obj B).full

def PreservesLen (F : P.toSeed.Display C) [C.Length] : Prop :=
  ∀ ⦃A⦄ (x : P.Cut A), len (F.cut x) = len x

def HasSimulation : Prop :=
  ∃ (C : Sheet) (_ : C.Tensor) (_ : C.Rectangle) (_ : C.Length)
    (F : P.toSeed.Display C),
    C.PureRects ∧ C.Complete ∧ C.ProductLength ∧
    F.Simulation ∧ F.obj S.zero = 0 ∧ P.Realizes F ∧ P.PreservesLen F

def Universal : Prop :=
  ∀ {C D : Sheet}
    [C.Tensor] [C.Rectangle] [C.PureRects] [D.Tensor] [D.Rectangle] [D.PureRects]
    (F : P.toSeed.Display C) (G : P.toSeed.Display D),
    F.Simulation → P.Realizes F → P.Realizes G →
      ∃ (H : C.Map D) (_ : H.PP) (_ : H.Sym),
        H.Total ∧ H.StrictMul ∧ H.Rect ∧ F.Relates G H

class SimulationTheory : Prop where
  simulation {S : Studio} (P : Carpet S) : P.Pure → P.HasSimulation
  universal {S : Studio} (P : Carpet S) : P.Universal

theorem preservesLen_map
    [C.Length] [D.Length]
    {F : P.toSeed.Display C} {G : P.toSeed.Display D} {H : C.Map D} [H.PP]
    (h : F.Relates G H) (f : F.Simulation)
    (hf : P.PreservesLen F) (hg : P.PreservesLen G) :
    H.LengthPreserving where
  len_cut {X U} _ hu := by
    obtain ⟨A,rfl⟩ := f.obj_bij.2 X
    obtain ⟨x,rfl⟩ := f.cut_surj hu
    rw [h.cut, hf, hg]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Carpet
end
end
end

-- Cat.Cyl.Defs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet

abbrev cyl (C : Sheet) [C.Tensor] [C.Rectangle] (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  X.cross Y U V
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C03.Cyl.Defs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh

abbrev cyl (W : Coh) (A B : W.C.Ob) : W.G.Cut → W.G.Cut → W.G.Cut :=
  (W.η.ob A).cross (W.η.ob B)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Cyl.Saturation.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Reg
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} {A B : W.C.Ob}
section Generic

@[simp] theorem cyl_bot_left (A B : W.C.Ob) (Y : W.G.Cut) :
    W.cyl A B ⊥ Y = (W.η.ob A).full * Y :=
  Ob.cross_bot_left ..

@[simp] theorem cyl_bot_right (A B : W.C.Ob) (X : W.G.Cut) :
    W.cyl A B X ⊥ = X * (W.η.ob B).full :=
  Ob.cross_bot_right ..

theorem cyl_mono (A B : W.C.Ob) {X X' Y Y' : W.G.Cut}
    (hx : X ≤ X') (hy : Y ≤ Y') : W.cyl A B X Y ≤ W.cyl A B X' Y' :=
  Ob.cross_mono _ _ hx hy
variable {X X' Y Y' : W.G.Cut}

theorem cyl_inf_left (hx : X ≤ (W.η.ob A).full) (hx' : X' ≤ (W.η.ob A).full)
    (hy : Y ≤ (W.η.ob B).full) :
    W.cyl A B (X ⊓ X') Y = W.cyl A B X Y ⊓ W.cyl A B X' Y :=
  Ob.cross_inf_left hx hx' hy

theorem cyl_inf_right (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob B).full)
    (hy' : Y' ≤ (W.η.ob B).full) :
    W.cyl A B X (Y ⊓ Y') = W.cyl A B X Y ⊓ W.cyl A B X Y' :=
  Ob.cross_inf_right hx hy hy'

theorem cyl_sup_sup (A B : W.C.Ob) (X X' Y Y' : W.G.Cut) :
    W.cyl A B (X ⊔ X') (Y ⊔ Y') = W.cyl A B X Y ⊔ W.cyl A B X' Y' :=
  Ob.cross_sup_sup ..
variable [W.Strict]

theorem cyl_assoc (A B C : W.C.Ob) (X Y Z : W.G.Cut) :
    W.cyl (A * B) C (W.cyl A B X Y) Z = W.cyl A (B * C) X (W.cyl B C Y Z) := by
  unfold cyl
  rw [W.η.ob_mulT, W.η.ob_mulT, Ob.cross_assoc]

theorem cyl_full_left (A : W.C.Ob) (hy : Y ≤ (W.η.ob B).full) :
    W.cyl A B (W.η.ob A).full Y = (W.η.ob (A * B)).full := by
  rw [W.η.ob_mulT]
  exact Ob.cross_full_left _ hy

theorem cyl_full_right (hx : X ≤ (W.η.ob A).full) (B : W.C.Ob) :
    W.cyl A B X (W.η.ob B).full = (W.η.ob (A * B)).full := by
  rw [W.η.ob_mulT]
  exact Ob.cross_full_right hx _

theorem cyl_comm (h : A.Apart B) (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob B).full) :
    W.cyl A B X Y = W.cyl B A Y X :=
  (W.η.apart_obT h).cross_comm hx hy
end Generic
section Integral
variable {S T U V : W.C.Cut}

theorem Saturated.cross (hU : W.Saturated A U) (hV : W.Saturated B V) :
    W.Saturated (A * B) (A.cross B U V) := by
  have ker := (hU.bundle.mul hV.bundle).saturated_ker
    (show (Sheet.Arr.On (A.proj U * B.proj V) (A * B) (A.quot U * B.quot V)) by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_mul (A.proj U) (B.proj V)) (Eq.trans (congrArg (fun x => x * (B.proj V).src) (Ob.src_proj A U)) (congrArg (fun x => A * x) (Ob.src_proj B V))), Eq.trans (Arr.tgt_mul (A.proj U) (B.proj V)) (Eq.trans (congrArg (fun x => x * (B.proj V).tgt) (Ob.tgt_proj A U)) (congrArg (fun x => A.quot U * x) (Ob.tgt_proj B V)))⟩)
  rwa [(A.epi_proj U).ker_mul (B.epi_proj V), Ob.src_proj, Ob.src_proj,
       Ob.ker_proj hU.le, Ob.ker_proj hV.le] at ker

theorem Saturated.cross_inf_rectangle
    (hS : W.Saturated A S) (hT : W.Saturated B T) (hu : U ≤ S) (hv : V ≤ T) :
    A.cross B U V ⊓ (S * T) = U * T ⊔ S * V := by
  rw [Ob.cross, ← hS.exchange hT.le, ← inf_assoc,
      sup_inf_assoc_of_le _ (mul_le_mul_left hu _),
      inf_comm (A.full * V), hS.exchange (hv.trans hT.le),
      inf_comm, ← inf_sup_assoc_of_le _ (mul_le_mul' hS.le hv),
      inf_comm, hT.exchange' (hu.trans hS.le)]

theorem Saturated.bend
    (hU : W.Saturated A U) (hS : W.Saturated A S) (hu : U ≤ S)
    (hV : W.Saturated B V) (hT : W.Saturated B T) (hv : V ≤ T)
    (a : W.Bundle A) (b : W.Bundle B) :
    W.Saturated (A * B) (U * T ⊔ S * V) :=
  hS.cross_inf_rectangle hT hu hv ▸ (hU.cross hV).inf (hS.mul hT a b)

theorem Saturated.inf_bend (hU : W.Saturated A U)
    (hu : U ≤ S) (hS : S ≤ A.full) (hv : V ≤ T) (hT : T ≤ B.full) :
    U * T ⊓ S * V = U * V := by
  apply le_antisymm
  · exact (inf_le_inf (mul_le_mul_right hT _) (mul_le_mul_left hS _)).trans
      (hU.exchange (hv.trans hT)).le
  · exact le_inf (mul_le_mul_right hv _) (mul_le_mul_left hu _)
end Integral
variable [W.Strict] {X Y S T : W.G.Cut}

theorem cyl_le (hx : X ≤ (W.η.ob A).full) (hy : Y ≤ (W.η.ob B).full) :
    W.cyl A B X Y ≤ (W.η.ob (A * B)).full := by
  rw [W.η.ob_mulT]
  exact Ob.cross_le_full hx hy

theorem Host.cyl (hx : W.Host A X) (hy : W.Host B Y) :
    W.Host (A * B) (W.cyl A B X Y) :=
  ⟨hx.bundle.mul hy.bundle, cyl_le hx.le hy.le⟩
namespace Reg

theorem cyl (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.Reg (A * B) (W.cyl A B X Y) :=
  (hx.mul hy.bundle.reg_full).sup (hx.bundle.reg_full.mul hy)

theorem sat_bend (hx : W.Reg A X) (hS : W.Reg A S) (hu : X ≤ S)
    (hy : W.Reg B Y) (hT : W.Reg B T) (hv : Y ≤ T) :
    W.sat (A * B) (X * T ⊔ S * Y) =
      W.sat A X * W.sat B T ⊔ W.sat A S * W.sat B Y := by
  apply (hx.saturated.bend hS.saturated (hx.sat_mono hS hu)
      hy.saturated hT.saturated (hy.sat_mono hT hv) hx.bundle hy.bundle).sat_eq
  rw [W.η.cut_sup, hx.eta_mul_sat hT, hS.eta_mul_sat hy]

theorem deg_bend (hx : W.Reg A X) (hS : W.Reg A S) (hu : X ≤ S)
    (hy : W.Reg B Y) (hT : W.Reg B T) (hv : Y ≤ T) :
    W.deg (A * B) (X * T ⊔ S * Y) =
      W.deg (A * B) (X * T) + W.deg (A * B) (S * Y) - W.deg (A * B) (X * Y) := by
  unfold deg
  rw [hx.sat_bend hS hu hy hT hv, hx.sat_mul hT, hS.sat_mul hy, hx.sat_mul hy,
      eq_sub_iff_add_eq, add_comm]
  rw [← hx.saturated.inf_bend (hx.sat_mono hS hu) hS.saturated.le
      (hy.sat_mono hT hv) hT.saturated.le]
  exact W.charge.val ..

theorem sat_cyl (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.sat (A * B) (W.cyl A B X Y) = A.cross B (W.sat A X) (W.sat B Y) := by
  rw [Coh.cyl, Ob.cross, hx.sat_bend hx.bundle.reg_full hx.le hy hy.bundle.reg_full hy.le,
      W.sat_full, W.sat_full, Ob.cross]

theorem deg_cyl (hx : W.Reg A X) (hy : W.Reg B Y) :
    W.deg (A * B) (W.cyl A B X Y) =
      W.deg A X * (W.r B - len Y) + (W.r A - len X) * W.deg B Y
      + W.d A * len Y + len X * W.d B := by
  rw [Coh.cyl, Ob.cross, hx.deg_bend hx.bundle.reg_full hx.le hy hy.bundle.reg_full hy.le,
      hx.deg_mul_full hy.bundle, hy.deg_full_mul hx.bundle, hx.deg_mul hy]
  ring
end Reg
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- Hub.Compare.Subcarpet.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Anchors
open Sheet PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log Carpet Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable {W : Coh} {I : Type 1} (A : W.Anchors I) (M : Expr I → Set W.G.Cut)

structure Sublattices : Prop where
  le {x u} : u ∈ M x → u ≤ A.top x
  top (x) : A.top x ∈ M x
  bot (x) : ⊥ ∈ M x
  sup {x u v} : u ∈ M x → v ∈ M x → u ⊔ v ∈ M x
  inf {x u v} : u ∈ M x → v ∈ M x → u ⊓ v ∈ M x
  map {x y u} (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) : u ∈ M x → (A.arr f).map u ∈ M y
  right {x u} : u ∈ M x → ∀ y, u * A.top y ∈ M (x*y)
  closed (x) : IsClosed (M x)

def DenseIn : Prop :=
  ∀ x, M x ⊆ closure {u | u ∈ M x ∧ W.Reg (A.bun x) u}

structure Subcarpet (P : Carpet (studio I)) (v : P.View A) : Prop where
  range (x) : Set.range (v.cut (x := x)) = M x
  reg {x} (u : P.Cut x) : W.Reg (A.bun x) (v.cut u) → P.Reg u
  pure : P.Pure
  integral {x y} (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) : P.Integral f
  ready : A.DenseIn M → P.Ready
namespace Sublattices
open Split Tail
variable {x y : Expr I} {P : Carpet (studio I)}
section Reduce
variable [W.Strict]

private theorem fiber_id : gen (1 : W.C.Ob) = 1 := W.η.ob_one

private theorem target_id (x : Expr I) : target A 1 x = A.host x := by
  rw [target, fiber_id, mul_one]

private theorem arrow_id (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) : arrow A 1 f = A.arr f := by
  rw [arrow, fiber_id, Ob.id_one, mul_one]

private theorem right_id {u} (hu : u ≤ A.top x) (y) :
    Tail.right A 1 x u y = u * A.top y := by
  rw [Tail.right, fiber_id]
  simpa only [Ob.full_one, mul_one] using cyl_prod hu (le_rfl (a := (1 : W.G.Ob).full)) (A.host y)
end Reduce

theorem univ [W.Strict] :
    A.Sublattices (fun x => Set.Iic (A.top x)) where
  le h := h
  top _ := Set.mem_Iic.mpr le_rfl
  bot _ := Set.mem_Iic.mpr bot_le
  sup := fun h k => Set.mem_Iic.mpr (sup_le h k)
  inf := fun h _ => Set.mem_Iic.mpr (inf_le_left.trans h)
  map _ _ := A.map_le _ _
  right h _ := A.mul_le h le_rfl
  closed _ := isClosed_Iic
variable [W.Strict] {A M} (h : A.Sublattices M)
include h

theorem left {u} (hu : u ∈ M x) (y) : A.top y * u ∈ M (y*x) := by
  have e : A.arr (.swap x y) = (A.host x).swap (A.host y) := by
    simp [A.arr_eq, A.host_eq]
  have hu' := h.map (.swap x y) (h.right hu y)
  rwa [e, Ob.map_swap_mul (h.le hu) le_rfl] at hu'

private theorem stable : Stable A 1 M where
  top x := by rw [target_id]; exact h.top x
  le hu := by rw [target_id]; exact h.le hu
  bot := h.bot
  sup := h.sup
  inf := h.inf
  map _ hu := by rw [arrow_id]; exact h.map _ hu
  left _ hu := h.left hu _

theorem comap (f : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Log.Hom x y) {u} (hu : u ∈ M y) :
    (A.arr f).comap u ∈ M x := by
  rw [← arrow_id]; exact h.stable.comap f hu

private theorem stable_reg : Stable A 1 (fun x => {u | u ∈ M x ∧ W.Reg (A.bun x) u}) where
  top x := by
    rw [target_id]; exact ⟨h.top x, (A.bundle x).reg_full⟩
  le hu := h.stable.le hu.1
  bot x := ⟨h.bot x, (A.bundle x).reg_bot⟩
  sup hu hv := ⟨h.sup hu.1 hv.1, hu.2.sup hv.2⟩
  inf hu hv := ⟨h.inf hu.1 hv.1, hu.2.inf hv.2⟩
  map {x y} _ f hu := by
    rw [arrow_id]
    exact ⟨h.map _ hu.1, hu.2.map (A.bundle y) (Hom.on_eval _ f)⟩
  left {y} _ x hu := ⟨h.left hu.1 x, by
    rw [A.bun_mul]
    exact (A.bundle x).reg_full.mul hu.2⟩
variable [W.Metric]

private def system : TailData A 1 where
  bundle := W.bundle_one
  rk := by rw [fiber_id, Ob.rk_one]
  M := M
  N x := {u | u ∈ M x ∧ W.Reg (A.bun x) u}
  ms := h.stable
  ns := h.stable_reg
  sub := fun hu => hu.1
  closed := h.closed
  reg hu := by rw [mul_one]; exact hu.2
  usc x := by
    simp only [mul_one, Set.mem_ofPred, and_assoc]
    exact ((h.closed x).preimage continuous_fst).inter (Metric.closed (A.bundle x))

private def viewOf (v : Tail.View h.system P) : P.View A where
  cut := v.cut
  le q := h.le (v.mem q)
  top x := by rw [v.top, target_id]
  bot := v.bot
  inf := v.inf
  sup := v.sup
  map f q := by rw [v.map, arrow_id]
  comap f q := by rw [v.comap, arrow_id]
  right q y := by rw [v.right, right_id A (h.le (v.mem q))]
  len_cut := v.len_cut
  reg hq := ((v.reg _).mp hq).2
  deg {_} q _ := by rw [v.deg, mul_one]
end Sublattices
section FromView
variable [W.Strict] {A} {P : Carpet (studio I)} (u : P.View A)
include u

private theorem pure_of_view : P.Pure where
  len_box q r := by
    rw [← u.len_cut, ← u.len_cut q, ← u.len_cut r, u.box]
    exact Cut.len_mul (u.le _) (u.le _)

private theorem grid_of_view
    (reg : ∀ {x} (q : P.Cut x), W.Reg (A.bun x) (u.cut q) → P.Reg q) :
    P.Grid := by
  have regBox {x y} {q : P.Cut x} {r : P.Cut y} (hq : P.Reg q) (hr : P.Reg r) :
      P.Reg (P.box q r) :=
    reg _ (by rw [u.box, A.bun_mul]; exact (u.reg hq).mul (u.reg hr))
  refine ⟨regBox, ?_, ?_⟩
  · intro x y q r hq hr
    rw [← u.deg (regBox hq hr), u.box, A.bun_mul, (u.reg hq).deg_mul (u.reg hr),
      u.deg hq, u.deg hr, u.len_cut, u.len_cut]
    exact add_comm ..
  · intro x y q r hq hr
    have hrq : P.Reg (P.right q y) :=
      reg _ (by rw [u.right, A.bun_mul]; exact (u.reg hq).mul (A.bundle y).reg_full)
    have hlr : P.Reg (P.left x r) :=
      reg _ (by rw [u.left, A.bun_mul]; exact (A.bundle x).reg_full.mul (u.reg hr))
    rw [← u.deg ((P.full _).sup hrq hlr), ← u.deg hrq, ← u.deg hlr, ← u.deg (regBox hq hr),
      u.sup, u.box, u.right, u.left, A.bun_mul]
    exact (u.reg hq).deg_bend (A.bundle x).reg_full (u.le q) (u.reg hr)
      (A.bundle y).reg_full (u.le r)
end FromView
namespace Sublattices
open Split Tail
variable [W.Strict] [W.Metric]
variable {A M} (h : A.Sublattices M)

private theorem of_system {P : Carpet (studio I)} (v : Tail.View h.system P) :
    A.Subcarpet M P (h.viewOf v) := by
  have reg {x} (q : P.Cut x) (hr : W.Reg (A.bun x) ((h.viewOf v).cut q)) :
      P.Reg q := (v.reg q).mpr ⟨v.mem q, hr⟩
  have pure := pure_of_view (h.viewOf v)
  exact {
    range := fun x => Set.ext fun _ =>
      ⟨by rintro ⟨q, rfl⟩; exact v.mem q, fun h => v.surj h⟩
    reg := reg
    pure := pure
    integral := v.integral
    ready := v.ready pure (grid_of_view _ reg)
  }

theorem exists_subcarpet (h : A.Sublattices M) :
    ∃ P : Carpet (studio I), ∃ v : P.View A, A.Subcarpet M P v :=
  ⟨h.system.carpet, _, h.of_system (TailData.view _)⟩
end Sublattices

theorem exists_full_carpet [W.Strict] [W.Metric] :
    ∃ P : Carpet (studio I), P.Pure ∧ ∃ v : P.View A, v.Exact := by
  obtain ⟨P, v, hv⟩ := (Sublattices.univ A).exists_subcarpet
  refine ⟨P, hv.pure, v, ?_, hv.reg⟩
  intro x u hu
  change u ∈ Set.range (v.cut (x := x))
  exact (hv.range x).symm ▸ Set.mem_Iic.mpr hu
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Anchors
end
end
