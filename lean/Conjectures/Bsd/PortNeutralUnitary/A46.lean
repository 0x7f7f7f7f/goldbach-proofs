import Conjectures.Bsd.PortNeutralUnitary.A45

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.BSD.RADCOM.Split
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.RadcomMegaC07C08.Label (event_univ event_nonmeas event_compl event_inter law_apply)
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C08.Split.LiftBuild.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Filter Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Map Filter
namespace Lift
variable {C : Sheet}
section regular
open Sheet.Arr

theorem retract {i p s : C.Arr} (h : Exact i p) (m : i.Mono)
    (t : (Sheet.Arr.On s p.tgt p.src)) (e : (Sheet.Arr.comp p s) = p.tgt.id) :
    ∃ g : C.Arr, ((Sheet.Arr.On g i.tgt i.src)) ∧ (Sheet.Arr.comp g i) = i.src.id := by
  have mid := h.mid
  let d := p.src.id + (Sheet.Arr.comp ((-s)) p)
  have a : d.im ≤ i.im := by
    (focus (rewrite [h.eq, ← comp_eq_zero_iff]; rotate_left; exact Eq.trans (tgt_add p.src.id ((-s).comp p)) (Ob.tgt_id p.src); try with_reducible rfl))
    unfold d
    (focus (rewrite [comp_add, ← comp_assoc, comp_neg, e]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Ob.src_id p.src) (Eq.symm (src_comp (-s) p)), Eq.trans (Ob.tgt_id p.src) (Eq.symm (Eq.trans (tgt_comp (-s) p) (Eq.trans (tgt_neg s) (on_iff.mp t).right)))⟩; try with_reducible rfl))
    simp [add_neg_arr]
  refine ⟨d.into i, by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_into d i) (Eq.trans (src_add p.src.id ((-s).comp p)) (Ob.src_id p.src))) (Eq.symm mid), tgt_into d i⟩, ?_⟩
  apply m.cancel (by exact Eq.trans (tgt_comp (d.into i) i) (tgt_into d i)) (by exact Ob.tgt_id i.src)
  rw [← comp_assoc, comp_into m (by exact Eq.trans (Eq.trans (tgt_add p.src.id ((-s).comp p)) (Ob.tgt_id p.src)) (Eq.symm mid)) a]
  unfold d
  (focus (rewrite [add_comp, comp_assoc, (comp_eq_zero_iff mid).mpr h.eq.le, comp_zero, add_zero_arr, id_comp]; rotate_left; exact mid; exact par_iff.mpr ⟨Eq.trans (Ob.src_id p.src) (Eq.symm (src_comp (-s) p)), Eq.trans (Ob.tgt_id p.src) (Eq.symm (Eq.trans (tgt_comp (-s) p) (Eq.trans (tgt_neg s) (on_iff.mp t).right)))⟩; try with_reducible rfl))
  simp
variable [C.Ab] [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  [C.Complete] [C.Biexact]

theorem ampMono (h : EpiLift C) (f : C.Arr) (m : f.Mono) :
    ∃ (S : C.Ob) (g : C.Arr), S.rk = 1 ∧ ((Sheet.Arr.On g (f.tgt * S) (f.src * S))) ∧
      (Sheet.Arr.comp g ((f * S.id))) = (f.src * S).id := by
  let p := f.tgt.proj f.im
  have hp : Exact f p := ⟨by exact Eq.symm (Ob.src_proj f.tgt f.im),(Ob.ker_proj (by exact im_le_full f)).symm⟩
  obtain ⟨S,s,hS,t,e⟩ := h p (by exact Ob.epi_proj f.tgt f.im)
  obtain ⟨g,on,c⟩ := retract (s := s) (hp.mul_id S) (by exact Mono.mul m (Iso.mono (Ob.iso_id S))) (by simpa using t)
    (by simpa using e)
  exact ⟨S,g,hS,by simpa using on,by simpa using c⟩

theorem regular (h : EpiLift C) (f : C.Arr) :
    ∃ (S : C.Ob) (g : C.Arr), S.rk = 1 ∧ ((Sheet.Arr.On g (f.tgt * S) (f.src * S))) ∧
      (Sheet.Arr.comp ((f * S.id)) ((Sheet.Arr.comp g ((f * S.id))))) = f * S.id := by
  obtain ⟨p,i,mid,e,m,rfl⟩ := f.exists_epi_mono_fact
  obtain ⟨S,s,hS,t,a⟩ := h p e
  obtain ⟨T,u,hT,o,b⟩ := ampMono h (i * S.id) (by exact Mono.mul m (Iso.mono (Ob.iso_id S)))
  have a' : (Sheet.Arr.comp ((p * S.id * T.id)) ((s * T.id))) = (p.tgt * S * T).id := by
    (focus (rewrite [← comp_mul_id, a, ← Ob.id_mul]; rotate_left; exact Eq.trans (on_iff.mp t).right (Eq.symm (Eq.trans (src_mul p S.id) (congrArg (fun x => p.src * x) (Ob.src_id S)))); try with_reducible rfl))
  have c : ((Sheet.Arr.comp i p)) * (S*T).id = (Sheet.Arr.comp ((i * S.id * T.id)) ((p * S.id * T.id))) := by
    (focus (rewrite [← comp_mul_id, ← comp_mul_id, mul_assoc, ← Ob.id_mul]; rotate_left; exact mid; exact Eq.trans (Eq.trans (tgt_mul p S.id) (Eq.trans (congrArg (fun x => x * S.id.tgt) mid) (congrArg (fun x => i.src * x) (Ob.tgt_id S)))) (Eq.symm (Eq.trans (src_mul i S.id) (congrArg (fun x => i.src * x) (Ob.src_id S)))); try with_reducible rfl))
  refine ⟨S*T, (Sheet.Arr.comp ((s * T.id)) u), by rw [Ob.rk_mul, hS,hT,one_mul], by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (s * T.id) u) (Eq.trans (on_iff.mp o).left (Eq.trans (congrArg (fun x => x * T) (Eq.trans (tgt_mul i S.id) (congrArg (fun x => i.tgt * x) (Ob.tgt_id S)))) (mul_assoc i.tgt S T)))) (Eq.symm (congrArg (fun x => x * (S * T)) (tgt_comp i p))), Eq.trans (Eq.trans (tgt_comp (s * T.id) u) (Eq.trans (tgt_mul s T.id) (Eq.trans (Eq.trans (congrArg (fun x => x * T.id.tgt) (on_iff.mp t).right) (congrArg (fun x => p.src * S * x) (Ob.tgt_id T))) (mul_assoc p.src S T)))) (Eq.symm (congrArg (fun x => x * (S * T)) (src_comp i p)))⟩, ?_⟩
  (focus (rewrite [c, comp_assoc, comp_assoc, ← comp_assoc (g := s * T.id), a', id_comp, ← comp_assoc (g := i * S.id * T.id), b, id_comp]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul (p * S.id) T.id) (Eq.trans (Eq.trans (congrArg (fun x => x * T.id.tgt) (Eq.trans (tgt_mul p S.id) (Eq.trans (congrArg (fun x => x * S.id.tgt) mid) (congrArg (fun x => i.src * x) (Ob.tgt_id S))))) (congrArg (fun x => i.src * S * x) (Ob.tgt_id T))) (mul_assoc i.src S T))) (Eq.symm (Eq.trans (congrArg (fun x => x * T) (Eq.trans (src_mul i S.id) (congrArg (fun x => i.src * x) (Ob.src_id S)))) (mul_assoc i.src S T))); exact Eq.trans (Eq.trans (tgt_comp u ((i * S.id * T.id).comp (p * S.id * T.id))) (Eq.trans (on_iff.mp o).right (Eq.trans (congrArg (fun x => x * T) (Eq.trans (src_mul i S.id) (congrArg (fun x => i.src * x) (Ob.src_id S)))) (mul_assoc i.src S T)))) (Eq.symm (Eq.trans (mul_assoc p.tgt S T) (congrArg (fun x => x * (S * T)) mid))); try with_reducible rfl))
end regular
variable [UPTheory]
  [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength] [C.Ab] [C.Complete]
  {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {D : Sheet} [D.Tensor] [D.Rectangle] [D.Length] [D.ProductLength] [D.Ab] [D.Complete]
  {F : (UP U (fun _ => C)).Map D} [F.Total] [F.PP] [F.LengthPreserving] [F.Sym] [F.IsEquiv]
open UPLink

theorem liftMono (x : F.UPLink) {f : D.Arr} (t : f.tgt = x.tgt) (m : f.Mono) :
    ∃ (l : F.UPLink) (a : ι → C.Arr), (∀ i, (Sheet.Arr.On (a i) (l.src i) (x.src i))) ∧ l.Arr x a f := by
  obtain ⟨A,h,r⟩ := x.cut_surj_all (t ▸ f.im_le_full)
  let a := fun i => (x.src i).incl (A i)
  obtain ⟨l,e,_,z⟩ := x.exists_mono (f := a) (X := fun i => (a i).src)
    (.of_forall fun i => by exact Arr.on_iff.mpr ⟨Eq.refl (a i).src, Ob.tgt_incl (x.src i) (A i)⟩) ⟨rfl,t⟩ (.of_forall fun i => by exact Ob.mono_incl (x.src i) (A i)) m
    ((x.cut_congr (.of_forall fun i => Ob.im_incl (h i))).trans r.eq)
  exact ⟨l,a,fun i => by rw [e]; exact Arr.on_iff.mpr ⟨Eq.refl (a i).src, Ob.tgt_incl (x.src i) (A i)⟩, z⟩

theorem liftInverse (h : EpiLift C) (x y : F.UPLink) {a : ι → C.Arr}
    (t : ∀ i, (Sheet.Arr.On (a i) (x.src i) (y.src i)))
    (z : x.Arr y a y.tgt.id) :
    ∃ (s : F.UPLink), (∀ i, (s.src i).rk = 1) ∧
      ∃ b : ι → C.Arr, (∀ i, (Sheet.Arr.On (b i) ((y*s).src i) ((x*s).src i))) ∧
        (y*s).Arr (x*s) b (y*s).tgt.id := by
  have : C.Biexact := ProductLength.biexact
  choose S b hS hb e using fun i => regular h (a i)
  let s := F.upLink (X := S) ⟨1, .of_forall fun i => (hS i).le⟩
  have w (i) : (Sheet.Arr.On (b i) ((y*s).src i) ((x*s).src i)) := by
    simpa only [(t i).src, (t i).tgt] using! hb i
  have r := (y*s).arr_self (x*s) (.of_forall w)
  have f := z.mul (Arr.id s)
  rw [← Ob.id_mul] at f
  have d := (f.comp (r.comp f)).unique_of f (.of_forall e)
  have hx : y.tgt = x.tgt := z.src
  have on := r.on
  (focus (rewrite [Arr.comp_id, Arr.id_comp] at d; rotate_left; exact Eq.trans (Eq.trans (UPLink.tgt_arr (y * s) (x * s) b) (tgt_mul x s)) (Eq.symm (congrArg (fun x => x * s.tgt) hx)); exact Eq.trans (Eq.trans (UPLink.src_arr (y * s) (x * s) b) (Eq.trans (tgt_mul y s) (congrArg (fun x => x * s.tgt) hx))) (Eq.symm (congrArg (fun x => x * s.tgt) hx)); try with_reducible rfl))
  rw [d] at r
  exact ⟨s,hS,b,w,r⟩

theorem liftRight (h : EpiLift C) (x : F.UPLink) (d : x.tgt.End) :
    ∃ s : F.UPLink, (∀ i, (s.src i).rk = 1) ∧
      ∃ a, Tracks (x*s) a ((Slot.right x.tgt s.tgt).op d) := by
  obtain ⟨l,a,t,z⟩ := liftMono (x.plus x) (f := x.tgt.id.pair d.arr)
    (by exact Eq.trans (Eq.trans (Arr.tgt_pairP x.tgt.id d.arr) (Eq.trans (congrArg (fun x_1 => HasPlus.plus x_1 d.arr.tgt) (Ob.tgt_id x.tgt)) (congrArg (fun x_1 => HasPlus.plus x.tgt x_1) (Ob.Hom.tgt_arr d)))) (Eq.symm (tgt_plusP x x))) (x.tgt.mono_id.pair_left _)
  have p := (Arr.fst x x).comp z
  have q := (Arr.snd x x).comp z
  (focus (rewrite [Arr.fst_comp_pairP] at p; rotate_left; exact Ob.tgt_id x.tgt; exact Ob.Hom.tgt_arr d; try with_reducible rfl))
  (focus (rewrite [Arr.snd_comp_pair] at q; rotate_left; exact Ob.tgt_id x.tgt; exact Ob.Hom.tgt_arr d; exact Eq.trans (Ob.src_id x.tgt) (Eq.symm (Ob.Hom.src_arr d)); try with_reducible rfl))
  obtain ⟨s,hS,b,w,r⟩ := liftInverse h l x (fun i => by have := t i; exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp ((x.src i).fst (x.src i)) (a i)) (Arr.on_iff.mp this).left, Eq.trans (Arr.tgt_comp ((x.src i).fst (x.src i)) (a i)) (Ob.tgt_fst (x.src i) (x.src i))⟩) p
  have e := (q.mul (Arr.id s)).comp r
  (focus (rewrite [Arr.comp_id] at e; rotate_left; exact Eq.trans (Eq.trans (Arr.src_mul d.arr s.tgt.id) (Eq.trans (congrArg (fun x => x * s.tgt.id.src) (Ob.Hom.src_arr d)) (congrArg (fun x_1 => x.tgt * x_1) (Ob.src_id s.tgt)))) (Eq.symm (tgt_mul x s)); try with_reducible rfl))
  exact ⟨s,hS, fun i => ⟨(Sheet.Arr.comp (((Sheet.Arr.comp ((x.src i).snd _) (a i))) * (s.src i).id) (b i)),
    by have := w i; exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_comp (((x.src i).snd (x.src i)).comp (a i) * (s.src i).id) (b i)) (Eq.trans (Arr.on_iff.mp this).left (congrFun (src_mul x s) i))) (Eq.symm (congrFun (src_mul x s) i)), Eq.trans (Eq.trans (Arr.tgt_comp (((x.src i).snd (x.src i)).comp (a i) * (s.src i).id) (b i)) (Eq.trans (Arr.tgt_mul (((x.src i).snd (x.src i)).comp (a i)) (s.src i).id) (Eq.trans (congrArg (fun x => x * (s.src i).id.tgt) (Eq.trans (Arr.tgt_comp ((x.src i).snd (x.src i)) (a i)) (Ob.tgt_snd (x.src i) (x.src i)))) (congrArg (fun x_1 => x.src i * x_1) (Ob.tgt_id (s.src i)))))) (Eq.symm (congrFun (src_mul x s) i))⟩⟩, e⟩

theorem liftAmp (h : EpiLift C) (x : F.UPLink) (d : (x*x).tgt.End) :
    ∃ s : F.UPLink, (∀ i, (s.src i).rk = 1) ∧
      ∃ a, Tracks (x*s*(x*s)) a ((Slot.amp x.tgt s.tgt).op d) := by
  obtain ⟨s,hS,a,t⟩ := liftRight h _ d
  have sw : (x*x*s).Arr (x*s*x) (fun i => (x.src i).id * (x.src i).swap (s.src i))
      (x.tgt.id * x.tgt.swap s.tgt) := by
    rw [mul_assoc, mul_assoc]
    exact (Arr.id x).mul (.swap x s)
  have e := (Placed.ofIso sw (fun _ => by (expose_names; exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_mul (x.src x_1).id ((x.src x_1).swap (s.src x_1))) (Eq.trans (congrArg (fun x_2 => x_2 * ((x.src x_1).swap (s.src x_1)).src) (Ob.src_id (x.src x_1))) (congrArg (fun x_2 => x.src x_1 * x_2) (Ob.src_swap (x.src x_1) (s.src x_1))))) (Eq.symm (Eq.trans (congrFun (src_mul (x * x) s) x_1) (Eq.trans (congrArg (fun x => x x_1 * s.src x_1) (src_mul x x)) (mul_assoc (x.src x_1) (x.src x_1) (s.src x_1))))), Eq.trans (Eq.trans (Arr.tgt_mul (x.src x_1).id ((x.src x_1).swap (s.src x_1))) (Eq.trans (congrArg (fun x_2 => x_2 * ((x.src x_1).swap (s.src x_1)).tgt) (Ob.tgt_id (x.src x_1))) (congrArg (fun x_2 => x.src x_1 * x_2) (Ob.tgt_swap (x.src x_1) (s.src x_1))))) (Eq.symm (Eq.trans (congrFun (src_mul (x * s) x) x_1) (Eq.trans (congrArg (fun x_2 => x_2 x_1 * x.src x_1) (src_mul x s)) (mul_assoc (x.src x_1) (s.src x_1) (x.src x_1)))))⟩)) (fun _ => by (expose_names; exact Arr.Iso.mul (Ob.iso_id (x.src x_1)) (Ob.iso_swap (x.src x_1) (s.src x_1))))).op t
  exact ⟨s,hS,_,(Placed.ofEq (mul_assoc (x*s) x s)).op ((Placed.right _ s).op e)⟩
variable {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  {Y Z : D.Ob}

def code (n : I ↪ ℕ) (P : Label Y.End I) : Y.End :=
  ∑ i, ↑(n i) * P.event {i}

theorem op_code (n : I ↪ ℕ) (P : Label Y.End I) (s : Slot Y Z) :
    s.op (code n P) = code n (s.lab P) := by
  simp [code]

theorem le_ker (n : I ↪ ℕ) (P : Label Y.End I) (j : I) :
    P.cut {j} ≤ (code n P - ↑(n j)).arr.ker := by
  have h : (code n P - ↑(n j)) * P.event {j} = 0 := by
    rw [code, sub_mul, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [mul_assoc, (P.event_idem _).eq, sub_self]
    · intro i _ hij
      rw [mul_assoc, P.event_ortho (by simpa), mul_zero]
    · simp
  exact (Arr.comp_eq_zero_iff (by exact Eq.trans (Label.tgt_proj P {j}) (Eq.symm (Ob.Hom.src_arr (code n P - (↑(n j) : Y.End)))))).mp (by simpa using congrArg Ob.Hom.arr h)

theorem decode [FittingTask] [Nonempty I]
    (char : ℚ →+* (1 : C.Ob).End)
    (x : F.UPLink) (n : I ↪ ℕ) (P : Label x.tgt.End I)
    {a} (t : Tracks x a (code n P)) :
    ∃ Q : ∀ i, Label (x.src i).End I,
      ∀ A, x.Arr x (fun i => (Q i).proj A) (P.proj A) := by
  classical
  choose Q hQ _ using fun i => FittingTask.decode char (a i) n
  have le (A : Set I) {u} (h : x.Cut (fun i => (Q i).cut A) u) :
      P.cut A ≤ u := by
    rw [← A.coe_toFinset, P.cut_finset]
    refine Finset.sup_le fun j hj => (le_ker n P j).trans ?_
    exact (t.sub (Tracks.natCast x (n j))).arr.ker.mono h (.of_forall fun i =>
      (hQ i j).trans ((Q i).cut_mono .of_discrete (Set.singleton_subset_iff.mpr (by simpa using hj))))
  refine ⟨Q, fun A => ?_⟩
  obtain ⟨q,r⟩ := Tracks.exists_op x (fun i => (Q i).event A)
  have m : MeasurableSet A := .of_discrete
  have id : IsIdempotentElem q :=
    Ob.Hom.ext ((r.mul r).arr.unique_of r.arr (.of_forall fun i =>
      congrArg Ob.Hom.arr ((Q i).event_idem A).eq))
  have e := (Ob.Hom.proj id).uniq (P.isProj A) (le A r.arr.im)
    ((P.ker_proj m).le.trans (le Aᶜ (r.arr.ker.congr (.of_forall fun i => (Q i).ker_proj m))))
  rw [← e]
  exact r.arr
end Lift

theorem liftTask [UPTheory] [FittingTask] : LiftTask where
  lift := by
    intro C _ _ _ _ _ _ ι _ U _ D _ _ _ _ _ _ F _ _ _ _ _ char h X I _ _ _ _ P
    let n : I ↪ ℕ := (Fintype.equivFin I).toEmbedding.trans (Fin.valEmbedding)
    obtain ⟨S,hS,a,t⟩ := Lift.liftAmp h X (Lift.code n P)
    erw [Lift.op_code] at t
    exact ⟨S,hS,Lift.decode char _ n _ t⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- C08.Split.ReadBuild.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR C08.Approx

private theorem len_chunks {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}
    {J : Type} [MeasurableSpace J] [MeasurableSingletonClass J]
    (Q : Label X.End J) (V : J → C.Cut) (h : ∀ j, V j ≤ Q.cut {j}) (s : Finset J) :
    len (s.sup V) = ∑ j ∈ s, len (V j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have le : s.sup V ≤ Q.cut s := Finset.sup_le fun j hj =>
      (h j).trans (Q.cut_mono s.measurableSet (Set.singleton_subset_iff.mpr hj))
    have disj : Disjoint (V i) (s.sup V) :=
      Disjoint.mono (h i) le (Q.cut_disjoint (by simpa))
    rw [Finset.sum_insert hi, Finset.sup_insert, ← ih, ← len_val,
      disj.eq_bot, Cut.len_bot, zero_add]

private theorem chunks {C : Sheet} [C.Length] [C.Ranked] {X : C.Ob}
    {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (Q : Label X.End J) (V : J → C.Cut) (h : ∀ j, V j ≤ Q.cut {j})
    {ε : ℝ} (mass : (1 - ε) * X.rk ≤ ∑ j, len (V j))
    {O : Set J} {W : C.Cut} (good : ∀ j ∈ O, V j ≤ W) :
    gap (Q.cut O) W ≤ ε * X.rk := by
  have m : MeasurableSet O := .of_discrete
  have le : Finset.univ.sup V ≤ (Q.cut O ⊓ W) ⊔ Q.cut Oᶜ := by
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j ∈ O
    · exact le_sup_of_le_left (le_inf
        ((h j).trans (Q.cut_mono m (by simpa))) (good j hj))
    · exact le_sup_of_le_right ((h j).trans (Q.cut_mono m.compl (by simpa)))
  rw [← len_chunks Q V h] at mass
  have e := len_val (Q.cut O) (Q.cut Oᶜ)
  rw [(Q.cut_disjoint_compl m).eq_bot, Cut.len_bot, Q.cut_sup_compl m, Ob.len_full] at e
  have b := mass.trans (len_mono le)
  rw [gap_eq]
  linarith [len_val (Q.cut O ⊓ W) (Q.cut Oᶜ),
    Cut.len_nonneg (Q.cut O ⊓ W ⊓ Q.cut Oᶜ)]

theorem readTask [FittingTask] : ReadTask where
  read := by
    intro C _ _ _ _ _ _ char exactComm K _ _ _ _ _ bi ε hε hε'
    obtain ⟨δ, hδ, f⟩ := exactComm K bi ε hε hε'
    refine ⟨δ, hδ, ?_⟩
    intro I _ _ _ _
    obtain ⟨α, hα, g⟩ := f I
    refine ⟨α, hα, ?_⟩
    intro X P k hx hp
    obtain ⟨J, _, _, n, v, S, H, d, hs, hh, mass, comm, comm'⟩ :=
      g X _ k hx P.completeOrthogonal hp
    let : MeasurableSpace J := ⊤
    let : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
    obtain ⟨Q, cover, cent⟩ := FittingTask.decode char d n
    refine ⟨S, H, Q.map v, hs, hh, ?_, ?_⟩
    · have c {Y : C.Ob} (s t : Slot (X * S * (X * S) * H) Y)
          (h : Commute (s.op d) (t.op d)) :
          (s.lab (Q.map v)).Commutes (t.lab (Q.map v)) := by
        intro A B
        obtain ⟨A', hA⟩ := Q.event_map_mem v A
        obtain ⟨B', hB⟩ := Q.event_map_mem v B
        rw [Slot.event_lab, Slot.event_lab, ← hA, ← hB]
        exact cent s _ (cent t _ h.symm B').symm A'
      refine ⟨c _ _ comm, ?_⟩
      rw [TestCol, ← Slot.comp_lab, ← Slot.comp_lab]
      exact c _ _ comm'
    · intro O hO
      rw [Label.cut_map _ (measurable_of_finite v) hO]
      refine chunks Q _ (fun j => ?_) mass ?_
      · exact inf_le_left.trans (cover j)
      · intro j hj
        rw [← P.event_finset, ← Slot.cut_im, Label.arr_event, Label.im_proj]
        refine inf_le_right.trans <| Slot.cut_mono _ (P.cut_mono .of_discrete ?_)
        intro i hi
        exact ⟨v j, hj, (Finset.mem_filter.mp hi).2⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- Cat.Saturation.Defs.lean
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Filter
variable [UPTheory] {ι : Type} (C : Sheet) [C.Length] [C.Reg]
  [C.Tensor] [C.Rectangle] [C.ProductLength]

structure Ret (U : Ultrafilter ι) where
  φ : (UP U (fun _ => C)).Map C
  [total : φ.Total]
  [pp : φ.PP]
  [len : φ.LengthPreserving]
  [sym : φ.Sym]
  unit : φ.unit = 1
  Fixed : C.Ob → Prop
  ob_eq {X} : Fixed X → φ.ob (UP.ob U (fun _ => X)) = X
  split_eq {X Y} : Fixed X → Fixed Y →
    φ.split (UP.ob U (fun _ => X)) (UP.ob U (fun _ => Y)) = (X * Y).id
instance instRettotalPort {C : Sheet} [C.Length] [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength] {U : Ultrafilter ι} (z : Ret C U) : z.φ.Total := z.total
instance instRetppPort {C : Sheet} [C.Length] [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength] {U : Ultrafilter ι} (z : Ret C U) : z.φ.PP := z.pp
instance instRetlenPort {C : Sheet} [C.Length] [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength] {U : Ultrafilter ι} (z : Ret C U) : z.φ.LengthPreserving := z.len
instance instRetsymPort {C : Sheet} [C.Length] [C.Reg] [C.Tensor] [C.Rectangle] [C.ProductLength] {U : Ultrafilter ι} (z : Ret C U) : z.φ.Sym := z.sym
variable {C} {U : Ultrafilter ι}

structure Ret.Keeps (r : C.Ret U) (f : C.Arr) : Prop where
  src : r.Fixed f.src
  tgt : r.Fixed f.tgt
  arr_eq : r.φ.arr (UP.arr U (fun _ => f)) = f
variable (C)

class Sat : Prop where
  pin {ι : Type} (U : Ultrafilter ι) [FreeUl U] (Z : Set C.Arr) [Small.{0} Z] :
    ∃ r : C.Ret U, ∀ f ∈ Z, r.Keeps f

def returns (U : Ultrafilter ι) : Filter (C.Ret U) where
  sets := {S | ∃ Z : Set C.Arr, Small.{0} Z ∧
    ∀ r : C.Ret U, (∀ f ∈ Z, r.Keeps f) → r ∈ S}
  univ_sets := ⟨∅, inferInstance, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro S T ⟨Z,hZ,h⟩ sub
    exact ⟨Z,hZ,fun r hr => sub (h r hr)⟩
  inter_sets := by
    rintro S T ⟨Z,hZ,h⟩ ⟨Y,hY,h'⟩
    exact ⟨Z ∪ Y, small_union _ _, fun r hr =>
      ⟨h _ (fun _ hf => hr _ (.inl hf)), h' _ (fun _ hf => hr _ (.inr hf))⟩⟩

instance [C.Sat] [FreeUl U] : (C.returns U).NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  have : ∅ ∈ C.returns U := by simp [h]
  obtain ⟨Z,hZ,h⟩ := this
  obtain ⟨r, hr⟩ := Sat.pin U Z
  exact h r hr
variable {C}

lemma eventually_keeps (U : Ultrafilter ι) (f : C.Arr) :
    ∀ᶠ r in C.returns U, r.Keeps f :=
  ⟨{f}, inferInstance, fun _ hr => hr _ rfl⟩

lemma eventually_fixed (U : Ultrafilter ι) (X : C.Ob) :
    ∀ᶠ r in C.returns U, r.Fixed X :=
  (eventually_keeps U X.id).mono (fun _ h => h.src)

private lemma forall_returns' {α : Type*} [Small.{0} α] {P : C.Ret U → α → Prop}
    (h : ∀ x, ∀ᶠ r in C.returns U, P r x) :
    ∀ᶠ r in C.returns U, ∀ x, P r x := by
  change ∀ x, ∃ Z : Set C.Arr, Small.{0} Z ∧
    ∀ r : C.Ret U, (∀ f ∈ Z, r.Keeps f) → P r x at h
  choose Z hZ h using h
  exact ⟨⋃ x, Z x, small_iUnion _, fun r hr x =>
    h x r (fun f hf => hr f (Set.mem_iUnion.mpr ⟨x,hf⟩))⟩

lemma returns_all {α : Sort*} [Small.{0} (PLift α)] {P : C.Ret U → α → Prop}
    (h : ∀ x, ∀ᶠ r in C.returns U, P r x) :
    ∀ᶠ r in C.returns U, ∀ x, P r x := by
  have : ∀ᶠ r in C.returns U, ∀ x : PLift α, P r x.down :=
    forall_returns' fun x => h x.down
  exact this.mono fun _ hr x => hr ⟨x⟩
example (U : Ultrafilter ι) {α : Type*} [Small.{0} α] (p : α → Prop) (f : α → C.Arr) :
    ∀ᶠ r in C.returns U, ∀ x, p x → r.Keeps (f x) :=
  returns_all fun _ => returns_all fun _ => eventually_keeps ..
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.FullScale.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet

class FullScale (C : Sheet) [C.Length] : Prop where
  has_scale (r : ℝ) : 0 ≤ r → ∃ X : C.Ob, X.rk = r
variable (C : Sheet) [C.Length]

def scaler (r : ℝ) : C.Ob := Classical.epsilon fun X => X.rk = r
variable [C.FullScale]

lemma exists_rk_eq {r : ℝ} (h : 0 ≤ r) : ∃ X : C.Ob, X.rk = r :=
  FullScale.has_scale _ h

lemma rk_scaler {r : ℝ} (h : 0 ≤ r) : (C.scaler r).rk = r :=
  Classical.epsilon_spec (C.exists_rk_eq h)

lemma fullScale_of_rk {D : Sheet} [D.Length]
    (h : ∀ X : C.Ob, ∃ Y : D.Ob, Y.rk = X.rk) : D.FullScale where
  has_scale _ hr := by
    obtain ⟨X,e⟩ := C.exists_rk_eq hr
    exact e ▸ h X
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- C08.Split.Upgrade.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet

class UpgradeTask [UPTheory] : Prop where
  upgrade (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] [C.FullScale] [C.Sat] (char : ℚ →+* (1 : C.Ob).End) :
    Tail C ∧ EpiLift C ∧ ExactComm C
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end
end

-- Cat.Saturation.Const.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ret
variable [UPTheory] {ι : Type} {C : Sheet} [C.Length] [C.Reg]
  [C.Tensor] [C.Rectangle] [C.ProductLength] {U : Ultrafilter ι}
  (r : C.Ret U) {X Y : C.Ob}

def link (h : r.Fixed X) : r.φ.UPLink where
  src := fun _ => X
  tgt := X
  fits := ⟨_, .of_forall fun _ => le_rfl⟩
  dom := r.φ.dom_all _
  iso := X.id
  iso_on := by rw [r.ob_eq h]; exact Arr.on_iff.mpr ⟨Ob.src_id X, Ob.tgt_id X⟩
  isIso := by exact Ob.iso_id X

@[simp] theorem src_link (h : r.Fixed X) (i) : (r.link h).src i = X := rfl

@[simp] theorem tgt_link (h : r.Fixed X) : (r.link h).tgt = X := rfl

@[simp] theorem iso_link (h : r.Fixed X) : (r.link h).iso = X.id := rfl

theorem link_mul (hX : r.Fixed X) (hY : r.Fixed Y) (h : r.Fixed (X * Y)) :
    r.link h = r.link hX * r.link hY := by
  refine Map.UPLink.ext rfl ?_
  change _ = (Sheet.Arr.comp (X.id * Y.id) (r.φ.split (UP.ob U (fun _ => X)) (UP.ob U (fun _ => Y))))
  rw [r.split_eq hX hY]
  simp [← Ob.id_mul]

theorem link_one (h : r.Fixed 1) : r.link h = 1 := by
  refine Map.UPLink.ext rfl ?_
  change _ = r.φ.unit
  simp [r.unit, Ob.id_one]
variable {r} {f : C.Arr}

theorem Keeps.arr (h : r.Keeps f) :
    (r.link h.src).Arr (r.link h.tgt) (fun _ => f) f where
  host := .of_forall fun _ => ⟨rfl,rfl⟩
  eq := by
    have hi : f.src.id.inv = f.src.id := (Ob.iso_id _).inv_eq_of_right rfl (by simp)
    simp [Map.UPLink.arr, h.arr_eq, hi]

theorem Keeps.arr_on (h : r.Keeps f) (hX : r.Fixed X) (hY : r.Fixed Y)
    (hf : (Sheet.Arr.On f X Y)) :
    (r.link hX).Arr (r.link hY) (fun _ => f) f := by
  obtain ⟨rfl,rfl⟩ := hf
  exact h.arr
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ret
end
end

-- C08.Split.UpgradeBuild.lean
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open C08.Approx Sheet Map.UPLink Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
namespace Upgrade
variable [UPTheory] {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
  [C.Ab] [C.Complete] [C.FullScale] [C.Sat] (U : Ultrafilter ℕ) [FreeUl U]

def seq (i : ℕ) := 1 / ((i : ℝ) + 1)

theorem pos (i : ℕ) : 0 < seq i := by unfold seq; positivity

theorem lim : Tendsto seq U (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (FreeUl.le_atTop U)
variable {U}

theorem one {r : C.Ret U} (l : r.φ.UPLink) {c : ℝ}
    (h : ∀ i, (l.src i).rk = c) : l.tgt.rk = c :=
  tendsto_nhds_unique l.rk (by simp_rw [h]; exact tendsto_const_nhds)

def link (r : C.Ret U) (X : ℕ → C.Ob) {c : ℝ}
    (h : ∀ i, (X i).rk = c) : r.φ.UPLink :=
  r.φ.upLink ⟨c, .of_forall fun i => (h i).le⟩
section tail
variable (E : ℕ → C.Ob)

def cost : ℕ → ℝ
  | 0 => 1
  | i+1 => cost i / (E i).rk

def tailAt (n i : ℕ) : C.Ob :=
  if _ : i < n then E i * tailAt n (i+1) else C.scaler (cost E i)
termination_by n - i

theorem cost_pos (h : ∀ i, 0 < (E i).rk) (i : ℕ) : 0 < cost E i := by
  induction i with
  | zero => simp [cost]
  | succ i ih => exact div_pos ih (h i)

theorem rk_tailAt (h : ∀ i, 0 < (E i).rk) (n i : ℕ) :
    (tailAt E n i).rk = cost E i := by
  rw [tailAt]
  split
  · rw [Ob.rk_mul, rk_tailAt h n (i+1), cost]
    exact mul_div_cancel₀ _ (h i).ne'
  · exact C.rk_scaler (cost_pos E h i).le
termination_by n - i
end tail
variable (U)

include U in
theorem tail : Tail C := by
  intro E h
  obtain ⟨r, hr⟩ := (returns_all fun i => eventually_fixed U (E i)).exists
  let t := fun i => link r (fun n => tailAt E n i) (fun n => rk_tailAt E h n i)
  refine ⟨fun i => (t i).tgt, ?_, ?_⟩
  · rw [one (t 0) (fun n => rk_tailAt E h n 0)]
    exact cost_pos E h 0
  intro i
  let m := r.link (hr i) * t (i+1)
  have he : ∀ᶠ n in (U : Filter ℕ), m.src n = (t i).src n := by
    filter_upwards [(eventually_gt_atTop i).filter_mono (FreeUl.le_atTop U)] with n hn
    change E i * _ = tailAt E n i
    rw [tailAt, dite_eq_left hn]; rfl
  exact ⟨_, (arr_cmp he).on, iso_cmp he⟩

theorem of_cut {f : C.Arr} {X Y : C.Ob} {A : C.Cut} (hf : (Sheet.Arr.On f X Y))
    (ha : A ≤ X.full)
    (h : len (A ⊓ f.ker) + (Y.rk - len (f.map A)) ≤ 0) :
    ∃ g : C.Arr, ((Sheet.Arr.On g Y X)) ∧ (Sheet.Arr.comp f g) = Y.id := by
  obtain ⟨rfl,rfl⟩ := hf
  let a := f.src.incl A
  have hna : 0 ≤ len (A ⊓ f.ker) := Sheet.Cut.len_nonneg _
  have hm : f.map A ≤ f.tgt.full := by exact Arr.map_le_full f A
  have hnm : len (f.map A) ≤ f.tgt.rk := len_mono hm
  have hi : ((Sheet.Arr.comp f a)).Iso := by
    have he : len ((Sheet.Arr.comp f a)) = len (f.map A) := by
      change len ((Sheet.Arr.comp f (f.src.incl A))).im = _
      rw [Arr.im_comp, Ob.im_incl ha]
    have ht : ((Sheet.Arr.comp f a)).tgt = f.tgt := by exact Arr.tgt_comp f a
    have hs : ((Sheet.Arr.comp f a)).src = f.src.sub A := by exact Eq.trans (Arr.src_comp f a) (Ob.src_incl f.src A)
    constructor
    · apply Arr.mono_of_le
      rw [hs, Ob.rk_sub _ _ ha, he]
      linarith [f.len_map_add ha]
    · apply Arr.epi_of_le
      rw [ht, he]
      linarith
  exact ⟨(Sheet.Arr.comp a (((Sheet.Arr.comp f a)).inv)), by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp a (f.comp a).inv) (Eq.trans (Arr.src_inv (f.comp a)) (Arr.tgt_comp f a)), Eq.trans (Arr.tgt_comp a (f.comp a).inv) (Ob.tgt_incl f.src A)⟩, by rw [← Arr.comp_assoc, hi.comp_inv]; simp⟩

include U in
theorem epiLift (h : ApproxSplit C) : EpiLift C := by
  have : C.Biexact := ProductLength.biexact
  intro f hf
  rcases le_or_gt f.src.rk 0 with hz|hp
  · have hi : f.Iso := hf.iso_of_le (hz.trans f.tgt.rk_nonneg)
    let g := f * (1 : C.Ob).id
    have hg : g.Iso := by exact Arr.Iso.mul hi (Ob.iso_id 1)
    exact ⟨1, g.inv, Ob.rk_one, by exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Arr.src_inv g) (Eq.trans (Arr.tgt_mul f (Ob.id 1)) (Eq.trans (congrArg (fun x => f.tgt * x) (Ob.tgt_id 1)) (mul_one f.tgt)))) (Eq.symm (mul_one f.tgt)), Eq.trans (Eq.trans (Arr.tgt_inv g) (Eq.trans (Arr.src_mul f (Ob.id 1)) (Eq.trans (congrArg (fun x => f.src * x) (Ob.src_id 1)) (mul_one f.src)))) (Eq.symm (mul_one f.src))⟩, by rw [hg.comp_inv]; simp [g]⟩
  obtain ⟨r,hr⟩ := (eventually_keeps U f).exists
  choose S hS A hA ha using fun n => h f hf hp (seq n) (pos n)
  let s := link r S hS
  let l := r.link hr.src * s
  let m := r.link hr.tgt * s
  have ha' : l.Cut A (l.cut A) := l.cut_self (.of_forall hA)
  have hg := hr.arr.mul (Arr.id s)
  have hlim := le_of_tendsto_of_tendsto'
    (((ha'.inf hg.ker).len).add (m.rk.sub (hg.map ha').len))
    ((lim U).mul l.rk)
    ha
  rw [zero_mul] at hlim
  obtain ⟨g,on,e⟩ := of_cut hg.on ha'.le_full hlim
  exact ⟨s.tgt,g,one s hS,on,e⟩

theorem splitEpi (h : EpiLift C) : SplitEpi C := by
  intro f hf
  obtain ⟨S,g,r,a⟩ := h f hf
  exact ⟨S, r.symm ▸ one_pos,g,a⟩
variable {U}

theorem tracks_zero {r : C.Ret U} {l : r.φ.UPLink} {f d}
    (h : Tracks l f d) (e : ∀ i, len (f i).arr ≤ seq i * (l.src i).rk) : d = 0 := by
  have hr := le_of_tendsto_of_tendsto' h.arr.len ((lim U).mul l.rk) e
  rw [zero_mul] at hr
  apply Ob.Hom.ext
  simpa using Arr.len_eq_zero.mp (le_antisymm hr d.arr.len_nonneg)

theorem colComm {r : C.Ret U} (b y : r.φ.UPLink) {f d}
    (h : Tracks (b*b*y) f d) (e : ∀ i, LowComm (seq i) (b.src i) (y.src i) (f i)) :
    ColComm d := by
  have t := (Placed.test₁ b y).op h
  have u := (Placed.test₂ b y).op h
  exact sub_eq_zero.mp (tracks_zero ((t.mul u).sub (u.mul t)) e)
variable {G : Type} [MetricSpace G] [Group G] {ε : ℝ}
  {I J : Type} [Fintype I] [Fintype J] {k : I → G}
  {n : J ↪ ℕ} {v : J → G}

theorem reads {r : C.Ret U} (x s y : r.φ.UPLink) {p : ∀ i, I → ((x*x).src i).End} {q f d}
    (hp : ∀ l, Tracks (x*x) (fun i => p i l) (q l))
    (h : Tracks (x*s*(x*s)*y) f d)
    (e : ∀ i, Reads ε (x.src i) (p i) k n v (s.src i) (y.src i) (f i)) :
    Reads ε x.tgt q k n v s.tgt y.tgt d := by
  let cell := fun j => Finset.univ.filter (fun l => dist (k l) (v j) ≤ ε)
  have t (j : J) := ((h.sub (Tracks.natCast _ (n j))).arr.ker.inf
    ((Placed.ampTest x s y).op (Tracks.sum (cell j) hp)).arr.im).len
  exact le_of_tendsto_of_tendsto'
    ((x*s*(x*s)*y).rk.const_mul (1-ε))
    (tendsto_finsetSum Finset.univ fun j _ => t j)
    e
variable (U)

include U in
theorem exactComm (h : EpiLift C) (ac : ApproxComm C) : ExactComm C := by
  intro G _ _ _ bi ε e₀ e₁
  obtain ⟨δ,d,c⟩ := ac (splitEpi h) G bi.left bi.right ε e₀ e₁
  refine ⟨δ,d,?_⟩
  intro I _ _
  obtain ⟨α,a,c⟩ := c I
  refine ⟨α,a,?_⟩
  intro X p k hX hp hk
  obtain ⟨J,fJ,nJ,n,v,c⟩ := c X p k hX hp hk
  choose S H f sr hr read col₁ col₂ using fun i => c _ (pos i)
  obtain ⟨r,hx,hxx,hp⟩ := ((eventually_fixed U X).and ((eventually_fixed U (X*X)).and
    (returns_all fun l => eventually_keeps U (p l).arr))).exists
  let x := r.link hx
  have keep (l : I) : Tracks (x*x) (fun _ => p l) (p l) := by
    have z := (hp l).arr_on hxx hxx ⟨Ob.Hom.src_arr _, Ob.Hom.tgt_arr _⟩
    rw [r.link_mul hx hx hxx] at z
    exact z
  let s := link r S sr
  let y := link r H hr
  obtain ⟨d,t⟩ := Tracks.exists_op (x*s*(x*s)*y) f
  exact ⟨J,fJ,nJ,n,v,s.tgt,y.tgt,d,one s sr,one y hr,
    reads x s y keep t read, colComm (x*s) y t col₁,
    colComm (x*s) y ((Placed.revTest (x*s) y).op t) col₂⟩
end Upgrade

theorem upgradeTask [UPTheory] [SplitTask] [CommTask] : UpgradeTask where
  upgrade := by
    intro C _ _ _ _ _ _ _ _ char
    have : C.Biexact := ProductLength.biexact
    have scale (r : ℝ) (h : 0 < r) := C.exists_rk_eq h.le
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have : FreeUl U := FreeUl.of_nat (Ultrafilter.of_le _)
    have epi := Upgrade.epiLift U (SplitTask.split C scale)
    exact ⟨Upgrade.tail U, epi, Upgrade.exactComm U epi (CommTask.approx C scale char)⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- Cat.Weave.Tensor.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Finset Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Weave
open Finset
open Arr Ob Finset
open scoped Classical
variable {C : Sheet} {ι κ : Type*}
variable [C.Tensor]

@[simp] theorem one_obj (s) : (1 : C.Weave ι).obj s = 1 := rfl

@[simp] theorem one_unit : (1 : C.Weave ι).unit = 1 := rfl

@[simp] theorem one_mul_map (s t) : (1 : C.Weave ι).mul s t = 1 := rfl

theorem good_one : (1 : C.Weave ι).Good where
  unit_on := one_on
  mul_on _ _ := by simp
  unit_iso := iso_one
  mul_iso _ := iso_one
  comm _ := by simp [id_one]
  unit_mul _ := by simp [id_one]
  assoc _ _ _ := by simp [id_one]

@[simp] theorem mul_obj (S T : C.Weave ι) (s) :
    (S*T).obj s = S.obj s * T.obj s := rfl

@[simp] theorem mul_unit (S T : C.Weave ι) :
    (S*T).unit = S.unit * T.unit := rfl

theorem mul_mul_map (S T : C.Weave ι) (s t) :
    (S*T).mul s t = (Sheet.Arr.comp (S.mul s t * T.mul s t) (interchange (S.obj s) (T.obj s) (S.obj t) (T.obj t))) := rfl

@[simp] theorem one_group (p : κ → Finset ι) :
    (1 : C.Weave ι).group p = 1 := rfl

theorem mul_group (S T : C.Weave ι) (p : κ → Finset ι) :
    (S*T).group p = S.group p * T.group p := rfl
namespace Good
variable {S T U : C.Weave ι}

theorem one_left (hs : S.Good) : 1 * S = S := by
  refine Weave.ext (fun _ => one_mul _) (one_mul _) ?_
  intro s t
  (focus (rewrite [mul_mul_map, one_mul_map, one_obj, one_obj, interchange_one_right, one_mul, one_mul, comp_id]; rotate_left; exact src_mul hs s t; try with_reducible rfl))

theorem one_right (hs : S.Good) : S * 1 = S := by
  refine Weave.ext (fun _ => mul_one _) (mul_one _) ?_
  intro s t
  (focus (rewrite [mul_mul_map, one_mul_map, one_obj, one_obj, interchange_one_left, mul_one, mul_one, comp_id]; rotate_left; exact src_mul hs s t; try with_reducible rfl))

theorem mul_assoc_good (hs : S.Good) (ht : T.Good) (hu : U.Good) :
    S * T * U = S * (T * U) := by
  refine Weave.ext (fun _ => mul_assoc ..) (mul_assoc ..) ?_
  intro s t
  simp only [mul_mul_map, mul_obj]
  nth_rw 1 [← comp_id (hu.src_mul s t)]
  nth_rw 2 [← comp_id (hs.src_mul s t)]
  (focus (rewrite [comp_mul_comp, comp_mul_comp, comp_assoc, comp_assoc, interchange_three_cols, mul_assoc]; rotate_left; exact Eq.trans (tgt_id (S.obj s * S.obj t)) (Eq.symm (src_mul hs s t)); exact Eq.trans (Eq.trans (tgt_interchange (T.obj s) (U.obj s) (T.obj t) (U.obj t)) (mul_assoc (T.obj s) (T.obj t) (U.obj s * U.obj t))) (Eq.symm (Eq.trans (Arr.src_mul (T.mul s t) (U.mul s t)) (Eq.trans (Eq.trans (congrArg (fun x => x * (U.mul s t).src) (src_mul ht s t)) (congrArg (fun x => T.obj s * T.obj t * x) (src_mul hu s t))) (mul_assoc (T.obj s) (T.obj t) (U.obj s * U.obj t))))); exact Eq.trans (Eq.trans (tgt_interchange (S.obj s) (T.obj s) (S.obj t) (T.obj t)) (mul_assoc (S.obj s) (S.obj t) (T.obj s * T.obj t))) (Eq.symm (Eq.trans (Arr.src_mul (S.mul s t) (T.mul s t)) (Eq.trans (Eq.trans (congrArg (fun x => x * (T.mul s t).src) (src_mul hs s t)) (congrArg (fun x => S.obj s * S.obj t * x) (src_mul ht s t))) (mul_assoc (S.obj s) (S.obj t) (T.obj s * T.obj t))))); exact Eq.trans (tgt_id (U.obj s * U.obj t)) (Eq.symm (src_mul hu s t)); try with_reducible rfl))

omit [C.Tensor] in
private theorem ident (X : C.Ob) : (Sheet.Arr.On X.id X X) := by exact on_iff.mpr ⟨src_id X, tgt_id X⟩

theorem mul (hs : S.Good) (ht : T.Good) : (S*T).Good where
  unit_on := by rw [Weave.mul_unit]; exact on_iff.mpr ⟨Eq.trans (Arr.src_mul S.unit T.unit) (Eq.trans (Eq.trans (congrArg (fun x => x * T.unit.src) (src_unit hs)) (congrArg (fun x => 1 * x) (src_unit ht))) (mul_one 1)), Eq.trans (Eq.trans (Arr.tgt_mul S.unit T.unit) (Eq.trans (congrArg (fun x => x * T.unit.tgt) (tgt_unit hs)) (congrArg (fun x => S.obj ∅ * x) (tgt_unit ht)))) (Eq.symm (mul_obj S T ∅))⟩
  mul_on _ _ := by rw [mul_mul_map]; (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (S.mul x x_1 * T.mul x x_1) (interchange (S.obj x) (T.obj x) (S.obj x_1) (T.obj x_1))) (Eq.trans (src_interchange (S.obj x) (T.obj x) (S.obj x_1) (T.obj x_1)) (mul_assoc (S.obj x) (T.obj x) (S.obj x_1 * T.obj x_1)))) (Eq.symm (Eq.trans (Eq.trans (congrArg (fun x => x * (S * T).obj x_1) (mul_obj S T x)) (congrArg (fun x_2 => S.obj x * T.obj x * x_2) (mul_obj S T x_1))) (mul_assoc (S.obj x) (T.obj x) (S.obj x_1 * T.obj x_1)))), Eq.trans (Eq.trans (tgt_comp (S.mul x x_1 * T.mul x x_1) (interchange (S.obj x) (T.obj x) (S.obj x_1) (T.obj x_1))) (Eq.trans (Arr.tgt_mul (S.mul x x_1) (T.mul x x_1)) (Eq.trans (congrArg (fun x_2 => x_2 * (T.mul x x_1).tgt) (tgt_mul hs x x_1)) (congrArg (fun x_2 => S.obj (x ∪ x_1) * x_2) (tgt_mul ht x x_1))))) (Eq.symm (mul_obj S T (x ∪ x_1)))⟩)
  unit_iso := by rw [Weave.mul_unit]; exact Iso.mul hs.unit_iso ht.unit_iso
  mul_iso _ := by rw [mul_mul_map]; (expose_names; exact Iso.comp (Iso.mul (hs.mul_iso h) (ht.mul_iso h)) (iso_interchange (S.obj s) (T.obj s) (S.obj t) (T.obj t)) (Eq.trans (Eq.trans (tgt_interchange (S.obj s) (T.obj s) (S.obj t) (T.obj t)) (mul_assoc (S.obj s) (S.obj t) (T.obj s * T.obj t))) (Eq.symm (Eq.trans (Arr.src_mul (S.mul s t) (T.mul s t)) (Eq.trans (Eq.trans (congrArg (fun x => x * (T.mul s t).src) (src_mul hs s t)) (congrArg (fun x => S.obj s * S.obj t * x) (src_mul ht s t))) (mul_assoc (S.obj s) (S.obj t) (T.obj s * T.obj t)))))))
  comm d := by
    (focus (rewrite [mul_mul_map, mul_mul_map, mul_obj, mul_obj, comp_assoc, interchange_swap_rows, ← comp_assoc, ← comp_mul_comp, hs.comm d, ht.comm d]; rotate_left; (expose_names; exact Eq.trans (tgt_swap (S.obj s) (S.obj t)) (Eq.symm (src_mul hs t s))); (expose_names; exact Eq.trans (tgt_swap (T.obj s) (T.obj t)) (Eq.symm (src_mul ht t s))); try with_reducible rfl))
  unit_mul _ := by
    (focus (rewrite [mul_mul_map, Weave.mul_unit, mul_obj, id_mul, comp_assoc, interchange_nat_on hs.unit_on ht.unit_on (ident _) (ident _), interchange_one_left, one_mul, comp_id, ← comp_mul_comp, hs.unit_mul, ht.unit_mul]; rotate_left; (expose_names; exact Eq.trans (Eq.trans (Arr.tgt_mul S.unit (S.obj x).id) (Eq.trans (congrArg (fun x_1 => x_1 * (S.obj x).id.tgt) (tgt_unit hs)) (congrArg (fun x => S.obj ∅ * x) (tgt_id (S.obj x))))) (Eq.symm (src_mul hs ∅ x))); (expose_names; exact Eq.trans (Eq.trans (Arr.tgt_mul T.unit (T.obj x).id) (Eq.trans (congrArg (fun x_1 => x_1 * (T.obj x).id.tgt) (tgt_unit ht)) (congrArg (fun x => T.obj ∅ * x) (tgt_id (T.obj x))))) (Eq.symm (src_mul ht ∅ x))); (expose_names; exact Eq.trans (Arr.src_mul (S.unit * (S.obj x).id) (T.unit * (T.obj x).id)) (Eq.trans (congrArg (fun x_1 => x_1 * (T.unit * (T.obj x).id).src) (Eq.trans (Arr.src_mul S.unit (S.obj x).id) (Eq.trans (Eq.trans (congrArg (fun x_1 => x_1 * (S.obj x).id.src) (src_unit hs)) (congrArg (fun x => 1 * x) (src_id (S.obj x)))) (one_mul (S.obj x))))) (congrArg (fun x_1 => S.obj x * x_1) (Eq.trans (Arr.src_mul T.unit (T.obj x).id) (Eq.trans (Eq.trans (congrArg (fun x_1 => x_1 * (T.obj x).id.src) (src_unit ht)) (congrArg (fun x => 1 * x) (src_id (T.obj x)))) (one_mul (T.obj x))))))); try with_reducible rfl))
  assoc {inst s t u} d e h := by
    simp only [mul_mul_map, mul_obj]
    (focus (rewrite [comp_mul_id, id_mul_comp, ← comp_assoc, comp_assoc (_ * _ : C.Arr)]; rotate_left; exact Eq.trans (Eq.trans (tgt_interchange (S.obj t) (T.obj t) (S.obj u) (T.obj u)) (mul_assoc (S.obj t) (S.obj u) (T.obj t * T.obj u))) (Eq.symm (Eq.trans (Arr.src_mul (S.mul t u) (T.mul t u)) (Eq.trans (Eq.trans (congrArg (fun x => x * (T.mul t u).src) (src_mul hs t u)) (congrArg (fun x => S.obj t * S.obj u * x) (src_mul ht t u))) (mul_assoc (S.obj t) (S.obj u) (T.obj t * T.obj u))))); exact Eq.trans (Eq.trans (tgt_interchange (S.obj s) (T.obj s) (S.obj t) (T.obj t)) (mul_assoc (S.obj s) (S.obj t) (T.obj s * T.obj t))) (Eq.symm (Eq.trans (Arr.src_mul (S.mul s t) (T.mul s t)) (Eq.trans (Eq.trans (congrArg (fun x => x * (T.mul s t).src) (src_mul hs s t)) (congrArg (fun x => S.obj s * S.obj t * x) (src_mul ht s t))) (mul_assoc (S.obj s) (S.obj t) (T.obj s * T.obj t))))); try with_reducible rfl))
    nth_rw 1 [id_mul]
    (focus (rewrite [interchange_nat_on (hs.mul_on s t) (ht.mul_on s t) (ident _) (ident _), ← comp_assoc, ← comp_mul_comp, comp_assoc, hs.assoc d e h, ht.assoc d e h, interchange_three_rows]; rotate_left; exact Eq.trans (Eq.trans (Arr.tgt_mul (S.mul s t) (S.obj u).id) (Eq.trans (congrArg (fun x => x * (S.obj u).id.tgt) (tgt_mul hs s t)) (congrArg (fun x => S.obj (s ∪ t) * x) (tgt_id (S.obj u))))) (Eq.symm (src_mul hs (s ∪ t) u)); exact Eq.trans (Eq.trans (Arr.tgt_mul (T.mul s t) (T.obj u).id) (Eq.trans (congrArg (fun x => x * (T.obj u).id.tgt) (tgt_mul ht s t)) (congrArg (fun x => T.obj (s ∪ t) * x) (tgt_id (T.obj u))))) (Eq.symm (src_mul ht (s ∪ t) u)); try with_reducible rfl))
    symm
    rw [← comp_assoc, comp_assoc (_ * _ : C.Arr)]
    nth_rw 1 [id_mul]
    (focus (rewrite [interchange_nat_on (ident _) (ident _) (hs.mul_on t u) (ht.mul_on t u), ← comp_assoc, ← comp_mul_comp, comp_assoc]; rotate_left; exact Eq.trans (Eq.trans (Arr.tgt_mul (S.obj s).id (S.mul t u)) (Eq.trans (congrArg (fun x => x * (S.mul t u).tgt) (tgt_id (S.obj s))) (congrArg (fun x => S.obj s * x) (tgt_mul hs t u)))) (Eq.symm (src_mul hs s (t ∪ u))); exact Eq.trans (Eq.trans (Arr.tgt_mul (T.obj s).id (T.mul t u)) (Eq.trans (congrArg (fun x => x * (T.mul t u).tgt) (tgt_id (T.obj s))) (congrArg (fun x => T.obj s * x) (tgt_mul ht t u)))) (Eq.symm (src_mul ht s (t ∪ u))); try with_reducible rfl))

theorem hom_swap (hs : S.Good) (ht : T.Good) :
    (S*T).Hom (T*S) (fun s => (S.obj s).swap (T.obj s)) where
  typed _ := by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_swap (S.obj x) (T.obj x)) (Eq.symm (mul_obj S T x)), Eq.trans (tgt_swap (S.obj x) (T.obj x)) (Eq.symm (mul_obj T S x))⟩)
  unit := by
    (focus (rewrite [Weave.mul_unit, Weave.mul_unit, swap_nat_on hs.unit_on ht.unit_on, swap_one_left, comp_id]; rotate_left; exact Eq.trans (Arr.src_mul T.unit S.unit) (Eq.trans (Eq.trans (congrArg (fun x => x * S.unit.src) (src_unit ht)) (congrArg (fun x => 1 * x) (src_unit hs))) (mul_one 1)); try with_reducible rfl))
  mul _ := by
    rw [mul_mul_map, mul_mul_map, ← comp_assoc, swap_nat_on (hs.mul_on _ _) (ht.mul_on _ _),
      comp_assoc, interchange_swap_cols, ← comp_assoc]
end Good
variable {S T U V : C.Weave ι}

theorem Hom.tensor (hs : S.Good) (ht : T.Good) (hu : U.Good) (hv : V.Good)
    {F G : Finset ι → C.Arr} (hf : S.Hom U F) (hg : T.Hom V G) :
    (S*T).Hom (U*V) (fun s => F s * G s) where
  typed s := (hf.typed s).mul (hg.typed s)
  unit := by
    have := hf.typed
    have := hg.typed
    (focus (rewrite [mul_unit, mul_unit, ← comp_mul_comp, hf.unit, hg.unit]; rotate_left; (expose_names; exact Eq.trans (Good.tgt_unit hs) (Eq.symm ((fun s => (on_iff.mp (this_1 s)).left) ∅))); exact Eq.trans (Good.tgt_unit ht) (Eq.symm ((fun s => (on_iff.mp (this s)).left) ∅)); try with_reducible rfl))
  mul d := by
    have := hf.typed
    have := hg.typed
    (focus (rewrite [mul_mul_map, mul_mul_map, ← comp_assoc, ← comp_mul_comp, hf.mul d, hg.mul d, comp_mul_comp, comp_assoc, ← interchange_nat_on (hf.typed _) (hg.typed _) (hf.typed _) (hg.typed _), ← comp_assoc]; rotate_left; (expose_names; exact Eq.trans (Eq.trans (tgt_mul (F s) (F t)) (Eq.trans (congrArg (fun x => x * (F t).tgt) ((fun s => (on_iff.mp (this_1 s)).right) s)) (congrArg (fun x => U.obj s * x) ((fun s => (on_iff.mp (this_1 s)).right) t)))) (Eq.symm (Good.src_mul hu s t))); (expose_names; exact Eq.trans (Eq.trans (tgt_mul (G s) (G t)) (Eq.trans (congrArg (fun x => x * (G t).tgt) ((fun s => (on_iff.mp (this s)).right) s)) (congrArg (fun x => V.obj s * x) ((fun s => (on_iff.mp (this s)).right) t)))) (Eq.symm (Good.src_mul hv s t))); (expose_names; exact Eq.trans (Good.tgt_mul hs s t) (Eq.symm ((fun s => (on_iff.mp (this_1 s)).left) (s ∪ t)))); (expose_names; exact Eq.trans (Good.tgt_mul ht s t) (Eq.symm ((fun s => (on_iff.mp (this s)).left) (s ∪ t)))); try with_reducible rfl))

theorem zip_mul (hs : S.Good) (ht : T.Good) (hu : U.Good) (hv : V.Good)
    {f g : ι → C.Arr} {s}
    (hf : ∀ i ∈ s, (Sheet.Arr.On (f i) (S.obj {i}) (U.obj {i})))
    (hg : ∀ i ∈ s, (Sheet.Arr.On (g i) (T.obj {i}) (V.obj {i}))) :
    (S*T).zip (U*V) (fun i => f i * g i) s = S.zip U f s * T.zip V g s := by
  symm
  apply (Hom.tensor hs ht hu hv (hs.hom_zip hu f) (ht.hom_zip hv g)).eq_zip
    (hs.mul ht) (hu.mul hv)
  intro i hi
  rw [hs.zip_singleton hu f (hf i hi), ht.zip_singleton hv g (hg i hi)]

theorem zip_swap (hs : S.Good) (ht : T.Good) (s) :
    (S*T).zip (T*S) (fun i => (S.obj {i}).swap (T.obj {i})) s =
      (S.obj s).swap (T.obj s) :=
  ((hs.hom_swap ht).eq_zip (hs.mul ht) (ht.mul hs) (fun _ _ => rfl)).symm
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Weave
end
end

-- Cat.Weave.Rect.lean
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Finset Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Weave
open Finset
open Arr Ob Finset
open scoped Classical
variable {C : Sheet} {ι κ : Type*} [C.Tensor] [C.Rectangle]
variable {S T : C.Weave ι}
noncomputable section

private def cutAssembly (hs : S.Good) : PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.WeaveAux.Assembly ι C.Cut where
  good s U := U ≤ (S.obj s).full
  unit := (S.obj ∅).full
  mul s t U V := (S.mul s t).map (U*V)
  unit_good := le_rfl
  mul_good _ _ _ := by (expose_names; exact le_trans (map_le_full (S.mul s t) (x * y)) (Eq.mpr (congrArg (fun x => x.full ≤ (S.obj (s ∪ t)).full) (Good.tgt_mul hs s t)) (le_refl (S.obj (s ∪ t)).full)))
  unit_mul {s U} hu := by
    have u : S.unit.map 1 = (S.obj ∅).full := by
      rw [← full_one, ← hs.tgt_unit, ← hs.src_unit]
      exact hs.unit_iso.epi.im
    (focus (rewrite [← u, ← map_mul_id, ← map_comp, hs.unit_mul, one_mul, map_id, inf_of_le_left hu]; rotate_left; exact le_trans Cut.one_le_full (Eq.mpr (congrArg (fun x => full 1 ≤ x.full) (Good.src_unit hs)) (le_refl (full 1))); exact hu; try with_reducible rfl))
  comm d _ _ := by (focus (rewrite [← hs.comm d, map_comp, map_swap_mul]; rotate_left; (expose_names; exact h); (expose_names; exact h_1); try with_reducible rfl))
  assoc d e f hu _ _ := by
    (focus (rewrite [← map_mul_id, ← map_id_mul hu, ← map_comp, ← map_comp, hs.assoc d e f, mul_assoc]; rotate_left; (expose_names; exact Eq.mpr (congrArg (fun x => y * z ≤ x.full) (Good.src_mul hs t u)) (Cut.mul_le_full h h_1)); (expose_names; exact Eq.mpr (congrArg (fun x_1 => x * y ≤ x_1.full) (Good.src_mul hs s t)) (Cut.mul_le_full hu h)); (expose_names; exact h_1); try with_reducible rfl))

private theorem exists_rect (hs : S.Good) (g : ι → C.Cut) :
    ∃ G, S.IsRect G ∧ ∀ i, g i ≤ (S.obj {i}).full → G {i} = g i := by
  obtain ⟨G, h, e, s, m⟩ := (cutAssembly hs).assemble
    (fun i => g i ⊓ (S.obj {i}).full)
    (fun _ => show _ ≤ _ from inf_le_right)
  refine ⟨G, ⟨h, e, ?_⟩, fun i hi => (s i).trans (inf_of_le_left hi)⟩
  intro dec
  cases Subsingleton.elim (Classical.typeDecidableEq ι) dec
  exact m
end
section

theorem Good.isRect (hs : S.Good) (g : ι → C.Cut) : S.IsRect (S.rect g) := by
  rw [rect, dite_eq_left (exists_rect hs g)]
  exact (exists_rect hs g).choose_spec.1

theorem Good.rect_singleton (hs : S.Good) (g : ι → C.Cut) {i : ι}
    (hi : g i ≤ (S.obj {i}).full) : S.rect g {i} = g i := by
  rw [rect, dite_eq_left (exists_rect hs g)]
  exact (exists_rect hs g).choose_spec.2 i hi

theorem Good.rect_le_full (hs : S.Good) (g : ι → C.Cut) (s) :
    S.rect g s ≤ (S.obj s).full :=
  (hs.isRect g).le s

theorem Good.isRect_full (hs : S.Good) : S.IsRect (fun s => (S.obj s).full) where
  le _ := le_rfl
  empty := rfl
  mul d := by rw [← full_mul, ← hs.tgt_mul, ← hs.src_mul]; exact (hs.mul_iso d).epi.im.symm
variable {G H : Finset ι → C.Cut}
namespace IsRect

theorem mono (h : S.IsRect G) (h' : S.IsRect H)
    {s : Finset ι} (le : ∀ i ∈ s, G {i} ≤ H {i}) : G s ≤ H s := by
  induction s using Finset.induction_on with
  | empty => rw [h.empty, h'.empty]
  | @insert i s hi ih =>
    rw [← singleton_union, h.mul (disjoint_singleton_left.mpr hi),
       h'.mul (disjoint_singleton_left.mpr hi)]
    exact map_mono _ (mul_le_mul' (le i (mem_insert_self ..)) (ih fun j hj =>
      le j (mem_insert_of_mem hj)))

theorem eq (h : S.IsRect G) (h' : S.IsRect H)
    {s : Finset ι} (e : ∀ i ∈ s, G {i} = H {i}) : G s = H s :=
  (h.mono h' fun i hi => (e i hi).le).antisymm (h'.mono h fun i hi => (e i hi).ge)

theorem eq_rect (h : S.IsRect G) (hs : S.Good) {g : ι → C.Cut}
    {s : Finset ι} (e : ∀ i ∈ s, G {i} = g i) :
    G s = S.rect g s :=
  h.eq (hs.isRect g) fun i hi =>
    (e i hi).trans (hs.rect_singleton g (by rw [← e i hi]; exact h.le _)).symm

theorem tensor (h : S.IsRect G) (h' : T.IsRect H)
    (hs : S.Good) (ht : T.Good) :
    (S*T).IsRect (fun s => G s * H s) where
  le s := Cut.mul_le_full (h.le s) (h'.le s)
  empty := by rw [h.empty, h'.empty, mul_obj, full_mul]
  mul d := by
    have := h.le
    have := h'.le
    (focus (rewrite [h.mul d, h'.mul d, mul_mul_map, map_comp, map_interchange, map_mul_cut]; rotate_left; (expose_names; exact Eq.mpr (congrArg (fun x => G s * G t ≤ x.full) (Good.src_mul hs s t)) (Cut.mul_le_full (this_1 s) (this_1 t))); (expose_names; exact Eq.mpr (congrArg (fun x => H s * H t ≤ x.full) (Good.src_mul ht s t)) (Cut.mul_le_full (this s) (this t))); (expose_names; exact this_1 s); (expose_names; exact this s); (expose_names; exact this_1 t); (expose_names; exact this t); try with_reducible rfl))

theorem inf [C.PureRects] (h : S.IsRect G) (h' : S.IsRect H)
    (hs : S.Good) :
    S.IsRect (fun s => G s ⊓ H s) where
  le s := inf_le_left.trans (h.le s)
  empty := by rw [h.empty, h'.empty, inf_idem]
  mul {inst s t} d := by
    have := h.le
    have := h'.le
    rw [h.mul d, h'.mul d,
      ← (hs.mul_iso d).mono.map_inf, Cut.mul_inf_mul_cut (h.le s) (h'.le s) (h.le t) (h'.le t)]
end IsRect

omit [C.Rectangle] in
theorem Hom.iso_empty {F : Finset ι → C.Arr} (h : S.Hom T F) (hs : S.Good) (ht : T.Good) :
    (F ∅).Iso :=
  h.iso hs ht (by simp)

theorem Hom.map_isRect {F : Finset ι → C.Arr} (h : S.Hom T F) (hs : S.Good) (ht : T.Good)
    (hg : S.IsRect G) :
    T.IsRect (fun s => (F s).map (G s)) where
  le s := by have := h.typed; exact le_trans (map_le_full (F s) (G s)) (Eq.mpr (congrArg (fun x => x.full ≤ (T.obj s).full) ((fun s => (on_iff.mp (this s)).right) s)) (le_refl (T.obj s).full))
  empty := by
    rw [hg.empty, ← h.src, ← h.tgt]
    exact (h.iso_empty hs ht).epi.im
  mul d := by
    have := hg.le
    have := h.typed
    (focus (rewrite [hg.mul d, ← map_comp, h.mul d, map_comp, map_mul_cut]; rotate_left; (expose_names; exact le_trans (this_1 s) (Eq.mpr (congrArg (fun x => (S.obj s).full ≤ x.full) ((fun s => (on_iff.mp (this s)).left) s)) (le_refl (S.obj s).full))); (expose_names; exact le_trans (this_1 t) (Eq.mpr (congrArg (fun x => (S.obj t).full ≤ x.full) ((fun s => (on_iff.mp (this s)).left) t)) (le_refl (S.obj t).full))); try with_reducible rfl))
namespace Good
variable {g g' : ι → C.Cut} {s : Finset ι}

theorem rect_mono (hs : S.Good)
    (hg : ∀ i ∈ s, g i ≤ g' i)
    (hg' : ∀ i ∈ s, g' i ≤ (S.obj {i}).full) :
    S.rect g s ≤ S.rect g' s :=
  (hs.isRect g).mono (hs.isRect g') fun i hi => by
    rw [hs.rect_singleton g' (hg' i hi), hs.rect_singleton g ((hg i hi).trans (hg' i hi))]
    exact hg i hi

theorem rect_congr (hs : S.Good)
    (hg : ∀ i ∈ s, g i ≤ (S.obj {i}).full)
    (e : ∀ i ∈ s, g i = g' i) :
    S.rect g s = S.rect g' s :=
  (hs.isRect g).eq_rect hs fun i hi => (hs.rect_singleton g (hg i hi)).trans (e i hi)

theorem rect_full_of (hs : S.Good)
    (hg : ∀ i ∈ s, g i = (S.obj {i}).full) :
    S.rect g s = (S.obj s).full :=
  (hs.isRect_full.eq_rect hs fun i hi => (hg i hi).symm).symm

theorem rect_mul (hs : S.Good) (ht : T.Good)
    (hg : ∀ i ∈ s, g i ≤ (S.obj {i}).full)
    (hg' : ∀ i ∈ s, g' i ≤ (T.obj {i}).full) :
    (S*T).rect (fun i => g i * g' i) s = S.rect g s * T.rect g' s := by
  symm
  apply ((hs.isRect g).tensor (ht.isRect g') hs ht).eq_rect (hs.mul ht)
  intro i hi
  rw [hs.rect_singleton g (hg i hi), ht.rect_singleton g' (hg' i hi)]

theorem rect_inf [C.PureRects] (hs : S.Good)
    (hg : ∀ i ∈ s, g i ≤ (S.obj {i}).full)
    (hg' : ∀ i ∈ s, g' i ≤ (S.obj {i}).full) :
    S.rect (fun i => g i ⊓ g' i) s = S.rect g s ⊓ S.rect g' s := by
  symm
  apply ((hs.isRect g).inf (hs.isRect g') hs).eq_rect hs
  intro i hi
  rw [hs.rect_singleton g (hg i hi), hs.rect_singleton g' (hg' i hi)]
open scoped Function

theorem rect_group (hs : S.Good) [DecidableEq ι]
    {p : κ → Finset ι} (hp : Pairwise (Disjoint on p))
    (g : ι → C.Cut) (t : Finset κ) :
    (S.group p).rect (fun i => S.rect g (p i)) t =
      S.rect g (t.biUnion p) := by
  symm
  apply ((hs.isRect g).group hp).eq_rect (hs.group hp)
  intro i _
  rw [singleton_biUnion]

theorem zip_map_rect (hs : S.Good) (ht : T.Good) {f : ι → C.Arr}
    (hf : ∀ i ∈ s, (Sheet.Arr.On (f i) (S.obj {i}) (T.obj {i})))
    (hg : ∀ i ∈ s, g i ≤ (S.obj {i}).full) :
    (S.zip T f s).map (S.rect g s) = T.rect (fun i => (f i).map (g i)) s := by
  apply ((hs.hom_zip ht f).map_isRect hs ht (hs.isRect g)).eq_rect ht
  intro i hi
  rw [hs.zip_singleton ht f (hf i hi), hs.rect_singleton g (hg i hi)]

theorem zip_im (hs : S.Good) (ht : T.Good) {f : ι → C.Arr}
    (hf : ∀ i ∈ s, (Sheet.Arr.On (f i) (S.obj {i}) (T.obj {i}))) :
    (S.zip T f s).im = T.rect (fun i => (f i).im) s := by
  rw [im, hs.src_zip ht]
  apply ((hs.hom_zip ht f).map_isRect hs ht hs.isRect_full).eq_rect ht
  intro i hi
  rw [hs.zip_singleton ht f (hf i hi), im, (hf i hi).src]

theorem zip_epi (hs : S.Good) (ht : T.Good) {f : ι → C.Arr}
    (hf : ∀ i ∈ s, (Sheet.Arr.On (f i) (S.obj {i}) (T.obj {i})))
    (he : ∀ i ∈ s, (f i).Epi) : (S.zip T f s).Epi := by
  rw [Epi, hs.zip_im ht hf, hs.tgt_zip ht]
  apply ht.rect_full_of
  intro i hi
  rw [(he i hi).im, (hf i hi).tgt]
variable [C.PureRects]

theorem zip_comap_rect (hs : S.Good) (ht : T.Good) {f : ι → C.Arr}
    (hf : ∀ i ∈ s, (Sheet.Arr.On (f i) (S.obj {i}) (T.obj {i})))
    (hg : ∀ i ∈ s, g i ≤ (T.obj {i}).full) :
    (S.zip T f s).comap (T.rect g s) =
      (S.zip T f s).ker ⊔ S.rect (fun i => (f i).comap (g i)) s := by
  have one (i : ι) (hi : i ∈ s) : (f i).im ≤ (T.obj {i}).full := by
    have := hf i hi; exact le_trans (im_le_full (f i)) (Eq.mpr (congrArg (fun x => x.full ≤ (T.obj {i}).full) (on_iff.mp this).right) (le_refl (T.obj {i}).full))
  let h := S.zip T f s
  let U := S.rect (fun i => (f i).comap (g i)) s
  have hu : U ≤ h.src.full := by unfold U h; exact le_trans (rect_le_full hs (fun i => (f i).comap (g i)) s) (Eq.mpr (congrArg (fun x => (S.obj s).full ≤ x.full) (src_zip hs ht f s)) (le_refl (S.obj s).full))
  have him : h.im = T.rect (fun i => (f i).im) s := hs.zip_im ht hf
  have e : h.map (h.comap (T.rect g s)) = h.map U := by
    rw [map_comap, him, ← ht.rect_inf one hg]
    unfold h U
    rw [hs.zip_map_rect ht hf (fun i hi => by have := hf i hi; exact le_trans (comap_le_full (f i) (g i)) (Eq.mpr (congrArg (fun x => x.full ≤ (S.obj {i}).full) (on_iff.mp this).left) (le_refl (S.obj {i}).full)))]
    simp only [map_comap]
  simpa only [comap_map_of_le (ker_le_comap ..) (comap_le_full ..),
      comap_map, inf_of_le_left hu] using congrArg h.comap e
end Good
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Weave
end

-- Cat.Tensor.Of.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Finset Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Weave
open Finset
open Arr Ob Cut Finset
variable {C : Sheet} [C.Tensor] {ι : Type*}
variable {s t : Finset ι}

theorem nodup_of_mul (h : Disjoint s t) : (s.toList ++ t.toList).Nodup :=
  List.nodup_append'.mpr ⟨nodup_toList _, nodup_toList _, fun _ hx hy =>
    disjoint_left.mp h (mem_toList.mp hx) (mem_toList.mp hy)⟩

theorem perm_of_mul [DecidableEq ι] (h : Disjoint s t) :
    (s.toList ++ t.toList).Perm (s ∪ t).toList :=
  (List.perm_ext_iff_of_nodup (nodup_of_mul h) (nodup_toList _)).mpr (by simp)
variable (X Y : ι → C.Ob)

theorem route_of_mul [DecidableEq ι] (h : Disjoint s t) :
    Route X (s.toList ++ t.toList) (s ∪ t).toList ((of X).mul s t) := by
  rw [of_mul]
  exact route_weave _ (perm_of_mul h) (nodup_of_mul h)

theorem of_good : (of X).Good where
  unit_on := by exact Eq.mpr (Eq.trans (congrArg (fun x => x.On 1 ((of X).obj ∅)) (of_unit X)) (congrArg (fun x => On 1 1 x) (Eq.trans (of_obj X ∅) (ten_empty X)))) (on_iff.mpr ⟨src_one, tgt_one⟩)
  mul_on _ _ := by rw [of_mul]; (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_weave X (x.toList ++ x_1.toList) (x ∪ x_1).toList) (Eq.trans (List.ten_append x.toList x_1.toList X) (Eq.trans (congrArg (fun x => x * List.ten x_1.toList X) (ten_toList x X)) (congrArg (fun x_2 => ten x X * x_2) (ten_toList x_1 X))))) (Eq.symm (Eq.trans (congrArg (fun x => x * (of X).obj x_1) (of_obj X x)) (congrArg (fun x_2 => ten x X * x_2) (of_obj X x_1)))), Eq.trans (Eq.trans (tgt_weave X (x.toList ++ x_1.toList) (x ∪ x_1).toList) (ten_toList (x ∪ x_1) X)) (Eq.symm (of_obj X (x ∪ x_1)))⟩)
  unit_iso := by rw [of_unit]; exact iso_one
  mul_iso h := by
    classical
    exact (route_of_mul X h).iso
  comm {s t} h := by
    classical
    have r := (route_of_mul X h.symm).comp (.swap _ _)
    rw [union_comm] at r
    exact r.unique (route_of_mul X h) (nodup_of_mul h)
  unit_mul s := by
    classical
    (focus (rewrite [of_unit, one_mul, of_mul, empty_union, toList_empty, List.nil_append, weave_self _ (nodup_toList _), comp_id]; rotate_left; exact Eq.trans (Eq.trans (src_id (List.ten s.toList X)) (ten_toList s X)) (Eq.symm (of_obj X s)); try with_reducible rfl))
    rfl
  assoc {_} {s t u} hst hsu htu := by
    have r := (route_of_mul X (disjoint_union_left.mpr ⟨hsu,htu⟩)).comp
      ((route_of_mul X hst).mul (.id _))
    have q := (route_of_mul X (disjoint_union_right.mpr ⟨hst,hsu⟩)).comp
      ((Route.id _).mul (route_of_mul X htu))
    rw [List.append_assoc, union_assoc] at r
    exact r.unique q (r.perm.symm.nodup (nodup_toList _))

theorem of_unzipTen :
    (of fun i => X i * Y i).Hom (of X * of Y) (fun s => unzipTen s X Y) where
  typed _ := unzipTen_on ..
  unit := by
    change (Sheet.Arr.comp (unzipTen ∅ X Y) 1) = 1*1
    simp
  mul {_} {s t} h := by
    change _ = (Sheet.Arr.comp (((Sheet.Arr.comp ((of X).mul s t * (of Y).mul s t) (interchange (s.ten X) (s.ten Y) (t.ten X) (t.ten Y))))) (unzipTen s X Y * unzipTen t X Y))
    simpa [of_mul, unzipWord_append, comp_assoc] using
      unzipWord_weave X Y (perm_of_mul h) (nodup_of_mul h)
variable {X Y} {f : ι → C.Arr}

theorem of_hom_ten (hf : ∀ i, (Sheet.Arr.On (f i) (X i) (Y i))) :
    (of X).Hom (of Y) (fun s => s.ten f) where
  typed _ := ten_on (fun i _ => hf i)
  unit := by simp
  mul h := by
    simpa [of_mul] using
      (weave_nat_on (perm_of_mul h) (nodup_of_mul h) (fun i _ => hf i)).symm

theorem of_zip (hf : ∀ i ∈ s, (Sheet.Arr.On (f i) (X i) (Y i))) :
    (of X).zip (of Y) f s = s.ten f := by
  classical
  let g i := if i ∈ s then f i else (X i).zero (Y i)
  have h : ∀ i, (Sheet.Arr.On (g i) (X i) (Y i)) := by
    intro i
    unfold g
    split
    · exact hf i ‹_›
    · exact on_iff.mpr ⟨src_zero (X i) (Y i), tgt_zero (X i) (Y i)⟩
  have e : ∀ i ∈ s, g i = f i := fun i hi => ite_eq_left hi
  rw [← ten_congr' e]
  exact ((of_hom_ten h).eq_zip (of_good _) (of_good _) (fun i hi => by simp [e i hi])).symm
variable [C.Rectangle] {U : ι → C.Cut}

theorem of_isRect_ten (hu : ∀ i, U i ≤ (X i).full) :
    (of X).IsRect (fun s => s.ten U) where
  le _ := ten_le_full (fun i _ => hu i)
  empty := by simp [full_one]
  mul h := by
    simpa [of_mul] using (map_weave (perm_of_mul h) (nodup_of_mul h) (fun i _ => hu i)).symm

theorem of_rect (hu : ∀ i ∈ s, U i ≤ (X i).full) :
    (of X).rect U s = s.ten U := by
  let V i := U i ⊓ (X i).full
  have h : ∀ i, V i ≤ (X i).full := fun _ => inf_le_right
  have e : ∀ i ∈ s, V i = U i := fun i hi => inf_of_le_left (hu i hi)
  rw [← ten_congr' e]
  exact ((of_isRect_ten h).eq_rect (of_good _) (fun i hi => by simp [e i hi])).symm
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Weave
end
end

-- C08.Split.VenueBuild.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
open Sheet Arr Ob Slot
open scoped Classical
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
variable {ι : Type} {w : C.Weave ι}

omit [C.Length] in
private theorem connect {P Q E F G : C.Ob} {a b : C.Arr}
    (ha : (Sheet.Arr.On a (P * E) Q)) (ai : a.Iso)
    (hb : (Sheet.Arr.On b (E * G) F)) (bi : b.Iso) :
    ∃ t : Slot (Q * G) (P * F),
      t.comp ((right Q G).comp (byFactor E a ha ai)) = right P F := by
  let c := (Sheet.Arr.comp ((P.id * b)) ((a * G.id).inv))
  have hc : (Sheet.Arr.On c (Q * G) (P * F)) := by unfold c; exact on_iff.mpr ⟨Eq.trans (src_comp (P.id * b) (a * G.id).inv) (Eq.trans (src_inv (a * G.id)) (Eq.trans (tgt_mul a G.id) (Eq.trans (congrArg (fun x => x * G.id.tgt) (on_iff.mp ha).right) (congrArg (fun x => Q * x) (tgt_id G))))), Eq.trans (tgt_comp (P.id * b) (a * G.id).inv) (Eq.trans (tgt_mul P.id b) (Eq.trans (congrArg (fun x => x * b.tgt) (tgt_id P)) (congrArg (fun x => P * x) (on_iff.mp hb).right)))⟩
  have ci : c.Iso := by unfold c; exact Iso.comp (Iso.mul (iso_id P) bi) (Iso.inv (Iso.mul ai (iso_id G))) (Eq.trans (Eq.trans (tgt_inv (a * G.id)) (Eq.trans (src_mul a G.id) (Eq.trans (Eq.trans (congrArg (fun x => x * G.id.src) (on_iff.mp ha).left) (congrArg (fun x => P * E * x) (src_id G))) (mul_assoc P E G)))) (Eq.symm (Eq.trans (src_mul P.id b) (Eq.trans (congrArg (fun x => x * b.src) (src_id P)) (congrArg (fun x => P * x) (on_iff.mp hb).left)))))
  refine ⟨ofIso c hc ci, ?_⟩
  rw [← Slot.comp_assoc, ← byFactor, byFactor_comp]
  trans byFactor (E * G) (P.id * b) (by exact on_iff.mpr ⟨Eq.trans (src_mul P.id b) (Eq.trans (congrArg (fun x => x * b.src) (src_id P)) (congrArg (fun x => P * x) (on_iff.mp hb).left)), Eq.trans (tgt_mul P.id b) (Eq.trans (congrArg (fun x => x * b.tgt) (tgt_id P)) (congrArg (fun x => P * x) (on_iff.mp hb).right))⟩) (by exact Iso.mul (iso_id P) bi)
  · apply byFactor_congr rfl
    unfold c
    (focus (rewrite [Arr.comp_assoc, (ai.mul G.iso_id).inv_comp, comp_id]; rotate_left; exact Eq.trans (Eq.trans (src_mul P.id b) (Eq.trans (congrArg (fun x => x * b.src) (src_id P)) (congrArg (fun x => P * x) (on_iff.mp hb).left))) (Eq.symm (Eq.trans (src_mul a G.id) (Eq.trans (Eq.trans (congrArg (fun x => x * G.id.src) (on_iff.mp ha).left) (congrArg (fun x => P * E * x) (src_id G))) (mul_assoc P E G)))); try with_reducible rfl))
  · rw [byFactor, right_iso (show (Sheet.Arr.On P.id P P) by exact on_iff.mpr ⟨src_id P, tgt_id P⟩) hb (by exact iso_id P) bi]
    exact comp_ofEq_refl _
variable [C.ProductLength]

private theorem chain (g : w.Good) (c : Tail C) (h : ∀ s, 0 < (w.obj s).rk)
    (chain : ℕ → Finset ι) (mono : Monotone chain) :
    ∃ Z : C.Ob, 0 < Z.rk ∧ ∃ k : ∀ i, Slot (w.obj (chain i)) Z,
      ∀ i j (e : i ≤ j), (k j).comp (inc g (mono e)) = k i := by
  let E := fun i => w.obj (chain (i + 1) \ chain i)
  obtain ⟨F, h0, adj⟩ := c E (fun _ => h _)
  let P := fun i => w.obj (chain i)
  let r := fun i => right (P i) (F i)
  have (i : ℕ) : ∃ t : Slot (P (i + 1) * F (i + 1)) (P i * F i),
      t.comp ((r (i + 1)).comp (inc g (mono (Nat.le_succ i)))) = r i := by
    obtain ⟨_, hb, bi⟩ := adj i
    exact connect _ _ hb bi
  choose t ht using this
  let T : ∀ i, Slot (P i * F i) (P 0 * F 0) :=
    Nat.rec (ofEq rfl) (fun i s => s.comp (t i))
  refine ⟨_, by rw [rk_mul]; exact mul_pos (h _) h0, fun i => (T i).comp (r i), ?_⟩
  intro i j e
  induction j, e using Nat.le_induction with
  | base => rw [inc_refl, comp_ofEq_refl]
  | succ j e ih =>
    rw [← inc_trans g (mono e) (mono (Nat.le_succ j))]
    exact (congrArg (fun s => ((T j).comp s).comp (inc g (mono e))) (ht j)).trans ih

private theorem countableVenue [Countable ι] (g : w.Good) (c : Tail C)
    (h : ∀ s, 0 < (w.obj s).rk) :
    ∃ V : Venue C ι, V.w = w := by
  obtain ⟨f, mf, t⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop (Finset ι)
  obtain ⟨Z, pos, k, hk⟩ := chain g c h f mf
  have (s : Finset ι) : ∃ i, s ⊆ f i := (t.eventually (Filter.eventually_ge_atTop s)).exists
  choose i hi using this
  let atSet s := (k (i s)).comp (inc g (hi s))
  refine ⟨⟨Z, pos, w, g, atSet, ?_⟩, rfl⟩
  have ex (s : Finset ι) {j} (e : i s ≤ j) :
      atSet s = (k j).comp (inc g ((hi s).trans (mf e))) := by
    rw [← inc_trans g (hi s) (mf e), ← Slot.comp_assoc, hk _ _ e]
  intro s t d
  let j := max (i (s ∪ t)) (i s)
  rw [← inc_union g d, ex _ (show i (s ∪ t) ≤ j from le_max_left ..),
    ex _ (show i s ≤ j from le_max_right ..), Slot.comp_assoc, inc_trans]

omit [C.ProductLength] in
private theorem finiteVenue [Finite ι] (g : w.Good) (h : ∀ s, 0 < (w.obj s).rk) :
    ∃ V : Venue C ι, V.w = w := by
  let := Fintype.ofFinite ι
  refine ⟨⟨_, h Finset.univ, w, g, fun s => inc g (Finset.subset_univ s), ?_⟩, rfl⟩
  intro s t d
  rw [← inc_union g d, inc_trans]

private theorem posWeave (g : w.Good) (h : ∀ i, 0 < (w.obj {i}).rk)
    (s : Finset ι) : 0 < (w.obj s).rk := by
  induction s using Finset.induction_on with
  | empty =>
    have k := g.unit_iso.rk_eq
    rw [g.unit_on.src, g.unit_on.tgt, rk_one] at k
    rw [← k]; exact zero_lt_one
  | @insert i s hi ih =>
    have d : Disjoint ({i} : Finset ι) s := Finset.disjoint_singleton_left.mpr hi
    have k := (g.mul_iso d).rk_eq
    rw [(g.mul_on _ _).src, (g.mul_on _ _).tgt, rk_mul,
      Finset.singleton_union] at k
    rw [← k]
    exact mul_pos (h i) ih

theorem venue_provider : VenueTask where
  finite X h := by
    obtain ⟨V, e⟩ := finiteVenue (Weave.of_good X)
      (posWeave (Weave.of_good X) (by simpa))
    exact ⟨V, by simp [e]⟩
  countable X h c := by
    obtain ⟨V, e⟩ := countableVenue (Weave.of_good X) c
      (posWeave (Weave.of_good X) (by simpa))
    exact ⟨V, by simp [e]⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Split
end
end

-- Cat.Abel.Defs.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D E : Sheet}

class Spans (j : C.Map D) : Prop where
  presents (A : D.Ob) : ∃ X, j.Dom X ∧ ∃ P i p,
    ((Sheet.Arr.On i P (j.ob X))) ∧ i.Mono ∧ ((Sheet.Arr.On p P A)) ∧ p.Epi

theorem presents (j : C.Map D) [j.Spans] (A : D.Ob) : ∃ X, j.Dom X ∧ ∃ P i p,
    ((Sheet.Arr.On i P (j.ob X))) ∧ i.Mono ∧ ((Sheet.Arr.On p P A)) ∧ p.Epi :=
  Spans.presents A

class FlatImage [D.Tensor] (j : C.Map D) : Prop where
  flat_sub {X : C.Ob} {P : D.Ob} {i : D.Arr} :
    j.Dom X → ((Sheet.Arr.On i P (j.ob X))) → i.Mono → P.Flat

instance [D.Tensor] [D.Biexact] (j : C.Map D) : j.FlatImage where
  flat_sub _ _ _ := Biexact.flat _

structure ExtendsAlong (H : D.Map E) (j : C.Map D) (F : C.Map E)
    [H.PP] [j.PP] [F.PP] : Prop where
  dom {X} : j.Dom X → F.Dom X
  ob (X) : j.Dom X → H.ob (j.ob X) = F.ob X
  arr (f : C.Arr) : j.Dom f.src → j.Dom f.tgt → H.arr (j.arr f) = F.arr f
  cut (X) : j.Dom X → ∀ U, U ≤ X.full → H.cut (j.cut U) = F.cut U

structure ExtendsSymAlong [C.Tensor] [D.Tensor] [E.Tensor]
    (H : D.Map E) (j : C.Map D) (F : C.Map E) [H.Sym] [j.Sym] [F.Sym] : Prop where
  unit : (Sheet.Arr.comp H.unit (H.arr j.unit)) = F.unit
  split (X Y) : j.Dom X → j.Dom Y →
    (Sheet.Arr.comp (H.split (j.ob X) (j.ob Y)) (H.arr (j.split X Y))) = F.split X Y

structure GeneratorIso (j : C.Map D) (H K : D.Map E) [H.PP] [K.PP]
    (a : C.Ob → E.Arr) : Prop where
  on (X) : j.Dom X → ((Sheet.Arr.On (a X) (H.ob (j.ob X)) (K.ob (j.ob X))))
  iso (X) : j.Dom X → (a X).Iso
  natural (f : C.Arr) : j.Dom f.src → j.Dom f.tgt →
    (Sheet.Arr.comp (K.arr (j.arr f)) (a f.src)) = (Sheet.Arr.comp (a f.tgt) (H.arr (j.arr f)))
  cuts (X) : j.Dom X → ∀ U, U ≤ (j.ob X).full →
    (a X).map (H.cut U) = K.cut U
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end

-- Hub.Compare.AbelUpTo.lean
section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet

class AbelUpToTheory : Prop where
  extend {C D E : Sheet} [C.Tensor] [C.Rectangle] [C.PureRects]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.Biexact]
      [E.Ab] [E.Tensor] [E.Rectangle] [E.Biexact]
      (j : C.Map D) [j.Total] [j.PP] [j.Embeds] [j.Spans] [j.Sym] [j.Rect]
      (k : C.Map E) [k.Total] [k.PP] [k.Sym] [k.Rect] :
    ∃ (F : D.Map E) (_ : F.Total) (_ : F.PP) (_ : F.Sym) (η : (F.comp j).Trans k),
      η.IsIso ∧ η.Monoidal ∧ η.Respects
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end

-- Cat.Abel.Spec.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet

class AbelTheory : Prop where
  abel (C : Sheet) :
    ∃ (D : Sheet) (_ : D.Ab) (j : C.Map D) (_ : j.Total) (_ : j.PP),
      j.Embeds ∧ j.Spans ∧ j.StrictAdd ∧ Function.Injective j.ob
  tensor (C : Sheet) [C.Tensor] [C.Rectangle] [C.FlatRects] :
    ∃ (D : Sheet) (_ : D.Ab) (_ : D.Tensor) (_ : D.Rectangle)
      (_ : D.RightExact) (j : C.Map D) (_ : j.Total) (_ : j.PP) (_ : j.Sym),
      j.Embeds ∧ j.Spans ∧ j.StrictAdd ∧ j.StrictMul ∧ j.Rect ∧
      j.FlatImage ∧ Function.Injective j.ob ∧ (C.PureRects → D.Biexact)
  extend {C D E : Sheet} [D.Ab] [E.Ab]
      (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] (F : C.Map E) [F.PP]
      (inj : Set.InjOn j.ob {X | j.Dom X})
      (dom : ∀ ⦃X⦄, j.Dom X → F.Dom X) :
    ∃ (H : D.Map E) (_ : H.Total) (_ : H.PP), H.ExtendsAlong j F
  extend_sym {C D E : Sheet} [C.Tensor] [C.Rectangle]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.RightExact]
      [E.Ab] [E.Tensor] [E.Rectangle] [E.RightExact]
      {j : C.Map D} [j.PP] [j.Embeds] [j.Spans] [j.Sym] [j.Rect] [j.FlatImage]
      {F : C.Map E} [F.PP] [F.Sym] [F.Rect] [F.FlatImage]
      {H : D.Map E} [H.Total] [H.PP] (h : H.ExtendsAlong j F) :
    ∃ (_ : H.Sym), H.ExtendsSymAlong j F
  extend_iso {C D E : Sheet} [D.Ab] [E.Ab]
      {j : C.Map D} [j.PP] [j.Embeds] [j.Spans]
      {H K : D.Map E} [H.Total] [H.PP] [K.Total] [K.PP]
      {a : C.Ob → E.Arr} (h : j.GeneratorIso H K a) :
    ∃ η : H.Trans K, η.IsIso ∧ ∀ X, j.Dom X → η.app (j.ob X) = a X
  trans_ext {C D E : Sheet}
      (j : C.Map D) [j.Spans]
      {H K : D.Map E} [H.Total] [H.PP] [K.Total] [K.PP]
      {η θ : H.Trans K}
      (h : ∀ X, j.Dom X → η.app (j.ob X) = θ.app (j.ob X)) : η = θ
  monoidal {C D E : Sheet}
      [D.Tensor] [D.RightExact] [E.Tensor]
      (j : C.Map D) [j.Spans] [j.FlatImage]
      {H K : D.Map E} [H.Total] [H.PP] [H.Sym] [K.Total] [K.PP] [K.Sym]
      (η : H.Trans K)
      (unit : (Sheet.Arr.comp K.unit (η.app 1)) = H.unit)
      (split : ∀ X Y, j.Dom X → j.Dom Y →
        (Sheet.Arr.comp (K.split (j.ob X) (j.ob Y)) (η.app (j.ob X * j.ob Y))) =
        (Sheet.Arr.comp (η.app (j.ob X) * η.app (j.ob Y)) (H.split (j.ob X) (j.ob Y)))) :
    η.Monoidal
  charge {C D : Sheet} [D.Ab]
      (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] (q : C.Charge) :
    ∃! r : D.Charge, j.Preserves q r
  length {C D : Sheet} [D.Ab] [C.Length]
      (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] :
    ∃ (_ : D.Length), j.LengthPreserving
  ranked {C D : Sheet} [D.Ab] [C.Length] [D.Length]
      (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] [j.LengthPreserving]
      [C.Ranked] : D.Ranked
  complete {C D : Sheet} [D.Ab] [C.Length] [D.Length]
      (j : C.Map D) [j.PP] [j.Embeds] [j.Spans] [j.LengthPreserving]
      [C.Complete] : D.Complete
  product_length {C D : Sheet} [D.Ab]
      [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
      [D.Tensor] [D.Rectangle] [D.Length] [D.Biexact]
      (j : C.Map D) [j.PP] [j.Embeds] [j.Spans]
      [j.Sym] [j.Rect] [j.LengthPreserving] :
    D.ProductLength
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Maps.TransLift.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Map.Trans
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.Trans
open Arr Ob
variable {C D E : Sheet} {F G : C.Map D} {J : D.Map E}
section
variable [J.Full] [J.Faithful]

def lift (η : (J.comp F).Trans (J.comp G)) (w : ∀ X, F.Dom X → J.Dom (F.ob X)) :
    F.Trans G where
  dom d := (η.dom ⟨d, w _ d⟩).1
  app X := J.liftArr (F.ob X) (G.ob X) (η.app X)
  on _ := by (expose_names; exact on_iff.mpr ⟨src_liftArr J (F.ob x) (G.ob x) (η.app x), tgt_liftArr J (F.ob x) (G.ob x) (η.app x)⟩)
  natural' f d e := by
    have := w _ d
    have := w _ e
    have := η.dom ⟨d, w _ d⟩
    have := η.dom ⟨e, w _ e⟩
    (focus (rewrite [← J.arr_inj, arr_comp, arr_comp, arr_liftArr, arr_liftArr]; rotate_left; (expose_names; exact this_2); exact ((comp_dom J G f.tgt).mp this).right; exact on_iff.mpr ⟨Eq.trans (src_app η f.tgt) (comp_ob J F f.tgt), Eq.trans (tgt_app η f.tgt) (comp_ob J G f.tgt)⟩; (expose_names; exact this_1); (expose_names; exact ((comp_dom J G f.src).mp this_3).right); exact on_iff.mpr ⟨Eq.trans (src_app η f.src) (comp_ob J F f.src), Eq.trans (tgt_app η f.src) (comp_ob J G f.src)⟩; exact Eq.trans (F.tgt_arr f) (Eq.symm (src_liftArr J (F.ob f.tgt) (G.ob f.tgt) (η.app f.tgt))); (expose_names; exact Eq.mpr (congrArg (fun x => J.1 x) (F.src_arr f)) this_1); (expose_names; exact Eq.mpr (congrArg (fun x => J.1 x) (F.tgt_arr f)) this_2); exact Eq.mpr (congrArg (fun x => J.1 x) (tgt_liftArr J (F.ob f.tgt) (G.ob f.tgt) (η.app f.tgt))) ((comp_dom J G f.tgt).mp this).right; exact Eq.trans (tgt_liftArr J (F.ob f.src) (G.ob f.src) (η.app f.src)) (Eq.symm (G.src_arr f)); (expose_names; exact Eq.mpr (congrArg (fun x => J.1 x) (src_liftArr J (F.ob f.src) (G.ob f.src) (η.app f.src))) this_1); (expose_names; exact Eq.mpr (congrArg (fun x => J.1 x) (tgt_liftArr J (F.ob f.src) (G.ob f.src) (η.app f.src))) ((comp_dom J G f.src).mp this_3).right); exact Eq.mpr (congrArg (fun x => J.1 x) (G.tgt_arr f)) ((comp_dom J G f.tgt).mp this).right; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (G.arr f) (liftArr J (F.ob f.src) (G.ob f.src) (η.app f.src))) (src_liftArr J (F.ob f.src) (G.ob f.src) (η.app f.src))) (Eq.symm (Eq.trans (src_comp (liftArr J (F.ob f.tgt) (G.ob f.tgt) (η.app f.tgt)) (F.arr f)) (F.src_arr f))), Eq.trans (Eq.trans (tgt_comp (G.arr f) (liftArr J (F.ob f.src) (G.ob f.src) (η.app f.src))) (G.tgt_arr f)) (Eq.symm (Eq.trans (tgt_comp (liftArr J (F.ob f.tgt) (G.ob f.tgt) (η.app f.tgt)) (F.arr f)) (tgt_liftArr J (F.ob f.tgt) (G.ob f.tgt) (η.app f.tgt))))⟩; (expose_names; exact Eq.mpr (congrArg (fun x => J.1 x) (Eq.trans (src_comp (G.arr f) (liftArr J (F.ob f.src) (G.ob f.src) (η.app f.src))) (src_liftArr J (F.ob f.src) (G.ob f.src) (η.app f.src)))) this_1); exact Eq.mpr (congrArg (fun x => J.1 x) (Eq.trans (tgt_comp (G.arr f) (liftArr J (F.ob f.src) (G.ob f.src) (η.app f.src))) (G.tgt_arr f))) ((comp_dom J G f.tgt).mp this).right; try with_reducible rfl))
    exact η.natural (by (expose_names; exact (comp_dom J F f.src).mpr ⟨d, this_1⟩)) (by (expose_names; exact (comp_dom J F f.tgt).mpr ⟨e, this_2⟩))
variable (η : (J.comp F).Trans (J.comp G)) (w : ∀ X, F.Dom X → J.Dom (F.ob X))

theorem arr_lift {X} (d : F.Dom X) : J.arr ((η.lift w).app X) = η.app X :=
  J.arr_liftArr (w _ d) (η.dom ⟨d, w _ d⟩).2 (η.on X)
variable {η}

theorem IsIso.lift (h : η.IsIso) : (η.lift w).IsIso := by
  intro X d
  have := w _ d
  have := η.dom ⟨d, w _ d⟩
  (focus (rewrite [← J.iso_arr_iff_full, arr_lift]; rotate_left; exact d; (expose_names; exact Eq.mpr (congrArg (fun x => J.1 x) (src_app (Trans.lift η w) X)) this_1); exact Eq.mpr (congrArg (fun x => J.1 x) (tgt_app (Trans.lift η w) X)) ((comp_dom J G X).mp this).right; try with_reducible rfl))
  exact h X (by (expose_names; exact (comp_dom J F X).mpr ⟨d, this_1⟩))
section
variable [F.PP] [G.PP] [J.PP] [J.Reflects]

theorem Respects.lift (h : η.Respects) : (η.lift w).Respects := by
  intro X d U u
  have := w _ d
  have e := η.dom ⟨d, w _ d⟩
  (focus (rewrite [← J.cut_inj e.2, cut_map, arr_lift]; rotate_left; exact d; exact Eq.mpr (congrArg (fun x => J.1 x) (src_app (Trans.lift η w) X)) this; exact Eq.mpr (congrArg (fun x => J.1 x) (tgt_app (Trans.lift η w) X)) ((comp_dom J G X).mp e).right; exact Eq.mpr (congrArg (fun x => F.cut U ≤ x.full) (src_app (Trans.lift η w) X)) (cut_le_full F d u); exact le_trans (map_le_full ((Trans.lift η w).app X) (F.cut U)) (Eq.mpr (congrArg (fun x => x.full ≤ (G.ob X).full) (tgt_app (Trans.lift η w) X)) (le_refl (G.ob X).full)); exact cut_le_full G ((comp_dom J G X).mp e).left u; try with_reducible rfl))
  exact h X (by exact (comp_dom J F X).mpr ⟨d, this⟩) U u

theorem Pres.lift (h : η.Pres) : (η.lift w).Pres := by
  intro X d U u
  have := w _ d
  have e := η.dom ⟨d, w _ d⟩
  (focus (rewrite [← J.cut_le_cut e.2, cut_map, arr_lift]; rotate_left; exact d; exact Eq.mpr (congrArg (fun x => J.1 x) (src_app (Trans.lift η w) X)) this; exact Eq.mpr (congrArg (fun x => J.1 x) (tgt_app (Trans.lift η w) X)) ((comp_dom J G X).mp e).right; exact Eq.mpr (congrArg (fun x => F.cut U ≤ x.full) (src_app (Trans.lift η w) X)) (cut_le_full F d u); exact le_trans (map_le_full ((Trans.lift η w).app X) (F.cut U)) (Eq.mpr (congrArg (fun x => x.full ≤ (G.ob X).full) (tgt_app (Trans.lift η w) X)) (le_refl (G.ob X).full)); exact cut_le_full G ((comp_dom J G X).mp e).left u; try with_reducible rfl))
  exact h X (by exact (comp_dom J F X).mpr ⟨d, this⟩) U u
end

theorem Monoidal.lift [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] [J.Sym]
    (h : η.Monoidal) : (η.lift w).Monoidal where
  unit := by
    have := (J.comp F).dom_one
    have := (J.comp G).dom_one
    (focus (rewrite [← J.arr_inj, arr_comp, arr_lift]; rotate_left; (expose_names; exact ((comp_dom J F 1).mp this_1).left); exact Eq.trans (tgt_app (Trans.lift η w) 1) (Eq.symm (src_unit G)); (expose_names; exact Eq.mpr (congrArg (fun x => J.1 x) (src_app (Trans.lift η w) 1)) ((comp_dom J F 1).mp this_1).right); exact Eq.mpr (congrArg (fun x => J.1 x) (tgt_app (Trans.lift η w) 1)) ((comp_dom J G 1).mp this).right; exact Eq.mpr (congrArg (fun x => J.1 x) (tgt_unit G)) (dom_one J); exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp G.unit ((Trans.lift η w).app 1)) (src_app (Trans.lift η w) 1)) (Eq.symm (src_unit F)), Eq.trans (Eq.trans (tgt_comp G.unit ((Trans.lift η w).app 1)) (tgt_unit G)) (Eq.symm (tgt_unit F))⟩; (expose_names; exact Eq.mpr (congrArg (fun x => J.1 x) (Eq.trans (src_comp G.unit ((Trans.lift η w).app 1)) (src_app (Trans.lift η w) 1))) ((comp_dom J F 1).mp this_1).right); exact Eq.mpr (congrArg (fun x => J.1 x) (Eq.trans (tgt_comp G.unit ((Trans.lift η w).app 1)) (tgt_unit G))) (dom_one J); try with_reducible rfl))
    apply J.iso_unit.mono.cancel (by exact Eq.trans (Eq.trans (tgt_comp (J.arr G.unit) (η.app 1)) (Eq.trans (J.tgt_arr G.unit) (congrArg (fun x => J.5 x) (tgt_unit G)))) (Eq.symm (src_unit J))) (by exact Eq.trans (Eq.trans (J.tgt_arr F.unit) (congrArg (fun x => J.5 x) (tgt_unit F))) (Eq.symm (src_unit J)))
    rw [← comp_assoc, ← comp_unit, h.unit, comp_unit]
  split X Y d e := by
    have d' : (J.comp F).Dom X := ⟨d, w _ d⟩
    have e' : (J.comp F).Dom Y := ⟨e, w _ e⟩
    have := (J.comp F).dom_mul d' e'
    have := η.dom this
    have a := η.dom d'
    have b := η.dom e'
    (focus (rewrite [← J.arr_inj, arr_comp, arr_lift, arr_comp]; rotate_left; exact Eq.trans (tgt_split F X Y) (Eq.symm (Eq.trans (src_mul ((Trans.lift η w).app X) ((Trans.lift η w).app Y)) (Eq.trans (congrArg (fun x => x * ((Trans.lift η w).app Y).src) (src_app (Trans.lift η w) X)) (congrArg (fun x => F.ob X * x) (src_app (Trans.lift η w) Y))))); (expose_names; exact Eq.mpr (congrArg (fun x => J.1 x) (src_split F X Y)) ((comp_dom J F (X * Y)).mp this_1).right); exact Eq.mpr (congrArg (fun x => J.1 x) (tgt_split F X Y)) (dom_mul J ((comp_dom J F X).mp d').right ((comp_dom J F Y).mp e').right); exact Eq.mpr (congrArg (fun x => J.1 x) (Eq.trans (tgt_mul ((Trans.lift η w).app X) ((Trans.lift η w).app Y)) (Eq.trans (congrArg (fun x => x * ((Trans.lift η w).app Y).tgt) (tgt_app (Trans.lift η w) X)) (congrArg (fun x => G.ob X * x) (tgt_app (Trans.lift η w) Y))))) (dom_mul J ((comp_dom J G X).mp a).right ((comp_dom J G Y).mp b).right); (expose_names; exact ((comp_dom J F (X * Y)).mp this_1).left); exact Eq.trans (tgt_app (Trans.lift η w) (X * Y)) (Eq.symm (src_split G X Y)); (expose_names; exact Eq.mpr (congrArg (fun x => J.1 x) (src_app (Trans.lift η w) (X * Y))) ((comp_dom J F (X * Y)).mp this_1).right); exact Eq.mpr (congrArg (fun x => J.1 x) (tgt_app (Trans.lift η w) (X * Y))) ((comp_dom J G (X * Y)).mp this).right; exact Eq.mpr (congrArg (fun x => J.1 x) (tgt_split G X Y)) (dom_mul J ((comp_dom J G X).mp a).right ((comp_dom J G Y).mp b).right); exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (G.split X Y) ((Trans.lift η w).app (X * Y))) (src_app (Trans.lift η w) (X * Y))) (Eq.symm (Eq.trans (src_comp ((Trans.lift η w).app X * (Trans.lift η w).app Y) (F.split X Y)) (src_split F X Y))), Eq.trans (Eq.trans (tgt_comp (G.split X Y) ((Trans.lift η w).app (X * Y))) (tgt_split G X Y)) (Eq.symm (Eq.trans (tgt_comp ((Trans.lift η w).app X * (Trans.lift η w).app Y) (F.split X Y)) (Eq.trans (tgt_mul ((Trans.lift η w).app X) ((Trans.lift η w).app Y)) (Eq.trans (congrArg (fun x => x * ((Trans.lift η w).app Y).tgt) (tgt_app (Trans.lift η w) X)) (congrArg (fun x => G.ob X * x) (tgt_app (Trans.lift η w) Y))))))⟩; (expose_names; exact Eq.mpr (congrArg (fun x => J.1 x) (Eq.trans (src_comp (G.split X Y) ((Trans.lift η w).app (X * Y))) (src_app (Trans.lift η w) (X * Y)))) ((comp_dom J F (X * Y)).mp this_1).right); exact Eq.mpr (congrArg (fun x => J.1 x) (Eq.trans (tgt_comp (G.split X Y) ((Trans.lift η w).app (X * Y))) (tgt_split G X Y))) (dom_mul J ((comp_dom J G X).mp a).right ((comp_dom J G Y).mp b).right); try with_reducible rfl))
    apply (J.iso_split a.2 b.2).mono.cancel (by exact Eq.trans (Eq.trans (tgt_comp (J.arr (G.split X Y)) (η.app (X * Y))) (Eq.trans (J.tgt_arr (G.split X Y)) (congrArg (fun x => J.5 x) (tgt_split G X Y)))) (Eq.symm (src_split J (G.ob X) (G.ob Y)))) (by exact Eq.trans (Eq.trans (tgt_comp (J.arr ((Trans.lift η w).app X * (Trans.lift η w).app Y)) (J.arr (F.split X Y))) (Eq.trans (J.tgt_arr ((Trans.lift η w).app X * (Trans.lift η w).app Y)) (congrArg (fun x => J.5 x) (Eq.trans (tgt_mul ((Trans.lift η w).app X) ((Trans.lift η w).app Y)) (Eq.trans (congrArg (fun x => x * ((Trans.lift η w).app Y).tgt) (tgt_app (Trans.lift η w) X)) (congrArg (fun x => G.ob X * x) (tgt_app (Trans.lift η w) Y))))))) (Eq.symm (src_split J (G.ob X) (G.ob Y))))
    (focus (rewrite [← comp_assoc, ← comp_split, h.split, ← comp_assoc (J.split _ _), ← J.split_nat_on ((η.lift w).on X) ((η.lift w).on Y), arr_lift, arr_lift, comp_assoc, comp_split]; rotate_left; exact ((comp_dom J F Y).mp e').left; exact ((comp_dom J F X).mp d').left; exact ((comp_dom J F X).mp d').right; exact ((comp_dom J G X).mp a).right; exact ((comp_dom J F Y).mp e').right; exact ((comp_dom J G Y).mp b).right; exact (comp_dom J F X).mpr ⟨((comp_dom J F X).mp d').left, ((comp_dom J F X).mp d').right⟩; exact (comp_dom J F Y).mpr ⟨((comp_dom J F Y).mp e').left, ((comp_dom J F Y).mp e').right⟩; try with_reducible rfl))
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.Trans
end
end
end

-- Cat.Maps.Quasi.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Arr Ob
variable {C D : Sheet} (F : C.Map D) [F.EssSurj]

def quasiData : D.idMap.LiftData F :=
  LiftData.ofExists fun X _ => EssSurj.ess_surj X
variable [F.Full] [F.Faithful]

abbrev quasi : D.Map C := F.quasiData.lift

theorem dom_quasi_ob (X) : F.Dom (F.quasi.ob X) :=
  F.quasiData.dom_lift_ob X

instance : (F.comp F.quasi).Total := ⟨fun _ => by (expose_names; exact (comp_dom F (quasi F) x).mpr ⟨(LiftData.dom_lift (quasiData F) x).mpr ((inclusion_dom (fun x => True) x).mpr True.intro), LiftData.dom_lift_ob (quasiData F) x⟩)⟩

def quasiTarget : (F.comp F.quasi).Trans D.idMap := F.quasiData.compare

theorem isIso_quasiTarget : F.quasiTarget.IsIso :=
  F.quasiData.isIso_compare

private def rawSource :
    (F.comp (F.quasi.comp F)).Trans (F.comp C.idMap) where
  dom _ := by (expose_names; exact (comp_dom F (idMap C) X).mpr ⟨(inclusion_dom (fun x => True) X).mpr ((inclusion_dom (fun x => True) (F.ob X)).mp ((LiftData.dom_lift (quasiData F) (F.ob X)).mp ((comp_dom (quasi F) F X).mp ((comp_dom F (comp (quasi F) F) X).mp h).left).right)), Eq.mpr (congrArg (fun x => F.1 x) (inclusion_ob (fun x => True) X)) ((comp_dom (quasi F) F X).mp ((comp_dom F (comp (quasi F) F) X).mp h).left).left⟩)
  app X := F.quasiTarget.app (F.ob X)
  on _ := by (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (Trans.src_app (quasiTarget F) (F.ob x)) (comp_ob F (quasi F) (F.ob x))) (Eq.symm (Eq.trans (comp_ob F (comp (quasi F) F) x) (congrArg (fun x => F.5 x) (comp_ob (quasi F) F x)))), Eq.trans (Eq.trans (Trans.tgt_app (quasiTarget F) (F.ob x)) (inclusion_ob (fun x => True) (F.ob x))) (Eq.symm (Eq.trans (comp_ob F (idMap C) x) (congrArg (fun x => F.5 x) (inclusion_ob (fun x => True) x))))⟩)
  natural' f _ _ := (F.quasiTarget.pre F).natural (by (expose_names; exact (comp_dom (comp F (quasi F)) F ((idMap C).arr f).src).mpr ⟨Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans ((idMap C).src_arr f) (inclusion_ob (fun x => True) f.src))) ((comp_dom (quasi F) F f.src).mp ((comp_dom F (comp (quasi F) F) f.src).mp h).left).left, (comp_dom F (quasi F) (F.ob ((idMap C).arr f).src)).mpr ⟨(LiftData.dom_lift (quasiData F) (F.ob ((idMap C).arr f).src)).mpr ((inclusion_dom (fun x => True) (F.ob ((idMap C).arr f).src)).mpr ((inclusion_dom (fun x => True) (F.ob f.tgt)).mp ((LiftData.dom_lift (quasiData F) (F.ob f.tgt)).mp ((comp_dom (quasi F) F f.tgt).mp ((comp_dom F (comp (quasi F) F) f.tgt).mp h_1).left).right))), LiftData.dom_lift_ob (quasiData F) (F.ob ((idMap C).arr f).src)⟩⟩)) (by (expose_names; exact (comp_dom (comp F (quasi F)) F ((idMap C).arr f).tgt).mpr ⟨Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans ((idMap C).tgt_arr f) (inclusion_ob (fun x => True) f.tgt))) ((comp_dom (quasi F) F f.tgt).mp ((comp_dom F (comp (quasi F) F) f.tgt).mp h_1).left).left, (comp_dom F (quasi F) (F.ob ((idMap C).arr f).tgt)).mpr ⟨(LiftData.dom_lift (quasiData F) (F.ob ((idMap C).arr f).tgt)).mpr ((inclusion_dom (fun x => True) (F.ob ((idMap C).arr f).tgt)).mpr ((inclusion_dom (fun x => True) (F.ob f.tgt)).mp ((LiftData.dom_lift (quasiData F) (F.ob f.tgt)).mp ((comp_dom (quasi F) F f.tgt).mp ((comp_dom F (comp (quasi F) F) f.tgt).mp h_1).left).right))), LiftData.dom_lift_ob (quasiData F) (F.ob ((idMap C).arr f).tgt)⟩⟩))

private theorem rawIso : F.rawSource.IsIso :=
  fun X _ => F.isIso_quasiTarget _ (by (expose_names; exact (comp_dom F (quasi F) (F.ob X)).mpr ⟨(LiftData.dom_lift (quasiData F) (F.ob X)).mpr ((inclusion_dom (fun x => True) (F.ob X)).mpr ((inclusion_dom (fun x => True) (F.ob X)).mp ((LiftData.dom_lift (quasiData F) (F.ob X)).mp ((comp_dom (quasi F) F X).mp ((comp_dom F (comp (quasi F) F) X).mp h).left).right))), LiftData.dom_lift_ob (quasiData F) (F.ob X)⟩))

def quasiSource : (F.quasi.comp F).Trans C.idMap :=
  F.rawSource.lift (by intros; (expose_names; exact Eq.mpr (congrArg (fun x => F.1 x) (comp_ob (quasi F) F X)) (LiftData.dom_lift_ob (quasiData F) (F.ob X))))

theorem isIso_quasiSource : F.quasiSource.IsIso :=
  F.rawIso.lift _

theorem arr_quasiSource {X} (d : F.Dom X) :
    F.arr (F.quasiSource.app X) = F.quasiTarget.app (F.ob X) :=
  F.rawSource.arr_lift _ (by exact (comp_dom (quasi F) F X).mpr ⟨d, (LiftData.dom_lift (quasiData F) (F.ob X)).mpr ((inclusion_dom (fun x => True) (F.ob X)).mpr True.intro)⟩)

theorem arr_quasiTarget (Y) :
    F.quasi.arr (F.quasiTarget.app Y) = F.quasiSource.app (F.quasi.ob Y) := by
  (focus (rewrite [← F.arr_inj, arr_quasiSource]; rotate_left; exact LiftData.dom_lift_ob (quasiData F) Y; exact par_iff.mpr ⟨Eq.trans (Eq.trans ((quasi F).src_arr ((quasiTarget F).app Y)) (congrArg (fun x => (quasi F).5 x) (Eq.trans (Trans.src_app (quasiTarget F) Y) (comp_ob F (quasi F) Y)))) (Eq.symm (Eq.trans (Trans.src_app (quasiSource F) ((quasi F).ob Y)) (comp_ob (quasi F) F ((quasi F).ob Y)))), Eq.trans (Eq.trans ((quasi F).tgt_arr ((quasiTarget F).app Y)) (congrArg (fun x => (quasi F).5 x) (Eq.trans (Trans.tgt_app (quasiTarget F) Y) (inclusion_ob (fun x => True) Y)))) (Eq.symm (Eq.trans (Trans.tgt_app (quasiSource F) ((quasi F).ob Y)) (inclusion_ob (fun x => True) ((quasi F).ob Y))))⟩; exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans ((quasi F).src_arr ((quasiTarget F).app Y)) (congrArg (fun x => (quasi F).5 x) (Eq.trans (Trans.src_app (quasiTarget F) Y) (comp_ob F (quasi F) Y))))) (LiftData.dom_lift_ob (quasiData F) (F.ob ((quasi F).ob Y))); exact Eq.mpr (congrArg (fun x => F.1 x) (Eq.trans ((quasi F).tgt_arr ((quasiTarget F).app Y)) (congrArg (fun x => (quasi F).5 x) (Eq.trans (Trans.tgt_app (quasiTarget F) Y) (inclusion_ob (fun x => True) Y))))) (LiftData.dom_lift_ob (quasiData F) Y); try with_reducible rfl))
  apply (F.isIso_quasiTarget Y (by exact (comp_dom F (quasi F) Y).mpr ⟨(LiftData.dom_lift (quasiData F) Y).mpr ((inclusion_dom (fun x => True) Y).mpr True.intro), LiftData.dom_lift_ob (quasiData F) Y⟩)).mono.cancel (by exact Eq.trans (Eq.trans (F.tgt_arr ((quasi F).arr ((quasiTarget F).app Y))) (congrArg (fun x => F.5 x) (Eq.trans ((quasi F).tgt_arr ((quasiTarget F).app Y)) (congrArg (fun x => (quasi F).5 x) (Eq.trans (Trans.tgt_app (quasiTarget F) Y) (inclusion_ob (fun x => True) Y)))))) (Eq.symm (Eq.trans (Trans.src_app (quasiTarget F) Y) (comp_ob F (quasi F) Y)))) (by exact Eq.trans (Eq.trans (Trans.tgt_app (quasiTarget F) (F.ob ((quasi F).ob Y))) (inclusion_ob (fun x => True) (F.ob ((quasi F).ob Y)))) (Eq.symm (Eq.trans (Trans.src_app (quasiTarget F) Y) (comp_ob F (quasi F) Y))))
  exact (F.quasiTarget.natural_on (F.quasiTarget.on Y) (by exact (comp_dom F (quasi F) ((comp F (quasi F)).ob Y)).mpr ⟨(LiftData.dom_lift (quasiData F) ((comp F (quasi F)).ob Y)).mpr ((inclusion_dom (fun x => True) ((comp F (quasi F)).ob Y)).mpr True.intro), LiftData.dom_lift_ob (quasiData F) ((comp F (quasi F)).ob Y)⟩) (by exact (comp_dom F (quasi F) ((idMap D).ob Y)).mpr ⟨(LiftData.dom_lift (quasiData F) ((idMap D).ob Y)).mpr ((inclusion_dom (fun x => True) ((idMap D).ob Y)).mpr True.intro), LiftData.dom_lift_ob (quasiData F) ((idMap D).ob Y)⟩)).symm
section
variable [F.PP] [F.Embeds]

theorem respects_quasiTarget : F.quasiTarget.Respects :=
  F.quasiData.respects_compare

private theorem rawRespects : F.rawSource.Respects :=
  fun X _ U u => (F.respects_quasiTarget.pre F) X (by (expose_names; exact (comp_dom (comp F (quasi F)) F X).mpr ⟨((comp_dom (quasi F) F X).mp ((comp_dom F (comp (quasi F) F) X).mp h).left).left, (comp_dom F (quasi F) (F.ob X)).mpr ⟨(LiftData.dom_lift (quasiData F) (F.ob X)).mpr ((inclusion_dom (fun x => True) (F.ob X)).mpr ((inclusion_dom (fun x => True) (F.ob X)).mp ((LiftData.dom_lift (quasiData F) (F.ob X)).mp ((comp_dom (quasi F) F X).mp ((comp_dom F (comp (quasi F) F) X).mp h).left).right))), LiftData.dom_lift_ob (quasiData F) (F.ob X)⟩⟩)) U u

theorem respects_quasiSource : F.quasiSource.Respects :=
  F.rawRespects.lift _
end
variable [C.Tensor] [D.Tensor] [F.Sym]

theorem monoidal_quasiTarget : F.quasiTarget.Monoidal :=
  F.quasiData.monoidal_compare

private theorem rawMonoidal : F.rawSource.Monoidal where
  unit := by
    have h := (F.monoidal_quasiTarget.pre F).unit
    rw [inclusion_comp_unit] at h
    rw [comp_inclusion_unit, ← assoc_unit]
    exact h
  split X Y _ _ := by
    have h := (F.monoidal_quasiTarget.pre F).split X Y (by (expose_names; exact (comp_dom (comp F (quasi F)) F X).mpr ⟨((comp_dom (quasi F) F X).mp ((comp_dom F (comp (quasi F) F) X).mp h).left).left, (comp_dom F (quasi F) (F.ob X)).mpr ⟨(LiftData.dom_lift (quasiData F) (F.ob X)).mpr ((inclusion_dom (fun x => True) (F.ob X)).mpr ((inclusion_dom (fun x => True) (F.ob Y)).mp ((LiftData.dom_lift (quasiData F) (F.ob Y)).mp ((comp_dom (quasi F) F Y).mp ((comp_dom F (comp (quasi F) F) Y).mp h_1).left).right))), LiftData.dom_lift_ob (quasiData F) (F.ob X)⟩⟩)) (by (expose_names; exact (comp_dom (comp F (quasi F)) F Y).mpr ⟨((comp_dom (quasi F) F Y).mp ((comp_dom F (comp (quasi F) F) Y).mp h_1).left).left, (comp_dom F (quasi F) (F.ob Y)).mpr ⟨(LiftData.dom_lift (quasiData F) (F.ob Y)).mpr ((inclusion_dom (fun x => True) (F.ob Y)).mpr ((inclusion_dom (fun x => True) (F.ob Y)).mp ((LiftData.dom_lift (quasiData F) (F.ob Y)).mp ((comp_dom (quasi F) F Y).mp ((comp_dom F (comp (quasi F) F) Y).mp h_1).left).right))), LiftData.dom_lift_ob (quasiData F) (F.ob Y)⟩⟩))
    rw [inclusion_comp_split] at h
    (focus (rewrite [comp_inclusion_split, ← assoc_split]; rotate_left; (expose_names; exact (comp_dom (comp F (quasi F)) F X).mpr ⟨((comp_dom (quasi F) F X).mp ((comp_dom F (comp (quasi F) F) X).mp h_1).left).left, (comp_dom F (quasi F) (F.ob X)).mpr ⟨(LiftData.dom_lift (quasiData F) (F.ob X)).mpr ((inclusion_dom (fun x => True) (F.ob X)).mpr ((inclusion_dom (fun x => True) (F.ob Y)).mp ((LiftData.dom_lift (quasiData F) (F.ob Y)).mp ((comp_dom (quasi F) F Y).mp ((comp_dom F (comp (quasi F) F) Y).mp h_2).left).right))), LiftData.dom_lift_ob (quasiData F) (F.ob X)⟩⟩); (expose_names; exact (comp_dom (comp F (quasi F)) F Y).mpr ⟨((comp_dom (quasi F) F Y).mp ((comp_dom F (comp (quasi F) F) Y).mp h_2).left).left, (comp_dom F (quasi F) (F.ob Y)).mpr ⟨(LiftData.dom_lift (quasiData F) (F.ob Y)).mpr ((inclusion_dom (fun x => True) (F.ob Y)).mpr ((inclusion_dom (fun x => True) (F.ob Y)).mp ((LiftData.dom_lift (quasiData F) (F.ob Y)).mp ((comp_dom (quasi F) F Y).mp ((comp_dom F (comp (quasi F) F) Y).mp h_2).left).right))), LiftData.dom_lift_ob (quasiData F) (F.ob Y)⟩⟩); (expose_names; exact ((comp_dom (quasi F) F X).mp ((comp_dom F (comp (quasi F) F) X).mp h_1).left).left); (expose_names; exact ((comp_dom (quasi F) F Y).mp ((comp_dom F (comp (quasi F) F) Y).mp h_2).left).left); try with_reducible rfl))
    exact h

theorem monoidal_quasiSource : F.quasiSource.Monoidal :=
  F.rawMonoidal.lift _
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end
