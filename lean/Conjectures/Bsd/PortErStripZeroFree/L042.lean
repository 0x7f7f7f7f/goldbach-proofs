import Conjectures.Bsd.PortErStripZeroFree.L018
import Conjectures.Bsd.PortErStripZeroFree.L020
import Conjectures.Bsd.PortErStripZeroFree.L029
import Conjectures.Bsd.PortErStripZeroFree.L037
import Conjectures.Bsd.PortErStripZeroFree.L041

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- ChargedBits/RingActionGraphs.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub
variable {L L' : Lin} {ι κ α R : Type} [Finite ι] [Finite κ] [Finite α] [Ring R]

abbrev Graph (L : Lin) := L.Sub (Unit ⊕ Unit)

def IsGraph (G : Graph L) (a : AddMonoid.End L.M) : Prop := ∀ x, x ∈ G ↔ a (x (.inl ())) = x (.inr ())

def Sends (G : Graph L) (X Y : L.Sub ι) : Prop := G.left ι ⊓ X.comap (.pull (.inl (), ·)) ≤ Y.comap (.pull (.inr (), ·))

def IsRep (G : R → Graph L) : Prop := ∃ op : R →+* AddMonoid.End L.M, ∀ a, IsGraph (G a) (op a)

variable {G : Graph L} {a b : AddMonoid.End L.M} {X Y : L.Sub ι}

theorem Sends.hom (h : Sends G X Y) (φ : Hom L L') : Sends (φ G) (φ X) (φ Y) := by simpa [Sends] using φ.mono h

@[simp] theorem sends_emb [Ranked L] [Ranked L'] (φ : Emb L L') : Sends (φ G) (φ X) (φ Y) ↔ Sends G X Y := by
  conv_rhs => rw [Sends, ← φ.le_iff]
  simp [Sends]

namespace IsGraph
variable (h : IsGraph G a)
include h

theorem sends : Sends G X Y ↔ ∀ x ∈ X, (fun i => a (x i)) ∈ Y :=
  ⟨fun s x m => by simpa using @s (fun p => p.1.elim (fun _ => x p.2) fun _ => a (x p.2)) (by simpa [h _] using m),
    fun s x m => by simp [h _] at m; simpa [m.1] using s _ m.2⟩

theorem unique {G'} (h' : IsGraph G' a) : G = G' := by apply Lin.Sub.ext; intro; rw [h, h']

theorem map_fst : G.map .fst = ⊤ := top_le_iff.1 fun x _ => ⟨Sum.elim x fun i => a (x i), (h _).2 rfl, by simp⟩

theorem inj : ∀ x ∈ G, Mat.fst.app x = 0 → x = 0 := fun x m e => by
  simp [funext_iff, Unique.forall_iff, h _] at m e ⊢; simp [← m, e]

theorem rk_eq [Ranked L] : rk G = 1 := by rw [← rk_map_eq h.inj, h.map_fst]; simp

theorem rk_tens [Ranked L] (s : Sends G X X) : rk (G.tens X) = rk X := by
  refine (Ranked.rank_map (f := .pull (.inl (), ·)) (fun x m e => ?_) (le_antisymm (map_le_iff.2 fun x m => ?_) fun x m => ?_)).symm
  · simp [funext_iff, Unique.forall_iff, h _] at m e ⊢; simp [← m.1, e]
  · simpa using (mem_tens.1 m).2 _
  · exact ⟨fun p => p.1.elim (fun _ => x p.2) fun _ => a (x p.2), by simpa [h _] using ⟨m, h.sends.1 s x m⟩, by simp⟩

theorem hom (φ : Hom L L') : ∃ b, IsGraph (φ G) b := by
  have t (u : L'.M) : ∃ x ∈ φ G, x (.inl ()) = u := by
    have : (fun _ => u) ∈ (φ G).map .fst := by rw [← φ.map_map, h.map_fst]; simp
    simpa [funext_iff, Unique.forall_iff] using this
  have i {x y} (m : x ∈ φ G) (m' : y ∈ φ G) (e : x (.inl ()) = y (.inl ())) : x = y := by
    have l := φ.mono (show G ⊓ ker .fst ≤ ⊥ from fun x m => h.inj x m.1 m.2)
    simpa [sub_eq_zero] using @l (x - y) (by simpa [funext_iff, Unique.forall_iff, e] using sub_mem m m')
  choose f m e using t
  refine ⟨AddMonoidHom.mk' (f · (.inr ())) fun u v => congrFun (i (m _) (add_mem (m u) (m v)) (by simp [e])) _, fun x =>
    ⟨fun k => congrFun (i (m _) k (e _)) _, fun k => ?_⟩⟩
  convert m (x (.inl ())); ext (_ | _); exacts [(e _).symm, k.symm]

end IsGraph

def ends (C : Class L) : Subring (AddMonoid.End L.M) :=
  let p (i : Fin 3) : Mat (Fin 3) Unit := .pull fun _ => i
  { carrier := {a | ∃ G, IsGraph G a ∧ C G}
    zero_mem' := ⟨ker .snd, fun x => by simp [funext_iff, Unique.forall_iff, eq_comm], by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))⟩
    one_mem' := ⟨ker (.fst - .snd), fun x => by simp [funext_iff, Unique.forall_iff, sub_eq_zero], by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))⟩
    neg_mem' := fun ⟨G, g, c⟩ => ⟨G.comap (.pair .fst (-.snd)), fun x => Iff.trans (by simp [g _]; rfl) neg_eq_iff_eq_neg.symm, C.comap c⟩, add_mem' {a b} := fun ⟨G, g, c⟩ ⟨H, h, d⟩ =>
      ⟨(G.comap (.pair (p 0) (p 1)) ⊓ H.comap (.pair (p 0) (p 2))).map (.pair (p 0) (p 1 + p 2)), fun x =>
        show _ ↔ a _ + b _ = _ from ⟨by rintro ⟨y, m, rfl⟩; simp [g _, h _, p] at m; simp [p, m], fun e =>
          ⟨![x (.inl ()), a (x (.inl ())), b (x (.inl ()))], by simp [g _, h _, p], by simpa [p, funext_iff, Unique.forall_iff]⟩⟩, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))⟩
    mul_mem' {a b} := fun ⟨G, g, c⟩ ⟨H, h, d⟩ =>
      ⟨(H.comap (.pair (p 0) (p 1)) ⊓ G.comap (.pair (p 1) (p 2))).map (.pair (p 0) (p 2)), fun x =>
        ⟨by rintro ⟨y, m, rfl⟩; simp [g _, h _, p] at m; simp [p, m], fun e =>
          ⟨![x (.inl ()), b (x (.inl ())), x (.inr ())], by simpa [g _, h _, p], by simp [p, funext_iff]⟩⟩, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))⟩ }

theorem IsGraph.of_ends {C : Class L} (h : IsGraph G a) : a ∈ ends C → C G := fun ⟨_, g, c⟩ => g.unique h ▸ c

namespace IsRep
variable {G : R → Graph L}

def op (h : IsRep G) : R →+* AddMonoid.End L.M := h.choose
theorem isGraph (h : IsRep G) (a) : IsGraph (G a) (h.op a) := h.choose_spec a

theorem of_fun (f : R → AddMonoid.End L.M) (g : ∀ a, IsGraph (G a) (f a)) (one : ∀ u, f 1 u = u)
    (mul : ∀ a b u, f (a * b) u = f a (f b u)) (add : ∀ a b u, f (a + b) u = f a u + f b u) : IsRep G :=
  ⟨.mk' ⟨⟨f, AddMonoidHom.ext one⟩, fun a b => AddMonoidHom.ext (mul a b)⟩ fun a b => AddMonoidHom.ext (add a b), g⟩

theorem hom (h : IsRep G) (φ : Hom L L') : IsRep fun a => φ (G a) := by
  obtain ⟨op, h⟩ := h
  choose f g using fun a => (h a).hom φ
  let p (i : Fin 3) : Mat (Fin 3) Unit := .pull fun _ => i
  refine of_fun f g (fun u => ?_) (fun a b u => ?_) fun a b u => ?_
  · have l := φ.mono (X := ⊤) (Y := (G 1).comap (.pair (1 : Mat Unit Unit) 1)) fun x => by simp [h _ _]
    simpa [g _ _] using @l fun _ => u
  · have l := φ.mono (X := (G b).comap (.pair (p 0) (p 1)) ⊓ (G a).comap (.pair (p 1) (p 2))) (Y := (G (a * b)).comap (.pair (p 0) (p 2)))
      fun x => by simp +contextual [h _ _, p]
    simpa [g _ _, p] using @l ![u, f b u, f a (f b u)]
  · have l := φ.mono (X := (G a).comap (.pair (p 0) (p 1)) ⊓ (G b).comap (.pair (p 0) (p 2))) (Y := (G (a + b)).comap (.pair (p 0) (p 1 + p 2)))
      fun x => by simp [h _ _, p]; intro e e'; rw [← e, ← e']; rfl
    simpa [g _ _, p] using @l ![u, f a u, f b u]

theorem lim {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] [Ranked L'] {P : Families L} (Λ : UltraOn 𝒰 P L')
    {G : ∀ i, R → Graph (L i)} (h : ∀ i, IsRep (G i)) (p : ∀ a, P (G · a)) : IsRep fun a => Λ.lim (G · a) := by
  let φ : Hom P.toClass.lin L' := Λ.limHom (fun i => (term i).comp P.toClass.incl) P.toClass.incl_mem
  have : IsRep fun a => P.toClass.toLin (family (G · a)) (by simpa using p a) :=
    of_fun (fun a => AddMonoidHom.mk' (M := ∀ i, (L i).M) (G := ∀ i, (L i).M) (fun u i => (h i).op a (u i)) fun u v => funext fun i => map_add ..)
      (fun a x => (forall_congr' fun i => (h i).isGraph a _).trans funext_iff.symm)
      (fun u => funext fun i => (let hCongr1 := map_one (h i).op; congr(($hCongr1) (u i)))) (fun a b u => funext fun i => (let hCongr1 := map_mul (h i).op a b; congr(($hCongr1) (u i))))
      fun a b u => funext fun i => (let hCongr1 := map_add (h i).op a b; congr(($hCongr1) (u i)))
  convert this.hom φ using 2; show _ = Λ.lim _; simp

theorem subquot (h : IsRep G) (S : Subquot L α) (top : ∀ a, Sends (G a) S.top S.top) (bot : ∀ a, Sends (G a) S.bot S.bot) :
    IsRep (fun a => S.lax (G a)) ∧
      ∀ {ι : Type} [Finite ι] (a) (X Y : S.lin.Sub ι), Sends (G a) (S.lift X) (S.lift Y) → Sends (S.lax (G a)) X Y := by
  obtain ⟨op, h⟩ := h
  let c : S.top →+ S.lin.M := .mk' (fun t => S.cls (fun _ : Unit => t) ()) fun _ _ => rfl
  have sur : Function.Surjective c := fun u => let ⟨t, e⟩ := S.cls_surjective fun _ : Unit => u; ⟨t (), congrFun e ()⟩
  have zero (t) : c t = 0 ↔ t.1 ∈ S.bot := by
    show S.cls (fun _ : Unit => t) () = 0 ↔ _; simpa [funext_iff, Unique.forall_iff, Subquot.flat] using S.cls_eq_zero (t := fun _ : Unit => t)
  let r (a) : S.top →+ S.top := .mk' (fun t => ⟨_, (h a).sends.1 (top a) _ t.2⟩) fun _ _ => by ext; simp
  have k (a) : ∃ f : AddMonoid.End S.lin.M, ∀ t, f (c t) = c (r a t) :=
    ⟨c.liftOfSurjective sur ⟨c.comp (r a), fun t m => (zero _).2 ((h a).sends.1 (bot a) _ ((zero _).1 m))⟩,
      c.liftOfRightInverse_comp_apply _ _ _⟩
  choose f e using k
  have g (a) : IsGraph (S.lax (G a)) (f a) := fun x => by
    rw [S.lax_apply, S.mem_induce]; constructor
    · rintro ⟨t, m, rfl⟩
      exact (e a (t _)).trans (congrArg c (Subtype.ext (funext fun i => (h a _).1 (mem_left.1 m i))))
    · intro k; obtain ⟨t, m⟩ := sur (x (.inl ()))
      refine ⟨Sum.elim (fun _ => t) fun _ => r a t, mem_left.2 fun i => (h a _).2 rfl, ?_⟩
      rw [← m, e] at k; ext (_ | _); exacts [m, k]
  refine ⟨of_fun f g (sur.forall.2 fun t => ?_) (fun a b => sur.forall.2 fun t => ?_) fun a b => sur.forall.2 fun t => ?_,
    fun a X Y s => (g a).sends.2 (S.cls_surjective.forall.2 fun t m => ?_)⟩
  · rw [e]; congr 1; ext; simp [r]
  · simp only [e]; congr 1; ext; simp [r]
  · simp only [e, ← map_add]; congr 1; ext i; exact (let hCongr1 := map_add op a b; congr(($hCongr1) (t.1 i)))
  · convert (S.flat_mem_lift Y (t := fun i => r a (t i))).1 ((h a).sends.1 s _ ((S.flat_mem_lift X).2 m))
    exact e a (t _)

end IsRep
end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/Automorphisms.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Equiv
variable {L : Lin} {ι : Type} [Finite ι] {G : Graph L} {a : AddMonoid.End L.M}

def act (G : Graph L) (X : L.Sub ι) : L.Sub ι := (G.left ι ⊓ X.comap (.pull (.inl (), ·))).map (.pull (.inr (), ·))

theorem IsGraph.mem_act (g : IsGraph G a) {X : L.Sub ι} {y} : y ∈ act G X ↔ ∃ x ∈ X, (fun i => a (x i)) = y :=
  ⟨by rintro ⟨x, m, rfl⟩; simp [g _] at m; exact ⟨_, m.2, by simp [m.1]⟩,
    fun ⟨x, m, e⟩ => ⟨fun p => p.1.elim (fun _ => x p.2) fun _ => a (x p.2), by simpa [g _] using m, by simpa⟩⟩

theorem IsGraph.map_left (g : IsGraph G a) : (G.left ι).map (.pull (.inl (), ·)) = ⊤ :=
  top_le_iff.1 fun x _ => ⟨fun p => p.1.elim (fun _ => x p.2) fun _ => a (x p.2), by simp [g _], by simp⟩

theorem IsGraph.inj_left (g : IsGraph G a) (h : Function.Injective a) (k) {X : L.Sub _} :
    ∀ x ∈ G.left ι ⊓ X, (Mat.pull (k, ·)).app x = 0 → x = 0 := fun x m e => by
  have m i : a (x (.inl (), i)) = x (.inr (), i) := (g _).1 (mem_left.1 m.1 i)
  obtain _ | _ := k <;> simp [funext_iff, Unique.forall_iff, ← m, map_eq_zero_iff _ h] at e ⊢ <;> exact e

variable [Ranked L] [Degrees L]

abbrev Auto (L : Lin) [Ranked L] [Degrees L] := (ends (Neutral : Class L))ˣ

namespace Auto
variable (u v : Auto L) {X Y : L.Sub ι}

def equiv : L.M ≃+ L.M := ⟨⟨u.1.1, u⁻¹.1.1, fun x => (let hCongr1 := u.inv_mul; congr(($hCongr1).1 x)), fun x => (let hCongr1 := u.mul_inv; congr(($hCongr1).1 x))⟩, map_add _⟩

theorem exists_emb : ∃ π : Emb L L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι),
    (∀ x, (fun i => u.equiv (x i)) ∈ π X ↔ x ∈ X) ∧ (∀ C : Class L, u.1.1 ∈ ends C → C X → C (π X)) ∧ ∀ D, Bdl X → deg D X ≤ deg D (π X) := by
  obtain ⟨G, g, n⟩ := u.1.2
  have mem {ι : Type} [Finite ι] (X : L.Sub ι) (x : ι → L.M) : (fun i => u.equiv (x i)) ∈ act G X ↔ x ∈ X :=
    g.mem_act.trans ⟨fun ⟨y, m, e⟩ => u.equiv.injective.comp_left e ▸ m, fun m => ⟨x, m, rfl⟩⟩
  have sur {ι : Type} : Function.Surjective fun (x : ι → L.M) i => u.equiv (x i) := u.equiv.surjective.comp_left
  have nat {ι κ : Type} (f : Mat ι κ) (x : ι → L.M) : f.app (fun i => u.equiv (x i)) = fun k => u.equiv (f.app x k) :=
    funext (f.app_natural u.equiv.toAddMonoidHom x)
  refine ⟨⟨.mk' (act G) (fun X Y => Lin.Sub.ext (sur.forall.2 (by simp [mem])))
    (fun f X => Lin.Sub.ext (sur.forall.2 fun y => by rw [mem, mem_map (X := act G X), sur.exists]; simp [mem, nat, funext_iff]))
    fun f X => Lin.Sub.ext (sur.forall.2 (by simp [mem, nat])), fun X => ?_⟩, fun {ι} _ X => ⟨mem X, fun C c h => ?_, fun D h => ?_⟩⟩
  · refine (rk_map_eq (g.inj_left u.equiv.injective _)).trans ?_
    rw [← rk_map_eq (g.inj_left u.equiv.injective (.inl ())), map_inf_comap, g.map_left, top_inf_eq]
  · exact C.map (C.inf (C.left (g.of_ends c)) (C.comap h))
  · have := Fintype.ofFinite ι
    refine le_trans ?_ (deg_le_map (D := fun p => D p.2) (.pull fun _ => le_rfl) (Bdl.inf (Bdl.left n.1) (Bdl.comap h)) (g.inj_left u.equiv.injective _))
    have e : deg (fun p => D p.2) (G.left ι) = deg D ⊤ := by rw [deg_top, deg, vol_left, ht_left n.1, n.2]; simp [g.rk_eq]
    simpa only [g.map_left, top_sup_eq, e, add_comm (deg D ⊤), add_le_add_iff_right] using
      deg_fibre (f := .pull (.inl (), ·)) (D := fun p => D p.2) (E := D) (.pull fun _ => le_rfl) (Bdl.left n.1) h

def emb : Emb L L := u.exists_emb.choose

theorem mem_emb {x} : (fun i => u.equiv (x i)) ∈ u.emb X ↔ x ∈ X := (u.exists_emb.choose_spec X).1 x
theorem class_emb {C : Class L} : u.1.1 ∈ ends C → C X → C (u.emb X) := (u.exists_emb.choose_spec X).2.1 C
theorem isBundle_emb : Bdl X → Bdl (u.emb X) := u.class_emb (u.1.2.imp fun _ h => ⟨h.1, h.2.1⟩)

theorem emb_le : u.emb X ≤ Y ↔ ∀ x ∈ X, (fun i => u.1.1 (x i)) ∈ Y :=
  ⟨fun h _ m => h (u.mem_emb.2 m), fun h => u.equiv.surjective.comp_left.forall.2 fun x m => h x (u.mem_emb.1 m)⟩

theorem emb_eq (h : ∀ x ∈ X, (fun i => u.1.1 (x i)) ∈ Y) (r : rk Y ≤ rk X) : u.emb X = Y := eq_of_le_of_rk_le (u.emb_le.2 h) (by simpa)

@[simp] theorem emb_one : emb 1 X = X := emb_eq _ (fun _ => id) le_rfl
theorem emb_mul : emb (u * v) X = u.emb (v.emb X) := emb_eq _ (fun _ m => u.mem_emb.2 (v.mem_emb.2 m)) (by simp)

theorem deg_emb (D) (h : Bdl X) : deg D (u.emb X) = deg D X := by
  have k (u : Auto L) {X : L.Sub ι} (h) : deg D X ≤ deg D (u.emb X) := (u.exists_emb.choose_spec X).2.2 D h
  exact le_antisymm (by simpa [← emb_mul] using k u⁻¹ (u.isBundle_emb h)) (k u h)

end Auto

def finitary : Subgroup (Perm Site) where
  carrier := {σ | ∃ I : Finset Site, ∀ s ∉ I, σ s = s}
  one_mem' := ⟨∅, by simp⟩
  mul_mem' := fun ⟨I, a⟩ ⟨J, b⟩ => ⟨I ∪ J, by simp +contextual [a, b]⟩
  inv_mem' := .imp fun _ h s m => Perm.inv_eq_iff_eq.2 (h s m).symm

theorem swap_fix (s t : Site) : ∀ u ∉ ({s, t} : Finset Site), swap s t u = u := by simp +contextual [swap_apply_of_ne_of_ne]

theorem exists_swaps (g : Perm Site) (P : Perm Site → Prop) (one : P 1) (mul : ∀ s t h, g s ≠ s → g t ≠ t → P h → P (swap s t * h))
    (I : Finset Site) : ∃ h, P h ∧ ∀ s, s ∈ I ∨ g s = s → h s = g s := by
  induction I using Finset.induction with
  | empty => exact ⟨1, one, by simp +contextual⟩
  | insert a I _ ih =>
    obtain ⟨h, p, e⟩ := ih
    by_cases x : h a = g a; exact ⟨h, p, by grind⟩
    have := h.injective; have := g.injective
    refine ⟨_, mul (h a) (g a) h (fun y => ?_) (by grind) p, fun s m => ?_⟩
    · have := h.injective ((e _ (.inr y)).trans y); grind
    · simp only [Perm.mul_apply, swap_apply_def]; grind

end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/ApproximateActions.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Equiv

structure Rules where
  𝒟 : Divisors
  R : Type
  [ring : Ring R]
  on : Finset Site → R → Prop
  exists_on (a) : ∃ I, on I a
  mor : R → 𝒟.group → Prop
  mem_closure (a) : a ∈ Subring.closure {a | ∃ D, mor a D}
  swap : Site → Site → R
  test : ℕ → R
  weight : ℕ → NNReal

instance fgx515_1 : FoundationFieldType (@Rules.ring) := @Rules.ring

class Symmetric {𝒟 : Divisors} (L : Lin) [Sited L] [Deg 𝒟 L] : Prop where
  bd_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Bd X → Bd (perm g X)
  degreePerm {ι : Type} [Finite ι] (g D) {X : L.Sub ι} : Bd X → dg D (perm g X) = dg D X

export Symmetric (bd_perm degreePerm)

structure Approx (Γ : Rules) where
  L : Lin
  [sited : Sited L]
  [deg : Deg Γ.𝒟 L]
  [symmetric : Symmetric (𝒟 := Γ.𝒟) L]
  graph : Γ.R → Graph L
  rep : IsRep graph
  bd_graph (a) : Bd (graph a)
  on_graph {I a} : Γ.on I a → On I (graph a)
  far {ι : Type} [Finite ι] (X : L.Sub ι) {I a} : Γ.on I a →
    ∃ S : Set Site, S.Countable ∧ ∀ g : Perm Site, (∀ s ∈ I, g s ∉ S) → Sends (perm g (graph a)) X X
  swaps {ι : Type} [Finite ι] (s t) (X : L.Sub ι) : Sends (graph (Γ.swap s t)) X (perm (swap s t) X)

instance fgx515_2 : FoundationFieldType (@Approx.sited) := @Approx.sited
instance fgx515_3 : FoundationFieldType (@Approx.deg) := @Approx.deg
instance fgx515_4 : FoundationFieldType (@Approx.symmetric) := @Approx.symmetric

variable {ι : Type} [Finite ι]

section
variable {𝒟 : Divisors} {L : Lin} [Sited L] [Deg 𝒟 L] [Symmetric L] {X : L.Sub ι}

theorem bd_move (e) (h : Bd X) : Bd (move e X) := let ⟨g, k⟩ := exists_move_eq e X; k ▸ bd_perm g h
theorem subDegree_move (e D) (h : Bd X) : dg D (move e X) = dg D X := let ⟨g, k⟩ := exists_move_eq e X; k ▸ degreePerm g D h

end

namespace Approx
variable {Γ : Rules} (ω : Approx Γ) {I : Finset Site} {a : Γ.R} {X : ω.L.Sub ι} {S : Set Site}

theorem keeps (h : Γ.on I a) (o : On S X) {g : Perm Site} (d : ∀ s ∈ I, g s ∉ S) : Sends (perm g (ω.graph a)) X X := by
  obtain ⟨A, c, H⟩ := ω.far X h
  obtain ⟨T, l, c', o⟩ := On.exists_countable o
  obtain ⟨k, f, m⟩ := exists_copy c' (I.countable_toSet.image g) c
    (Set.disjoint_right.2 (Set.forall_mem_image.2 fun s h x => d s h (l x)))
  rw [← sends_emb (perm k), On.fixed o f, ← perm_mul]
  exact H _ fun s h => Set.disjoint_right.1 m ⟨_, ⟨s, h, rfl⟩, rfl⟩

theorem keeps_odd (a) (X : ω.L.Sub ι) : Sends (move even (ω.graph a)) (move odd X) (move odd X) := by
  obtain ⟨I, h⟩ := Γ.exists_on a
  obtain ⟨S, c, o⟩ := exists_on X
  obtain ⟨g, e⟩ := Site.exists_extend I.countable_toSet even.injective.injOn
  obtain ⟨k, e'⟩ := Site.exists_extend c odd.injective.injOn
  rw [move_eq (ω.on_graph h) e, move_eq o e']
  exact ω.keeps h (On.image o k) fun s m ⟨t, m', x⟩ => even_ne_odd s t (by rw [← e s m, ← e' t m', x])

@[simp] theorem rk_graph (a) : rk (ω.graph a) = 1 := (ω.rep.isGraph a).rk_eq

@[simp] theorem cov_graph (a) (X : ω.L.Sub ι) : cov (ω.graph a) X = 0 := by
  simp [cov, ((ω.rep.hom (move even).toHom).isGraph a).rk_tens (ω.keeps_odd a X)]

theorem subDegree_graph_nonpos (a D) : dg (Sum.elim (fun _ => 0) D) (ω.graph a) ≤ 0 := by
  simpa [(ω.rep.isGraph a).map_fst] using subDegree_le_map_of_injective (.fst (D := fun _ => 0) (E := D)) (ω.bd_graph a) (ω.rep.isGraph a).inj

def fine (k : ℕ) : ℝ := Γ.weight k * (1 - rk ((ω.graph (Γ.test k)).comap .inl))

theorem fine_nonneg (k) : 0 ≤ ω.fine k := mul_nonneg (by simp) (sub_nonneg.2 (rk_le_one _))

structure Good : Prop where
  mor {a D} : Γ.mor a D → 0 ≤ dg (Sum.elim (fun _ => 0) fun _ => D) (ω.graph a)
  summable : Summable ω.fine

end Approx
end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/NamesAndMerits.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Equiv Filter
variable {Γ : Rules} {n : ℕ}

inductive Term (Γ : Rules) : ℕ → Type
  | bot {n : ℕ} : Term Γ n
  | graph : Γ.R → Term Γ 2
  | inf {n : ℕ} : Term Γ n → Term Γ n → Term Γ n
  | comap {n m : ℕ} : Mat (Fin n) (Fin m) → Term Γ m → Term Γ n
  | perm {n : ℕ} : Perm Site → Term Γ n → Term Γ n
  | name {n : ℕ} (D : Fin n → Γ.𝒟.group) (m : Bool → ℕ) (S : ∀ b, Term Γ (m b)) (p : ∀ b, Mat (Fin (m b)) (Fin n)) (a : NNReal) (w β : ℝ) :
    0 < β → Term Γ n

structure Name (Γ : Rules) where
  n : ℕ
  D : Fin n → Γ.𝒟.group
  m : Bool → ℕ
  S (b) : Term Γ (m b)
  p (b) : Mat (Fin (m b)) (Fin n)
  a : NNReal
  w : ℝ
  β : ℝ
  pos : 0 < β

def Name.term (r : Name Γ) : Term Γ r.n := .name r.D r.m r.S r.p r.a r.w r.β r.pos

theorem exists_more (S : Set Site) : ∃ A : Set Site, S.Countable → A.Countable ∧
    ∀ {L : Lin} [Sited L] {n} (X : L.Sub (Fin n)), ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ On A (perm g X) := by
  by_cases c : S.Countable; swap; simp [c]
  obtain ⟨u, i, h⟩ := Site.exists_new ℕ c
  refine ⟨S ∪ .range u, fun _ => ⟨c.union (Set.countable_range u), fun X => ?_⟩⟩
  obtain ⟨T, c', d, o⟩ := exists_on_union S X
  obtain ⟨f, j⟩ := Set.countable_iff_exists_injOn.1 c'
  obtain ⟨k, e⟩ := Site.exists_extend c' (i.comp_injOn j)
  obtain ⟨g, a, b⟩ := Site.exists_glue₂ c c' 1 k d (Set.disjoint_right.2 (Set.forall_mem_image.2 fun s m => by simp [e s m, h]))
  exact ⟨g, a, On.mono (On.image o g) (Set.image_subset_iff.2 fun s m => m.imp (fun m => by rwa [a s m]) fun m => by simp [b s m, e s m])⟩

def more (S : Set Site) : Set Site := (exists_more S).choose

namespace Term

def size : ∀ {n}, Term Γ n → ℕ
  | _, .bot | _, .graph _ => 0
  | _, .inf s t => s.size + t.size
  | _, .comap _ t | _, .perm _ t => t.size
  | _, .name _ _ S .. => (S true).size + (S false).size + 1

def supp : ∀ {n}, Term Γ n → Set Site
  | _, .bot => ∅
  | _, .graph a => (Γ.exists_on a).choose
  | _, .inf s t => s.supp ∪ t.supp
  | _, .comap _ t => t.supp
  | _, .perm g t => g '' t.supp
  | _, .name _ _ S .. => more (⋃ b, (S b).supp)

theorem countable (t : Term Γ n) : t.supp.Countable := by
  induction t with
  | name _ _ _ _ _ _ _ _ h => exact ((exists_more _).choose_spec (Set.countable_iUnion h)).1
  | perm g _ h => exact h.image g
  | graph => exact Finset.countable_toSet _
  | _ => simp [supp, *]

@[simp] def eval (ω : Approx Γ) (X : ∀ r : Name Γ, ω.L.Sub (Fin r.n)) : ∀ {n}, Term Γ n → ω.L.Sub (Fin n)
  | _, .bot => ⊥
  | _, .graph a => (ω.graph a).comap (.pull (Sum.elim (fun _ => 0) fun _ => 1))
  | _, .inf s t => s.eval ω X ⊓ t.eval ω X
  | _, .comap f t => (t.eval ω X).comap f
  | _, .perm g t => Sited.perm g (t.eval ω X)
  | n, .name D m S p a w β h => X ⟨n, D, m, S, p, a, w, β, h⟩

theorem eval_congr {ω : Approx Γ} {X Y} (t : Term Γ n) (h : ∀ r : Name Γ, r.term.size ≤ t.size → X r = Y r) : t.eval ω X = t.eval ω Y := by
  induction t with
  | inf s t a b => rw [eval, eval, a fun r l => h r (by rw [size]; omega), b fun r l => h r (by rw [size]; omega)]
  | comap _ _ a | perm _ _ a => rw [eval, eval, a h]
  | name D m S p a w β q => exact h ⟨_, D, m, S, p, a, w, β, q⟩ le_rfl
  | _ => rfl

end Term

structure IndexedApproximation (Γ : Rules) extends Approx Γ where
  good : toApprox.Good
  X (r : Name Γ) : L.Sub (Fin r.n)
  bd_X (r) : Bd (X r)
  on_X (r) : On r.term.supp (X r)

def Stage (Γ : Rules) := Option (Name Γ)

def Stage.first : Stage Γ := none
def Name.stage (r : Name Γ) : Stage Γ := some r
def Stage.key (i : Stage Γ) : ℕ ×ₗ Cardinal := toLex (Option.elim i 0 (·.term.size), embeddingToCardinal i)

instance : LinearOrder (Stage Γ) := .lift' Stage.key fun _ _ h => embeddingToCardinal.injective congr((ofLex $h).2)
instance : WellFoundedLT (Stage Γ) := StrictMono.wellFoundedLT (f := Stage.key) fun _ _ => id

theorem Stage.not_lt_first (i : Stage Γ) : ¬i < .first := fun h => by
  obtain _ | r := i; exacts [lt_irrefl _ h, Nat.not_succ_le_zero _ (Prod.Lex.monotone_fst _ _ h.le)]

namespace IndexedApproximation
variable (ω : IndexedApproximation Γ) (r : Name Γ)

abbrev val (t : Term Γ n) : ω.L.Sub (Fin n) := t.eval ω.toApprox ω.X

theorem on_val (t : Term Γ n) : On t.supp (ω.val t) := by
  induction t with
  | bot => exact (On _).bot
  | graph a => exact (On _).comap (ω.on_graph (Γ.exists_on a).choose_spec)
  | inf _ _ a b => exact (On _).inf (On.inl a) (On.inr b)
  | comap _ _ a => exact (On _).comap a
  | perm g _ a => exact On.image a g
  | name D m S p a w β q => exact ω.on_X ⟨_, D, m, S, p, a, w, β, q⟩

theorem bd_val (t : Term Γ n) : Bd (ω.val t) := by
  induction t with
  | bot => exact Bd.bot
  | graph a => exact Bd.comap (ω.bd_graph a)
  | inf _ _ a b => exact Bd.inf a b
  | comap _ _ a => exact Bd.comap a
  | perm g _ a => exact bd_perm g a
  | name D m S p a w β q => exact ω.bd_X ⟨_, D, m, S, p, a, w, β, q⟩

def degreeRankFunctional (Y : ω.L.Sub (Fin r.n)) : ℝ := dg r.D Y + r.a * ∑ b, rk (ω.val (r.S b) ⊓ Y.comap (r.p b)) + r.w * rk Y + r.β * rk Y ^ 2

def tilt : Tilt Γ.𝒟 ω.L (Fin r.n) := ⟨r.D, fun b => (ω.val (r.S b)).map (r.p b), r.a, r.w⟩

theorem degreeRankFunctional_eq (Y) : ω.degreeRankFunctional r Y = (ω.tilt r).val Y + r.a * ∑ b, rk (ω.val (r.S b) ⊓ ker (r.p b)) + r.β * rk Y ^ 2 := by
  have e b : rk (ω.val (r.S b) ⊓ Y.comap (r.p b)) = rk (ω.val (r.S b) ⊓ ker (r.p b)) + rk (Y ⊓ (ω.val (r.S b)).map (r.p b)) := by
    rw [← rk_exact (r.p b), map_inf_comap, inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono (r.p b) (bot_le (a := Y))), inf_comm Y]
  simp only [degreeRankFunctional, tilt, Tilt.val, e, Fintype.sum_bool]; ring

theorem exists_degreeRankFunctional_le : ∃ M, ∀ ω : IndexedApproximation Γ, Err ω.L 1 → ∀ Y, Bd Y → ω.degreeRankFunctional r Y ≤ M :=
  ⟨(spread r.D + 1) * Nat.card (Fin r.n) + r.a * ∑ b, (Nat.card (Fin (r.m b)) : ℝ) + |r.w| * Nat.card (Fin r.n) + r.β * Nat.card (Fin r.n) ^ 2,
    fun ω e Y h => by
      have := r.pos
      unfold degreeRankFunctional; grw [e.subDegree_le_spread_mul_card r.D h]; gcongr <;> simp only [rk_le_card, le_abs_self, rk_nonneg]⟩

def score : Stage Γ → IndexedApproximation Γ → ℝ
  | none, ω => -∑' k, ω.fine k
  | some r, ω => ω.degreeRankFunctional r (ω.X r)

def sharp : Filter (IndexedApproximation Γ) := ⨅ ε > 0, 𝓟 {ω | Err ω.L ε}

theorem eventually_err {ε : ℝ} (p : 0 < ε) : ∀ᶠ ω : IndexedApproximation Γ in sharp, Err ω.L ε := le_principal_iff.1 (iInf₂_le ε p)

theorem exists_rename (Y : ∀ ω : IndexedApproximation Γ, ω.L.Sub (Fin r.n)) (h : ∀ ω, Bd (Y ω)) : ∃ u : IndexedApproximation Γ → IndexedApproximation Γ, Tendsto u sharp sharp ∧
    (∀ i < r.stage, ∀ ω, score i (u ω) = score i ω) ∧ ∀ ω, score r.stage (u ω) = ω.degreeRankFunctional r (Y ω) := by
  classical
  choose g f o using fun ω => ((exists_more _).choose_spec (Set.countable_iUnion fun b => (r.S b).countable)).2 (Y ω)
  let u (ω : IndexedApproximation Γ) : IndexedApproximation Γ := { ω with
    X := Function.update ω.X r (perm (g ω) (Y ω))
    bd_X := (Function.forall_update_iff ω.X fun _ X => Bd X).2 ⟨bd_perm _ (h ω), fun s _ => ω.bd_X s⟩
    on_X := (Function.forall_update_iff ω.X fun r X => On r.term.supp X).2 ⟨o ω, fun s _ => ω.on_X s⟩ }
  have e (ω : IndexedApproximation Γ) (s : Name Γ) (l : s.stage ≤ r.stage) b Z :
      (s.S b).eval ω.toApprox (Function.update ω.X r Z) = (s.S b).eval ω.toApprox ω.X :=
    Term.eval_congr _ fun k m => Function.update_of_ne (fun x => by
      have : (s.S true).size + (s.S false).size + 1 ≤ r.term.size := Prod.Lex.monotone_fst _ _ l
      subst x; cases b <;> omega) ..
  refine ⟨u, tendsto_iInf_iInf fun _ => tendsto_iInf_iInf fun _ => tendsto_principal_principal.2 fun _ h => h, ?_, fun ω => ?_⟩
  · rintro (_ | s) l ω; rfl
    simp only [score, degreeRankFunctional, u, val, e ω s l.le, Function.update_of_ne (show s ≠ r from fun x => l.ne (x ▸ rfl))]
  · have k b : rk (ω.val (r.S b) ⊓ (perm (g ω) (Y ω)).comap (r.p b)) = rk (ω.val (r.S b) ⊓ (Y ω).comap (r.p b)) := by
      rw [← (perm (g ω)).rk_eq (_ ⊓ (Y ω).comap _), Hom.map_inf, Hom.map_comap, On.fixed (ω.on_val _) fun s m => f ω s (Set.mem_iUnion.2 ⟨b, m⟩)]
    simp only [score, Name.stage, degreeRankFunctional, u, val, e ω r le_rfl, Function.update_self, degreePerm _ _ (h ω), k, Emb.rk_eq]

variable {ω}

theorem eventually_degreeRankFunctional_le (h : Optimal sharp score ω) {c} (l : ω.degreeRankFunctional r (ω.X r) < c) :
    ∀ᶠ B in lexNearMaxFilter sharp score ω r.stage, ∀ Y, Bd Y → B.degreeRankFunctional r Y ≤ c := by
  have (B : IndexedApproximation Γ) : ∃ Y, Bd Y ∧ (B.degreeRankFunctional r Y ≤ c → ∀ Y, Bd Y → B.degreeRankFunctional r Y ≤ c) := by
    by_cases! x : ∀ Y, Bd Y → B.degreeRankFunctional r Y ≤ c
    exacts [⟨⊥, Bd.bot, fun _ => x⟩, x.imp fun _ x => ⟨x.1, fun y => (x.2.not_ge y).elim⟩]
  choose Y b H using this
  obtain ⟨u, t, e, k⟩ := exists_rename r Y b
  exact ((tendsto_lexNearMaxFilter _ _ ω _ t e).eventually (h r.stage c l)).mono fun B m => H B (k B ▸ m)

theorem degreeRankFunctional_le_of_optimal [Exact ω.L] (h : Optimal sharp score ω) {Y} (b : Bd Y) : ω.degreeRankFunctional r Y ≤ ω.degreeRankFunctional r (ω.X r) := by
  have : pure ω ≤ lexNearMaxFilter sharp score ω r.stage := by
    simp only [lexNearMaxFilter, sharp, le_inf_iff, le_iInf_iff, le_principal_iff]
    exact ⟨fun _ p => Exact.err.mono p.le, fun _ _ _ => le_of_lt⟩
  exact le_of_forall_gt_imp_ge_of_dense fun c l => this (eventually_degreeRankFunctional_le r h l) Y b

theorem max_X [Exact ω.L] (h : Optimal sharp score ω) : (ω.tilt r).Max (-(2 * r.β * rk (ω.X r))) (ω.X r) := ⟨ω.bd_X r, fun Y b => by
  have := degreeRankFunctional_le_of_optimal r h b
  rw [degreeRankFunctional_eq, degreeRankFunctional_eq] at this; linarith [mul_nonneg r.pos.le (sq_nonneg (rk Y - rk (ω.X r)))]⟩

end IndexedApproximation
end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/TiltedPieces.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Equiv
variable {Γ : Rules} {ω : Approx Γ} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {t : Tilt Γ.𝒟 ω.L α}

def Tilt.moved (t : Tilt Γ.𝒟 ω.L α) (e : Site ↪ Site) : Tilt Γ.𝒟 ω.L α := { t with Z b := move e (t.Z b) }

theorem Tilt.val_moved (e) {X : ω.L.Sub α} (h : Bd X) : (t.moved e).val (move e X) = t.val X := by
  simp only [val, moved, subDegree_move _ _ h, ← Hom.map_inf, Emb.rk_eq]

theorem Tilt.Max.moved {s X} (h : t.Max s X) (e) : (t.moved e).Max s (move e X) := by
  obtain ⟨S, c, o⟩ := exists_on_family t.Z
  obtain ⟨g, k⟩ := Site.exists_extend c e.injective.injOn
  refine ⟨bd_move _ h.1, fun Y y => ?_⟩
  obtain ⟨Y, b, rfl⟩ : ∃ Z, Bd Z ∧ perm g Z = Y := ⟨_, bd_perm g⁻¹ y, by simp⟩
  rw [val_moved _ h.1]
  simpa only [val, Tilt.moved, move_eq (o _) k, degreePerm _ _ b, ← Hom.map_inf, Emb.rk_eq] using h.2 Y b

namespace Cut.J
variable {c : Cut t} (j : c.J)

def sub : Subquot ω.L α := ⟨move odd j.bot, move odd j.top, by simpa only [lt_iff_le_not_ge, Emb.le_iff, top, bot] using j.2⟩

@[simp] theorem size_sub : j.sub.size = j.wt := by simp [Subquot.size, sub, wt]
theorem bd_top : Bd j.sub.top := bd_move _ j.max_top.1
theorem bd_bot : Bd j.sub.bot := bd_move _ j.max_bot.1
@[simp] theorem perm_top (g) : perm (spare g) j.sub.top = j.sub.top := perm_odd ..
@[simp] theorem perm_bot (g) : perm (spare g) j.sub.bot = j.sub.bot := perm_odd ..

theorem exists_perm (g) : ∃ π : Emb j.sub.lin j.sub.lin,
    ∀ {ι : Type} [Finite ι] (Y : j.sub.lin.Sub ι), j.sub.lift (π Y) = perm (spare g) (j.sub.lift Y) := by
  have {ι : Type} [Finite ι] (Y : j.sub.lin.Sub ι) : ∃ Z, j.sub.lift Z = perm (spare g) (j.sub.lift Y) :=
    ⟨_, j.sub.lift_induce_of_le (by simpa only [Lax.map_right, perm_bot] using (perm (spare g)).mono (j.sub.le_lift Y))
      (by simpa only [Lax.map_right, perm_top] using (perm (spare g)).mono (j.sub.lift_le Y))⟩
  choose F h using @this
  refine ⟨⟨.mk' F (fun X Y => j.sub.lift_inj.1 ?_) (fun f X => j.sub.lift_inj.1 ?_) fun f X => j.sub.lift_inj.1 ?_,
    fun X => (?_ : rk (F X) = _)⟩, h⟩
  all_goals simp [h, Subquot.lift_map, Subquot.lift_comap, Subquot.rk_eq]

instance : Sited j.sub.lin where
  perm g := (j.exists_perm g).choose
  perm_one X := j.sub.lift_inj.1 (by rw [(j.exists_perm _).choose_spec]; simp)
  perm_mul g h X := j.sub.lift_inj.1 (by
    rw [(j.exists_perm _).choose_spec, (j.exists_perm _).choose_spec, (j.exists_perm _).choose_spec, map_mul, perm_mul])
  exists_fixed X := by
    obtain ⟨S, c, o⟩ := exists_on (j.sub.lift X)
    refine ⟨_, c.preimage even.injective, fun g f => j.sub.lift_inj.1 (((j.exists_perm _).choose_spec _).trans (On.fixed o fun s m => ?_))⟩
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := even_or_odd s
    exacts [by simp [f s m], by simp]

theorem lift_perm (g) (Y : j.sub.lin.Sub ι) : j.sub.lift (perm g Y) = perm (spare g) (j.sub.lift Y) := (j.exists_perm g).choose_spec Y

instance : Deg Γ.𝒟 j.sub.lin where
  Bd :=
    { Mem Y := Bd (j.sub.lift Y)
      top := by intros; simpa using Bd.right j.bd_top
      inf h h' := by simpa using Bd.inf h h'
      map h := by simpa only [Subquot.lift_map] using Bd.sup (Bd.map h) (Bd.right j.bd_bot)
      comap h := by simpa only [Subquot.lift_comap] using Bd.inf (Bd.comap h) (Bd.right j.bd_top) }
  dg {ι} _ E Y := (((t.moved odd).right E).val (j.sub.lift Y) - ((t.moved odd).right E).val (j.sub.bot.right ι)) / j.wt - j.μ * rk Y
  degree_bot₂ := by simp
  degreeUnit := by
    rw [Subquot.lift_top, Tilt.val_right _ _ j.bd_top, Tilt.val_right _ _ j.bd_bot, rk_top]
    simp [sub, Tilt.val_moved _ j.max_top.1, Tilt.val_moved _ j.max_bot.1, μ]
  degree_fibre {ι κ _ _ f D E X Z} i h h' := by
    have : _ + ((t.moved odd).right E).val _ ≤ _ + ((t.moved odd).right E).val _ :=
      ((t.moved odd).right D).val_fibre (f := Subquot.mat α f) (E := ((t.moved odd).right E).D) (Z := ((t.moved odd).right E).Z)
        (fun p x z => by simpa using i p.1 _ fun k l => z (k, p.2) (add_le_add l le_rfl))
        (fun b x m => by simpa [Tilt.right] using fun k => fun_app_mem f (mem_right.1 m) k) h h'
    rw [Subquot.lift_inf, Subquot.lift_sup, Subquot.lift_map, Subquot.lift_comap, sup_assoc, sup_eq_right.2 (j.sub.le_lift Z),
      ← inf_assoc, inf_right_comm, inf_eq_left.2 (j.sub.lift_le X)]
    have p := j.wt_pos
    linear_combination this / j.wt + j.μ * rank_fibre f X Z
  degreeAdd {ι _} D E X h := by
    simp only [Tilt.val, Tilt.right, add_right_comm _ E]
    rw [degreeAdd _ E h, degreeAdd _ E (Bd.right j.bd_bot), j.sub.rk_lift, size_sub, rk_right]
    have := j.wt_pos; field_simp; ring
  degree_local {ι _} F D E U V X u v d h := by
    have k {X : ω.L.Sub (ι × α)} := degree_local (X := X) (fun p => F p.1 + (t.moved odd).D p.2) (fun p => u p.1) (fun p => v p.1) d
    simp only [Tilt.val, Tilt.right, add_assoc]
    linear_combination (k h - k (Bd.right j.bd_bot)) / j.wt

theorem bd_iff {Y : j.sub.lin.Sub ι} : Bd Y ↔ Bd (j.sub.lift Y) := .rfl

theorem degree_eq_tilted_sub_div (E) (Y : j.sub.lin.Sub ι) : dg E Y =
    (((t.moved odd).right E).val (j.sub.lift Y) - ((t.moved odd).right E).val (j.sub.bot.right ι)) / j.wt - j.μ * rk Y := rfl

instance : Symmetric j.sub.lin where
  bd_perm g _ h := by rw [bd_iff, lift_perm]; exact bd_perm _ (j.bd_iff.1 h)
  degreePerm g E Y h := by
    have e b : perm (spare g) (j.sub.lift Y) ⊓ ((t.moved odd).right E).Z b = perm (spare g) (j.sub.lift Y ⊓ ((t.moved odd).right E).Z b) := by
      simp [Tilt.right, Tilt.moved]
    simp only [degree_eq_tilted_sub_div, lift_perm, Tilt.val, degreePerm _ _ (j.bd_iff.1 h), e, Emb.rk_eq]

theorem bd_induce {U : ω.L.Sub (ι × α)} (h : Bd U) : Bd (j.sub.induce U) := by
  have := j.bd_top; have := j.bd_bot
  rw [bd_iff, Subquot.lift_induce]; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))

def down : Lax ω.L j.sub.lin := j.sub.lax.comp (move even).toLax

theorem down_apply (X : ω.L.Sub ι) : j.down X = j.sub.induce ((move even X).left α) := rfl
theorem bd_down {X : ω.L.Sub ι} (h : Bd X) : Bd (j.down X) := j.bd_induce (Bd.left (bd_move _ h))

theorem down_perm (g) (X : ω.L.Sub ι) : j.down (perm g X) = perm g (j.down X) :=
  j.sub.lift_inj.1 (by simp [lift_perm, down_apply, Subquot.lift_induce])

theorem on_down {S} {X : ω.L.Sub ι} (o : On S X) : On S (j.down X) :=
  o.imp fun _ h => ⟨h.1, h.2.1, fun g f => by rw [← down_perm, h.2.2 g f]⟩

theorem sends_down (g a) {X Y : j.sub.lin.Sub ι} (h : Sends (move even (perm g (ω.graph a))) (j.sub.lift X) (j.sub.lift Y)) :
    Sends (perm g (j.down (ω.graph a))) X Y := by
  have k (a) (Z : ω.L.Sub α) : Sends (move even (perm g (ω.graph a))) (move odd Z) (move odd Z) := by
    simpa using (ω.keeps_odd a Z).hom (perm (spare g)).toHom
  rw [← down_perm]
  exact (((ω.rep.hom (perm g).toHom).hom (move even).toHom).subquot j.sub (k · _) (k · _)).2 a X Y h

abbrev piece : Approx Γ where
  L := j.sub.lin
  graph a := j.down (ω.graph a)
  rep := ((ω.rep.hom (move even).toHom).subquot j.sub (ω.keeps_odd · _) (ω.keeps_odd · _)).1
  bd_graph a := j.bd_down (ω.bd_graph a)
  on_graph h := j.on_down (ω.on_graph h)
  far X I a h := by
    obtain ⟨S, c, o⟩ := exists_on (j.sub.lift X)
    obtain ⟨k, e⟩ := Site.exists_extend I.countable_toSet even.injective.injOn
    refine ⟨_, c.preimage even.injective, fun g d => j.sends_down g a ?_⟩
    rw [← perm_even, move_eq (ω.on_graph h) e, ← perm_mul]
    exact ω.keeps h o fun s m => by simpa [e s m] using d s m
  swaps s u X := by
    obtain ⟨S, c, o⟩ := exists_on (ω.graph (Γ.swap s u))
    obtain ⟨k, e⟩ := Site.exists_extend ((c.insert s).insert u) even.injective.injOn
    rw [← perm_one (j.down _)]; apply j.sends_down
    rw [perm_one, move_eq o (g := k) fun x m => e x (by simp [m]), lift_perm, spare_swap, ← e s (by simp), ← e u (by simp), swap_apply_apply]
    simpa only [perm_mul, perm_perm_inv] using (ω.swaps s u (perm k⁻¹ (j.sub.lift X))).hom (perm k).toHom

theorem err : Err j.sub.lin c.ε := Err.of_unit fun Y h => by
  let U := (j.sub.lift Y).comap (.pull Prod.snd)
  have e : j.sub.lift Y = U.right Unit := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [U, Unique.forall_iff]
  have b : Bd U := Bd.comap (j.bd_iff.1 h)
  have r := j.sub.rk_lift Y
  rw [e] at r
  have m : (t.moved odd).Max (j.s + c.ε) j.sub.bot := j.max_bot.moved odd
  have x := m.2 U b
  rw [degree_eq_tilted_sub_div, e, Tilt.val_right _ _ b, Tilt.val_right _ _ j.bd_bot, sub_le_iff_le_add, div_le_iff₀ j.wt_pos]
  simp at r ⊢
  have := j.wt_pos; have := rk_nonneg Y
  linear_combination x + (j.s + c.ε) * r + j.wt * rk Y * j.le_μ

theorem rk_down (X : ω.L.Sub ι) : j.wt * (rk (j.down X) - rk X) = cov X j.top - cov X j.bot := by
  rw [mul_sub, down_apply, ← size_sub, j.sub.rk_induce, size_sub]; simp only [cov, tens, sub, wt]; ring

end J
variable (c : Cut t)

theorem sum_rk_induce (U : ω.L.Sub (ι × α)) : ∑ j : c.J, j.wt * rk (j.sub.induce U) = rk U := by
  simp only [← J.size_sub, Subquot.rk_induce]
  exact (c.telescope fun P => rk (U ⊓ (move odd P).right ι)).trans (by simp)

theorem sum_rk_down (X : ω.L.Sub ι) : ∑ j : c.J, j.wt * rk (j.down X) = Nat.card α * rk X := (c.sum_rk_induce _).trans (by simp)

theorem le_sum_induce (E : ι → Γ.𝒟.group) {U : ω.L.Sub (ι × α)} (h : Bd U) :
    ((t.moved odd).right E).val U ≤ ∑ j : c.J, j.wt * (dg E (j.sub.induce U) + j.μ * rk (j.sub.induce U)) := by
  have e := c.telescope fun P => ((t.moved odd).right E).val (U ⊓ (move odd P).right ι)
  simp only [Lax.map_top, Lax.map_bot, right_top, right_bot, inf_top_eq, inf_bot_eq, Tilt.val_bot, sub_zero] at e
  refine e.ge.trans (Finset.sum_le_sum fun j _ => ?_)
  have := ((t.moved odd).right E).val_super (Bd.inf h (Bd.right j.bd_top)) (Bd.right j.bd_bot)
  rw [inf_assoc U, inf_eq_right.2 (j.sub.bot_le_top (ι := ι))] at this
  rw [j.degree_eq_tilted_sub_div E (j.sub.induce U), sub_add_cancel, mul_div_cancel₀ _ j.wt_pos.ne', Subquot.lift_induce]
  rw [show move odd j.top = j.sub.top from rfl, show move odd j.bot = j.sub.bot from rfl, sub_le_sub_iff]
  exact this.trans_eq (add_comm ..)

theorem le_sum_down (E : ι → Γ.𝒟.group) {X : ω.L.Sub ι} (h : Bd X) : Nat.card α * dg E X + t.a * ∑ b, cov X (t.Z b) ≤
    ∑ j : c.J, j.wt * (dg E (j.down X) + j.μ * (rk (j.down X) - rk X)) := by
  have a := c.le_sum_induce E (Bd.left (bd_move even h))
  have b : (t.moved odd).val ⊤ = t.val ⊤ := by simpa using t.val_moved odd Bd.top
  rw [Tilt.val_left _ _ (bd_move _ h), subDegree_move _ _ h, b] at a
  simp only [Tilt.moved, Emb.rk_eq, ← J.down_apply] at a
  simp only [mul_sub, ← add_sub_assoc, ← mul_assoc _ _ (rk X), Finset.sum_sub_distrib, ← Finset.sum_mul, c.sum_μ]
  simp only [cov]; linarith

end Cut
end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/Conditioning.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Filter Topology IndexedApproximation
variable {Γ : Rules} {ω : IndexedApproximation Γ} {ι α : Type} [Finite ι] [Finite α] {t : Tilt Γ.𝒟 ω.L α} {n : ℕ} {γ : ℝ}

namespace Cut
variable (c : Cut t)

theorem sum_fine (k) : ∑ j : c.J, j.wt * j.piece.fine k ≤ Nat.card α * ω.fine k :=
  calc _ ≤ ∑ j : c.J, Γ.weight k * (j.wt - j.wt * rk (j.down ((ω.graph (Γ.test k)).comap .inl))) := Finset.sum_le_sum fun j _ => by
        have := j.wt_pos
        unfold Approx.fine; linear_combination j.wt * Γ.weight k * rk_mono (j.down.comap_le (ω.graph (Γ.test k)) .inl)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, c.sum_wt, c.sum_rk_down, Approx.fine]; ring

variable {c} in
theorem J.good (j : c.J) : j.piece.Good where
  mor {a D} h := by
    have s := c.le_sum_down (Sum.elim (fun _ => 0) fun _ => D) (ω.bd_graph a)
    have r (j : c.J) : rk (j.down (ω.graph a)) = 1 := j.piece.rk_graph a
    have l (j : c.J) (_ : j ∈ Finset.univ) := mul_nonpos_of_nonneg_of_nonpos j.wt_pos.le (j.piece.subDegree_graph_nonpos a fun _ => D)
    simp [r, (ω.subDegree_graph_nonpos a _).antisymm (ω.good.mor h)] at s
    exact ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos l).1 ((Finset.sum_nonpos l).antisymm s) j (by simp))).resolve_left j.wt_pos.ne').ge
  summable := ((ω.good.summable.mul_left (Nat.card α : ℝ)).div_const j.wt).of_nonneg_of_le j.piece.fine_nonneg fun k =>
    (le_div_iff₀' j.wt_pos).2 <| (Finset.single_le_sum (fun (j : c.J) _ => mul_nonneg j.wt_pos.le (j.piece.fine_nonneg k))
      (Finset.mem_univ j)).trans (c.sum_fine k)

variable {c} in
abbrev J.named (j : c.J) : IndexedApproximation Γ := ⟨j.piece, j.good, fun r => j.down (ω.X r), fun r => j.bd_down (ω.bd_X r), fun r => j.on_down (ω.on_X r)⟩

variable {c} in
theorem J.down_val (j : c.J) (s : Term Γ n) : j.down (ω.val s) ≤ j.named.val s := by
  induction s with
  | bot => exact j.down.map_bot.le
  | graph => exact j.down.comap_le ..
  | inf _ _ a b => exact (j.down.inf_le ..).trans (inf_le_inf a b)
  | comap f _ a => exact (j.down.comap_le ..).trans (Lin.Sub.comap_mono f a)
  | perm g _ a => exact (j.down_perm ..).trans_le ((perm g).mono a)
  | name => exact le_rfl

theorem le_sum_wt_mul_score_sub (r : Name Γ) : t.a * ∑ b, cov (ω.X r) (t.Z b) +
    ∑ j : c.J, j.wt * (r.β * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 - j.μ * (rk (j.down (ω.X r)) - rk (ω.X r))) ≤
      ∑ j : c.J, j.wt * (score r.stage j.named - score r.stage ω) := by
  have z {ι : Type} [Finite ι] (X : ω.L.Sub ι) : ∑ j : c.J, j.wt * (rk (j.down X) - rk X) = 0 := by
    simp [J.rk_down, c.telescope (cov X)]
  let S b := ω.val (r.S b) ⊓ (ω.X r).comap (r.p b)
  have l (j : c.J) b : rk (j.down (S b)) ≤ rk (j.named.val (r.S b) ⊓ (j.down (ω.X r)).comap (r.p b)) :=
    rk_mono (j.down_val (.inf (r.S b) (.comap (r.p b) r.term)))
  have key (j : c.J) (_ : j ∈ Finset.univ) :
      j.wt * (r.β * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 - j.μ * (rk (j.down (ω.X r)) - rk (ω.X r))) +
        j.wt * (dg r.D (j.down (ω.X r)) + j.μ * (rk (j.down (ω.X r)) - rk (ω.X r))) +
        r.a * (j.wt * (rk (j.down (S true)) - rk (S true)) + j.wt * (rk (j.down (S false)) - rk (S false))) +
        (r.w + 2 * r.β * rk (ω.X r)) * (j.wt * (rk (j.down (ω.X r)) - rk (ω.X r))) ≤
      j.wt * (score r.stage j.named - score r.stage ω) + dg r.D (ω.X r) * j.wt := by
    have := j.wt_pos
    simp only [score, Name.stage, degreeRankFunctional, Fintype.sum_bool]
    linear_combination j.wt * r.a * (l j true + l j false)
  have := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, z, c.sum_wt] at this
  linarith [c.le_sum_down r.D (ω.bd_X r)]

end Cut

namespace Tilt
variable (t)

def fine : Filter (Cut t) := .comap Cut.ε (𝓝 0)

theorem eventually_mesh (p : 0 < γ) : ∀ᶠ c in t.fine, c.ε ≤ γ := tendsto_comap.eventually_le_const p

variable {t} in
theorem Max.frequently [Exact ω.L] {s X} (h : t.Max s X) : ∃ᶠ c in t.fine, ∃ k, c.P k = X :=
  frequently_comap.2 ((frequently_gt_nhds 0).mono fun _ => h.exists_cut)

instance [Exact ω.L] : t.fine.NeBot := frequently_true_iff_neBot _ |>.1 ((t.exists_max 0).choose_spec.frequently.mono (by simp))

def pieces : Filter (IndexedApproximation Γ) := likely (T := Cut.J) t.fine (fun _ j => j.wt) (fun _ j => j.named) fun _ j => j.wt_pos.le

def Keeps (i : Stage Γ) : Prop := ∀ d < score i ω, ∀ᶠ B in t.pieces, d ≤ score i B

theorem le_lexNearMaxFilter {k} (h : ∀ i < k, t.Keeps i) : t.pieces ≤ lexNearMaxFilter sharp score ω k := by
  simp only [lexNearMaxFilter, sharp, le_inf_iff, le_iInf_iff, le_principal_iff]
  exact ⟨fun ε p γ q => (t.eventually_mesh p).mono fun c l => (Finset.sum_eq_zero fun j _ => by
    split_ifs with x; exacts [mul_zero _, (x (Err.mono j.err l)).elim]).trans_le q.le, h⟩

theorem exists_eventual_uniform_bound (i) : ∃ M, ∀ᶠ c in t.fine, ∀ j : c.J, score i j.named ≤ M := by
  obtain _ | r := i; exact ⟨0, .of_forall fun c j => neg_nonpos.2 (tsum_nonneg j.piece.fine_nonneg)⟩
  exact (exists_degreeRankFunctional_le r).imp fun M h => (t.eventually_mesh one_pos).mono fun c l j => h j.named (Err.mono j.err l) _ (j.named.bd_X r)

variable {t} (opt : Optimal sharp score ω) {i : Stage Γ} (h : t.pieces ≤ lexNearMaxFilter sharp score ω i)
include opt h

theorem mean_le (p : 0 < γ) : ∀ᶠ c in t.fine, ∑ j : c.J, j.wt * (score i j.named - score i ω) ≤ γ :=
  (likely_excess Cut.sum_wt (t.exists_eventual_uniform_bound i).choose_spec (fun d l => h (opt i d l)) p).mono fun _ =>
    le_trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_left ..) j.wt_pos.le)

theorem keeps_of_mean (m : ∀ γ > 0, ∀ᶠ c in t.fine, -γ ≤ ∑ j : c.J, j.wt * (score i j.named - score i ω)) : t.Keeps i :=
  likely_ge Cut.sum_wt (t.exists_eventual_uniform_bound i).choose_spec (fun d l => h (opt i d l)) m

end Tilt

namespace IndexedApproximation
variable [Exact ω.L] (opt : Optimal sharp score ω) {r : Name Γ}
include opt

theorem cov_nonpos {Z : ω.L.Sub α} (h : ∀ a, Tilt.pieces ⟨fun _ => 0, fun _ => Z, a, 0⟩ ≤ lexNearMaxFilter sharp score ω r.stage) : cov (ω.X r) Z ≤ 0 := by
  refine not_lt.1 fun p => ?_
  obtain ⟨a, p, l⟩ := exists_pos_mul_lt p (Nat.card α * (9 / r.β) + 1)
  lift a to NNReal using p.le
  let t : Tilt Γ.𝒟 ω.L α := ⟨fun _ => 0, fun _ => Z, a, 0⟩
  have b : t.Bounded (2 * a) := by simpa [t] using t.bounded_of (R := 0) fun X h => by simpa [t] using Exact.err h
  obtain ⟨c, e, m⟩ := ((t.eventually_mesh p).and (Tilt.mean_le opt (h a) (pow_pos p 2))).exists
  have s := (c.le_sum_wt_mul_score_sub r).trans m
  have := r.pos
  grw [← Finset.sum_le_sum (s := .univ) (f := fun j : c.J => j.wt * -(9 / r.β * a ^ 2))] at s
  · rw [← Finset.sum_mul, c.sum_wt, Fintype.sum_bool] at s; simp only [t] at s; nlinarith
  · refine fun j _ => mul_le_mul_of_nonneg_left ?_ j.wt_pos.le
    have := sq_le_sq' (abs_le.1 ((j.abs_μ b).trans (add_le_add le_rfl e))).1 (abs_le.1 ((j.abs_μ b).trans (add_le_add le_rfl e))).2
    generalize rk (j.down (ω.X r)) - rk (ω.X r) = δ
    field_simp; nlinarith [sq_nonneg (2 * r.β * δ - j.μ)]

theorem step (h : t.pieces ≤ lexNearMaxFilter sharp score ω r.stage) (z : ∀ b, cov (ω.X r) (t.Z b) = 0) (neg : ∀ s Y, t.Max s Y → cov (ω.X r) Y ≤ 0) :
    t.Keeps r.stage ∧ ∀ s Y, t.Max s Y → cov (ω.X r) Y = 0 := by
  have β := r.pos
  have key γ (p : 0 < γ) : ∀ᶠ c in t.fine, r.β / 2 * ∑ j : c.J, j.wt * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 - γ ≤
      ∑ j : c.J, j.wt * (score r.stage j.named - score r.stage ω) := by
    obtain ⟨η, p, l⟩ := exists_pos_mul_lt p (Nat.card α)
    filter_upwards [t.eventually_mesh (Real.sqrt_pos.2 (mul_pos β p))] with c e
    have a := c.le_sum_wt_mul_score_sub r
    have b := c.sum_nonpos (cov_top (ω.X r)) (cov_bot _) fun k => neg _ _ (c.max k)
    have k (j : c.J) (_ : j ∈ Finset.univ) : r.β / 2 * (j.wt * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2) ≤
        j.wt * (r.β * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 - j.μ * (rk (j.down (ω.X r)) - rk (ω.X r))) +
          j.s * (cov (ω.X r) j.top - cov (ω.X r) j.bot) + η * j.wt := by
      rw [← j.rk_down]; generalize rk (j.down (ω.X r)) - rk (ω.X r) = δ
      have := (Real.le_sqrt (sub_nonneg.2 j.le_μ) (mul_pos β p).le).1 (by linarith [j.μ_le])
      have x : (j.μ - j.s) * δ ≤ r.β / 2 * δ ^ 2 + η := le_of_mul_le_mul_left (by nlinarith [sq_nonneg (r.β * δ - (j.μ - j.s))]) β
      have := j.wt_pos; linear_combination j.wt * x
    have := Finset.sum_le_sum k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, c.sum_wt, z, Finset.sum_const_zero] at this a; linarith
  refine ⟨Tilt.keeps_of_mean opt h fun γ p => (key γ p).mono fun c => le_trans ?_, fun s Y m => abs_nonpos_iff.1 (not_lt.1 fun p => ?_)⟩
  · simpa [β] using Finset.sum_nonneg fun (j : c.J) _ => mul_nonneg j.wt_pos.le (sq_nonneg _)
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt p (Nat.card α + 1)
  have q : 0 < r.β / 4 * η ^ 2 := by positivity
  obtain ⟨c, ⟨k, rfl⟩, a, b⟩ := (m.frequently.and_eventually ((key _ q).and (Tilt.mean_le opt h q))).exists
  have v : ∑ j : c.J, j.wt * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 ≤ η ^ 2 := le_of_mul_le_mul_left (by linarith) β
  have x (j : c.J) (_ : j ∈ Finset.univ) : η * |cov (ω.X r) j.top - cov (ω.X r) j.bot| ≤
      η ^ 2 * j.wt + j.wt * (rk (j.down (ω.X r)) - rk (ω.X r)) ^ 2 := by
    rw [← j.rk_down, abs_mul, abs_of_pos j.wt_pos, ← sq_abs (_ - _)]; generalize |rk (j.down (ω.X r)) - rk (ω.X r)| = δ
    have := j.wt_pos; linear_combination j.wt / 2 * (sq_nonneg (δ - η) + sq_nonneg δ + sq_nonneg η)
  have x := Finset.sum_le_sum x
  have y := c.abs_le_sum (cov (ω.X r)) k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, c.sum_wt, cov_bot, sub_zero] at x y; nlinarith

theorem stages (i : Stage Γ) (t : Tilt Γ.𝒟 ω.L α) (z : ∀ r : Name Γ, r.stage ≤ i → ∀ b, cov (ω.X r) (t.Z b) = 0) :
    t.Keeps i ∧ ∀ r : Name Γ, r.stage = i → ∀ s Y, t.Max s Y → cov (ω.X r) Y = 0 := by
  induction i using WellFoundedLT.induction generalizing t with | _ i ih
  have h := t.le_lexNearMaxFilter fun k l => (ih k l t fun r m => z r (m.trans l.le)).1
  obtain _ | r := i
  · refine ⟨Tilt.keeps_of_mean opt h fun γ p => .of_forall fun c => ?_, nofun⟩
    have := hasSum_le c.sum_fine (hasSum_sum fun (j : c.J) _ => j.good.summable.hasSum.mul_left j.wt) (ω.good.summable.hasSum.mul_left _)
    simp only [score, neg_sub_neg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, c.sum_wt]; linarith
  refine (step opt h (z r le_rfl) fun s Y m => cov_nonpos opt fun a => Tilt.le_lexNearMaxFilter _ fun k l => (ih k l _ fun u x _ => ?_).1).imp id
    (by rintro h _ ⟨⟩; exact h)
  exact (ih _ (x.trans_lt l) t fun v y => z v (y.trans (x.trans l.le))).2 u rfl s Y m

theorem harmless_fibre (f : Mat α ι) {Z : ω.L.Sub α} {Z' : ω.L.Sub ι} (h : ∀ r, cov (ω.X r) Z = 0) (h' : ∀ r, cov (ω.X r) Z' = 0) (r : Name Γ) :
    cov (ω.X r) (Z ⊓ Lin.Sub.comap f Z') = 0 ∧ cov (ω.X r) (Z.map f ⊔ Z') = 0 := by
  induction r using (InvImage.wf (Name.stage (Γ := Γ)) wellFounded_lt).induction with | _ r ih
  have n {α : Type} [Finite α] {Z : ω.L.Sub α} (h : ∀ s : Name Γ, s.stage < r.stage → cov (ω.X s) Z = 0) : cov (ω.X r) Z ≤ 0 :=
    cov_nonpos opt fun a => Tilt.le_lexNearMaxFilter _ fun i l => (stages opt i ⟨fun _ => 0, fun _ => Z, a, 0⟩ fun s m _ => h s (m.trans_lt l)).1
  have a := n (Z := Z ⊓ Z'.comap f) fun s l => (ih s l).1
  have b := n (Z := Z.map f ⊔ Z') fun s l => (ih s l).2
  constructor <;> linarith [cov_fibre (ω.X r) f Z Z', h r, h' r]

def Harmless : Class ω.L where
  Mem Z := ∀ r, cov (ω.X r) Z = 0
  top := by simp
  inf h h' r := by simpa using (harmless_fibre opt 1 h h' r).1
  map h r := by simpa using (harmless_fibre opt _ h (fun _ => cov_bot _) r).2
  comap h r := by simpa using (harmless_fibre opt _ (fun _ => cov_top _) h r).1

theorem harmless_val (s : Term Γ n) : Harmless opt (ω.val s) := by
  induction s with
  | bot => exact Class.bot _
  | graph a => exact Class.comap _ fun r => (cov_comm ..).trans (ω.cov_graph a _)
  | inf _ _ a b => exact Class.inf _ a b
  | comap _ _ a => exact Class.comap _ a
  | perm g _ a => exact fun r => (cov_perm ..).trans (a r)
  | name D m S p a w β q h =>
    let u : Name Γ := ⟨_, D, m, S, p, a, w, β, q⟩
    exact fun r => (stages opt r.stage (ω.tilt u) fun s _ b => (Harmless opt).map (f := p b) (h b) s).2 r rfl _ _ (max_X u opt)

end IndexedApproximation
end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/ProductSlopes.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub
variable {𝒟 : Divisors} {L : Lin} [Sited L] [Deg 𝒟 L] {κ α : Type} [Finite κ] [Finite α]

def Tilt.both (u : Tilt 𝒟 L κ) (t : Tilt 𝒟 L α) (U : L.Sub (κ × α)) : ℝ :=
  (t.right u.D).val U + u.a * ∑ b, rk (U ⊓ (u.Z b).left α) + u.w * rk U

variable (L) in
class Pure : Prop where
  rk_tens {κ α : Type} [Finite κ] [Finite α] {S} {Y : L.Sub κ} {X : L.Sub α} : On S Y → On Sᶜ X → rk (Y.tens X) = rk Y * rk X
  both_le {κ α : Type} [Finite κ] [Finite α] (u : Tilt 𝒟 L κ) (t : Tilt 𝒟 L α) {S U} (h : ℝ → ℝ) (M : ℝ) : (∀ b, On S (u.Z b)) →
    (∀ b, On Sᶜ (t.Z b)) → Bd U → (∀ μ, |μ| ≤ t.bound + 1 → ∀ Y, Bd Y → u.val Y + μ * rk Y ≤ h μ) →
      (∀ c : Cut t, ∑ j : c.J, j.wt * h j.μ ≤ M) → u.both t U ≤ M

structure Quot (S : Set Site) (Y' Y : L.Sub κ) : Prop where
  on' : On S Y'
  on : On S Y
  bd' : Bd Y'
  bd : Bd Y
  le : Y' ≤ Y

def Near (E : κ → 𝒟.group) (Y' Y : L.Sub κ) (b m : ℝ) : Prop := ∀ V, Bd V → Y' ≤ V → V ≤ Y → dg E V - dg E Y' ≤ b * (rk V - rk Y') + m

def heavy (E : κ → 𝒟.group) (Y' Y : L.Sub κ) (A : NNReal) (w : ℝ) : Tilt 𝒟 L κ := ⟨E, fun b => cond b Y' Y, A, w - A⟩

variable [Exact L] {S : Set Site} {E : κ → 𝒟.group} {D : α → 𝒟.group} {Y' Y : L.Sub κ} {X' X : L.Sub α} {a b m : ℝ}

theorem exists_weight_bound₂ (E) (y : Quot S Y' Y) (p : 0 < m) (w R : ℝ) : ∃ A, ∀ μ, |μ| ≤ R → ∀ V, Bd V → ∃ Z, Bd Z ∧ Y' ≤ Z ∧ Z ≤ Y ∧
    (heavy E Y' Y A w).val V + μ * rk V ≤ A * rk Y' + dg E Z + (w + μ) * rk Z + m := by
  obtain ⟨A, a, H⟩ := exists_stable E y.bd (half_pos p)
  obtain ⟨A', a', H'⟩ := exists_stable E y.bd' (half_pos p)
  obtain ⟨N, l⟩ := exists_nat_ge (A + A' + |w| + R)
  refine ⟨N, fun μ h V v => ⟨V ⊓ Y ⊔ Y', Bd.sup (Bd.inf v y.bd) y.bd', le_sup_right, sup_le inf_le_right y.le, ?_⟩⟩
  have d := subDegree_supermodular E (Bd.inf v y.bd) y.bd'
  have r := rk_sup_add_inf (V ⊓ Y) Y'
  rw [inf_assoc, inf_eq_right.2 y.le] at d r
  specialize H _ (Bd.sup v y.bd); specialize H' _ (Bd.inf v y.bd')
  rw [dist_comm, dist_of_le le_sup_right] at H; rw [dist_of_le inf_le_right] at H'
  have x := mul_le_mul_of_nonneg_left (rk_mono (inf_le_left : V ⊓ Y ≤ _)) (a := N - A - w - μ) (by linarith [le_abs_self w, le_abs_self μ])
  have x' := mul_le_mul_of_nonneg_left (rk_mono (inf_le_right : V ⊓ Y' ≤ _)) (a := N - A' + w + μ) (by linarith [neg_le_abs w, neg_le_abs μ])
  simp only [heavy, Tilt.val, Fintype.sum_bool, cond, NNReal.coe_natCast]
  linear_combination d + subDegree_supermodular E v y.bd + H + H' + x + x' - (w + μ) * r + A * rk_sup_add_inf V Y

theorem Quot.exists_near (y : Quot S Y' Y) (E) (p : 0 < m) : ∃ b, Near E Y' Y b m :=
  (exists_stable E y.bd' p).imp fun b h V v l _ => by have := h.2 V v; rw [dist_comm, dist_of_le l] at this; linarith

theorem le_of_forall_mul {x y C : ℝ} (h : ∀ m > 0, x ≤ y + C * m) : x ≤ y :=
  le_of_forall_pos_le_add fun ε p => let ⟨m, p, l⟩ := exists_pos_mul_lt p C; by linarith [h m p]

variable [Pure L] (y : Quot S Y' Y) (x : Quot Sᶜ X' X)
include x y

theorem subDegree_le_of_near (p : 0 < m) (hb : Near E Y' Y b m) (ha : Near D X' X a m) {V} (v : Bd V) (lo : Y'.tens X ⊔ Y.tens X' ≤ V) (hi : V ≤ Y.tens X) :
    dg (fun p => E p.1 + D p.2) V ≤ dg (fun p => E p.1 + D p.2) (Y'.tens X) + (rk Y - rk Y') * dg D X' + (dg E Y - dg E Y') * rk X' +
      (b + a) * (rk V - rk Y' * rk X - (rk Y - rk Y') * rk X') + (3 * Nat.card α + 2 * (rk Y - rk Y')) * m := by
  obtain rfl | lt := y.le.eq_or_lt
  · simp [hi.antisymm (le_sup_left.trans lo), Pure.rk_tens 𝒟 y.on x.on, p]
  have F := sub_pos.2 (rk_strictMono lt)
  obtain ⟨A', -, H⟩ := exists_stable E y.bd p
  obtain ⟨B, r, B0, BA, r0, rF, e⟩ : ∃ B r, 0 < B ∧ b + A' ≤ B ∧ 0 ≤ r ∧ 0 ≤ rk Y - rk Y' - r ∧ r * B = b * (rk Y - rk Y') + m - (dg E Y - dg E Y') := by
    obtain ⟨B, l⟩ := exists_gt (0 ⊔ (b + A') ⊔ (b * (rk Y - rk Y') + m - (dg E Y - dg E Y')) / (rk Y - rk Y'))
    simp only [sup_lt_iff] at l
    exact ⟨B, _, l.1.1, l.1.2.le, div_nonneg (sub_nonneg.2 (hb Y y.bd y.le le_rfl)) l.1.1.le,
      sub_nonneg.2 ((div_le_comm₀ F l.1.1).1 l.2.le), div_mul_cancel₀ _ l.1.1.ne'⟩
  obtain ⟨T, ht⟩ := exists_weight_bound₂ D x p (-(b + a)) (B + |b|)
  obtain ⟨A, hu⟩ := exists_weight_bound₂ E y p 0 ((heavy D X' X T (-(b + a))).bound + 1)
  have key := Pure.both_le (heavy E Y' Y A 0) (heavy D X' X T (-(b + a)))
    (fun μ => A * rk Y' + dg E Y' + 3 * m + rk Y' * μ + (rk Y - rk Y' - r) * max (μ - (0 - b)) 0 + r * max (μ - (B - b)) 0)
    ((A * rk Y' + dg E Y' + 3 * m) * Nat.card α + rk Y' * (heavy D X' X T (-(b + a))).val ⊤ +
      (rk Y - rk Y') * ((T - a) * rk X' + dg D X' + 2 * m) - r * B * rk X')
    (Bool.forall_bool.2 ⟨y.on, y.on'⟩) (Bool.forall_bool.2 ⟨x.on, x.on'⟩) (Bd.sup v (Bd.left y.bd')) (fun μ l V v => ?_) fun c => ?_
  · have d := subDegree_supermodular (fun p => E p.1 + D p.2) v (Bd.left y.bd')
    have k := rk_sup_add_inf V (Y'.left α)
    have i : V ⊓ Y'.left α = Y'.tens X := le_antisymm (fun _ h => ⟨h.2, (hi h.1).2⟩) (le_inf (le_sup_left.trans lo) inf_le_left)
    rw [i] at d k; rw [subDegree_left _ _ y.bd'] at d; rw [Pure.rk_tens 𝒟 y.on' x.on, rk_left] at k
    have s : rk V ≤ rk ((V ⊔ Y'.left α) ⊓ X.right κ) := rk_mono (le_inf le_sup_left (hi.trans inf_le_right))
    have s' : rk (Y.tens X') ≤ rk ((V ⊔ Y'.left α) ⊓ X'.right κ) := rk_mono (le_inf (le_sup_of_le_left (le_sup_right.trans lo)) inf_le_right)
    rw [Pure.rk_tens 𝒟 y.on x.on'] at s'
    simp only [Tilt.both, heavy, Tilt.val, Tilt.right, Fintype.sum_bool, cond, top_inf_eq, rk_top, rk_left, inf_eq_right.2 (le_sup_right : Y'.left α ≤ V ⊔ _),
      inf_eq_left.2 (sup_le (hi.trans inf_le_left) (left_mono y.le))] at key
    linear_combination key + d + (T : ℝ) * (s + s') + (b + a + T) * k - rk X' * e + mul_nonneg p.le (rk_nonneg X')
  · obtain ⟨Z, z, l, l', h⟩ := hu μ l V v
    have u := le_max_left (μ - (0 - b)) 0; have u' := le_max_right (μ - (0 - b)) 0
    have w := le_max_left (μ - (B - b)) 0; have w' := le_max_right (μ - (B - b)) 0
    obtain k | k := le_total (rk Z) (rk Y - r)
    · have := sub_nonneg.2 (rk_mono l)
      linear_combination h + hb Z z l l' + (rk Z - rk Y') * u + mul_le_mul_of_nonneg_left k u' + r * w' + p
    · specialize H Z z; rw [dist_of_le l'] at H
      have := sub_nonneg.2 (rk_mono l'); have := sub_nonneg.2 k
      linear_combination h + H + (rk Y - rk Z) * BA + e + (rk Y - rk Y' - r) * u + (rk Z - (rk Y - r)) * w + mul_le_mul_of_nonneg_left (rk_mono l') w'
  · have ramp s (l : 0 ≤ s) (l' : s ≤ B) : ∑ j : c.J, j.wt * max (j.μ - (s - b)) 0 ≤ (T - a - s) * rk X' + dg D X' + 2 * m := by
      obtain ⟨V, v, k⟩ := c.exists_sum_posPart_le_val_sub (s - b)
      obtain ⟨Z, z, u, u', h⟩ := ht (b - s) (by grw [abs_sub, abs_of_nonneg l]; linarith) V v
      linear_combination k + h + ha Z z u u' + s * rk_mono u
    simp only [mul_add (Cut.J.wt _), mul_left_comm (Cut.J.wt _), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, c.sum_wt, c.sum_μ]
    linear_combination (rk Y - rk Y' - r) * ramp 0 le_rfl B0.le + r * ramp B B0.le le_rfl

theorem rk_corner : rk (Y'.tens X ⊔ Y.tens X') = rk Y' * rk X + (rk Y - rk Y') * rk X' := by
  have := rk_sup_add_inf (Y'.tens X) (Y.tens X')
  rw [← tens_inf, inf_eq_left.2 y.le, inf_eq_right.2 x.le, Pure.rk_tens 𝒟 y.on' x.on, Pure.rk_tens 𝒟 y.on x.on', Pure.rk_tens 𝒟 y.on' x.on'] at this
  linarith

variable (E D)

theorem subDegree_tens_sup_tens_le : dg (fun p => E p.1 + D p.2) (Y'.tens X ⊔ Y.tens X') ≤
    dg (fun p => E p.1 + D p.2) (Y'.tens X) + (rk Y - rk Y') * dg D X' + (dg E Y - dg E Y') * rk X' :=
  le_of_forall_mul (C := 3 * Nat.card α + 2 * (rk Y - rk Y')) fun m p => by
    simpa [rk_corner y x] using subDegree_le_of_near y x p (y.exists_near E p).choose_spec (x.exists_near D p).choose_spec
      (Bd.sup (Bd.tens y.bd' x.bd) (Bd.tens y.bd x.bd')) le_rfl (sup_le (tens_mono y.le le_rfl) (tens_mono le_rfl x.le))

omit x y in
theorem subDegree_tens (o : On S Y) (o' : On Sᶜ X) (y : Bd Y) (x : Bd X) : dg (fun p => E p.1 + D p.2) (Y.tens X) = rk X * dg E Y + rk Y * dg D X := by
  have a := subDegree_tens_sup_tens_le E D ⟨Class.bot _, o, Bd.bot, y, bot_le⟩ ⟨o', Class.top _, x, Bd.top, le_top⟩
  have b := subDegree_tens_sup_tens_le E D ⟨o, Class.top _, y, Bd.top, le_top⟩ ⟨o', Class.top _, x, Bd.top, le_top⟩
  have c := subDegree_supermodular (fun p => E p.1 + D p.2) (Bd.left y) (Bd.right x)
  rw [degree_right_eq _ _ x, ← tens] at c
  simp at a b; linarith

theorem subDegree_tens_sup_tens : dg (fun p => E p.1 + D p.2) (Y'.tens X ⊔ Y.tens X') =
    dg (fun p => E p.1 + D p.2) (Y'.tens X) + (rk Y - rk Y') * dg D X' + (dg E Y - dg E Y') * rk X' := by
  have := subDegree_supermodular (fun p => E p.1 + D p.2) (Bd.tens y.bd' x.bd) (Bd.tens y.bd x.bd')
  rw [← tens_inf, inf_eq_left.2 y.le, inf_eq_right.2 x.le, subDegree_tens E D y.on x.on' y.bd x.bd', subDegree_tens E D y.on' x.on' y.bd' x.bd'] at this
  linarith [subDegree_tens_sup_tens_le E D y x]

theorem near_tens (hb : Near E Y' Y b 0) (ha : Near D X' X a 0) : Near (fun p => E p.1 + D p.2) (Y'.tens X ⊔ Y.tens X') (Y.tens X) (b + a) 0 :=
  fun V v lo hi => by
    have := le_of_forall_mul fun m p => subDegree_le_of_near (E := E) (D := D) (a := a) (b := b) y x p (fun V v l u => by linarith [hb V v l u])
      (fun V v l u => by linarith [ha V v l u]) v lo hi
    rw [subDegree_tens_sup_tens E D y x, rk_corner y x]; linarith

end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/OptimalDegree.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Filter Topology
variable {𝒟 : Divisors} {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] [∀ i, Deg 𝒟 (L i)]
  {K : Lin} [Ranked K] {P : Families L} (Λ : UltraOn 𝒰 P K)

def Reaches (Y : K.Sub ι) (c : ℝ) : Prop := ∃ X, P X ∧ (∀ i, Bd (X i)) ∧ Λ.lim X = Y ∧ ∀ d < c, ∀ᶠ i in 𝒰, d < dg (fun _ => 0) (X i)

theorem closed_reaches [Unbounded (𝒰 : Filter I)] (cl : P.Closed 𝒰) : IsClosed {p : K.Sub ι × ℝ | Reaches Λ p.1 p.2} := by
  refine IsSeqClosed.isClosed fun p q h t => ?_
  choose X m b e h using h
  obtain ⟨k, tk, H⟩ := exists_slow (l := 𝒰) (p := fun n i => (p n).2 - 1 / (n + 1) < dg (fun _ => 0) (X n i) ∧
      ∀ l ∈ Finset.Iic n, dist (X n i) (X l i) < dist (p n).1 (p l).1 + 1 / (n + 1)) fun n =>
    (h n _ (sub_lt_self _ (by positivity))).and ((eventually_all_finset _).2 fun l _ =>
      (Λ.tendsto_dist (m n) (m l)).eventually_lt_const (by rw [e, e]; exact lt_add_of_pos_right _ (by positivity)))
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have near l ε (lt : dist q.1 (p l).1 < ε) : ∀ᶠ i in 𝒰, dist (X (k i) i) (X l i) ≤ ε := by
    filter_upwards [H, tk.eventually_ge_atTop l,
      (((t.fst_nhds.dist (tendsto_const_nhds (x := (p l).1))).add z).comp tk).eventually_lt_const ((add_zero _).trans_lt lt)] with i a b c
    exact (((a _ le_rfl).2 l (by simpa)).trans c).le
  have M := cl X k m fun ε l => ((Metric.tendsto_nhds.1 t.fst_nhds ε l).exists).imp fun n d => near n ε (by rwa [dist_comm])
  refine ⟨_, M, fun i => b _ _, ?_, fun d l => ?_⟩
  · simpa using le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist t.fst_nhds) (tendsto_const_nhds.dist t.fst_nhds) fun l =>
      le_of_forall_gt_imp_ge_of_dense fun ε lt => le_of_tendsto (e l ▸ Λ.tendsto_dist M (m l)) (near l ε lt)
  · filter_upwards [H, ((t.snd_nhds.sub z).comp tk).eventually_const_lt (l.trans_eq (sub_zero _).symm)] with i a c
    exact c.trans (a _ le_rfl).1

structure IsBest [Deg 𝒟 K] : Prop where
  best {ι : Type} [Finite ι] {Y : K.Sub ι} : Bd Y →
    ∃ X, P X ∧ (∀ i, Bd (X i)) ∧ Λ.lim X = Y ∧ ∀ D, Tendsto (fun i => dg D (X i)) 𝒰 (𝓝 (dg D Y))
  le {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι} {D u c} : P X → (∀ i, Bd (X i)) → Tendsto u 𝒰 (𝓝 c) → (∀ᶠ i in 𝒰, u i ≤ dg D (X i)) →
    Bd (Λ.lim X) ∧ c ≤ dg D (Λ.lim X)

theorem exists_tendsto {u : I → ℝ} {a b : ℝ} (h : ∀ᶠ i in 𝒰, a ≤ u i ∧ u i ≤ b) : ∃ c, Tendsto u 𝒰 (𝓝 c) :=
  (isCompact_Icc.ultrafilter_le_nhds' (𝒰.map u) h).imp fun _ => And.right

theorem exists_best [Unbounded (𝒰 : Filter I)] (cl : P.Closed 𝒰) (err : ∀ ε > 0, ∀ᶠ i in 𝒰, Err (L i) ε) :
    ∃ _ : Deg 𝒟 K, Exact K ∧ IsBest Λ := by
  have neg {ι : Type} [Finite ι] {Y : K.Sub ι} {c} : Reaches Λ Y c → c ≤ 0 := fun ⟨X, _, b, _, h⟩ => not_lt.1 fun p => by
    obtain ⟨ε, q, l⟩ := exists_pos_mul_lt p (Nat.card ι)
    obtain ⟨i, x, y⟩ := ((h _ l).and (err ε q)).exists
    nlinarith [y (b i), rk_le_card (X i)]
  have key {ι : Type} [Finite ι] (Y : K.Sub ι) : ∃ d : (ι → 𝒟.group) → ℝ, (∃ c, Reaches Λ Y c) →
      (∀ c, Reaches Λ Y c → c ≤ d fun _ => 0) ∧ ∃ X, P X ∧ (∀ i, Bd (X i)) ∧ Λ.lim X = Y ∧ ∀ D, Tendsto (fun i => dg D (X i)) 𝒰 (𝓝 (d D)) := by
    by_cases ne : ∃ c, Reaches Λ Y c; swap; exact ⟨0, fun h => (ne h).elim⟩
    obtain ⟨c, ⟨X, m, b, e, h⟩, u⟩ : ∃ c, IsGreatest {c | Reaches Λ Y c} c :=
      ⟨_, ((closed_reaches Λ cl).preimage (Continuous.prodMk_right Y)).isGreatest_csSup ne ⟨0, fun _ => neg⟩⟩
    have t : Tendsto (fun i => dg (fun _ => 0) (X i)) 𝒰 (𝓝 c) := tendsto_order.2 ⟨h, fun d l => by_contra fun x =>
      l.not_ge (u ⟨X, m, b, e, fun _ l => (𝒰.eventually_not.2 x).mono fun _ y => l.trans_le (not_lt.1 y)⟩)⟩
    have v D : ∃ d, Tendsto (fun i => dg D (X i)) 𝒰 (𝓝 d) := by
      obtain ⟨v, s⟩ := exists_tendsto (𝒰 := 𝒰) (.of_forall fun i => abs_le.1 ((subDegree_lipschitz D (b i) Bd.bot).trans
        (mul_le_mul_of_nonneg_left ((dist_bot _).trans_le (rk_le_card _)) (spread_nonneg D))))
      exact ⟨_, by simpa using s.add t⟩
    choose d s using v
    exact ⟨d, fun _ => ⟨tendsto_nhds_unique t (s _) ▸ u, X, m, b, e, s⟩⟩
  choose d H using @key
  have le {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι} {D u c} (m : P X) (b : ∀ i, Bd (X i)) (t : Tendsto u 𝒰 (𝓝 c))
      (l : ∀ᶠ i in 𝒰, u i ≤ dg D (X i)) : (∃ c, Reaches Λ (Λ.lim X) c) ∧ c ≤ d (Λ.lim X) D := by
    have r {Z : ∀ i, (L i).Sub ι} {v} (m' : P Z) (b' : ∀ i, Bd (Z i)) (s : Tendsto (fun i => dg D (Z i) - dg (fun _ => 0) (Z i)) 𝒰 (𝓝 v)) :
        Reaches Λ (Λ.lim X) (c - v - spread D * dist (Λ.lim X) (Λ.lim Z)) := ⟨X, m, b, rfl, fun _ lt => by
      filter_upwards [l, ((t.sub s).sub ((Λ.tendsto_dist m m').const_mul _)).eventually_const_lt lt] with i x y
      linarith [(abs_le.1 (subDegree_lipschitz D (b i) (b' i))).2]⟩
    have ne : ∃ c, Reaches Λ (Λ.lim X) c := ⟨_, r (v := 0) P.bot (by simp) (by simp)⟩
    obtain ⟨u, Z, m', b', e, s⟩ := H _ ne
    have := u _ (r m' b' ((s _).sub (s _)))
    rw [e, dist_self] at this; exact ⟨ne, by linarith⟩
  have fibre {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {D E X Z} (i : f.Integral D E) (x : ∃ c, Reaches Λ X c) (z : ∃ c, Reaches Λ Z c) :
      (∃ c, Reaches Λ (X ⊓ Z.comap f) c) ∧ (∃ c, Reaches Λ (X.map f ⊔ Z) c) ∧ d X D + d Z E ≤ d (X ⊓ Z.comap f) D + d (X.map f ⊔ Z) E := by
    obtain ⟨-, X, m, b, rfl, s⟩ := H _ x
    obtain ⟨-, Z, m', b', rfl, t⟩ := H _ z
    have p n := Bd.inf (b n) (Bd.comap (f := f) (b' n))
    have q n := Bd.sup (Bd.map (f := f) (b n)) (b' n)
    obtain ⟨c, u⟩ : ∃ c, Tendsto (fun n => dg D (X n ⊓ (Z n).comap f)) 𝒰 (𝓝 c) := by
      apply exists_tendsto (a := d (Λ.lim X) D + d (Λ.lim Z) E - 1 - (spread E + 1) * Nat.card κ) (b := (spread D + 1) * Nat.card ι)
      filter_upwards [err 1 one_pos, ((s D).add (t E)).eventually_const_lt (sub_one_lt _)] with n e l
      exact ⟨by linarith [e.subDegree_le_spread_mul_card E (q n), degree_fibre i (b n) (b' n)], e.subDegree_le_spread_mul_card D (p n)⟩
    have x := le (D := D) (P.inf m (P.comap m')) p u (by simp)
    have y := le (D := E) (P.sup (P.map m) m') q (((s D).add (t E)).sub u) (.of_forall fun n => by linarith [degree_fibre i (b n) (b' n)])
    rw [Λ.lim_inf m (P.comap m'), Λ.lim_comap _ m'] at x
    rw [Λ.lim_sup (P.map m) m', Λ.lim_map _ m] at y
    exact ⟨x.1, y.1, by linarith [x.2, y.2]⟩
  have top {ι : Type} [Finite ι] : Reaches Λ (⊤ : K.Sub ι) 0 := ⟨_, P.top, by simp +contextual⟩
  have bot {ι : Type} [Finite ι] : Reaches Λ (⊥ : K.Sub ι) 0 := ⟨_, P.bot, by simp +contextual⟩
  have iff {ι : Type} [Finite ι] {Y : K.Sub ι} {c} : (∃ c, Reaches Λ Y c) ∧ c ≤ d Y (fun _ => 0) ↔ Reaches Λ Y c :=
    ⟨fun ⟨h, l⟩ => let ⟨X, m, b, e, t⟩ := (H _ h).2; ⟨X, m, b, e, fun _ lt => (t _).eventually_const_lt (lt.trans_le l)⟩,
      fun h => ⟨⟨_, h⟩, (H _ ⟨_, h⟩).1 _ h⟩⟩
  refine ⟨⟨⟨fun Y => ∃ c, Reaches Λ Y c, ⟨_, top⟩, fun x z => by simpa using (fibre (.const 1 0) x z).1,
    fun x => by simpa using (fibre (.const _ 0) x ⟨_, bot⟩).2.1, fun z => by simpa using (fibre (.const _ 0) ⟨_, top⟩ z).1⟩,
    fun D Y => d Y D, fun D => ?_, (neg (iff.1 ⟨⟨_, top⟩, le_rfl⟩)).antisymm (iff.2 top).2, fun i x z => (fibre i x z).2.2,
    fun D E Y h => ?_, fun F D E U V Y u v z h => ?_⟩, @Exact.mk _ _ _ (_) (Λ.complete cl) (fun h => (neg (iff.1 ⟨h, le_rfl⟩)).trans (by simp)) fun c => ?_,
    @IsBest.mk _ _ _ _ _ _ _ _ _ Λ (_) (fun h => (H _ h).2) le⟩
  · obtain ⟨-, X, m, b, e, t⟩ := H _ ⟨_, bot (ι := ‹Type›)⟩
    have := le_of_tendsto_of_tendsto' ((t D).sub (t _)).abs ((Λ.tendsto_rk m).const_mul (spread D)) fun i => by
      simpa using subDegree_lipschitz D (b i) Bd.bot
    simpa [e, (neg (iff.1 ⟨⟨_, bot⟩, le_rfl⟩)).antisymm (iff.2 bot).2] using this
  · obtain ⟨-, X, m, b, rfl, t⟩ := H _ h
    exact tendsto_nhds_unique ((t _).congr fun i => degreeAdd D E (b i)) ((t _).add ((Λ.tendsto_rk m).mul_const _))
  · obtain ⟨-, X, m, b, rfl, t⟩ := H _ h
    exact tendsto_nhds_unique (((t _).add (t _)).congr fun i => degree_local F u v z (b i)) ((t _).add (t _))
  · convert (closed_reaches Λ cl).preimage (Continuous.prodMk_left c) using 1; exact Set.ext fun _ => iff

end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/ExtremalAction.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy.IndexedApproximation
open Lin.Sub Equiv Filter Topology
variable {Γ : Rules}

theorem exists_limit {I : Type} (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] (B : I → IndexedApproximation Γ) (err : ∀ ε > 0, ∀ᶠ i in 𝒰, Err (B i).L ε)
    (low : ∀ j, ∃ c, ∀ᶠ i in 𝒰, c ≤ score j (B i)) : ∃ ω : IndexedApproximation Γ, Exact ω.L ∧ ∀ j c, (∀ᶠ i in 𝒰, c ≤ score j (B i)) → c ≤ score j ω := by
  let P := Families.supported fun i => (B i).L
  obtain ⟨K, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 P
  obtain ⟨_, ex, H⟩ := exists_best Λ Families.closed_supported err
  have pg a : P fun i => (B i).graph a := let ⟨I, h⟩ := Γ.exists_on a; ⟨I, I.countable_toSet, fun i => (B i).on_graph h⟩
  have pt {n} (t : Term Γ n) : P fun i => (B i).val t := ⟨_, t.countable, fun i => (B i).on_val t⟩
  have px (r : Name Γ) : P fun i => (B i).X r := pt r.term
  have sym {ι : Type} [Finite ι] g D {X : K.Sub ι} (h : Bd X) : Bd (perm g X) ∧ dg D X ≤ dg D (perm g X) := by
    obtain ⟨X, m, b, rfl, t⟩ := H.best h
    rw [← Λ.lim_perm g m]
    exact H.le (P.perm_mem g m) (fun i => bd_perm g (b i)) (t D) (.of_forall fun i => (degreePerm g D (b i)).ge)
  have : Symmetric K := ⟨fun g _ h => (sym g 0 h).1, fun g D _ h => le_antisymm (by simpa using (sym g⁻¹ D (sym g D h).1).2) (sym g D h).2⟩
  have sends {ι : Type} [Finite ι] {G} {X Y : ∀ i, (B i).L.Sub ι} (g : P G) (x : P X) (y : P Y) (h : ∀ i, Sends (G i) (X i) (Y i)) :
      Sends (Λ.lim G) (Λ.lim X) (Λ.lim Y) := by
    have := Λ.lim_mono (P.inf (P.left g) (P.comap x)) (P.comap y) (.of_forall h)
    rwa [Λ.lim_inf (P.left g) (P.comap x), Λ.lim_left g, Λ.lim_comap _ x, Λ.lim_comap _ y] at this
  have rep := IsRep.lim Λ (fun i => (B i).rep) pg
  let A : Approx Γ :=
    { L := K
      graph a := Λ.lim fun i => (B i).graph a
      rep
      bd_graph a := (rep.isGraph a).of_ends <| (Subring.closure_le (s := {a | ∃ D, Γ.mor a D}) (t := (ends Bd).comap rep.op)).2 (fun a ⟨D, h⟩ => ⟨_, rep.isGraph a,
        (H.le (pg a) (fun i => (B i).bd_graph a) tendsto_const_nhds (.of_forall fun i => (B i).good.mor h)).1⟩) (Γ.mem_closure a)
      on_graph h := Λ.on_lim (pg _) (.of_forall fun i => (B i).on_graph h)
      far X I a h := by
        obtain ⟨X, m, rfl⟩ := Λ.surjective X
        exact m.imp fun S o => ⟨o.1, fun g d => Λ.lim_perm g (pg a) ▸ sends (P.perm_mem g (pg a)) m m fun i => (B i).keeps h (o.2 i) d⟩
      swaps s t X := by
        obtain ⟨X, m, rfl⟩ := Λ.surjective X
        exact Λ.lim_perm _ m ▸ sends (pg _) m (P.perm_mem _ m) fun i => (B i).swaps s t _ }
  have fines c (h : ∀ᶠ i in 𝒰, c ≤ score .first (B i)) (s : Finset ℕ) : ∑ k ∈ s, A.fine k ≤ -c :=
    le_of_tendsto (f := fun i => ∑ k ∈ s, (B i).fine k)
      (tendsto_finsetSum _ fun k _ => ((Λ.lim_comap .inl (pg _) ▸ Λ.tendsto_rk (P.comap (pg _))).const_sub 1).const_mul _)
      (h.mono fun i l => ((B i).good.summable.sum_le_tsum s fun k _ => (B i).fine_nonneg k).trans (le_neg.1 l))
  have names (r : Name Γ) c (h : ∀ᶠ i in 𝒰, c ≤ (B i).degreeRankFunctional r ((B i).X r)) := H.le (D := r.D) (px r) (fun i => (B i).bd_X r)
    (((((tendsto_finsetSum .univ fun b _ => Λ.tendsto_rk (P.inf (pt (r.S b)) (P.comap (f := r.p b) (px r)))).const_mul (r.a : ℝ)).add
      ((Λ.tendsto_rk (px r)).const_mul r.w)).add (((Λ.tendsto_rk (px r)).pow 2).const_mul r.β)).const_sub c)
    (h.mono fun i l => by unfold degreeRankFunctional at l; linarith)
  let ω : IndexedApproximation Γ := ⟨A, ⟨fun h => (H.le (pg _) (fun i => (B i).bd_graph _) tendsto_const_nhds (.of_forall fun i => (B i).good.mor h)).2,
    summable_of_sum_le A.fine_nonneg (fines _ (low _).choose_spec)⟩, fun r => Λ.lim fun i => (B i).X r,
    fun r => (names r _ (low r.stage).choose_spec).1, fun r => Λ.on_lim (px r) (.of_forall fun i => (B i).on_X r)⟩
  have e {n} (t : Term Γ n) : Λ.lim (fun i => (B i).val t) = ω.val t := by
    induction t with
    | bot => exact Λ.lim_bot
    | graph a => exact Λ.lim_comap _ (pg a)
    | inf s t a b => exact (Λ.lim_inf (pt s) (pt t)).trans congr($a ⊓ $b)
    | comap f t a => exact (Λ.lim_comap f (pt t)).trans (congrArg _ a)
    | perm g t a => exact (Λ.lim_perm g (pt t)).trans (congrArg _ a)
    | name => rfl
  refine ⟨ω, ex, ?_⟩
  rintro (_ | r) c h
  · exact le_neg.1 (Real.tsum_le_of_sum_le A.fine_nonneg (fines c h))
  · have := (names r c h).2
    simp only [Λ.lim_inf (pt _) (P.comap (px r)), Λ.lim_comap _ (px r), e] at this
    exact (sub_le_iff_le_add.1 this).trans_eq (by simp only [← add_assoc]; rfl)

theorem exists_final (A : Approx Γ) (good : A.Good) (err : Err A.L 0) :
    ∃ ω : IndexedApproximation Γ, Exact ω.L ∧ Optimal sharp score ω ∧ ∑' k, ω.fine k ≤ ∑' k, A.fine k := by
  classical
  let a : IndexedApproximation Γ := ⟨A, good, fun _ => ⊥, by simp, by simp⟩
  have t : pure a ≤ sharp := le_iInf₂ fun _ p => le_principal_iff.2 (err.mono p.le)
  have := NeBot.mono inferInstance t
  obtain ⟨G, le, _, low, H⟩ := exists_optimal (sharp (Γ := Γ)) score
  have first := low .first (fun _ => a) _ (tendsto_const_pure.mono_right t) (by simp [Stage.not_lt_first]) fun _ => le_rfl
  let C := {p : Stage Γ × ℝ // ∀ᶠ y in G, p.2 ≤ score p.1 y}
  choose B b e using fun i : Finset C × ℕ =>
    (((eventually_all_finset i.1).2 fun p _ => p.2).and (le (eventually_err (Nat.one_div_pos_of_nat (n := i.2))))).exists
  let 𝒰 := Ultrafilter.of (atTop ×ˢ atTop : Filter (Finset C × ℕ))
  have snd : Tendsto Prod.snd 𝒰.toFilter atTop := tendsto_snd.mono_left (Ultrafilter.of_le _)
  have : Unbounded 𝒰.toFilter := ⟨_, snd⟩
  have ev {j c} (h : ∀ᶠ y in G, c ≤ score j y) : ∀ᶠ i in 𝒰, c ≤ score j (B i) :=
    ((tendsto_fst.mono_left (Ultrafilter.of_le _)).eventually_ge_atTop ({⟨(j, c), h⟩} : Finset C)).mono fun i m => b i ⟨(j, c), h⟩ (by simpa using m)
  obtain ⟨ω, ex, h⟩ := exists_limit 𝒰 B
    (fun ε p => ((tendsto_one_div_add_atTop_nhds_zero_nat.comp snd).eventually_le_const p).mono fun i => Err.mono (e i)) (by
      rintro (_ | r); exact ⟨_, ev (first _ (sub_one_lt _))⟩
      obtain ⟨u, t, e, k⟩ := exists_rename r (fun _ => ⊥) (by simp)
      exact ⟨_, ev (low r.stage u 0 t e (fun y => by simp [k, degreeRankFunctional, mul_nonneg, add_nonneg]) _ (sub_one_lt _))⟩)
  exact ⟨ω, ex, H ω fun j c m => h j c (ev m), neg_le_neg_iff.1 (le_of_forall_lt_imp_le_of_dense fun d l => h .first d (ev (first d l)))⟩

end GaussianFoundations.TestsBoundedBy.IndexedApproximation
end
end

-- ChargedBits/PreservedSubspaces.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Filter Topology
variable {Γ : Rules} {ω : IndexedApproximation Γ} {ι α : Type} [Finite ι] [Finite α] {n m : ℕ}

def restrictEmb {L : Lin} [Ranked L] (C : Class L) (π : Emb L L) (h : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, C X → C (π X)) : Emb C.lin C.lin :=
  ⟨.mk' (fun X => C.toLin _ (h (C.incl_mem X))) (fun _ _ => C.incl_eq_iff.1 (by simp)) (fun _ _ => C.incl_eq_iff.1 (by simp))
    fun _ _ => C.incl_eq_iff.1 (by simp), fun X => π.rk_eq (C.incl X)⟩

@[simp] theorem incl_restrictEmb {L : Lin} [Ranked L] (C : Class L) (π h) (X : C.lin.Sub ι) : C.incl (restrictEmb C π @h X) = π (C.incl X) := rfl

namespace IndexedApproximation

structure Final (ω : IndexedApproximation Γ) : Prop where
  opt : Optimal sharp score ω
  dense (n : ℕ) : DenseRange (ω.val (n := n))

section
variable [Exact ω.L] (opt : Optimal sharp score ω)
include opt

theorem map_val_mem_closure (S : Term Γ m) (p : Mat (Fin m) (Fin n)) :
    (ω.val S).map p ∈ closure (ω.val '' {s | ∃ r : Name Γ, (⟨n, s⟩ : Σ n, Term Γ n) = ⟨_, r.term⟩}) := by
  refine Metric.mem_closure_iff.2 fun ε q => ?_
  obtain ⟨a, l⟩ := exists_nat_gt ((n ^ 2 - dg (fun _ => 0) ((ω.val S).map p)) / ε)
  let r : Name Γ := ⟨n, fun _ => 0, fun _ => m, fun _ => S, fun _ => p, a, -a, 1, one_pos⟩
  have h := degreeRankFunctional_le_of_optimal r opt (Bd.map (f := p) (ω.bd_val S))
  rw [degreeRankFunctional_eq, degreeRankFunctional_eq] at h
  have b := Exact.err (ω.bd_X r)
  refine ⟨_, ⟨r.term, ⟨r, rfl⟩, rfl⟩, ?_⟩
  change dist _ (ω.X r : ω.L.Sub (Fin n)) < ε
  generalize ω.X r = X at h b ⊢
  change ω.L.Sub (Fin n) at X
  have s : rk X ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr; simp; simpa using rk_le_card X
  refine lt_of_mul_lt_mul_left ?_ a.cast_nonneg
  rw [div_lt_iff₀ q] at l
  simp only [tilt, Tilt.val, r, Fintype.sum_bool, inf_idem, NNReal.coe_natCast, rk_inf_eq_dist X] at h b
  rw [dist_comm]; linarith [sq_nonneg (rk ((ω.val S).map p))]

theorem map_kept (S : Term Γ m) (p : Mat (Fin m) (Fin n)) : (ω.val S).map p ∈ closure (Set.range ω.val) :=
  closure_mono (Set.image_subset_range ..) (map_val_mem_closure opt S p)

def Kept : Class ω.L :=
  have inf {n} {X Y : ω.L.Sub (Fin n)} (h : X ∈ closure (Set.range ω.val)) (h' : Y ∈ closure (Set.range ω.val)) :
      X ⊓ Y ∈ closure (Set.range ω.val) :=
    map_mem_closure₂ continuous_inf h h' (by rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩; exact ⟨.inf s t, rfl⟩)
  { Mem {ι} _ X := ∀ n (f : Mat (Fin n) ι), X.comap f ∈ closure (Set.range ω.val)
    top n _ := subset_closure ⟨.comap (0 : Mat _ (Fin n)) .bot, by simp [val]⟩
    inf h h' n f := inf (h n f) (h' n f)
    comap h n f := by rw [Lin.Sub.comap_comap]; exact h _ _
    map {ι κ _ _ g X} h n f := by
      obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (ι ⊕ Fin n)
      let a : Mat (Fin m) ι := .pull (e ∘ .inl)
      let b : Mat (Fin m) (Fin n) := .pull (e ∘ .inr)
      have k (h : Mat (Fin m) κ) : ker h ∈ Set.range ω.val := ⟨.comap ((Mat.pull (Finite.equivFin κ).symm).comp h) .bot,
        (Lin.Sub.comap_comap ..).symm.trans (congrArg _ (reindex_bot _))⟩
      rw [← closure_closure]
      convert map_mem_closure (Lin.Sub.continuous_map b) (inf (h m a) (subset_closure (k (g.comp a - f.comp b))))
        (Set.forall_mem_range.2 fun S => map_kept opt S b)
      apply GaussianFoundations.Lin.Sub.ext; intro y; simp [val, a, b, sub_eq_zero]
      exact ⟨fun ⟨x, h⟩ => ⟨Sum.elim x y ∘ e.symm, by simpa using h⟩, by rintro ⟨x, h, rfl⟩; exact ⟨_, h⟩⟩ }

theorem exists_kept : ∃ B : IndexedApproximation Γ, Exact B.L ∧ B.Final ∧ ∑' k, B.fine k = ∑' k, ω.fine k := by
  have cl : (Kept opt).Closed := fun ι _ => by
    simp only [Kept, Set.ofPred_forall]; exact isClosed_iInter fun _ => isClosed_iInter fun f => isClosed_closure.preimage (continuous_comap f)
  have v {n} (s : Term Γ n) : Kept opt (ω.val s) := fun _ f => subset_closure ⟨.comap f s, rfl⟩
  have p g {ι : Type} [Finite ι] {X : ω.L.Sub ι} (h : Kept opt X) : Kept opt (perm g X) := fun n f =>
    (perm g).map_comap f X ▸ map_mem_closure (perm g).continuous (h n f) (Set.forall_mem_range.2 fun s => ⟨.perm g s, rfl⟩)
  have g a : Kept opt (ω.graph a) := by
    convert (Kept opt).comap (f := .pull ![(.inl () : Unit ⊕ Unit), .inr ()]) (v (.graph a)); apply GaussianFoundations.Lin.Sub.ext; intro; simp [val, ω.rep.isGraph a _]
  have k {n} {X : ω.L.Sub (Fin n)} (h : Kept opt X) := h n 1
  generalize Kept opt = C at cl v p g k
  let _ : Sited C.lin := ⟨fun g => restrictEmb C (perm g) (p g), fun _ => C.incl_eq_iff.1 (perm_one _), fun g h _ => C.incl_eq_iff.1 (perm_mul g h _),
    fun X => (Sited.exists_fixed (C.incl X)).imp fun _ h => ⟨h.1, fun g f => C.incl_eq_iff.1 (h.2 g f)⟩⟩
  let _ : Deg Γ.𝒟 C.lin := .comap C.emb
  have : Symmetric C.lin := ⟨fun g _ h => bd_perm (L := ω.L) g h, fun g D _ h => degreePerm (L := ω.L) g D h⟩
  have o {ι : Type} [Finite ι] {S} {X : C.lin.Sub ι} (h : On S (C.incl X)) : On S X :=
    h.imp fun _ h => ⟨h.1, h.2.1, fun g f => C.incl_eq_iff.1 (h.2.2 g f)⟩
  let B : IndexedApproximation Γ :=
    { L := C.lin
      graph a := C.toLin _ (g a)
      rep := ω.rep
      bd_graph := ω.bd_graph
      on_graph h := o (ω.on_graph h)
      far X _ _ h := (ω.far (C.incl X) h).imp fun _ h => ⟨h.1, fun g d => (sends_emb C.emb).1 (h.2 g d)⟩
      swaps s t X := (sends_emb C.emb).1 (ω.swaps s t (C.incl X))
      good := ⟨ω.good.mor, ω.good.summable⟩
      X r := C.toLin _ (v r.term)
      bd_X := ω.bd_X
      on_X r := o (ω.on_X r) }
  have e {n} (s : Term Γ n) : C.incl (B.val s) = ω.val s := by
    induction s with
    | inf _ _ a b => exact congr($a ⊓ $b)
    | comap f _ a => exact congr(Lin.Sub.comap f $a)
    | perm g _ a => exact congr(perm g $a)
    | _ => rfl
  have s : ∀ i, score i B = score i ω := by rintro (_ | r); rfl; simp only [score, degreeRankFunctional, ← e]; rfl
  refine ⟨B, @Exact.mk _ _ _ _ (C.complete_lin cl) (Exact.err (L := ω.L)) fun c => (Exact.closed c).preimage C.emb.continuous,
    ⟨by simpa only [Optimal, lexNearMaxFilter, s] using opt, fun n => Metric.denseRange_iff.2 fun X ε p => ?_⟩, rfl⟩
  simpa only [← e, Lin.Sub.comap_one, Class.dist_incl] using Metric.mem_closure_range_iff.1 (k (C.incl_mem X)) ε p

end

namespace Final
variable (h : ω.Final)
include h

theorem dense_reindex (e : Fin n ≃ ι) : DenseRange fun s => (ω.val s).reindex e :=
  (reindexIso e).surjective.denseRange.comp (h.dense n) (continuous_reindex e)

theorem dense_class (C : Class ω.L) (v : ∀ {n} (s : Term Γ n), C (ω.val s)) : Dense {X : ω.L.Sub ι | C X} :=
  Dense.mono (Set.range_subset_iff.2 fun s => C.reindex (v s)) (h.dense_reindex (Finite.equivFin ι).symm)

theorem cov_eq_zero [Exact ω.L] (X : ω.L.Sub ι) (Z : ω.L.Sub α) : cov X Z = 0 := by
  have a r : cov (ω.X r) Z = 0 :=
    (h.dense_class _ (harmless_val h.opt)).induction (P := (cov (ω.X r) · = 0)) (fun _ m => m r) (isClosed_eq (continuous_cov _) continuous_const) Z
  have b {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) (X : ω.L.Sub ι) : cov Z X ≤ cov Z (X.reindex e) := by
    simpa [← reindex_eq_map, show Lin.Sub.comap (.pull e.symm) (⊥ : ω.L.Sub κ) = ⊥ from reindex_bot e.symm] using cov_fibre Z (.pull e.symm) X ⊥
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  rw [cov_comm]
  refine (h.dense_reindex e.symm).induction_on X (isClosed_eq (continuous_cov _) continuous_const) fun s => ?_
  refine (le_antisymm (by simpa using b e ((ω.val s).reindex e.symm)) (b _ (ω.val s))).trans ?_
  have k := map_val_mem_closure (n := n) h.opt s 1; rw [Lin.Sub.map_one] at k
  refine closure_minimal (t := {X | cov Z X = 0}) ?_ (isClosed_eq (continuous_cov _) continuous_const) k
  rintro _ ⟨s, ⟨r, e⟩, rfl⟩
  have e := congrArg (fun p : Σ n, Term Γ n => cov Z (ω.val p.2)) e
  dsimp only at e
  rw [show ω.val r.term = ω.X r from rfl, cov_comm Z (ω.X r), a] at e; exact e

end Final
end IndexedApproximation
end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/SlopeSpread.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy.IndexedApproximation.Final
open Lin.Sub Filter Topology
variable {Γ : Rules} {ω : IndexedApproximation Γ} [Exact ω.L] {κ α : Type} [Finite κ] [Finite α] {n : ℕ} (fin : ω.Final) (t : Tilt Γ.𝒟 ω.L α)

def named (B : IndexedApproximation Γ) (e : Fin n ≃ κ) (s : Bool → Term Γ n) (u : Tilt Γ.𝒟 ω.L κ) : Tilt Γ.𝒟 B.L κ :=
  ⟨u.D, fun b => (B.val (s b)).reindex e, u.a, u.w⟩

variable (e : Fin n ≃ κ) (s : Bool → Term Γ n) (u : Tilt Γ.𝒟 ω.L κ) {h : ℝ → ℝ} {R M : ℝ}
include fin

theorem likely_le (H : ∀ μ, |μ| ≤ R → ∀ Y, Bd Y → (named ω e s u).val Y + μ * rk Y ≤ h μ) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ B in t.pieces, ∀ μ ∈ Set.Icc (-R) R, ∀ V, Bd V → (named B e s u).val V + μ * rk V ≤ h μ + δ := by
  obtain ⟨β, p, l⟩ := exists_pos_mul_lt p (n ^ 2 + 2 * n + 1)
  suffices ∀ᶠ B in t.pieces, ∀ μ ∈ Set.Icc (-R) R, |μ| ≤ R → ∀ V, Bd V → (named B e s u).val V + μ * rk V ≤ h μ + δ from
    this.mono fun B h μ m => h μ m (abs_le.2 m)
  refine isCompact_Icc.induction_on (p := fun K => ∀ᶠ B in t.pieces, ∀ μ ∈ K, |μ| ≤ R → ∀ V, Bd V → (named B e s u).val V + μ * rk V ≤ h μ + δ)
    (by simp) (fun _ _ l h => h.mono fun _ h μ m => h μ (l m)) (fun _ _ a b => (a.and b).mono fun _ h μ m => m.elim (h.1 μ) (h.2 μ))
    fun ν _ => ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds ν p), ?_⟩
  let r : Name Γ := ⟨n, fun i => u.D (e i), fun _ => n, s, fun _ => 1, u.a, u.w + ν, β, p⟩
  have eq (B : IndexedApproximation Γ) {V : B.L.Sub (Fin n)} (v : Bd V) : B.degreeRankFunctional r V = (named B e s u).val (V.reindex e) + ν * rk V + β * rk V ^ 2 := by
    simp only [degreeRankFunctional, r, named, Tilt.val, subDegree_reindex _ _ v, ← reindex_inf, rk_reindex, Lin.Sub.comap_one, inf_comm V]; ring
  filter_upwards [t.le_lexNearMaxFilter (fun i _ => (stages fin.opt i t fun _ _ _ => fin.cov_eq_zero ..).1)
    (eventually_degreeRankFunctional_le r fin.opt (lt_add_of_pos_right _ p))] with B a μ m b V b'
  obtain ⟨V, v, rfl⟩ : ∃ W : B.L.Sub (Fin n), Bd W ∧ W.reindex e = V := ⟨V.reindex e.symm, Bd.reindex b', by simp⟩
  obtain ⟨X, x, a⟩ : ∃ X : ω.L.Sub (Fin n), Bd X ∧ B.degreeRankFunctional r V ≤ ω.degreeRankFunctional r X + β := ⟨_, ω.bd_X r, a V v⟩
  have b := H μ b _ (Bd.reindex (e := e) x)
  rw [eq B v, eq ω x] at a; rw [rk_reindex] at b ⊢
  obtain ⟨m, m'⟩ := abs_le.1 (show |μ - ν| ≤ β from m)
  have v : rk V ≤ n := by simpa using rk_le_card V
  have x : rk X ≤ n := by simpa using rk_le_card X
  have := rk_nonneg V; have := rk_nonneg X
  linear_combination a + b + l.le + rk X * m + rk V * m' + β * (v + x + pow_le_pow_left₀ this x 2 + sq_nonneg (rk V))

theorem both_named_le (H : ∀ μ, |μ| ≤ t.bound + 1 → ∀ Y, Bd Y → (named ω e s u).val Y + μ * rk Y ≤ h μ)
    (mean : ∀ c : Cut t, ∑ j : c.J, j.wt * h j.μ ≤ M) {U} (b : Bd U) : ((named ω e s u).moved even).both (t.moved odd) U ≤ M := by
  refine le_of_forall_pos_le_add fun γ p => ?_
  obtain ⟨δ, -, k⟩ := likely_mean Cut.sum_wt (fun δ => fin.likely_le t e s u H)
    ((spread u.D + 1) * Nat.card κ + u.a * ∑ _ : Bool, (Nat.card κ : ℝ) + |u.w| * Nat.card κ + (t.bound + 1) * Nat.card κ - 0) p
  obtain ⟨c, k, l⟩ := (k.and (t.eventually_mesh one_pos)).exists
  have μ (j : c.J) : |j.μ| ≤ t.bound + 1 := (j.abs_μ t.bounded).trans (by gcongr)
  have a := k (fun j => (named j.named e s u).val (j.sub.induce U) + j.μ * rk (j.sub.induce U) - h j.μ) (fun j => by
    have z : 0 ≤ h j.μ := by simpa using H _ (μ j) ⊥ Bd.bot
    have := (abs_nonneg _).trans (μ j); have := (le_abs_self _).trans (μ j)
    simp only [Tilt.val, named]; grw [Err.subDegree_le_spread_mul_card (Err.mono j.err l) u.D (j.bd_induce b)]
    gcongr <;> simp only [rk_le_card, le_abs_self, rk_nonneg]) fun j m => sub_le_iff_le_add'.2 (m _ (abs_le.1 (μ j)) _ (j.bd_induce b))
  have r b : rk (U ⊓ (move even ((ω.val (s b)).reindex e)).left α) ≤ ∑ j : c.J, j.wt * rk (j.sub.induce U ⊓ (j.named.val (s b)).reindex e) := by
    rw [← c.sum_rk_induce]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (rk_mono (le_inf (j.sub.induce_mono inf_le_left) ?_)) j.wt_pos.le
    exact (j.sub.induce_mono inf_le_right).trans ((j.down.map_reindex _ e).trans_le (reindex_mono (j.down_val _)))
  have d := c.le_sum_induce u.D b
  rw [Tilt.both, ← c.sum_rk_induce U]; change (Tilt.right _ u.D).val U + _ + _ ≤ _; grw [d]
  simp only [Tilt.moved, Tilt.val, named, Fintype.sum_bool, mul_add (Cut.J.wt _), mul_sub (Cut.J.wt _), mul_left_comm (Cut.J.wt _) (u.a : ℝ),
    mul_left_comm (Cut.J.wt _) u.w, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at a ⊢
  linear_combination a + mean c + (u.a : ℝ) * (r true + r false)

theorem both_le (H : ∀ μ, |μ| ≤ t.bound + 1 → ∀ Y, Bd Y → u.val Y + μ * rk Y ≤ h μ)
    (mean : ∀ c : Cut t, ∑ j : c.J, j.wt * h j.μ ≤ M) {U} (b : Bd U) : (u.moved even).both (t.moved odd) U ≤ M := by
  refine le_of_forall_mul (C := 4 * u.a * Nat.card α) fun η p => ?_
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  choose s d using fun b => (fin.dense_reindex e.symm).exists_dist_lt (u.Z b) p
  have near {ι : Type} [Finite ι] (X : ω.L.Sub ι) {Y Z c} (l : dist Y Z ≤ c) : rk (X ⊓ Y) ≤ rk (X ⊓ Z) + c := by
    linarith [(abs_le.1 (abs_rk_sub_le (X ⊓ Y) (X ⊓ Z))).2, dist_inf_inf X Y X Z, dist_self X]
  have key := fin.both_named_le t e.symm s u (h := fun μ => h μ + 2 * u.a * η) (M := M + Nat.card α * (2 * u.a * η)) (fun μ l Y y => ?_) (fun c => ?_) b
  · have r b := near U (Y := (move even (u.Z b)).left α) (Z := (move even ((ω.val (s b)).reindex e.symm)).left α) (c := Nat.card α * η)
      (by rw [dist_left, Emb.dist_eq]; gcongr; exact (d b).le)
    simp only [Tilt.both, Tilt.moved, named, Fintype.sum_bool] at key ⊢
    linear_combination key + (u.a : ℝ) * (r true + r false)
  · have r b := near Y ((dist_comm ..).trans_le (d b).le)
    specialize H μ l Y y
    simp only [Tilt.val, named, Fintype.sum_bool] at H ⊢
    linear_combination H + (u.a : ℝ) * (r true + r false)
  · simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, c.sum_wt, add_le_add_iff_right] using mean c

theorem pure : Pure ω.L where
  rk_tens o o' := sub_eq_zero.1 ((cov_eq o o').symm.trans (fin.cov_eq_zero ..))
  both_le {κ α _ _} u t S U h M o o' b H mean := by
    obtain ⟨e, k⟩ := exists_apart (L := ω.L) S 1 1
    simp only [perm_one] at k
    simpa only [Tilt.both, Tilt.moved, Tilt.right, Tilt.val, ← k.1 (o _), ← k.2 (o' _), ← Lax.map_left, ← Lax.map_right, ← Hom.map_inf, Emb.rk_eq,
      subDegree_move _ _ b] using fin.both_le t u H mean (bd_move e b)

end GaussianFoundations.TestsBoundedBy.IndexedApproximation.Final
end
end

-- ChargedBits/HiddenVariables.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub hiding map_one

section
variable {𝒟 : Divisors} {L : Lin} [Sited L] [Deg 𝒟 L] {ι κ : Type} [Finite ι] [Finite κ]

def local' (D : ι → 𝒟.group) : L.Sub ι → ℝ := (exists_vol D).choose

theorem continuous_local (D : ι → 𝒟.group) : Continuous (local' (L := L) D) := (exists_vol D).choose_spec.1
theorem local_eq (D) {X : L.Sub ι} (h : Bd X) : local' D X = dg D X - dg (fun _ => 0) X := (exists_vol D).choose_spec.2 X h

theorem subDegree_diagonal (D E : 𝒟.group) :
    dg (Sum.elim (fun _ => D) fun _ => E) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = 𝒟.degree (D ⊓ E) := by
  have k (F : Unit ⊕ Unit → 𝒟.group) (i) (e : F i = D ⊓ E) (l : ∀ j, D ⊓ E ≤ F j) : dg F (ker (.fst - .snd) : L.Sub _) = 𝒟.degree (D ⊓ E) := by
    convert degree_map_of_integral (L := L) (f := .pull fun _ => ()) (g := .pull fun _ => i) (D := fun _ => D ⊓ E) (.pull l) (.pull fun _ => e.le) Bd.top (by simp)
    · apply GaussianFoundations.Lin.Sub.ext; intro x; simp [funext_iff, Unique.forall_iff, sub_eq_zero]; exact ⟨fun h => ⟨fun _ => _, rfl, h⟩, fun ⟨_, a, b⟩ => a ▸ b⟩
    · simp [degree_top_eq_sum]
  have := degree_local (L := L) (fun _ => D ⊓ E) (D := Sum.elim (fun _ : Unit => D - D ⊓ E) fun _ : Unit => 0) (E := Sum.elim 0 fun _ => E - D ⊓ E)
    (U := D - D ⊓ E) (V := E - D ⊓ E) (by simp [abs_of_nonneg]) (by simp [abs_of_nonneg]) (by rw [← inf_sub, sub_self])
    (Bd.comap (f := .fst - .snd) Bd.bot)
  rw [k (fun _ => _ ⊓ _) (.inl ()) rfl (by simp), k (fun _ => _ + D ⊓ E) (.inr ()) (by simp) (by simp),
    k (fun _ => _ + D ⊓ E) (.inl ()) (by simp) (by simp), add_left_inj] at this
  convert this with (_ | _) <;> simp

variable [Exact L] (dense : ∀ {ι : Type} [Finite ι], Dense {X : L.Sub ι | Bd X})

abbrev toDegrees : Degrees L where
  divisors := 𝒟
  Bdl := Bd
  ht X := -dg (fun _ => 0) X
  vol := local'
  dense := dense
  closed c := by simpa only [neg_le] using Exact.closed (L := L) (-c)
  ht_nonneg h := by simpa using Exact.err h
  ht_top := by simp
  ht_prod h h' := by rw [← neg_add, ← degree_prod_sumElim _ _ h h']; simp
  continuous_vol := continuous_local
  vol_bot _ := by simp [local_eq]
  vol_zero := dense.induction (fun _ h => by simp [local_eq _ h.out]) (isClosed_eq (continuous_local _) continuous_const)
  vol_add D E := dense.induction (fun _ h => by rw [local_eq _ h.out, local_eq _ h.out, degreeAdd _ _ h.out]; ring) (isClosed_eq (continuous_local _) ((continuous_local D).add (continuous_rk.mul continuous_const)))
  vol_prod D E X := dense.induction (fun Y h' => dense.induction (P := fun X => local' _ (X.prod Y) = local' D X + _)
    (fun X h => by
      have := degree_prod_sumElim (fun _ => 0) (fun _ => 0) h.out h'.out
      rw [local_eq _ h.out, local_eq _ h'.out, local_eq _ (Bd.prod h.out h'.out), degree_prod_sumElim _ _ h.out h'.out]; simp at this; linarith)
    (isClosed_eq ((continuous_local _).comp (Lin.Sub.continuous_prod continuous_id continuous_const)) ((continuous_local D).add continuous_const)) X)
    (isClosed_eq ((continuous_local _).comp (Lin.Sub.continuous_prod continuous_const continuous_id)) (continuous_const.add (continuous_local E)))
  vol_diagonal D E := by
    rw [local_eq _ (Bd.comap Bd.bot), subDegree_diagonal]; simpa using subDegree_diagonal (L := L) 0 0
  exact i h := by
    rw [local_eq _ h, local_eq _ (Bd.map h), local_eq _ (Bd.inf h (Bd.comap Bd.bot))]; simpa using degree_fibre i h Bd.bot

theorem deg_eq_degree (D) {X : L.Sub ι} (h : Bd X) : letI := toDegrees @dense; GaussianFoundations.deg D X = dg D X := by
  show local' _ _ - -_ = _; rw [local_eq _ h]; ring

abbrev toTensorDegreeStructure [Symmetric L] [Pure L]
    (pack : ∀ (ι : Type) [Finite ι] [Nonempty ι], ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bd Φ ∧ -dg (fun _ => 0) Φ = 0) : World L where
  rk_tens := Pure.rk_tens 𝒟
  complete := Complete.complete
  toDegrees := toDegrees @dense
  bdl_perm := bd_perm
  ht_perm g _ h := (let hCongr1 := degreePerm g _ h; congr(-($hCongr1)))
  vol_perm g D := dense.induction (P := fun X => local' D (perm g X) = local' D X)
    (fun _ h => by rw [local_eq _ h.out, local_eq _ (bd_perm g h.out), degreePerm _ _ h.out, degreePerm _ _ h.out]) (isClosed_eq ((continuous_local D).comp (perm g).continuous) (continuous_local D))
  exists_packing := pack
  deg_tens D E _ _ _ o o' x y := by
    rw [deg_eq_degree dense _ x, deg_eq_degree dense _ y, deg_eq_degree dense _ (Bd.tens x y)]; exact subDegree_tens D E o o' x y
  slopes_tens {ι κ _ _} D E S X' X Y' Y o₁ o₂ o₃ o₄ x' x y' y l l' := by
    let _ := toDegrees @dense
    have p : Quot S X' X := ⟨o₁, o₂, x', x, l⟩
    have q : Quot Sᶜ Y' Y := ⟨o₃, o₄, y', y, l'⟩
    have e {ι : Type} [Finite ι] {D a} {Y' Y : L.Sub ι} (h : Bd Y') : SlopesLe D Y' Y a ↔ Near D Y' Y a 0 :=
      forall₂_congr fun V v => by rw [deg_eq_degree dense _ v, deg_eq_degree dense _ h, add_zero]
    have b := Bd.sup (Bd.tens x' y) (Bd.tens x y')
    refine ⟨?_, fun _ _ h h' => (e b).2 (near_tens D E p q ((e x').1 h) ((e y').1 h'))⟩
    rw [deg_eq_degree dense _ b, deg_eq_degree dense _ (Bd.tens x' y), deg_eq_degree dense _ (Bd.tens x y'), deg_eq_degree dense _ (Bd.tens x' y')]
    linarith [subDegree_tens_sup_tens D E p q, subDegree_tens D E o₂ o₃ x y', subDegree_tens D E o₁ o₃ x' y']

end

def Rules.HasUnits (Γ : Rules) : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι], ∃ E : ι → ι → Γ.R,
  (∀ i j, Γ.mor (E i j) 0) ∧ ∑ i, E i i = 1 ∧ ∀ i j k l, E i j * E k l = if j = k then E i l else 0

theorem isPacking {L : Lin} {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι) {E : ι → ι → AddMonoid.End L.M} {G : ι → Graph L}
    (g : ∀ i, IsGraph (G i) (E o i)) (one : ∑ i, E i i = 1) (mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) :
    IsPacking (inter fun i => (G i).comap (.pull (Sum.elim .inr fun _ => .inl i))) := by
  have one u : ∑ i, E i i u = u := (AddMonoidHom.finsetSum_apply ..).symm.trans congr($one u)
  have mul i j k l u : E i j (E k l u) = if j = k then E i l u else 0 := (let hCongr1 := mul i j k l; congr(($hCongr1) u)).trans (by split <;> rfl)
  refine ⟨⟨(G o).comap (.pull fun _ => ()), le_antisymm (map_le_iff.2 fun x m => ?_) fun x m => ?_⟩,
    top_le_iff.1 fun y _ => ⟨Sum.elim (E o · (y ())) y, by simp [g _ _]⟩, le_bot_iff.1 fun x m => ?_, le_bot_iff.1 fun x m => ?_⟩
  · simp [g _ _] at m ⊢; simp [← m, mul]
  · exact ⟨Sum.elim x fun _ => ∑ i, E i o (x i), by simpa [g _ _, mul] using m, by simp⟩
  · simp [g _ _, funext_iff, Unique.forall_iff] at m ⊢
    exact ⟨m.2, (one _).symm.trans (Finset.sum_eq_zero fun i _ => by simpa [m] using (mul i o o i (x (.inr ()))).symm)⟩
  · simp [g _ _, funext_iff, Unique.forall_iff] at m ⊢; simp [← m.1, m.2]

structure Action (Γ : Rules) (L : Lin) [World L] where
  div : Γ.𝒟.group →ₗ[ℝ] L.Div
  div_inf (D E) : div (D ⊓ E) = div D ⊓ div E
  divisorDegree_div (D) : ddeg (div D) = Γ.𝒟.degree D
  op : Γ.R →+* AddMonoid.End L.M
  graph : Γ.R → Graph L
  isGraph (a) : IsGraph (graph a) (op a)
  on_graph {I a} : Γ.on I a → On I (graph a)
  bdl_graph (a) : Bdl (graph a)
  deg_graph {a D} : Γ.mor a D → deg (Sum.elim (fun _ => 0) fun _ => div D) (graph a) = 0
  keeps {ι : Type} [Finite ι] {I a} {X : L.Sub ι} : Γ.on I a → On (↑I)ᶜ X → Sends (graph a) X X
  swaps {ι : Type} [Finite ι] (s t) (X : L.Sub ι) : Sends (graph (Γ.swap s t)) X (perm (Equiv.swap s t) X)
  dense {ι : Type} [Finite ι] : Dense {X : L.Sub ι | ∃ I : Finset Site, On I X}

def Local {L : Lin} [Sited L] : Class L where
  Mem X := ∃ I : Finset Site, On I X
  top := ⟨∅, by simp⟩
  inf := fun ⟨I, h⟩ ⟨J, h'⟩ => ⟨I ∪ J, by simpa using (On _).inf (On.inl h) (On.inr h')⟩
  map := .imp fun _ => Class.map _
  comap := .imp fun _ => Class.comap _

theorem IndexedApproximation.local_val {Γ : Rules} {ω : IndexedApproximation Γ} [Exact ω.L] (opt : Optimal sharp score ω) {n} (s : Term Γ n) : Local (ω.val s) := by
  have key (r : Name Γ) (h : ∀ b, Local (ω.val (r.S b))) : Local (ω.X r) := by
    choose I o using fun b => Local.map (f := r.p b) (h b)
    refine ⟨Finset.univ.biUnion I, (on_iff (Finset.countable_toSet _)).2 fun g f => ?_⟩
    have x := ω.bd_X r; have y := bd_perm g x
    have e b : rk (perm g (ω.X r) ⊓ (ω.tilt r).Z b) = rk (ω.X r ⊓ (ω.tilt r).Z b) := by
      rw [← (perm g).rk_eq (ω.X r ⊓ _), Hom.map_inf, On.fixed (X := (ω.tilt r).Z b) (o b) fun s m => f s (Finset.mem_biUnion.2 ⟨b, by simp, m⟩)]
    have v : (ω.tilt r).val (perm g (ω.X r)) = (ω.tilt r).val (ω.X r) := by simp only [Tilt.val, e, degreePerm _ _ x, Emb.rk_eq]
    have a := degreeRankFunctional_le_of_optimal r opt (Bd.sup x y)
    have k := rk_sup_add_inf (ω.X r) (perm g (ω.X r))
    rw [degreeRankFunctional_eq, degreeRankFunctional_eq] at a; rw [Emb.rk_eq] at k
    have : (rk (ω.X r ⊔ perm g (ω.X r)) - rk (ω.X r)) ^ 2 ≤ 0 := le_of_mul_le_mul_left (by
      linear_combination a + (max_X r opt).2 _ (Bd.inf x y) + (ω.tilt r).val_super x y - v - 2 * r.β * rk (ω.X r) * k) r.pos
    exact eq_of_le_of_rk_le (left_eq_sup.1 (eq_of_le_of_rk_le le_sup_left (sub_eq_zero.1 ((sq_nonpos_iff _).1 this)).le)) (by simp)
  induction s with
  | bot => exact Class.bot _
  | graph a => exact Class.comap _ ((Γ.exists_on a).imp fun _ => ω.on_graph)
  | inf _ _ a b => exact Class.inf _ a b
  | comap _ _ a => exact Class.comap _ a
  | perm g _ a => obtain ⟨I, o⟩ := a; exact ⟨I.image g, by rw [Finset.coe_image]; exact On.image o g⟩
  | name D m S p a w β q h => exact key ⟨_, D, m, S, p, a, w, β, q⟩ h

section
variable {Γ : Rules} (ω : Approx Γ) (good : ω.Good) (units : Γ.HasUnits) [Exact ω.L] (dense : ∀ {ι : Type} [Finite ι], Dense {X : ω.L.Sub ι | Bd X})
include good units dense

theorem Approx.exists_packing (ι : Type) [Finite ι] [n : Nonempty ι] : ∃ Φ : ω.L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bd Φ ∧ -dg (fun _ => 0) Φ = 0 := by
  classical
  let _ := toDegrees @dense
  have := Fintype.ofFinite ι
  obtain ⟨E, m, one, mul⟩ := units ι
  have k i : Neutral (ω.graph (E n.some i)) :=
    ⟨ω.bd_graph _, neg_eq_zero.2 (by simpa using (ω.subDegree_graph_nonpos _ _).antisymm (good.mor (m n.some i)))⟩
  exact ⟨_, isPacking n.some (E := fun i j => ω.rep.op (E i j)) (G := fun i => ω.graph (E n.some i)) (fun _ => ω.rep.isGraph _)
    (by rw [← map_sum, one, map_one]) fun i j k l => by rw [← map_mul, mul, apply_ite ω.rep.op, map_zero],
    neutral_iff.1 (Neutral.inter fun i => Neutral.comap (k i))⟩

theorem Approx.exists_action [Pure ω.L] (loc : ∀ {ι : Type} [Finite ι], Dense {X : ω.L.Sub ι | Local X}) :
    ∃ (L : Lin) (_ : World L) (ρ : Action Γ L), ∀ a, rk ((ρ.graph a).comap .inl) = rk ((ω.graph a).comap .inl) := by
  have k {ι : Type} [Finite ι] {I a} {X : ω.L.Sub ι} (h : Γ.on I a) (o : On (↑I)ᶜ X) : Sends (ω.graph a) X X := by
    simpa using ω.keeps h o (g := 1) (by simp)
  have z {a D} (h : Γ.mor a D) := (deg_eq_degree dense _ (ω.bd_graph a)).trans ((ω.subDegree_graph_nonpos a _).antisymm (good.mor h))
  let w := toTensorDegreeStructure @dense (ω.exists_packing good units @dense)
  exact ⟨ω.L, w, ⟨.id, fun _ _ => rfl, fun _ => rfl, ω.rep.op, ω.graph, ω.rep.isGraph, ω.on_graph, ω.bd_graph, z, k, ω.swaps, loc⟩, fun _ => rfl⟩

end

theorem exists_tensorDegreeStructure_hasSum_le {Γ : Rules} (A : Approx Γ) (good : A.Good) (err : Err A.L 0) (units : Γ.HasUnits) :
    ∃ (L : Lin) (_ : World L) (ρ : Action Γ L) (c : ℝ),
      HasSum (fun k => Γ.weight k * (1 - rk ((ρ.graph (Γ.test k)).comap .inl))) c ∧ c ≤ ∑' k, A.fine k := by
  obtain ⟨B, _, opt, le⟩ := IndexedApproximation.exists_final A good err
  obtain ⟨ω, _, fin, e⟩ := IndexedApproximation.exists_kept opt
  have := fin.pure
  obtain ⟨L, w, ρ, h⟩ := ω.exists_action ω.good units (fin.dense_class Bd ω.bd_val) (fin.dense_class Local (IndexedApproximation.local_val fin.opt))
  exact ⟨L, w, ρ, _, by simp only [h]; exact ω.good.summable.hasSum, e.trans_le le⟩

end GaussianFoundations.TestsBoundedBy
end
end

-- ChargedBits/SitePermutations.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Equiv Filter
variable {L : Lin} [Ranked L] [Degrees L] {ι : Type} [Finite ι]

abbrev Deg.ofDegrees : Deg (Degrees.divisors L) L where
  Bd := Bdl
  dg := deg
  degree_bot₂ := deg_bot
  degreeUnit := by simp
  degree_fibre := deg_fibre
  degreeAdd _ _ _ _ := deg_add_const ..
  degree_local F D E U V X u v d _ := by
    have := vol_local F u v d X
    rw [show F + D + E = D + (E + F) by abel, add_comm F, add_comm F] at this
    simp only [deg, Pi.add_def] at this ⊢; linarith

def stabilizerSubring (X : L.Sub ι) : Subring (AddMonoid.End L.M) :=
  { carrier := {a | ∀ x ∈ X, (fun i => a (x i)) ∈ X}
    zero_mem' _ _ := zero_mem X
    one_mem' _ := id
    neg_mem' h x m := neg_mem (h x m), add_mem' h h' x m := add_mem (h x m) (h' x m)
    mul_mem' h h' x m := h _ (h' x m) }

def kept (a : AddMonoid.End L.M) : Class L where
  Mem X := a ∈ stabilizerSubring X
  top _ _ := trivial
  inf h h' x m := ⟨h x m.1, h' x m.2⟩
  map {_ _ _ _ f _} h := by rintro _ ⟨x, m, rfl⟩; exact ⟨_, h x m, funext (f.app_natural a x)⟩
  comap {_ _ _ _ f _} h x m := by rw [Lin.Sub.mem_comap]; convert h _ m; exact f.app_natural a x _

def Mor (a : AddMonoid.End L.M) (D : L.Div) : Prop := ∃ G, IsGraph G a ∧ Bdl G ∧ 0 ≤ deg (Sum.elim (fun _ => 0) fun _ => D) G

theorem mor_zero {a : AddMonoid.End L.M} : Mor a 0 ↔ a ∈ ends Neutral := exists_congr fun G => by simp [neutral_iff_le]

variable (L) in
structure Germ where
  gen : Finset Site → Set (AddMonoid.End L.M)
  mono : Monotone gen
  comm {I J a b} : Disjoint I J → a ∈ gen I → b ∈ gen J → Commute a b
  mor {I a} : a ∈ gen I → ∃ D, Mor a D
  θ : finitary →* Auto L
  θ_mem {I} {σ : finitary} : (∀ s ∉ I, σ.1 s = s) → (θ σ).1.1 ∈ Subring.closure (gen I)
  conj {I a} (σ : finitary) : a ∈ gen I → ∃ b ∈ gen (I.image σ.1), (θ σ).1.1 * a = b * (θ σ).1.1

namespace Germ
variable (W : Germ L) {I J : Finset Site} {X : L.Sub ι} {a : AddMonoid.End L.M}

def ring : Subring (AddMonoid.End L.M) := ⨆ I, .closure (W.gen I)

theorem mem_ring : a ∈ W.ring ↔ ∃ I, a ∈ Subring.closure (W.gen I) :=
  Subring.mem_iSup_of_directed (Monotone.directed_le fun _ _ l => Subring.closure_mono (W.mono l))

theorem gen_mem (h : a ∈ W.gen I) : a ∈ W.ring := W.mem_ring.2 ⟨I, Subring.subset_closure h⟩

abbrev rules (test : ℕ → W.ring) (weight : ℕ → NNReal) : Rules where
  𝒟 := Degrees.divisors L
  R := W.ring
  on I a := a.1 ∈ Subring.closure (W.gen I)
  exists_on a := W.mem_ring.1 a.2
  mor a := Mor a.1
  mem_closure a := by
    have : W.ring ≤ (Subring.closure {a : W.ring | ∃ D, Mor a.1 D}).map W.ring.subtype :=
      iSup_le fun I => Subring.closure_le.2 fun a m => ⟨⟨a, W.gen_mem m⟩, Subring.subset_closure (W.mor m), rfl⟩
    obtain ⟨b, m, e⟩ := this a.2; exact Subtype.ext e ▸ m
  swap s t := ⟨(W.θ ⟨swap s t, _, swap_fix s t⟩).1.1, W.mem_ring.2 ⟨_, W.θ_mem (swap_fix s t)⟩⟩
  test
  weight

def Lives (I : Finset Site) : Class L := ⨅ (J) (_ : Disjoint J I) (a ∈ W.gen J), kept a

variable {W}

theorem lives_iff : W.Lives I X ↔ ∀ J, Disjoint J I → ∀ a ∈ W.gen J, a ∈ stabilizerSubring X := by simp [Lives, kept]
theorem lives_mono (h : W.Lives I X) (l : I ⊆ J) : W.Lives J X := lives_iff.2 fun K d => lives_iff.1 h K (d.mono_right l)
theorem keeps (h : W.Lives I X) (d : Disjoint J I) : Subring.closure (W.gen J) ≤ stabilizerSubring X := Subring.closure_le.2 (lives_iff.1 h J d)

theorem lives_emb (h : W.Lives I X) (σ) : W.Lives (I.image σ.1) ((W.θ σ).emb X) := lives_iff.2 fun J d a m x k => by
  obtain ⟨b, m, e⟩ := W.conj σ⁻¹ m
  rw [← (W.θ σ⁻¹).mem_emb, ← Auto.emb_mul, ← map_mul, inv_mul_cancel, W.θ.map_one, Auto.emb_one] at k ⊢
  convert lives_iff.1 h _ (Finset.disjoint_left.2 (Finset.forall_mem_image.2 fun s j i =>
    Finset.disjoint_left.1 d j (Finset.mem_image.2 ⟨_, i, by simp⟩))) b m _ k using 2
  exact congr($e _)

theorem emb_congr (h : W.Lives I X) {σ τ : finitary} (e : ∀ s ∈ I, σ.1 s = τ.1 s) : (W.θ σ).emb X = (W.θ τ).emb X := by
  obtain ⟨J, f⟩ := (τ⁻¹ * σ).2
  rw [← mul_inv_cancel_left τ σ, map_mul, Auto.emb_mul,
    (W.θ (τ⁻¹ * σ)).emb_eq (keeps h (Finset.sdiff_disjoint (s := I) (t := J)) (W.θ_mem fun s m => ?_)) le_rfl]
  by_cases i : s ∈ I; exacts [by simp [e s i], f s (by simpa [i] using m)]

theorem gen_le (I) : Subring.closure (W.gen I) ≤ ends (Bdl ⊓ W.Lives I) := Subring.closure_le.2 fun a m =>
  let ⟨_, G, g, b, _⟩ := W.mor m
  ⟨G, g, b, lives_iff.2 fun _ d c k _ h => (g _).2 ((let hCongr1 := (W.comm d k m).eq; congr(($hCongr1) _)).symm.trans (congrArg c ((g _).1 h)))⟩

variable (W)

theorem exists_approx (test weight) : ∃ A : Approx (W.rules test weight), Err A.L 0 ∧
    (∀ {a D}, Mor (Subtype.val a) D → 0 ≤ dg (Sum.elim (fun _ => 0) fun _ => D) (A.graph a)) ∧
      ∀ (a : W.ring) (X : L.Sub Unit), (∀ x ∈ X, a.1 (x ()) = 0) → rk X ≤ rk ((A.graph a).comap .inl) := by
  obtain ⟨C, mem⟩ : ∃ C : Class L, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, C X ↔ ∃ I, W.Lives I X :=
    ⟨_, Class.iSup_apply (Monotone.directed_le fun _ _ l _ _ _ h => lives_mono h l)⟩
  choose k fin e using fun g => exists_swaps g (· ∈ finitary) (one_mem _) fun s t _ _ _ => mul_mem ⟨_, swap_fix s t⟩
  let π (σ : finitary) := restrictEmb C (W.θ σ).emb fun h => let ⟨_, l⟩ := mem.1 h; mem.2 ⟨_, lives_emb l σ⟩
  have ev {ι : Type} [Finite ι] {X : C.lin.Sub ι} {I} (g : Perm Site) (σ : finitary) (l : W.Lives I (C.incl X)) (h : ∀ s ∈ I, σ.1 s = g s) :
      ∀ᶠ J in atTop, π ⟨_, fin g J⟩ X = π σ X :=
    (eventually_ge_atTop I).mono fun J m => C.incl_eq_iff.1 (emb_congr l fun s i => (e g J s (.inl (m i))).trans (h s i).symm)
  choose p hp using fun g => exists_emb (l := atTop) (fun J => π ⟨_, fin g J⟩) fun X =>
    let ⟨I, l⟩ := mem.1 (C.incl_mem X); ⟨_, ev g ⟨_, fin g I⟩ l fun s m => e g I s (.inl m)⟩
  have eq {ι : Type} [Finite ι] {X : C.lin.Sub ι} {I} {g : Perm Site} (σ : finitary) (l : W.Lives I (C.incl X)) (h : ∀ s ∈ I, σ.1 s = g s) :
      C.incl (p g X) = (W.θ σ).emb (C.incl X) := let ⟨_, a, b⟩ := ((hp g X).and (ev g σ l h)).exists; (let hCongr1 := a.symm.trans b; congr(C.incl ($hCongr1)))
  have ex (g : Perm Site) (I : Finset Site) : ∃ σ : finitary, ∀ s ∈ I, σ.1 s = g s := ⟨⟨_, fin g I⟩, fun s m => e g I s (.inl m)⟩
  have fix {ι : Type} [Finite ι] {X : C.lin.Sub ι} {I} (l : W.Lives I (C.incl X)) (g : Perm Site) (h : ∀ s ∈ I, g s = s) : p g X = X := by
    simpa using eq (g := g) 1 l fun s m => (h s m).symm
  choose supp lives using fun (ι : Type) (_ : Finite ι) (X : C.lin.Sub ι) => mem.1 (C.incl_mem X)
  let _ : Sited C.lin := ⟨p, fun X => fix (lives _ _ X) 1 fun _ _ => rfl, fun g h X => by
    obtain ⟨τ, b⟩ := ex h (supp _ _ X)
    obtain ⟨σ, a⟩ := ex g ((supp _ ‹_› X).image τ.1)
    have y := eq τ (lives _ _ X) b
    rw [← C.incl_eq_iff, eq σ (y ▸ lives_emb (lives _ _ X) τ) a, y, ← Auto.emb_mul, ← map_mul]
    exact eq _ (lives _ _ X) fun s m => (a _ (Finset.mem_image_of_mem _ m)).trans (congrArg g (b s m)),
    fun X => ⟨_, Finset.countable_toSet _, fix (lives _ _ X)⟩⟩
  let _ := Deg.ofDegrees (L := L)
  let _ : Deg (Degrees.divisors L) C.lin := .comap C.emb
  have sym {ι : Type} [Finite ι] g (X : C.lin.Sub ι) (h : Bdl (C.incl X)) : Bdl (C.incl (p g X)) ∧ ∀ D, deg D (C.incl (p g X)) = deg D (C.incl X) := by
    rw [eq _ (lives _ _ X) (ex g _).choose_spec]; exact ⟨Auto.isBundle_emb _ h, fun D => Auto.deg_emb _ D h⟩
  have : Symmetric C.lin := ⟨fun g X h => (sym g X h).1, fun g D X h => (sym g X h).2 D⟩
  have gr (a : W.ring) : ∃ G : Graph C.lin, IsGraph (C.incl G) a.1 ∧ Bdl (C.incl G) :=
    let ⟨I, m⟩ := W.mem_ring.1 a.2; let ⟨G, g, b, l⟩ := gen_le I m; ⟨C.toLin G (mem.2 ⟨I, l⟩), g, b⟩
  choose G g b using gr
  refine ⟨{
    L := C.lin, graph := G, rep := ⟨W.ring.subtype, g⟩, bd_graph := b
    on_graph := fun {I a} h => ⟨I, le_rfl, I.countable_toSet, fix ((g a).of_ends (gen_le I h)).2⟩
    far := fun X I a h => ⟨supp _ ‹_› X, Finset.countable_toSet _, fun k d => ?_⟩
    swaps := fun s t X => (sends_emb C.emb).1 ((g _).sends.2 fun x m => ?_) },
    fun {_ _ X} h => ?_, fun ⟨_, x, _, d⟩ => (x.unique (g _) ▸ d :), fun a X h => rk_mono (b := (C.incl (G a)).comap .inl) fun x m => ?_⟩
  · obtain ⟨σ, e⟩ := ex k⁻¹ (supp _ ‹_› X)
    rw [← sends_emb (perm k⁻¹), perm_inv_perm, ← sends_emb C.emb]
    refine (g a).sends.2 (keeps (eq σ (lives _ _ X) e ▸ lives_emb (lives _ _ X) σ : W.Lives _ (C.incl (p k⁻¹ X))) ?_ h)
    exact Finset.disjoint_right.2 (Finset.forall_mem_image.2 fun s m i => d _ i (by simpa [e s m]))
  · show _ ∈ C.incl (p _ X)
    rw [eq ⟨swap s t, _, swap_fix s t⟩ (lives _ _ X) fun _ _ => rfl]; exact (Auto.mem_emb _).2 m
  · show deg _ (C.incl X) ≤ _; simpa using ht_nonneg (L := L) h
  · simpa [g a _] using h x m

end Germ
end GaussianFoundations.TestsBoundedBy
end
end

-- Cube/InfinitelyManySites/OperatorLimits.lean
section
noncomputable section
namespace GaussianFoundations.Cube.InfiniteSiteLimit
open Lin.Sub Filter Topology

def IsGraph {L : Lin} (a : AddMonoid.End L.M) (G : L.Sub (Unit ⊕ Unit)) : Prop := ∀ x, x ∈ G ↔ a (x (.inl ())) = x (.inr ())

variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {K : Lin} [Ranked K]
  {P : Families L} (Λ : UltraOn 𝒰 P K)

set_option maxHeartbeats 400000 in
theorem exists_extend [Unbounded (𝒰 : Filter I)] : ∃ (Q : Families L) (Λ' : UltraOn 𝒰 Q K),
    ∀ {ι : Type} [Finite ι] {X Z : ∀ i, (L i).Sub ι}, P Z → Tendsto (fun i => dist (X i) (Z i)) 𝒰 (𝓝 0) →
      Q X ∧ Λ'.lim X = Λ.lim Z := by
  have sq {f g : I → ℝ} (t : Tendsto g 𝒰 (𝓝 0)) (l : ∀ i, f i ≤ g i) (p : ∀ i, 0 ≤ f i := by simp) := squeeze_zero p l t
  let Q : Families L := ⟨fun X => ∃ Z, P Z ∧ Tendsto (fun i => dist (X i) (Z i)) 𝒰 (𝓝 0), ⟨_, P.top, by simp⟩,
    fun ⟨_, p, t⟩ ⟨_, p', t'⟩ => ⟨_, P.inf p p', sq (by simpa using t.add t') fun _ => dist_inf_inf ..⟩,
    fun ⟨_, p, t⟩ => ⟨_, P.map p, sq t fun _ => dist_map_le ..⟩, fun ⟨_, p, t⟩ => ⟨_, P.comap p, sq t fun _ => dist_comap_le ..⟩⟩
  have (ι : Type) [Finite ι] (X : ∀ i, (L i).Sub ι) :
      ∃ Y, ∀ Z, P Z → Tendsto (fun i => dist (X i) (Z i)) 𝒰 (𝓝 0) → Y = Λ.lim Z := by
    by_cases h : Q X; swap; exact ⟨⊥, fun Z p t => (h ⟨Z, p, t⟩).elim⟩
    obtain ⟨Z, p, t⟩ := h
    exact ⟨_, fun Z' p' t' => (Λ.lim_eq_iff p p').2 (sq (by simpa using t.add t') fun i => dist_triangle_left _ _ (X i))⟩
  choose lim e using this
  refine ⟨Q, ⟨lim _, fun Y => ?_, ?_, ?_, ?_, ?_⟩, fun p t => ⟨⟨_, p, t⟩, e _ _ _ p t⟩⟩
  · obtain ⟨X, p, rfl⟩ := Λ.surjective Y; exact ⟨X, ⟨X, p, by simp⟩, e _ _ _ p (by simp)⟩
  · rintro ι _ X X' ⟨Z, p, t⟩ ⟨Z', p', t'⟩
    rw [e _ _ _ p t, e _ _ _ p' t', ← Λ.lim_inf p p']
    exact e _ _ _ (P.inf p p') (sq (by simpa using t.add t') fun _ => dist_inf_inf ..)
  · rintro ι κ _ _ f X ⟨Z, p, t⟩
    rw [e _ _ _ p t, ← Λ.lim_map f p]; exact e _ _ _ (P.map p) (sq t fun _ => dist_map_le ..)
  · rintro ι κ _ _ f X ⟨Z, p, t⟩
    rw [e _ _ _ p t, ← Λ.lim_comap f p]; exact e _ _ _ (P.comap p) (sq t fun _ => dist_comap_le ..)
  · rintro ι _ X ⟨Z, p, t⟩
    rw [e _ _ _ p t]; exact (Λ.tendsto_rk p).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => by
      rw [dist_comm, Real.dist_eq]; exact abs_rk_sub_le (X i) (Z i)) t)

def HasOperatorLimit (a : ∀ i, AddMonoid.End (L i).M) (b : AddMonoid.End K.M) : Prop :=
  ∃ G, P G ∧ (∀ i, IsGraph (a i) (G i)) ∧ IsGraph b (Λ.lim G)

abbrev two (j k : ι) : Mat ι (Unit ⊕ Unit) := .pull (Sum.elim (fun _ => j) fun _ => k)

theorem transfer {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ] {X Y Z W}
    (p : P X) (f : Mat ι α) (q : P Y) (g : Mat ι β) (r : P Z) (h : Mat ι γ) (s : P W) (k : Mat ι δ)
    (H : ∀ᶠ i in 𝒰, ∀ x, f.app x ∈ X i → g.app x ∈ Y i → h.app x ∈ Z i → k.app x ∈ W i) (x) :
    f.app x ∈ Λ.lim X → g.app x ∈ Λ.lim Y → h.app x ∈ Λ.lim Z → k.app x ∈ Λ.lim W := by
  have := Λ.lim_mono (P.inf (P.comap (f := f) p) (P.inf (P.comap (f := g) q) (P.comap (f := h) r))) (P.comap (f := k) s)
    (H.mono fun i H x m => H x m.1 m.2.1 m.2.2)
  rw [Λ.lim_inf (P.comap p) (P.inf (P.comap q) (P.comap r)), Λ.lim_inf (P.comap q) (P.comap r), Λ.lim_comap _ p,
    Λ.lim_comap _ q, Λ.lim_comap _ r, Λ.lim_comap _ s] at this
  exact fun a b c => this ⟨a, b, c⟩

variable {Λ} {a b c d : ∀ i, AddMonoid.End (L i).M} {a' b' c' d' : AddMonoid.End K.M}

theorem exists_graph {G} (p : P G) (h : ∀ i, IsGraph (a i) (G i)) : ∃ b, IsGraph b (Λ.lim G) := by
  have total (u : K.M) : ∃ x ∈ Λ.lim G, x (.inl ()) = u := by
    have := Λ.lim_mono P.top (P.map (f := .fst) p)
      (.of_forall fun i x _ => mem_map.2 ⟨Sum.elim x fun _ => a i (x ()), by simp [h i _], by simp⟩)
    rw [Λ.lim_top, Λ.lim_map _ p] at this
    simpa [funext_iff, Unique.forall_iff] using this (mem_top (x := fun _ => u))
  have uniq {x y} (m : x ∈ Λ.lim G) (m' : y ∈ Λ.lim G) (e : x (.inl ()) = y (.inl ())) : x (.inr ()) = y (.inr ()) := by
    simpa [funext_iff, sub_eq_zero, e] using transfer Λ p 1 p 1 P.bot (.pull fun _ : Unit => .inl ()) P.bot
      (.pull fun _ : Unit => .inr ()) (.of_forall fun i x => by simp [h i _, funext_iff]; grind) (x - y)
      (by simpa using sub_mem m m') (by simpa using sub_mem m m')
  choose f m e using total
  refine ⟨AddMonoidHom.mk' (fun u => f u (.inr ())) fun u w => uniq (m _) (add_mem (m u) (m w)) (by simp [e]),
    fun x => ⟨fun h => uniq (m _) h (e _), fun h => ?_⟩⟩
  convert m (x (.inl ())) using 1; ext (_ | _); exacts [(e _).symm, h.symm]

theorem HasOperatorLimit.one : HasOperatorLimit Λ (fun _ => 1) 1 := by
  have h (L : Lin) : IsGraph (L := L) 1 (ker (.fst - .snd)) := by simp [IsGraph, funext_iff, sub_eq_zero, Unique.forall_iff]
  exact ⟨_, P.comap P.bot, fun _ => h _, by rw [Λ.lim_comap _ P.bot, Λ.lim_bot]; exact h _⟩

theorem HasOperatorLimit.square (ha : HasOperatorLimit Λ a a') (hb : HasOperatorLimit Λ b b') (hc : HasOperatorLimit Λ c c') (hd : HasOperatorLimit Λ d d')
    (h : ∀ᶠ i in 𝒰, a i * b i = c i * d i) : a' * b' = c' * d' := by
  obtain ⟨_, p, e, e'⟩ := ha; obtain ⟨_, q, f, f'⟩ := hb; obtain ⟨_, r, g, g'⟩ := hc; obtain ⟨_, s, k, k'⟩ := hd
  refine DFunLike.ext _ _ fun x => ?_
  simpa [e' _, f' _, g' _, k' _] using transfer Λ q (two 0 1) s (two 0 2) r (two 2 3) p (two 1 3)
    (h.mono fun i h x => by
      have : a i (b i (x 0)) = c i (d i (x 0)) := DFunLike.congr_fun h (x 0)
      simp [e i _, f i _, g i _, k i _]; grind) ![x, b' x, d' x, c' (d' x)]

theorem HasOperatorLimit.mul (ha : HasOperatorLimit Λ a a') (hb : HasOperatorLimit Λ b b') (hc : HasOperatorLimit Λ c c') (h : ∀ᶠ i in 𝒰, a i = b i * c i) : a' = b' * c' :=
  ha.square .one hb hc h

theorem HasOperatorLimit.eq_one (ha : HasOperatorLimit Λ a a') (h : ∀ᶠ i in 𝒰, a i = 1) : a' = 1 := ha.mul .one .one h

theorem HasOperatorLimit.add (ha : HasOperatorLimit Λ a a') (hb : HasOperatorLimit Λ b b') (hc : HasOperatorLimit Λ c c') (h : ∀ᶠ i in 𝒰, a i = b i + c i) : a' = b' + c' := by
  obtain ⟨_, p, e, e'⟩ := ha; obtain ⟨_, q, f, f'⟩ := hb; obtain ⟨_, r, g, g'⟩ := hc
  refine DFunLike.ext _ _ fun x => show _ = b' x + c' x from ?_
  simpa [e' _, f' _, g' _] using transfer Λ q (two 0 1) q (two 0 1) r (two 0 2) p
    (.pair (.pull fun _ => 0) (.of fun x _ => x 1 + x 2) : Mat (Fin 3) (Unit ⊕ Unit))
    (h.mono fun i h x => by
      have : a i (x 0) = b i (x 0) + c i (x 0) := DFunLike.congr_fun h (x 0)
      simp [e i _, f i _, g i _]; grind) ![x, b' x, c' x]

theorem HasOperatorLimit.maps (ha : HasOperatorLimit Λ a a') {X Y : ∀ i, (L i).Sub Unit} (q : P X) (r : P Y)
    (h : ∀ᶠ i in 𝒰, ∀ x ∈ X i, (fun k => a i (x k)) ∈ Y i) : ∀ x ∈ Λ.lim X, (fun k => a' (x k)) ∈ Λ.lim Y := fun x => by
  obtain ⟨_, p, e, e'⟩ := ha
  simpa [e' _] using transfer Λ p 1 p 1 q .fst r .snd (h.mono fun i h x m _ m' => by
    rw [Mat.one_app, e i] at m; convert h _ m' using 1; ext; simp [m]) (Sum.elim x fun k => a' (x k))

theorem HasOperatorLimit.isClosed (ha : HasOperatorLimit Λ a a') : IsClosed {p : K.Sub Unit × K.Sub Unit | ∀ x ∈ p.1, (fun k => a' (x k)) ∈ p.2} := by
  obtain ⟨G, -, -, e⟩ := ha
  convert isClosed_le (f := fun p : K.Sub Unit × K.Sub Unit => Λ.lim G ⊓ p.1.comap .fst) (g := fun p => p.2.comap .snd)
    (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_comap; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Lin.Sub.continuous_comap; fun_prop)) with p
  refine ⟨fun h x m => ?_, fun h x m => by simpa using @h (Sum.elim x fun k => a' (x k)) (by simpa [e _] using m)⟩
  rw [mem_inf, e] at m; rw [Lin.Sub.mem_comap]; convert h _ m.2 using 1; ext; simp [m.1]

end GaussianFoundations.Cube.InfiniteSiteLimit
end
end

-- CategoriesAndStructures/Main.lean
section
namespace GaussianFoundations.Bridge
open CategoryTheory Statement Filter Topology

theorem categoriesGiveWeil [CodesGiveWeil] : CategoriesGiveWeil := by
  intro C _ _ _ _ _ _ Z _ π τ W A lie ind h l f
  obtain ⟨L, _, c, -, -, -, l', f'⟩ := exists_code h
  exact CodesGiveWeil.out c lie ind (l' l) (f' f)

theorem hasCode_iff {Z : Flow} {π : Primes Z} : HasCode π ↔ ∃ (L : Lin) (_ : World L) (c : Code L π), c.Lipschitz ∧ c.Faithful := by
  constructor
  · rintro ⟨C, _, _, _, _, _, _, τ, W, A, h, l, f⟩
    obtain ⟨L, _, c, -, -, -, l', f'⟩ := exists_code h
    exact ⟨L, _, c, l' l, f' f⟩
  · rintro ⟨L, _, c, l, f⟩
    obtain ⟨τ, W, A, h, l', f'⟩ := Converse.exists_code c
    exact ⟨Converse.Obj L, _, _, _, inferInstance, _, inferInstance, τ, W, A, h, l' l, f' f⟩

variable {C P : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C] {U : C} {Y Y' : Subobject U}

theorem exists_embeds_of_isConstant (τ : Twists C P) (h : IsConstant U) :
    ∃ (L : Lin) (_ : World L) (δ : PrimeDivisors L P) (n : ℕ) (φ : Subobject U → L.Sub (Fin n)), Embeds τ δ φ :=
  let ⟨L, _, δ, _, k⟩ := exists_structure_realizing_tensor_products τ; ⟨L, _, δ, exists_embeds (fun s => ⟨_, (k (0 : ℝ) s).1⟩) h⟩

theorem height_le_of_tendsto (h : IsConstant U) {X : ℕ → Subobject U} {r : ℝ} (b : IsSubbundle Y) (k : ∀ n, IsSubbundle (X n) ∧ height (X n) ≤ r)
    (t : Tendsto (fun n => distance (X n) Y) atTop (𝓝 0)) : height Y ≤ r := by
  obtain ⟨L, _, δ, n, φ, e⟩ := exists_embeds_of_isConstant (P := Empty) ⟨nofun, nofun, nofun, nofun⟩ h
  simp only [← e.dist_eq, ← tendsto_iff_dist_tendsto_zero] at t
  exact e.ht_eq b ▸ ((Degrees.closed r).mem_of_tendsto t (.of_forall fun n => ⟨e.bdl _, (e.ht_eq (k n).1).trans_le (k n).2⟩)).2

theorem liouville (τ : Twists C P) (h : IsConstant U) (b : IsSubbundle Y) (b' : IsSubbundle Y') {s : Finset P} {Δ : P → ℝ} (pos : ∀ p ∈ s, 0 < Δ p) :
    ∑ p ∈ s, Δ p * (distance Y Y' - τ.distance p (Δ p) Y Y') ≤ 2 * height Y + 2 * height Y' := by
  obtain ⟨L, _, δ, n, φ, e⟩ := exists_embeds_of_isConstant τ h
  rw [← e.ht_eq b, ← e.ht_eq b']
  refine (Finset.sum_congr rfl fun p m => ?_).trans_le (GaussianFoundations.Reduction.liouville δ (fun p m => (pos p m).le) (e.bdl Y) (e.bdl Y'))
  rw [e.dist_eq, e.distAt_eq p b b' (pos p m)]

end GaussianFoundations.Bridge
end

