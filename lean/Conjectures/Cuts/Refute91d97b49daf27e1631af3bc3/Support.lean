import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Network

/-
SPDX-License-Identifier: Apache-2.0

Countable tests for the pointwise topology. Outside one countable set
of arguments, membership survives arbitrary changes in a small cylinder,
with the real parameter allowed to move in a neighborhood.
-/

noncomputable section
namespace SplitGraph
open Set Topology Filter TopologicalSpace PiNat

def Same (p : K) (m : ℕ) (f g : K → ℝ) : Prop :=
  ∀ q, q ∉ cylinder p m → f q = g q

theorem Same.restrict {p : K} {m n : ℕ} {f g : K → ℝ}
    (h : Same p n f g) (mn : m ≤ n) : Same p m f g :=
  fun q hq => h q fun k => hq (cylinder_anti p mn k)

theorem Same.trans {p : K} {m : ℕ} {f g h : K → ℝ}
    (e : Same p m f g) (d : Same p m g h) : Same p m f h :=
  fun q hq => (e q hq).trans (d q hq)

def Sensitive (A : Set Y) (y : Y) (F : Set K) : Prop :=
  ∀ᶠ z in 𝓝 (pos y), ∀ w : Y, pos w = z →
    (∀ p ∈ F, read y p = read w p) → w ∈ A

theorem small {A : Set Y} (op : IsOpen A) (x : A) :
    ∃ (V : Set Y) (F : Set K), IsOpen V ∧ x.val ∈ V ∧ F.Finite ∧
      ∀ y ∈ V, Sensitive A y F := by
  obtain ⟨U,ou,rfl⟩ := isOpen_induced_iff.mp op
  obtain ⟨B,D,ob,od,xb,xd,sub⟩ := isOpen_prod_iff.mp ou (pos x.val) (read x.val) x.property
  obtain ⟨s,r,hr,h⟩ := isOpen_pi_iff.mp od _ xd
  let V := pos ⁻¹' B ∩ ⋂ p ∈ (s : Set K), {y | read y p ∈ r p}
  refine ⟨V, ↑s, (ob.preimage pos_cont).inter (s.finite_toSet.isOpen_biInter
    fun p hp => (hr p hp).1.preimage (read_cont p)),
    ⟨xb,mem_iInter₂.mpr fun p hp => (hr p hp).2⟩, s.finite_toSet, ?_⟩
  intro y hy
  filter_upwards [ob.mem_nhds (show pos y ∈ B from hy.1)] with z zb w e he
  refine sub (a := w.val) ⟨show pos w ∈ B from e.symm ▸ zb,h ?_⟩
  apply Set.mem_pi.mpr
  intro p hp
  change read w p ∈ r p
  rw [←he p hp]
  exact mem_iInter₂.mp hy.2 p hp

theorem countable_probes {A : Set Y} (op : IsOpen A) :
    ∃ S : Set K, S.Countable ∧ ∀ x ∈ A, ∃ F : Set K,
      F.Finite ∧ F ⊆ S ∧ Sensitive A x F := by
  classical
  choose V F ov xv hf test using small op
  obtain ⟨N⟩ := has_network
  obtain ⟨r,cr,hr⟩ := Net.subcover N A V ov xv
  refine ⟨⋃ a ∈ r, F a, cr.biUnion fun a _ => (hf a).countable, fun x hx => ?_⟩
  obtain ⟨a,ar,xa⟩ := hr ⟨x,hx⟩
  exact ⟨F a,hf a,fun _ u => mem_iUnion₂.mpr ⟨a,ar,u⟩,test a _ xa⟩

def Stable (p : K) (x : Y) (A : Set Y) : Prop :=
  ∃ m, ∀ᶠ z in 𝓝 (pos x), ∀ y : Y, pos y = z →
    Same p m (read x) (read y) → y ∈ A

theorem open_stable_eq {A : Set Y} (op : IsOpen A) {x : Y} (hx : x ∈ A) (p : K) :
    ∃ m, ∀ᶠ z in 𝓝 (pos x), ∀ y : Y, pos y = z →
      Same p m (read x) (read y) → read y p = read x p → y ∈ A := by
  obtain ⟨_,F,_,xv,hf,t⟩ := small op ⟨x,hx⟩
  obtain ⟨m,dis⟩ := exists_disjoint_cylinder (hf.sdiff (t := {p})).isClosed
    (x := p) (fun h => h.2 rfl)
  refine ⟨m,?_⟩
  filter_upwards [t x xv] with z h y eq e hp
  refine h y eq fun q hq => ?_
  by_cases a : q = p
  · exact a.symm ▸ hp.symm
  · exact e q (disjoint_left.mp dis ⟨hq,a⟩)

theorem find_fresh (S : Set K) (ct : S.Countable) : ∃ p, p ∉ S := by
  obtain ⟨e,he⟩ := (ct.insert (fun _ => false)).exists_eq_range (insert_nonempty _ _)
  let p : K := fun n => !(e n n)
  refine ⟨p,fun h => ?_⟩
  obtain ⟨n,hn⟩ := show p ∈ range e by rw [←he]; exact mem_insert_of_mem _ h
  have b : e n n = !(e n n) := congrFun hn n
  cases eq : e n n <;> simp [eq] at b

theorem fresh (A : Set (Set Y)) (ct : A.Countable) (op : ∀ a ∈ A, IsOpen a) :
    ∃ p : K, ∀ a ∈ A, ∀ x ∈ a, Stable p x a := by
  classical
  choose S cs uses using fun a : A => countable_probes (op a a.property)
  let : Countable A := ct.to_subtype
  obtain ⟨p,hp⟩ := find_fresh (⋃ a, S a) (countable_iUnion cs)
  refine ⟨p,fun a ha x hx => ?_⟩
  obtain ⟨F,cf,fs,test⟩ := uses ⟨a,ha⟩ x hx
  obtain ⟨m,dis⟩ := exists_disjoint_cylinder cf.isClosed
    (x := p) (fun h => hp (mem_iUnion.mpr ⟨⟨a,ha⟩,fs h⟩))
  refine ⟨m,?_⟩
  filter_upwards [test] with z u y e h
  exact u y e fun q hq => h q (disjoint_left.mp dis hq)

end SplitGraph
