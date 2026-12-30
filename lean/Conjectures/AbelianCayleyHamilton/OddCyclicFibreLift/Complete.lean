import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Distinct
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Start
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Avoid
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Orbit
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Tree
import Conjectures.AbelianCayleyHamilton.OddCyclicFibreLift.Finish

open Equiv Finset
namespace Fibre

theorem complete {A Q : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Fintype Q] [DecidableEq Q] [Nonempty Q] {m t : ℕ}
    (a : A) (π : A → Q) (b : Fin t → Perm Q) (p : Fin t → Perm A)
    (ht : 2 ≤ t) (hm : 16 * (t-1) + 12 ≤ m)
    (hd : 4 * (t-1) * (m-1) < Fintype.card Q)
    (nz : a ≠ 0) (odd : Odd m) (per : m • a = 0)
    (surj : Function.Surjective π)
    (hf : ∀ q, (univ.filter (fun x => π x = q)).card = m)
    (hs : ∀ x y, π x = π y ↔ ∃ n : ℕ, x + n • a = y)
    (hb : ∀ i, (b i).IsCycleOn Set.univ) (hn : ∀ i x, b i x ≠ x)
    (sep : ∀ i j, i ≠ j → ∀ x, b i x ≠ b j x ∧ b j (b i x) ≠ x)
    (hp : ∀ i x, π (p i x) = b i (π x)) (hc : ∀ i x, p i x + a = p i (x+a))
    (G : SimpleGraph A)
    (hit : ∀ x c d, arc a p c x = arc a p d x → c = d)
    (back : ∀ x c d, arc a p c (arc a p d x) ≠ x)
    (graph : ∀ x y, G.Adj x y ↔ ∃ c, arc a p c x = y ∨ arc a p c y = x) :
    HamDecomp.PermDecomp G (t+1) := by
  classical
  have hπ (x) : π (x+a) = π x := ((hs _ _).mpr ⟨1, by simp⟩).symm
  have wide : 28 ≤ m := by omega
  choose g hg gd z u hu hz he hzsize using fun i =>
    orbit a π (b i) (p i) (m:=m) (by omega) (hb i) hf hs (hp i) (hc i)
  have hgm (i) : g i ≤ m := Nat.le_of_dvd (by omega) (gd i)
  obtain ⟨j,_,hmax⟩ := exists_max_image univ g ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨E,R₀,hE,hEc,hRE₀,hrc₀,hr₀,hmat,hind⟩ := matching ht hm hd b g j hn sep hgm
  obtain ⟨F,hF,size,hl,treeW⟩ := tree b j (hb j) hn E hE hmat
  have bound : g j - 1 ≤ (F j).card := by
    have s : (∑ i ∈ univ.erase j, (F i).card) ≤ (t-1)*(m-1) := by
      calc
        _ ≤ ∑ _i ∈ (univ.erase j), (m-1) := by
            apply sum_le_sum
            intro i hi
            have ne := (mem_erase.mp hi).1
            rw [hF _ ne,hEc _ ne]
            exact Nat.sub_le_sub_right (hgm _) _
        _ = _ := by simp [card_erase_of_mem]
    rw [←add_sum_erase _ _ (mem_univ j)] at size
    have ht' : 1*(m-1) ≤ (t-1)*(m-1) := Nat.mul_le_mul_right _ (by omega)
    rw [mul_assoc 4 (t-1) (m-1)] at hd
    have := hgm j
    omega
  let R := fun i => (R₀ i).filter fun _ => g i=m
  have sub (i) : R i ⊆ R₀ i := filter_subset _ _
  have hRE (i) : R i ⊆ E i := Subset.trans (sub _) (hRE₀ _)
  have hj : R j = ∅ := subset_empty.mp (hE ▸ hRE j)
  obtain ⟨w,hw,join,cross⟩ := start a π b p j g z u nz odd per surj hπ hp hm
    (fun i => hmax i (mem_univ _)) hg hgm hu hz he hzsize hf (F j) bound R hj
    (fun i => (card_le_card (sub i)).trans (hr₀ i))
    (fun _ _ h => (mem_filter.mp h).2) (fun i k x y q hx hy =>
      hmat i k x y q (hRE _ hx) (hRE _ hy))
    (fun i k x y q hx hy => hind i k x y q (sub _ hx) (sub _ hy))
  have plan (i) : ∃ v : Q → A, (∀ x ∈ F i, π (v x) = x) ∧
      joined a (p i) ((F i).image v) ∧ (i = j → v = w) ∧
      (i ≠ j → ∀ q ∈ F j, ∀ x ∈ F i, ¬ meets (p j) (p i) (w q) (v x)) := by
    by_cases hij : i=j
    · subst i
      exact ⟨w,hw,join,fun _ => rfl,fun n => (n rfl).elim⟩
    have rsize (H : g i = m) : (R i).card = 4 := by
      simpa [R,H] using hrc₀ i hij H
    obtain ⟨v,hv,hk,hsafe⟩ := avoid a π (b j) (b i) (p j) (p i) (hp j) (hp i) nz hπ
      wide odd (hg i) (gd i) (z i) (u i) (hu i) (hz i) (he i) (hzsize i)
      (F j) (E i) (R i) (hEc _ hij) (hRE _) rsize w hw (fun _ => cross i)
    rw [hF i hij]
    exact ⟨v,hv,hk,fun h => (hij h).elim,fun _ => hsafe⟩
  choose v hv hjn hjv hvw using plan
  refine finish a π b p surj hs hp hc hn F hl treeW v hv ?_ hjn G hit back graph
  have proj (i x Z) (hx : x ∈ F i) (hh : touches (p i) (v i x) Z) :
      touches (b i) x (π Z) := by
    rcases hh with rfl|rfl
    · exact Or.inl (hv _ _ hx).symm
    · exact Or.inr (by rw [hp,hv _ _ hx])
  intro i k x y Z hx hy l r
  by_cases e : i=k
  · subst k
    exact ⟨rfl, distinct a π (p i) (F i) (v i) hπ (hc i)
      (fun X => by rw [hp]; exact hn _ _) (hv i) (hjn i) x y Z hx hy l r⟩
  by_cases hi : i=j
  · subst i
    rw [hjv j rfl] at l
    exact (hvw k (Ne.symm e) x hx y hy ⟨Z,l,r⟩).elim
  by_cases hk : k=j
  · subst k
    rw [hjv j rfl] at r
    exact (hvw i hi y hy x hx ⟨Z,r,l⟩).elim
  exact hmat i k x y (π Z) ((hF i hi) ▸ hx) ((hF k hk) ▸ hy)
    (proj _ _ _ hx l) (proj _ _ _ hy r)
