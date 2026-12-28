import Conjectures.GaussianBeal.KleinFull.Points
import Conjectures.GaussianBeal.KleinFull.Grid
import Conjectures.GaussianBeal.KleinFull.Finish
import Conjectures.GaussianBeal.KleinFull.GeomEnum
import Conjectures.GaussianBeal.KleinFull.RecoverZ

namespace GKlein.Cub.Book

open GKlein.Ed

def dirs : List GaussianInt := [0,1,⟨1,1⟩,2,⟨2,1⟩,⟨1,2⟩]

private theorem dir_mem (s : State) (hn : s.n=0 ∨ (0 < s.n.re ∧ 0 ≤ s.n.im)) : s.n ∈ dirs := by
  have hb : (Grid.circle 7).all (fun n => decide ((n=0 ∨ (0 < n.re ∧ 0 ≤ n.im)) → n ∈ dirs)) =
      true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hb s.n (Grid.inCircle s.n 7 s.hn))) hn

def approved (r : Row) : Bool :=
  decide (r.y^2=r.x^3+r.z^5) && front r.y &&
    (RecoverZ.candidates r.x r.y r.z).all fun d =>
      let f := RecoverZ.restore r.x r.y r.z d
      dirs.all fun n => (Scope.ms f n).all fun m => Finish.test f m n

def Clean (t : Tree) : Prop := t.all approved=true

theorem both {i : ℤ} {u v : Tree} (hu : Clean u) (hv : Clean v) :
    Clean (.branch i u v) := by
  simp only [Clean,Tree.all,Bool.and_eq_true]
  exact ⟨hu,hv⟩

private theorem sign {y w : GaussianInt} (h : y^2=w^2)
    (hy : 0<y.re ∨ (y.re=0 ∧ 0≤y.im)) (hw : front w=true) : y=w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact h
  rw [h,Zsqrtd.re_neg,Zsqrtd.im_neg] at hy
  simp only [front,decide_eq_true_eq] at hw
  have he : w=0 := by apply Zsqrtd.ext <;> simp only [Zsqrtd.re_zero,Zsqrtd.im_zero] <;> omega
  simp [h,he]

theorem close (ok : Clean points) (s : State) (x y z : GaussianInt)
    (hz : Z s.P = -(z:ℂ)) (hx : Y s.P = -(x:ℂ)) (hy : X s.P=(y:ℂ))
    (hz0 : z≠0) (hr : 0≤z.re) (hi : 0≤z.im) (hs : 0<y.re ∨ (y.re=0 ∧ 0≤y.im))
    (hn : s.n=0 ∨ (0 < s.n.re ∧ 0 ≤ s.n.im)) (e : GaussianInt)
    (he : s.η^2=(e:ℂ)) (hl : 1≤e.norm.natAbs) (hu : e.norm.natAbs≤2)
    (hy2 : y^2=x^3+z^5) (hcov : covered z x=true) : False := by
  obtain ⟨w,hw⟩ := locate approved z x points ok hcov
  simp only [approved,Bool.and_eq_true,decide_eq_true_eq] at hw
  have eq := sign (hy2.trans hw.1.1.symm) hs hw.1.2
  subst w
  obtain ⟨d,hd,Q,m,hQ,hint,hD,hm⟩ := RecoverZ.recover s x y z hz hx hy hz0 hr hi
  let f := RecoverZ.restore x y z d
  have hf := RecoverZ.restore_ok hQ hint hz hx hy hz0 hD
  have ht := List.all_eq_true.mp (List.all_eq_true.mp hw.2 d hd) s.n (dir_mem s hn)
  have hmem := Scope.mem s e he hl hu Q m hQ f hf hm
  exact Finish.sound s e he hl hu Q m hQ f hf hm (List.all_eq_true.mp ht m hmem)

end GKlein.Cub.Book
