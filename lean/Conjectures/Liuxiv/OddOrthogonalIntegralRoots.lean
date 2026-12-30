import Conjectures.Liuxiv.OddOrthogonalIntegralRoots.Undo
import Conjectures.Liuxiv.OddOrthogonalIntegralRoots.Diag
import Conjectures.Liuxiv.OddOrthogonalIntegralRoots.Maps
import Conjectures.Liuxiv.OddOrthogonalIntegralRoots.Pivot

theorem Conjectures.Liuxiv.OddOrthogonalIntegralRoots : (∀ (R U : Type) [CommRing R] [IsLocalRing R] [AddCommGroup U] [Module R U]
    [Module.Free R U] [Module.Finite R U] (h : R) (B : LinearMap.BilinForm R U),
  2 * h = 1 → B.IsSymm → (∃ t, IsUnit (B t t)) →
  let V := R × U × R
  let H := fun x y : V => x.1*y.2.2 + B x.2.1 y.2.1 + x.2.2*y.1
  let X := fun (t : U) (x : V) =>
    (x.1 - B t x.2.1 - h * B t t * x.2.2, x.2.1 + x.2.2 • t, x.2.2)
  let Y := fun (t : U) (x : V) =>
    (x.1, x.2.1 + x.1 • t, x.2.2 - B t x.2.1 - h * B t t * x.1)
  ∀ g : V ≃ₗ[R] V, (∀ x y, H (g x) (g y) = H x y) →
    LinearMap.det g.toLinearMap = 1 →
    ∃ (p t r : U) (a : Rˣ) (k : U ≃ₗ[R] U),
      (∀ x y, B (k x) (k y) = B x y) ∧ LinearMap.det k.toLinearMap = 1 ∧
      ∀ x : V, g x = X p (Y t (X r (a.val * x.1, k x.2.1, a⁻¹.val * x.2.2)))) := by
  intro R U _ _ _ _ _ _ h B hh hs hu V H X Y g hp hd
  let e : V := (1,0,0)
  let l : V := (0,0,1)
  change ∀ x y, RootO.H B (g x) (g y) = RootO.H B x y at hp
  obtain ⟨p,a,ha⟩ := RootO.pivot h B hh hu hs (g e) (g l)
    (by rw [hp]; simp [e,l,RootO.H])
  obtain ⟨f,_,hf,_,fd,_,fp,_⟩ := RootO.maps h B hh hs p
  let t := -(a⁻¹.val • (f (g e)).2.1)
  obtain ⟨_,u,_,hu',_,ud,_,up⟩ := RootO.maps h B hh hs t
  let b := (g.trans f).trans u
  have bp (x y) : RootO.H B (b x) (b y) = RootO.H B x y := by
    simp only [b,LinearEquiv.trans_apply,up,fp,hp]
  have be : b e = (a.val,0,0) := by
    have a' : (f (g e)).1 = a.val := by rw [hf,ha]
    have x : (b e).1 = a.val := by simp only [b, LinearEquiv.trans_apply,hu',RootO.Y,a']
    have y : (b e).2.1 = 0 := by
      simp only [b,LinearEquiv.trans_apply,hu',RootO.Y,t,a',smul_neg,smul_smul,
        Units.mul_inv,one_smul,add_neg_cancel]
    have w := bp e e
    simp only [RootO.H,x,y,map_zero,add_zero] at w
    exact Prod.ext x (Prod.ext y (RootO.hz h hh a _ (by simpa [e] using w)))
  have bl : (b l).2.2 = a⁻¹.val := by
    have w := bp e l
    rw [be] at w
    have s : a.val * (b l).2.2 = 1 := by simpa [RootO.H,e,l] using w
    exact a.isUnit.mul_left_cancel (s.trans a.val_inv.symm)
  let r := -(a.val • (b l).2.1)
  obtain ⟨v,_,hv,_,vd,_,vp,_⟩ := RootO.maps h B hh hs r
  have ve : v (b e) = (a.val,0,0) := by simp [be,hv,RootO.X]
  have vl : v (b l) = (0,0,a⁻¹.val) := by
    have x : (v (b l)).2.2 = a⁻¹.val := by simp only [hv,RootO.X,bl]
    have y : (v (b l)).2.1 = 0 := by
      simp only [hv,RootO.X,r,bl,smul_neg,smul_smul,Units.inv_mul,one_smul,add_neg_cancel]
    have w := (vp (b l) (b l)).trans (bp l l)
    simp only [RootO.H,x,y,map_zero,add_zero] at w
    exact Prod.ext (RootO.hz h hh a⁻¹ _ (by rw [add_comm];simpa [l] using w))
      (Prod.ext y x)
  obtain ⟨k,kp,kd,equ⟩ := RootO.diag B a (b.trans v)
    (fun x y => (vp (b x) (b y)).trans (bp x y))
    (RootO.detTrans _ _ (RootO.detTrans _ _ (RootO.detTrans _ _ hd fd) ud) vd) ve vl
  refine ⟨-p,-t,-r,a,k,kp,kd,?_⟩
  intro x
  rw [← equ]
  change g x = RootO.X h B (-p) (RootO.Y h B (-t) (RootO.X h B (-r) (v (b x))))
  simp only [b,LinearEquiv.trans_apply,hv,hu',hf,RootO.undoX h B hh,RootO.undoY h B hh]
