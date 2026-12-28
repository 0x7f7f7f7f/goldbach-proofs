import Mathlib
open Filter IsUltrametricDist
namespace EH
theorem localImage {F X G : Type} [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAddCommGroup X] [NormedSpace F X] [FiniteDimensional F X] [Group G]
    (H : Subgroup G) (γ : X → G) (α : X → H) (f : X → X)
    (hz : f 0 = 0) (hd : HasStrictFDerivAt f (ContinuousLinearMap.id F X) 0)
    (he : ∀ᶠ x in nhds (0:X), γ (f x) = (α x).val) :
    ∀ᶠ x in nhds (0:X), γ x ∈ H := by
  let : CompleteSpace X := FiniteDimensional.completeSpace F X
  rw [← hz, ← hd.map_nhds_eq_of_equiv (f' := ContinuousLinearEquiv.refl F X), eventually_map]
  exact he.mono fun x hx => hx.symm ▸ (α x).property

theorem small {X : Type} [NormedAddCommGroup X] {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1)
    {p : X → Prop} (h : ∀ᶠ x in nhds (0:X), p x) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X, ‖x‖ ≤ ρ^n → p x := by
  obtain ⟨ε,he,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hr).eventually (gt_mem_nhds he)]
    with n hn x hx
  exact hs (show x ∈ Metric.closedBall (0:X) ε by simpa using hx.trans (le_of_lt hn))

theorem onto {F X : Type} [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAddCommGroup X] [NormedSpace F X] [FiniteDimensional F X] [IsUltrametricDist X]
    {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1) (f : X → X)
    (hz : f 0 = 0) (hd : HasStrictFDerivAt f (ContinuousLinearMap.id F X) 0)
    (he : ∀ᶠ x in nhds (0:X), ‖f x - x‖ ≤ ‖x‖ / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ y : X, ‖y‖ ≤ ρ^n → ∃ x, ‖x‖ ≤ ρ^n ∧ f x = y := by
  let : CompleteSpace X := FiniteDimensional.completeSpace F X
  have h : ∀ᶠ y in nhds (0:X), ∃ x, ‖x‖ ≤ ‖y‖ ∧ f x = y := by
    rw [← hz, ← hd.map_nhds_eq_of_equiv (f' := ContinuousLinearEquiv.refl F X), eventually_map]
    filter_upwards [he] with x hx
    refine ⟨x, ?_, rfl⟩
    have ha := norm_add_le_max (f x) (-(f x - x))
    rw [norm_neg, ← sub_eq_add_neg, sub_sub_cancel] at ha
    rcases le_max_iff.mp ha with h|h
    · exact h
    · linarith [norm_nonneg (f x)]
  filter_upwards [small hp hr h] with n hn y hy
  obtain ⟨x,hx,e⟩ := hn y hy
  exact ⟨x,hx.trans hy,e⟩

section
variable {G : Type} [Group G] {U H J V : Subgroup G}

theorem inj (d : U ⊓ H = ⊥) :
    Set.InjOn (fun p : G × G => p.1*p.2) ((U:Set G) ×ˢ (H:Set G)) := by
  intro p hp q hq e
  have h := Subgroup.mul_injective_of_disjoint (show Disjoint U H from disjoint_iff.mpr d)
    (a₁ := (⟨p.1,hp.1⟩,⟨p.2,hp.2⟩)) (a₂ := (⟨q.1,hq.1⟩,⟨q.2,hq.2⟩)) e
  exact Prod.ext (congrArg (fun z : U × H => z.1.val) h) (congrArg (fun z : U × H => z.2.val) h)

def Fact (U H J : Subgroup G) : Prop :=
  ∀ g ∈ J, ∃ u ∈ U, ∃ h ∈ H, u*h = g

set_option maxHeartbeats 3000000 in
theorem glue (d : U ⊓ H = ⊥) (uj : U ≤ J) (hj : H ≤ J) (vj : V ≤ J)
    (fac : Fact U H J) (sub : Fact (V ⊓ U) (V ⊓ H) V)
    (w : G → ℂˣ) (one : w 1 = 1)
    (wu : ∀ x ∈ U, ∀ y ∈ U, w (x*y) = w x*w y)
    (wv : ∀ x ∈ V, ∀ y ∈ V, w (x*y) = w x*w y)
    (wh : ∀ x ∈ H, w x = 1)
    (comm : ∀ x ∈ U, ∀ y ∈ H, x*y*x⁻¹*y⁻¹ ∈ V ∧ w (x*y*x⁻¹*y⁻¹) = 1)
    (conj : ∀ x ∈ J, ∀ y ∈ V, x*y*x⁻¹ ∈ V ∧ w (x*y*x⁻¹) = w y) :
    ∃ χ : J →* ℂˣ, (∀ x : J, x.val ∈ U → χ x = w x.val) ∧
      (∀ x : J, x.val ∈ H → χ x = 1) ∧ (∀ x : J, x.val ∈ V → χ x = w x.val) := by
  classical
  let q : G → ℂˣ := fun g => if h : g ∈ J then w (fac g h).choose else 1
  have pair (x) (hx : x ∈ U) (y) (hy : y ∈ H) : q (x*y) = w x := by
    have h := J.mul_mem (uj hx) (hj hy)
    dsimp [q]
    rw [dite_eq_left h]
    obtain ⟨ha,b,hb,e⟩ := (fac _ h).choose_spec
    exact congrArg w (congrArg Prod.fst (inj d (x₁ := ((fac _ h).choose,b)) (x₂ := (x,y)) ⟨ha,hb⟩ ⟨hx,hy⟩ e))
  have right (g) (hg : g ∈ J) (y) (hy : y ∈ H) : q (g*y) = q g := by
    obtain ⟨a,ha,b,hb,rfl⟩ := fac g hg
    rw [mul_assoc, pair a ha _ (H.mul_mem hb hy), pair a ha b hb]
  have left (x) (hx : x ∈ U) (g) (hg : g ∈ J) : q (x*g) = w x*q g := by
    obtain ⟨a,ha,b,hb,rfl⟩ := fac g hg
    rw [← mul_assoc, pair _ (U.mul_mem hx ha) b hb, wu x hx a ha, pair a ha b hb]
  have valV (v) (hv : v ∈ V) : q v = w v := by
    obtain ⟨a,ha,b,hb,rfl⟩ := sub v hv
    rw [pair a ha.2 b hb.2, wv a ha.1 b hb.1, wh b hb.2, mul_one]
  have rv (g) (hg : g ∈ J) (v) (hv : v ∈ V) : q (g*v) = q g*w v := by
    obtain ⟨a,ha,b,hb,rfl⟩ := fac g hg
    obtain ⟨hm,hw⟩ := conj b (hj hb) v hv
    rw [pair a ha b hb, mul_assoc, left a ha _ (J.mul_mem (hj hb) (vj hv))]
    have eq := right _ (vj hm) b hb
    rw [inv_mul_cancel_right, valV _ hm, hw] at eq
    rw [eq]
  have mult (g) (hg : g ∈ J) (t) (ht : t ∈ J) : q (g*t) = q g*q t := by
    obtain ⟨a,ha,b,hb,rfl⟩ := fac g hg
    obtain ⟨x,hx,y,hy,rfl⟩ := fac t ht
    obtain ⟨hm,hw⟩ := comm x hx b hb
    have hbx := J.mul_mem (hj hb) (uj hx)
    have hq := rv _ hbx _ (conj _ (J.inv_mem hbx) _ hm).1
    rw [(conj _ (J.inv_mem hbx) _ hm).2, hw, mul_one,
      show b*x*((b*x)⁻¹*(x*b*x⁻¹*b⁻¹)*((b*x)⁻¹)⁻¹) = x*b by group, pair x hx b hb] at hq
    rw [← mul_assoc, right _ (J.mul_mem (J.mul_mem (uj ha) (hj hb)) (uj hx)) y hy,
      mul_assoc, left a ha _ hbx, ← hq, pair a ha b hb, pair x hx y hy]
  have h1 : q 1 = 1 := by simpa [one] using pair 1 U.one_mem 1 H.one_mem
  refine ⟨⟨⟨fun x => q x.val,h1⟩,fun x y => mult _ x.property _ y.property⟩,?_,?_,?_⟩
  · intro x hx
    simpa using pair _ hx 1 H.one_mem
  · intro x hx
    simpa [one] using pair 1 U.one_mem _ hx
  · exact fun x hx => valV _ hx
end

theorem plus {X : Type} [NormedAddCommGroup X] [IsUltrametricDist X]
    {x y : X} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x+y‖ ≤ r :=
  (norm_add_le_max x y).trans (max_le hx hy)

theorem build {X G : Type} [AddCommGroup X] [Group G] (γ : X → G)
    (i : X → X) (m : X → X → X) (S : Set X) (h0 : γ 0 = 1) (zero : 0 ∈ S)
    (inv : ∀ x ∈ S, γ (i x) = (γ x)⁻¹ ∧ i x + x ∈ S)
    (mul : ∀ x ∈ S, ∀ y ∈ S, γ (m x y) = γ x * γ y ∧ m x y - x - y ∈ S)
    (add : ∀ x ∈ S, ∀ y ∈ S, x+y ∈ S) (neg : ∀ x ∈ S, -x ∈ S) :
    ∃ K : Subgroup G, (K:Set G) = γ '' S := by
  refine ⟨{ carrier := γ '' S
            one_mem' := ⟨0,zero,h0⟩
            inv_mem' := ?_
            mul_mem' := ?_ },rfl⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨m x y,by simpa using add _ (add _ (mul x hx y hy).2 y hy) x hx,(mul x hx y hy).1⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨i x,by simpa using add _ (inv x hx).2 _ (neg x hx),(inv x hx).1⟩

theorem ultra (X Y : Type) [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [IsUltrametricDist X] [IsUltrametricDist Y] : IsUltrametricDist (X × Y) := by
  constructor
  intro x y z
  simp only [Prod.dist_eq]
  exact max_le ((IsUltrametricDist.dist_triangle_max x.1 y.1 z.1).trans
    (max_le_max (le_max_left _ _) (le_max_left _ _)))
    ((IsUltrametricDist.dist_triangle_max x.2 y.2 z.2).trans (max_le_max (le_max_right _ _) (le_max_right _ _)))

theorem bij {G : Type} [Group G] {U H J : Subgroup G}
    (d : U ⊓ H = ⊥) (uj : U ≤ J) (hj : H ≤ J) (h : Fact U H J) :
    Set.BijOn (fun p : G × G => p.1*p.2) ((U:Set G) ×ˢ (H:Set G)) J := by
  refine ⟨fun p hp => J.mul_mem (uj hp.1) (hj hp.2), inj d, ?_⟩
  intro g hg
  obtain ⟨x,hx,y,hy,e⟩ := h g hg
  exact ⟨(x,y),⟨hx,hy⟩,e⟩
end EH
open EH
set_option maxHeartbeats 100000000 in
theorem Conjectures.EdgePublic.HcSmallChartWhittakerGluing : (by
  classical
  exact ((∀ (F X G:Type) [NontriviallyNormedField F] [CompleteSpace F]
  [NormedAddCommGroup X] [NormedSpace F X] [FiniteDimensional F X]
  [Group G] (H:Subgroup G) (γ:X → G) (α:X → H) (f:X → X),
  f 0=0 → HasStrictFDerivAt f (ContinuousLinearMap.id F X) 0 →
  (∀ᶠ x in nhds (0:X),γ (f x)=(α x).val) →
  ∀ᶠ x in nhds (0:X),γ x∈H) ∧
 ∀ (F G:Type) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
  [Group G] (r z:ℕ) (π:F) (c t:ℕ) (D:ℝ) (N P:Subgroup G) (ψ:F → ℂˣ),
 let X:=Fin r → F
 let Y:=X × (Fin z → F)
 let E:=X × Y
 let ρ:=‖π‖
 let ball:=fun j:ℕ => {x:E | ‖x‖≤ρ^j}
 ∀ (γ:E → G) (m:E → E → E) (i:E → E) (k:E → E → E)
  (l:E →ₗ[F] F) (ω:E →ₗ[F] E →ₗ[F] F),
 let a:=fun x:E => (x.1,(0:Y))
 let b:=fun x:E => ((0:X),x.2)
 let u:=fun x:E => m (a x) (b x)
 let v:=fun x:E => m (b x) (a x)
 0<ρ → ρ<1 → 1≤D → D*ρ^(2*c)≤1 →
 γ 0=1 → Set.InjOn γ (ball t) →
 (∀ᶠ x in nhds (0:E),(γ x∈N ↔ x.2=0) ∧ (γ x∈P ↔ x.1=0)) →
 (∀ x∈ball t,γ (i x)=(γ x)⁻¹ ∧ ‖i x+x‖≤D*‖x‖^2) →
 (∀ x∈ball t,∀ y∈ball t,
  γ (m x y)=γ x*γ y ∧ ‖m x y-x-y‖≤D*‖x‖*‖y‖ ∧
  ‖l (m x y-x-y)‖≤D*‖x‖*‖y‖ ∧
  γ (k x y)=γ x*γ y*(γ x)⁻¹*(γ y)⁻¹ ∧
  ‖k x y‖≤D*‖x‖*‖y‖ ∧
  ‖l (k x y)-ω x y‖≤D*(max ‖x‖ ‖y‖)^3) →
 HasStrictFDerivAt (fun p:E×E => m p.1 p.2)
  (ContinuousLinearMap.fst F E E + ContinuousLinearMap.snd F E E) 0 →
 (∀ x,l (b x)=0) →
 (∀ x∈ball t,∀ y∈ball t,l (m (a x) (a y))=l (a x)+l (a y)) →
 (∀ x y,‖ω x y‖≤‖x‖*‖y‖) →
 (∀ x y,ψ (x+y)=ψ x*ψ y) → (∀ x,‖x‖≤1 → ψ x=1) →
 ∀ᶠ s:ℕ in Filter.atTop,
 let A:=ball s ∩ {x:E | x.2=0}
 let T:=ball s ∩ {x:E | ‖x.2.2‖≤ρ^(s+c)}
 let B:=T ∩ {x:E | x.1=0}
 let C:=ball (s+c)
 let f:=fun x:E => ψ ((π^(2*s))⁻¹*l x)
 let prod:=fun R S U:Set G => Set.BijOn (fun p:G×G => p.1*p.2) (R ×ˢ S) U
 ∃ K V U H J:Subgroup G,
 (K:Set G)=γ '' ball (s-c) ∧ (V:Set G)=γ '' C ∧
 (U:Set G)=γ '' A ∧ (H:Set G)=γ '' B ∧ (J:Set G)=γ '' T ∧
 V≤J ∧ J≤K ∧ U=J⊓N ∧ H=J⊓P ∧ U⊓H=⊥ ∧
 (∀ g∈K,∀ h∈V,g*h*g⁻¹∈V) ∧
 (∀ x∈ball (s-c),∀ y∈ball (s-c),m x y-x-y∈C ∧
   (γ x*(γ y)⁻¹∈V ↔ x-y∈C)) ∧
 Set.BijOn u C C ∧ Set.BijOn v C C ∧
 prod (V⊓U:Subgroup G) (V⊓H:Subgroup G) V ∧
 prod (V⊓H:Subgroup G) (V⊓U:Subgroup G) V ∧
 prod H U J ∧ prod U H J ∧
 (∀ g∈U,∀ h∈H,g*h∈V ↔ g∈V ∧ h∈V) ∧
 (∀ x∈A,∀ y∈B,k x y∈C ∧ ‖l (k x y)‖≤ρ^(2*s) ∧ f (k x y)=1) ∧
 (∀ x∈T,∀ y∈C,k x y∈C ∧ f (k x y)=1) ∧
 ∃! χ:J →* ℂˣ,
   (∀ x∈A,∀ h:γ x∈J,χ ⟨γ x,h⟩=f x) ∧
   (∀ x∈B,∀ h:γ x∈J,χ ⟨γ x,h⟩=1) ∧
   (∀ x∈C,∀ h:γ x∈J,χ ⟨γ x,h⟩=f x))) := by
  classical
  constructor
  · intro F X G _ _ _ _ _ _ H γ α f
    exact localImage (F := F) H γ α f
  intro F G _ _ _ _ r z π c t D N P ψ X Y E ρ ball γ m i k l ω a b u v hp hr hd hc h0 hi hn hin hm hder hl ha hw hψ hunit
  let : IsUltrametricDist Y := ultra X (Fin z → F)
  let : IsUltrametricDist E := ultra X Y
  have dp : 0 < D := by linarith
  have mono {n j : ℕ} (h : n ≤ j) : ball j ⊆ ball n :=
    fun _ hx => le_trans hx (pow_le_pow_of_le_one hp.le hr.le h)
  have zero (n) : (0:E) ∈ ball n := by simp [ball,hp.le, pow_nonneg]
  have ab (x : E) : a x + b x = x := by simp [a,b]
  have na (x : E) : ‖a x‖ ≤ ‖x‖ := by
    rw [Prod.norm_def, Prod.norm_def x]
    exact max_le (le_max_left _ _) ((norm_zero).le.trans ((norm_nonneg _).trans (le_max_right _ _)))
  have nb (x : E) : ‖b x‖ ≤ ‖x‖ := by
    rw [Prod.norm_def, Prod.norm_def x]
    exact max_le ((norm_zero).le.trans ((norm_nonneg _).trans (le_max_left _ _))) (le_max_right _ _)
  let L : E →L[F] E := (ContinuousLinearMap.fst F X Y).prod (0 : E →L[F] Y)
  let R : E →L[F] E := (0 : E →L[F] X).prod (ContinuousLinearMap.snd F X Y)
  let S := ContinuousLinearMap.fst F E E + ContinuousLinearMap.snd F E E
  have du : HasStrictFDerivAt u (ContinuousLinearMap.id F E) 0 := by
    have e : S.comp (L.prod R) = ContinuousLinearMap.id F E :=
      ContinuousLinearMap.ext ab
    rw [← e]
    exact hder.comp (f := ⇑(L.prod R)) (0:E) (L.prod R).hasStrictFDerivAt
  have dv : HasStrictFDerivAt v (ContinuousLinearMap.id F E) 0 := by
    have e : S.comp (R.prod L) = ContinuousLinearMap.id F E :=
      ContinuousLinearMap.ext fun x => (add_comm (b x) (a x)).trans (ab x)
    rw [← e]
    exact hder.comp (f := ⇑(R.prod L)) (0:E) (R.prod L).hasStrictFDerivAt
  have err (x y : E) (hx : x ∈ ball t) (hy : y ∈ ball t) :
      ‖m x y - (x+y)‖ ≤ D*‖x‖*‖y‖ := by
    rw [← sub_sub]
    exact (hm x hx y hy).2.1
  have mz : m 0 0 = 0 := by simpa using err 0 0 (zero t) (zero t)
  have ev : ∀ᶠ x in nhds (0:E), ‖u x-x‖ ≤ ‖x‖/2 ∧ ‖v x-x‖ ≤ ‖x‖/2 := by
    have ct : ContinuousAt (fun x : E => D*‖x‖) 0 := by fun_prop
    filter_upwards [ct.eventually (gt_mem_nhds (show D*‖(0:E)‖ < 1/2 by simp)),
      Metric.ball_mem_nhds (0:E) (pow_pos hp t)] with x hx ht
    have xt : x ∈ ball t := by simpa [ball,Metric.mem_ball] using (Metric.mem_ball.mp ht).le
    have bound (p q : E) (h : ‖p‖ ≤ ‖x‖) (j : ‖q‖ ≤ ‖x‖) (e : p+q=x) :
        ‖m p q-x‖ ≤ ‖x‖/2 := by
      have h1 := err p q (h.trans xt) (j.trans xt)
      rw [e] at h1
      calc
        _ ≤ D*‖x‖*‖x‖ := h1.trans (by gcongr)
        _ ≤ (1/2)*‖x‖ := mul_le_mul_of_nonneg_right (le_of_lt hx) (norm_nonneg _)
        _ = _ := by ring
    exact ⟨bound _ _ (na x) (nb x) (ab x),bound _ _ (nb x) (na x) ((add_comm _ _).trans (ab x))⟩
  have su := onto hp hr u mz du (ev.mono fun _ h => h.1)
  have sv := onto hp hr v mz dv (ev.mono fun _ h => h.2)
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hr).const_mul D
  rw [mul_zero] at lim
  obtain ⟨n,hnn⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨j,hj⟩ := eventually_atTop.1 (small hp hr hn)
  obtain ⟨q,hq⟩ := eventually_atTop.1 (su.and sv)
  filter_upwards [eventually_ge_atTop (n+3*c+t+j+q)] with s hs
  intro A T B C f prod
  let W := ball (s-c)
  have wt : W ⊆ ball t := mono (by omega)
  have sw : ball s ⊆ W := mono (Nat.sub_le _ _)
  have cs : C ⊆ ball s := mono (by omega)
  have tw : T ⊆ W := fun _ h => sw h.1
  have ct : C ⊆ T := fun x h => ⟨cs h, (norm_snd_le x.2).trans ((norm_snd_le x).trans h)⟩
  have bound (x) (hx : x ∈ W) (y) (hy : y ∈ W) : D*‖x‖*‖y‖ ≤ ρ^(s+c) := by
    change ‖x‖ ≤ ρ^(s-c) at hx
    change ‖y‖ ≤ ρ^(s-c) at hy
    calc
      _ ≤ D*ρ^(s-c)*ρ^(s-c) := by gcongr
      _ = D*ρ^(s-3*c)*ρ^(s+c) := by
        rw [mul_assoc,mul_assoc,← pow_add,← pow_add,show s-c+(s-c)=s-3*c+(s+c) by omega]
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (le_of_lt (hnn _ (by omega)))
  have er (x) (hx : x ∈ W) (y) (hy : y ∈ W) : m x y-x-y ∈ C :=
    (hm _ (wt hx) _ (wt hy)).2.1.trans (bound _ hx _ hy)
  have iv (x) (hx : x ∈ W) : i x+x ∈ C :=
    (hin _ (wt hx)).2.trans (by rw [sq,← mul_assoc]; exact bound _ hx _ hx)
  have add (p : ℕ) (x) (hx : x ∈ ball p) (y) (hy : y ∈ ball p) : x+y ∈ ball p := plus hx hy
  have neg (p : ℕ) (x) (hx : x ∈ ball p) : -x ∈ ball p := by simpa [ball] using hx
  have make (Z : Set E) (cz : C ⊆ Z) (zw : Z ⊆ W)
      (ad : ∀ x ∈ Z, ∀ y ∈ Z, x+y ∈ Z) (ng : ∀ x ∈ Z, -x ∈ Z) :=
    build γ i m Z h0 (cz (zero _))
      (fun x hx => ⟨(hin _ (wt (zw hx))).1,cz (iv _ (zw hx))⟩)
      (fun x hx y hy => ⟨(hm _ (wt (zw hx)) _ (wt (zw hy))).1,cz (er _ (zw hx) _ (zw hy))⟩) ad ng
  obtain ⟨K,eK⟩ := make W (cs.trans sw) Set.Subset.rfl (add _) (neg _)
  obtain ⟨V,eV⟩ := make C Set.Subset.rfl (cs.trans sw) (add _) (neg _)
  have atT (x) (hx : x ∈ T) (y) (hy : y ∈ T) : x+y ∈ T := ⟨add _ _ hx.1 _ hy.1,plus hx.2 hy.2⟩
  have nt (x) (hx : x ∈ T) : -x ∈ T := ⟨neg _ _ hx.1,by change ‖-x.2.2‖ ≤ ρ^(s+c); simpa using (show ‖x.2.2‖ ≤ ρ^(s+c) from hx.2)⟩
  obtain ⟨J,eJ⟩ := make T ct tw atT nt
  let U := J ⊓ N
  let H := J ⊓ P
  have vj : V ≤ J := by
    change (V:Set G) ⊆ (J:Set G)
    rw [eV,eJ]
    exact Set.image_mono ct
  have jk : J ≤ K := by
    change (J:Set G) ⊆ (K:Set G)
    rw [eJ,eK]
    exact Set.image_mono tw
  have uj : U ≤ J := inf_le_left
  have hj' : H ≤ J := inf_le_left
  have coord (x) (hx : x ∈ ball s) := hj s (by omega) x hx
  have AT : A ⊆ T := by
    rintro x ⟨hx,h⟩
    change x.2 = 0 at h
    exact ⟨hx,by change ‖x.2.2‖ ≤ ρ^(s+c); rw [h]; simpa using (pow_pos hp (s+c)).le⟩
  have eU : (U:Set G) = γ '' A := by
    ext g
    change (g ∈ (J:Set G) ∧ g ∈ N) ↔ _
    rw [eJ]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hg⟩
      exact ⟨x,⟨hx.1,(coord x hx.1).1.mp hg⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,AT hx,rfl⟩,(coord x hx.1).1.mpr hx.2⟩
  have eH : (H:Set G) = γ '' B := by
    ext g
    change (g ∈ (J:Set G) ∧ g ∈ P) ↔ _
    rw [eJ]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hg⟩
      exact ⟨x,⟨hx,(coord x hx.1).2.mp hg⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx.1,rfl⟩,(coord x hx.1.1).2.mpr hx.2⟩
  have dis : U ⊓ H = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    obtain ⟨x,hx,rfl⟩ := (show g ∈ γ '' T by rw [← eJ]; exact uj hg.1)
    have e : x = 0 := Prod.ext ((coord x hx.1).2.mp hg.2.2) ((coord x hx.1).1.mp hg.1.2)
    exact Subgroup.mem_bot.mpr (by rw [e,h0])
  have gv (x) (hx : x ∈ W) : γ x ∈ V ↔ x ∈ C := by
    change γ x ∈ (V:Set G) ↔ _
    rw [eV]
    constructor
    · rintro ⟨y,hy,e⟩
      exact hi (wt (sw (cs hy))) (wt hx) e ▸ hy
    · exact fun h => ⟨_,h,rfl⟩
  have cm (x) (hx : x ∈ W) (y) (hy : y ∈ W) : k x y ∈ C :=
    (hm _ (wt hx) _ (wt hy)).2.2.2.2.1.trans (bound _ hx _ hy)
  have cg (x) (hx : x ∈ W) (y) (hy : y ∈ W) := (hm _ (wt hx) _ (wt hy)).2.2.2.1
  have mv (x) (hx : x ∈ W) (y) (hy : y ∈ W) : γ (m x y) = γ x*γ y :=
    (hm _ (wt hx) _ (wt hy)).1
  have cl (x) (hx : x ∈ W) (y) (hy : y ∈ W) : m x y ∈ W := by
    simpa using add (s-c) _ (add _ _ (sw (cs (er x hx y hy))) y hy) x hx
  have normal (g) (hg : g ∈ K) (h) (hh : h ∈ V) : g*h*g⁻¹ ∈ V := by
    obtain ⟨x,hx,rfl⟩ := (show g ∈ γ '' W by rw [← eK]; exact hg)
    obtain ⟨y,hy,rfl⟩ := (show h ∈ γ '' C by rw [← eV]; exact hh)
    have hc' := cm x hx y (sw (cs hy))
    have hv := (gv _ (sw (cs hc'))).2 hc'
    rw [cg _ hx _ (sw (cs hy))] at hv
    simpa using V.mul_mem hv hh
  have diff (x) (hx : x ∈ W) (y) (hy : y ∈ W) : γ x*(γ y)⁻¹ ∈ V ↔ x-y ∈ C := by
    have iy : i y ∈ W := by simpa using add (s-c) _ (sw (cs (iv _ hy))) _ (neg _ y hy)
    rw [← (hin _ (wt hy)).1, ← mv x hx _ iy, gv _ (cl _ hx _ iy)]
    have e : m x (i y) - (x-y) ∈ C := by
      convert add (s+c) _ (er _ hx _ iy) _ (iv _ hy) using 1
      abel
    constructor
    · intro h
      rw [show x-y = -(m x (i y) - (x-y)) + m x (i y) by abel]; exact add (s+c) _ (neg _ _ e) _ h
    · intro h
      simpa using add (s+c) _ e _ h
  have aw (x) (hx : x ∈ W) : a x ∈ W := (na x).trans hx
  have bw (x) (hx : x ∈ W) : b x ∈ W := (nb x).trans hx
  have gu (x) (hx : x ∈ W) : γ (u x) = γ (a x)*γ (b x) := mv _ (aw _ hx) _ (bw _ hx)
  have gv' (x) (hx : x ∈ W) : γ (v x) = γ (b x)*γ (a x) := mv _ (bw _ hx) _ (aw _ hx)
  have pre (x) (hx : x ∈ ball s) (h : u x ∈ T ∨ v x ∈ T) : x ∈ T := by
    have e : u x-x ∈ C ∧ v x-x ∈ C := by
      have eu := er _ (aw _ (sw hx)) _ (bw _ (sw hx))
      have ev' := er _ (bw _ (sw hx)) _ (aw _ (sw hx))
      rw [sub_sub,ab] at eu
      rw [sub_sub,add_comm,ab] at ev'
      exact ⟨eu,ev'⟩
    have back (y) (hy : y ∈ T) (he : y-x ∈ C) : x ∈ T := by
      rw [show x = y + -(y-x) by abel]
      exact atT _ hy _ (nt _ (ct he))
    exact h.elim (fun h => back _ h e.1) (fun h => back _ h e.2)
  have AU (x) (hx : x ∈ T) : γ (a x) ∈ U := by
    change γ (a x) ∈ (U:Set G)
    rw [eU]
    exact ⟨_,⟨(na x).trans hx.1,rfl⟩,rfl⟩
  have BH (x) (hx : x ∈ T) : γ (b x) ∈ H := by
    change γ (b x) ∈ (H:Set G)
    rw [eH]
    exact ⟨_,⟨⟨(nb x).trans hx.1,hx.2⟩,rfl⟩,rfl⟩
  have uh : Fact U H J := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := (show g ∈ γ '' T by rw [← eJ]; exact hg)
    obtain ⟨y,hy,rfl⟩ := (hq s (by omega)).1 x hx.1
    have ht := pre y hy (.inl hx)
    exact ⟨_,AU _ ht,_,BH _ ht,(gu _ (sw hy)).symm⟩
  have hu : Fact H U J := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := (show g ∈ γ '' T by rw [← eJ]; exact hg)
    obtain ⟨y,hy,rfl⟩ := (hq s (by omega)).2 x hx.1
    have ht := pre y hy (.inr hx)
    exact ⟨_,BH _ ht,_,AU _ ht,(gv' _ (sw hy)).symm⟩
  have av (x) (hx : x ∈ C) : γ (a x) ∈ V ⊓ U :=
    ⟨(gv _ (aw _ (sw (cs hx)))).2 ((na _).trans hx),AU _ (ct hx)⟩
  have bv (x) (hx : x ∈ C) : γ (b x) ∈ V ⊓ H :=
    ⟨(gv _ (bw _ (sw (cs hx)))).2 ((nb _).trans hx),BH _ (ct hx)⟩
  have vu : Fact (V ⊓ U) (V ⊓ H) V := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := (show g ∈ γ '' C by rw [← eV]; exact hg)
    obtain ⟨y,hy,rfl⟩ := (hq (s+c) (by omega)).1 x hx
    exact ⟨_,av _ hy,_,bv _ hy,(gu _ (sw (cs hy))).symm⟩
  have vh : Fact (V ⊓ H) (V ⊓ U) V := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := (show g ∈ γ '' C by rw [← eV]; exact hg)
    obtain ⟨y,hy,rfl⟩ := (hq (s+c) (by omega)).2 x hx
    exact ⟨_,bv _ hy,_,av _ hy,(gv' _ (sw (cs hy))).symm⟩
  have di : (V ⊓ U) ⊓ (V ⊓ H) = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf inf_le_right inf_le_right).trans dis.le)
  have rev : H ⊓ U = ⊥ := (inf_comm _ _).trans dis
  have back (x y : E) (hx : x ∈ C) (hy : y ∈ C)
      (ea : γ (a x) = γ (a y)) (eb : γ (b x) = γ (b y)) : x = y := by
    have e1 := hi (wt (aw _ (sw (cs hx)))) (wt (aw _ (sw (cs hy)))) ea
    have e2 := hi (wt (bw _ (sw (cs hx)))) (wt (bw _ (sw (cs hy)))) eb
    exact (ab x).symm.trans ((congrArg₂ (· + ·) e1 e2).trans (ab y))
  have bu : Set.BijOn u C C := by
    refine ⟨?_,?_,(hq (s+c) (by omega)).1⟩
    · intro x hx
      change m (a x) (b x) ∈ C
      apply (gv _ (cl _ (aw _ (sw (cs hx))) _ (bw _ (sw (cs hx))))).mp
      rw [mv _ (aw _ (sw (cs hx))) _ (bw _ (sw (cs hx)))]
      exact V.mul_mem (av _ hx).1 (bv _ hx).1
    · intro x hx y hy e
      have h := congrArg γ e
      rw [gu _ (sw (cs hx)),gu _ (sw (cs hy))] at h
      have eq := inj dis (x₁ := (γ (a x),γ (b x))) (x₂ := (γ (a y),γ (b y)))
        ⟨(av _ hx).2,(bv _ hx).2⟩ ⟨(av _ hy).2,(bv _ hy).2⟩ h
      exact back _ _ hx hy (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have bvv : Set.BijOn v C C := by
    refine ⟨?_,?_,(hq (s+c) (by omega)).2⟩
    · intro x hx
      change m (b x) (a x) ∈ C
      apply (gv _ (cl _ (bw _ (sw (cs hx))) _ (aw _ (sw (cs hx))))).mp
      rw [mv _ (bw _ (sw (cs hx))) _ (aw _ (sw (cs hx)))]
      exact V.mul_mem (bv _ hx).1 (av _ hx).1
    · intro x hx y hy e
      have h := congrArg γ e
      rw [gv' _ (sw (cs hx)),gv' _ (sw (cs hy))] at h
      have eq := inj rev (x₁ := (γ (b x),γ (a x))) (x₂ := (γ (b y),γ (a y)))
        ⟨(bv _ hx).2,(av _ hx).2⟩ ⟨(bv _ hy).2,(av _ hy).2⟩ h
      exact back _ _ hx hy (congrArg Prod.snd eq) (congrArg Prod.fst eq)
  have split (g) (hg : g ∈ U) (h) (hh : h ∈ H) : g*h ∈ V ↔ g ∈ V ∧ h ∈ V := by
    refine ⟨fun e => ?_,fun e => V.mul_mem e.1 e.2⟩
    obtain ⟨x,hx,y,hy,eq⟩ := vu _ e
    have he := inj dis (x₁ := (x,y)) (x₂ := (g,h)) ⟨hx.2,hy.2⟩ ⟨hg,hh⟩ eq
    cases he
    exact ⟨hx.1,hy.1⟩
  let φ := fun d : F => ψ ((π^(2*s))⁻¹*d)
  have trivialφ (d : F) (h : ‖d‖ ≤ ρ^(2*s)) : φ d = 1 := by
    apply hunit
    rw [norm_mul,norm_inv,norm_pow]
    exact (inv_mul_le_iff₀ (pow_pos hp (2*s))).mpr (by simpa using h)
  have addφ (x y : F) : φ (x+y) = φ x * φ y := by simp only [φ,mul_add,hψ]
  have zeroφ : φ 0 = 1 := trivialφ _ (by rw [norm_zero]; positivity)
  have cubic (x) (hx : x ∈ ball s) (y) (hy : y ∈ ball s) :
      ‖l (k x y)‖ ≤ ρ^(2*s) := by
    have h1 := (hm _ (wt (sw hx)) _ (wt (sw hy))).2.2.2.2.2
    have h2 : max ‖x‖ ‖y‖ ≤ ρ^s := max_le hx hy
    have h3 : ‖l (k x y)-ω x y‖ ≤ ρ^(2*s) := by
      calc
        _ ≤ D*(ρ^s)^3 := h1.trans (by gcongr)
        _ = D*ρ^s*ρ^(2*s) := by rw [mul_assoc,← pow_add,← pow_mul,show s*3=s+2*s by omega]
        _ ≤ _ := mul_le_of_le_one_left (by positivity) (le_of_lt (hnn s (by omega)))
    have h4 : ‖ω x y‖ ≤ ρ^(2*s) := by
      rw [two_mul,pow_add]
      exact (hw x y).trans (mul_le_mul hx hy (norm_nonneg _) (pow_pos hp _).le)
    simpa using plus h3 h4
  have ck (x) (hx : x ∈ ball s) (y) (hy : y ∈ ball s) : f (k x y) = 1 :=
    trivialφ _ (cubic _ hx _ hy)
  refine ⟨K,V,U,H,J,eK,eV,eU,eH,eJ,vj,jk,rfl,rfl,dis,normal,
    fun x hx y hy => ⟨er _ hx _ hy,diff _ hx _ hy⟩,bu,bvv,
    bij di inf_le_left inf_le_left vu,bij ((inf_comm _ _).trans di) inf_le_left inf_le_left vh,
    bij rev hj' uj hu,bij dis uj hj' uh,split,
    fun x hx y hy => ⟨cm _ (sw hx.1) _ (sw hy.1.1),cubic _ hx.1 _ hy.1.1,ck _ hx.1 _ hy.1.1⟩,
    fun x hx y hy => ⟨cm _ (tw hx) _ (sw (cs hy)),ck _ hx.1 _ (cs hy)⟩,?_⟩
  let w := fun g => f (Function.invFunOn γ (ball t) g)
  have val (x) (hx : x ∈ W) : w (γ x) = φ (l x) := by
    dsimp only [w]
    rw [hi.leftInvOn_invFunOn (wt hx)]
  have one : w 1 = 1 := by rw [← h0,val _ (zero _),map_zero,zeroφ]
  have wu (g) (hg : g ∈ U) (h) (hh : h ∈ U) : w (g*h) = w g*w h := by
    obtain ⟨x,hx,rfl⟩ := (show g ∈ γ '' A by rw [← eU]; exact hg)
    obtain ⟨y,hy,rfl⟩ := (show h ∈ γ '' A by rw [← eU]; exact hh)
    have hx' := sw hx.1
    have hy' := sw hy.1
    have e := ha x (wt hx') y (wt hy')
    rw [show a x = x from Prod.ext rfl (Eq.symm hx.2),show a y = y from Prod.ext rfl (Eq.symm hy.2)] at e
    rw [← mv _ hx' _ hy',val _ (cl _ hx' _ hy'),val _ hx',val _ hy',e,addφ]
  have wh (h) (hh : h ∈ H) : w h = 1 := by
    obtain ⟨x,hx,rfl⟩ := (show h ∈ γ '' B by rw [← eH]; exact hh)
    have e := hl x
    rw [show b x = x from Prod.ext (Eq.symm hx.2) rfl] at e
    rw [val _ (tw hx.1),e,zeroφ]
  have wv (g) (hg : g ∈ V) (h) (hh : h ∈ V) : w (g*h) = w g*w h := by
    obtain ⟨x,hx,rfl⟩ := (show g ∈ γ '' C by rw [← eV]; exact hg)
    obtain ⟨y,hy,rfl⟩ := (show h ∈ γ '' C by rw [← eV]; exact hh)
    have hx' := sw (cs hx)
    have hy' := sw (cs hy)
    rw [← mv _ hx' _ hy',val _ (cl _ hx' _ hy'),val _ hx',val _ hy']
    have he : ‖l (m x y-x-y)‖ ≤ ρ^(2*s) := by
      change ‖x‖ ≤ ρ^(s+c) at hx
      change ‖y‖ ≤ ρ^(s+c) at hy
      calc
        _ ≤ D*ρ^(s+c)*ρ^(s+c) := (hm _ (wt hx') _ (wt hy')).2.2.1.trans (by gcongr)
        _ = D*ρ^(2*c)*ρ^(2*s) := by
          rw [mul_assoc,mul_assoc,← pow_add,← pow_add,show s+c+(s+c)=2*c+2*s by omega]
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hc
    calc
      _ = φ (l (m x y-x-y)+(l x+l y)) := by rw [map_sub,map_sub]; congr 1; abel
      _ = _ := by rw [addφ,trivialφ _ he,one_mul,addφ]
  have comm (g) (hg : g ∈ J) (h) (hh : h ∈ J) :
      g*h*g⁻¹*h⁻¹ ∈ V ∧ w (g*h*g⁻¹*h⁻¹) = 1 := by
    obtain ⟨x,hx,rfl⟩ := (show g ∈ γ '' T by rw [← eJ]; exact hg)
    obtain ⟨y,hy,rfl⟩ := (show h ∈ γ '' T by rw [← eJ]; exact hh)
    have he := cm _ (tw hx) _ (tw hy)
    rw [← cg _ (tw hx) _ (tw hy),val _ (sw (cs he))]
    exact ⟨(gv _ (sw (cs he))).2 he,ck _ hx.1 _ hy.1⟩
  have conj (g) (hg : g ∈ J) (h) (hh : h ∈ V) :
      g*h*g⁻¹ ∈ V ∧ w (g*h*g⁻¹) = w h := by
    obtain ⟨hm',he⟩ := comm _ hg _ (vj hh)
    have e := wv _ hm' _ hh
    rw [he,one_mul,inv_mul_cancel_right] at e
    exact ⟨normal _ (jk hg) _ hh,e⟩
  obtain ⟨χ,cu,ch,cv⟩ := glue dis uj hj' vj uh vu w one wu wv wh
    (fun _ hx _ hy => comm _ (uj hx) _ (hj' hy)) conj
  refine ⟨χ,⟨?_,?_,?_⟩,?_⟩
  · intro x hx h
    exact (cu ⟨_,h⟩ (show γ x ∈ (U:Set G) by rw [eU]; exact ⟨_,hx,rfl⟩)).trans (val _ (sw hx.1))
  · intro x hx h
    exact ch ⟨_,h⟩ (show γ x ∈ (H:Set G) by rw [eH]; exact ⟨_,hx,rfl⟩)
  · intro x hx h
    exact (cv ⟨_,h⟩ ((gv _ (sw (cs hx))).2 hx)).trans (val _ (sw (cs hx)))
  · intro ξ hξ
    apply MonoidHom.ext
    rintro ⟨g,hg⟩
    obtain ⟨p,hp',q',hq',rfl⟩ := uh g hg
    obtain ⟨x,hx,rfl⟩ := (show p ∈ γ '' A by rw [← eU]; exact hp')
    obtain ⟨y,hy,rfl⟩ := (show q' ∈ γ '' B by rw [← eH]; exact hq')
    let X' : J := ⟨γ x,uj hp'⟩
    let Y' : J := ⟨γ y,hj' hq'⟩
    have ex : ξ X' = χ X' := (hξ.1 x hx _).trans ((cu X' hp').trans (val _ (sw hx.1))).symm
    have ey : ξ Y' = χ Y' := (hξ.2.1 y hy _).trans (ch Y' hq').symm
    change ξ (X'*Y') = χ (X'*Y')
    rw [map_mul,map_mul,ex,ey]
