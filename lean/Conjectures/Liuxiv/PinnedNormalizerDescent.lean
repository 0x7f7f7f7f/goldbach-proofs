import Mathlib

namespace U05Pin
noncomputable section
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℚ V]
abbrev Aut (V : Type) [AddCommGroup V] [Module ℚ V] := V ≃ₗ[ℚ] V
variable {R P S : Set V} {h : V →ₗ[ℚ] ℚ} {s : V → Aut V}

def signs (R P : Set V) (h : V →ₗ[ℚ] ℚ) :=
  ∀ x ∈ R, -x ∈ R ∧ h x ≠ 0 ∧ (x ∈ P ↔ 0 < h x)
def rules (R : Set V) (s : V → Aut V) :=
  ∀ x ∈ R, s x * s x = 1 ∧ s x x = -x ∧ s (-x) = s x ∧
    ∀ y ∈ R, s x y ∈ R ∧ s (s x y) = s x * s y * (s x)⁻¹
def good (P S : Set V) (s : V → Aut V) :=
  ∀ x ∈ S, ∀ y ∈ P, x ≠ y → s x y ∈ P
def pos (P : Set V) (w : Aut V) := ∀ x ∈ P, w x ∈ P
abbrev weyl (S : Set V) (s : V → Aut V) := Subgroup.closure (s '' S)

lemma signs.neg (e : signs R P h) {x : V} (hx : x ∈ R) : -x ∈ P ↔ x ∉ P := by
  rw [(e _ (e x hx).1).2.2,map_neg,(e x hx).2.2]
  have a := (e x hx).2.1
  exact ⟨fun b => not_lt_of_gt (neg_pos.mp b),fun b => neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt b) a)⟩

lemma rootsExt (hr : Submodule.span ℚ R = ⊤) (u v : Aut V) (a : ∀ x ∈ R, u x = v x) :
    u = v := by
  have he : u.toLinearMap = v.toLinearMap := LinearMap.ext_on hr fun x hx => a x hx
  exact LinearEquiv.ext fun x => congrArg (fun f : V →ₗ[ℚ] V => f x) he

def word (s : V → Aut V) (l : List S) : Aut V :=
  l.foldr (fun x w => w * s x.val) 1

lemma words (hs : S ⊆ P) (hp : P ⊆ R) (a : rules R s) {w : Aut V} (hw : w ∈ weyl S s) :
    ∃ l : List S, word s l = w := by
  induction hw using Subgroup.closure_induction_right with
  | one => exact ⟨[],rfl⟩
  | mul_right u _ z hz ih =>
    obtain ⟨x,hx,rfl⟩ := hz
    obtain ⟨l,rfl⟩ := ih
    exact ⟨⟨x,hx⟩ :: l,rfl⟩
  | mul_inv_cancel u _ z hz ih =>
    obtain ⟨x,hx,rfl⟩ := hz
    obtain ⟨l,rfl⟩ := ih
    rw [inv_eq_of_mul_eq_one_right (a x (hp (hs hx))).1]
    exact ⟨⟨x,hx⟩ :: l,rfl⟩

lemma exchange (hs : S ⊆ P) (hp : P ⊆ R) (a : rules R s) (b : good P S s)
    (l : List S) (y : V) (hy : y ∈ P) (e : word s l y ∉ P) :
    ∃ r : List S, r.length < l.length ∧ word s r = word s l * s y := by
  induction l generalizing y with
  | nil => exact (e hy).elim
  | cons x l ih =>
    change word s l (s x.val y) ∉ P at e
    have ax := a x.val (hp (hs x.property))
    change ∃ r : List S, r.length < l.length + 1 ∧ word s r = word s l * s x.val * s y
    by_cases he : x.val = y
    · subst y
      exact ⟨l,Nat.lt_succ_self _,by rw [mul_assoc,ax.1,mul_one]⟩
    obtain ⟨r,hr,er⟩ := ih _ (b _ x.property _ hy he) e
    refine ⟨x :: r,Nat.succ_lt_succ hr,?_⟩
    change word s r * s x.val = _
    rw [er,(ax.2.2.2 _ (hp hy)).2,mul_assoc (word s l),inv_mul_cancel_right,mul_assoc]

lemma chamber (hs : S ⊆ P) (hp : P ⊆ R) (sg : signs R P h) (a : rules R s)
    (b : good P S s) {w : Aut V} (hw : w ∈ weyl S s) (fix : pos P w) : w = 1 := by
  classical
  obtain ⟨l,hl⟩ := words hs hp a hw
  have ex : ∃ n, ∃ r : List S, r.length = n ∧ word s r = w := ⟨_,l,rfl,hl⟩
  obtain ⟨r,len,eq⟩ := Nat.find_spec ex
  cases r with
  | nil => exact eq.symm
  | cons x r =>
    change word s r * s x.val = w at eq
    have q := fix x.val (hs x.property)
    rw [← eq,mul_apply_eq_comp,(a _ (hp (hs x.property))).2.1,map_neg] at q
    have e : word s r x.val ∉ P := fun z => (sg.neg (hp z)).mp q z
    obtain ⟨u,lt,hu⟩ := exchange hs hp a b r _ (hs x.property) e
    have le := Nat.find_min' ex (show ∃ j : List S, j.length = u.length ∧ word s j = w from
      ⟨u,rfl,hu.trans eq⟩)
    rw [List.length_cons] at len
    omega

lemma finiteW (fr : R.Finite) (hr : Submodule.span ℚ R = ⊤)
    {W : Subgroup (Aut V)} (act : ∀ w : W, ∀ x ∈ R, w.val x ∈ R) : Finite W := by
  let _ : Finite R := fr
  let f : W → (R → R) := fun w x => ⟨_,act w _ x.property⟩
  apply Finite.of_injective f
  intro u v e
  exact Subtype.ext (rootsExt hr _ _ fun x hx => congrArg Subtype.val (congrFun e ⟨x,hx⟩))

lemma toChamber (hs : S ⊆ P) (hp : P ⊆ R) (sg : signs R P h) (a : rules R s)
    (b : good P S s) (cone : ∀ l : V →ₗ[ℚ] ℚ, (∀ x ∈ S, 0 < l x) → ∀ x ∈ P, 0 < l x)
    (fin : Finite (weyl S s)) (v : Aut V)
    (maps : ∀ w : weyl S s, ∀ x ∈ R, (v * w.val) x ∈ R) :
    ∃ w : weyl S s, pos P (v * w.val) := by
  classical
  let F (w : weyl S s) := P ∩ ((v * w.val) '' P)
  obtain ⟨w,_,mx⟩ := Set.Finite.exists_maximalFor F Set.univ (Set.toFinite _) Set.univ_nonempty
  let A := v * w.val
  have hi (x : V) (hx : x ∈ S) : A x ∈ P := by
    by_contra e
    let u : weyl S s := ⟨s x,Subgroup.subset_closure (Set.mem_image_of_mem s hx)⟩
    have ax := a x (hp (hs hx))
    have eq : v * (w*u).val = A * s x := (mul_assoc v w.val (s x)).symm
    have le : F w ⊆ F (w*u) := by
      rintro _ ⟨hy,y,hp',rfl⟩
      have he : x ≠ y := by rintro rfl; exact e hy
      refine ⟨hy,s x y,b x hx y hp' he,?_⟩
      rw [eq,← mul_apply_eq_comp (A*s x) (s x),mul_assoc A,ax.1,mul_one]
    have m : -(A x) ∈ F (w*u) := by
      refine ⟨(sg.neg (maps w _ (hp (hs hx)))).mpr e,x,hs hx,?_⟩
      rw [eq,mul_apply_eq_comp,ax.2.1,map_neg]
    obtain ⟨y,hy,he⟩ := (mx (Set.mem_univ _) le m).2
    have ny : -x ∈ P := by
      have t : y = -x := A.injective (by rw [map_neg]; exact he)
      rwa [← t]
    exact (sg.neg (hp (hs hx))).mp ny (hs hx)
  refine ⟨w,?_⟩
  intro x hx
  exact (sg _ (maps w _ (hp hx))).2.2.mpr
    (cone (h.comp A.toLinearMap) (fun y hy =>
      (sg _ (maps w _ (hp (hs hy)))).2.2.mp (hi y hy)) x hx)

variable {T B : Subgroup G} {U : V → Subgroup G}
abbrev normT (T : Subgroup G) := Subgroup.normalizer (T : Set G)
abbrev inside (T : Subgroup G) := T.comap (normT T).subtype

def carry (B : Subgroup G) (g : G) := ∀ y ∈ B, g * y * g⁻¹ ∈ B
def transports (R : Set V) (U : V → Subgroup G) (a : normT T →* Aut V) :=
  ∀ g : normT T, ∀ x ∈ R, a g x ∈ R ∧
    ∀ y : G, y ∈ U x ↔ g.val * y * g.val⁻¹ ∈ U (a g x)

variable {a : normT T →* Aut V}
lemma carry.mem {g : G} (hg : g ∈ B) : carry B g :=
  fun _ h => B.mul_mem (B.mul_mem hg h) (B.inv_mem hg)
lemma carry.mul {g k : G} (p : carry B g) (q : carry B k) : carry B (g*k) := by
  intro y hy
  simpa only [mul_inv_rev,mul_assoc] using p _ (q _ hy)

lemma posCarry (hp : P ⊆ R) (tb : T ≤ B) (hu : ∀ x ∈ R, U x ≤ B ↔ x ∈ P)
    (eb : B = T ⊔ Subgroup.closure {g | ∃ x ∈ P, g ∈ U x})
    (tr : transports R U a) (g : normT T) (hg : pos P (a g)) : carry B g.val := by
  suffices h : B ≤ B.comap (MulAut.conj g.val).toMonoidHom from fun _ hy => h hy
  have w := congrArg (fun K : Subgroup G => K ≤ B.comap (MulAut.conj g.val).toMonoidHom) eb
  apply w.mpr
  apply sup_le
  · exact fun t ht => tb ((Subgroup.mem_normalizer_iff.mp g.property t).mp ht)
  rw [Subgroup.closure_le]
  rintro y ⟨x,hx,hy⟩
  have h := tr g x (hp hx)
  exact (hu _ h.1).mpr (hg x hx) ((h.2 y).mp hy)

lemma carryPos (hp : P ⊆ R) (hu : ∀ x ∈ R, U x ≤ B ↔ x ∈ P)
    (tr : transports R U a) (g : normT T) (hg : carry B g.val) : pos P (a g) := by
  intro x hx
  have t := tr g x (hp hx)
  apply (hu _ t.1).mp
  intro y hy
  let z := g.val⁻¹ * y * g.val
  have hz : g.val * z * g.val⁻¹ = y := by unfold z; group
  have m := (t.2 z).mpr (hz.symm ▸ hy)
  exact hz ▸ hg _ ((hu x (hp hx)).mpr hx m)

lemma meetT (tb : T ≤ B) (cent : ∀ g : G, (∀ t ∈ T, g * t = t * g) → g ∈ T)
    (p : B →* T) (ret : ∀ t : B, t.val ∈ T → (p t).val = t.val)
    (g : normT T) (bg : g.val ∈ B) : g ∈ inside T := by
  let b : B := ⟨g.val,bg⟩
  have z : (p b).val⁻¹ * g.val ∈ T := by
    apply cent
    intro t ht
    let u : B := ⟨t,tb ht⟩
    have et : (b*u*b⁻¹).val ∈ T := (Subgroup.mem_normalizer_iff.mp g.property _).mp ht
    have e := ret _ et
    rw [map_mul,map_mul,map_inv,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,
      ret u ht] at e
    change (p b).val * t * (p b).val⁻¹ = g.val * t * g.val⁻¹ at e
    calc
      _ = (p b).val⁻¹ * (g.val*t*g.val⁻¹) * g.val := by group
      _ = _ := by rw [← e]; group
  change g.val ∈ T
  simpa only [mul_inv_cancel_left] using T.mul_mem (p b).property z

lemma stabilizer (hp : P ⊆ R) (tb : T ≤ B) (hu : ∀ x ∈ R, U x ≤ B ↔ x ∈ P)
    (eb : B = T ⊔ Subgroup.closure {g | ∃ x ∈ P, g ∈ U x})
    (tr : transports R U a) (ker : ∀ g ∈ inside T, a g = 1)
    (mt : ∀ g : normT T, g.val ∈ B → g ∈ inside T)
    {W : Subgroup (Aut V)} (ch : ∀ w : W, pos P w.val → w.val = 1)
    (f : W → normT T) (f1 : f 1 = 1) (fa : ∀ w : W, a (f w) = w.val)
    (br : ∀ g : G, ∃ b c : B, ∃ w : W, g = b.val * (f w).val * c.val)
    (g : normT T) : pos P (a g) ↔ g ∈ inside T := by
  constructor
  · intro e
    obtain ⟨b,c,w,eq⟩ := br g.val
    have act := posCarry hp tb hu eb tr g e
    have t : (f w).val = b.val⁻¹ * g.val * c.val⁻¹ := by
      rw [eq]; group
    have m : carry B (f w).val := by
      rw [t]
      exact ((carry.mem (B.inv_mem b.property)).mul act).mul (carry.mem (B.inv_mem c.property))
    have pw := carryPos hp hu tr (f w) m
    rw [fa] at pw
    have hw : w = 1 := Subtype.ext (ch w pw)
    apply mt
    rw [eq,hw,f1,Subgroup.coe_one,mul_one]
    exact B.mul_mem b.property c.property
  intro hg
  rw [ker _ hg]
  exact fun _ hx => hx

lemma quotient {H K : Type} [Group H] [Group K] (a : H →* K)
    (D : Subgroup H) (W : Subgroup K) (ed : a.ker = D) (ew : a.range = W) [D.Normal] :
    ∃ e : (H ⧸ D) ≃* W, ∀ g : H, (e (QuotientGroup.mk g)).val = a g := by
  subst D W
  exact ⟨QuotientGroup.quotientKerEquivRange a,fun _ => rfl⟩

lemma descend {H K : Type} [Group H] [Group K] (a : H →* K)
    (D : Subgroup H) (W : Subgroup K) (ed : a.ker = D) (ew : a.range = W)
    (σ : H ≃* H) (δ : K) (eq : ∀ g, a (σ g) = δ * a g * δ⁻¹)
    (lang : ∀ d ∈ D, ∃ t ∈ D, t * (σ t)⁻¹ = d) :
    {w | ∃ g : H, σ g = g ∧ a g = w} = {w | w ∈ W ∧ Commute w δ} := by
  subst D W
  ext w
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨⟨g,rfl⟩,?_⟩
    have e := eq g
    rw [hg] at e
    exact (mul_inv_eq_iff_eq_mul.mp e.symm).symm
  rintro ⟨⟨g,rfl⟩,he⟩
  have hg : g⁻¹ * σ g ∈ a.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,eq,← he.eq,mul_inv_cancel_right,inv_mul_cancel]
  obtain ⟨t,ht,et⟩ := lang _ hg
  refine ⟨g*t,?_,by rw [map_mul,MonoidHom.mem_ker.mp ht,mul_one]⟩
  rw [map_mul]
  calc
    _ = g * (g⁻¹ * σ g) * σ t := by group
    _ = _ := by rw [← et]; group

end
end U05Pin

open U05Pin

theorem Conjectures.Liuxiv.PinnedNormalizerDescent : (∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℚ V]
    (T B : Subgroup G) (U : V → Subgroup G)
    (R P S : Set V) (h : V →ₗ[ℚ] ℚ) (s : V → V ≃ₗ[ℚ] V),
    R.Finite → Submodule.span ℚ R = ⊤ → S ⊆ P → P ⊆ R →
    (∀ x ∈ R, -x ∈ R ∧ h x ≠ 0 ∧ (x ∈ P ↔ 0 < h x)) →
    (∀ l : V →ₗ[ℚ] ℚ, (∀ x ∈ S, 0 < l x) → ∀ x ∈ P, 0 < l x) →
    (∀ x ∈ R, s x * s x = 1 ∧ s x x = -x ∧ s (-x) = s x ∧
      ∀ y ∈ R, s x y ∈ R ∧ s (s x y) = s x * s y * (s x)⁻¹) →
    (∀ x ∈ S, ∀ y ∈ P, x ≠ y → s x y ∈ P) →
    T ≤ B → (∀ g : G, (∀ t ∈ T, g * t = t * g) → g ∈ T) →
    (∃ p : B →* T, ∀ t : B, t.val ∈ T → (p t).val = t.val) →
    (∀ x ∈ R, U x ≤ B ↔ x ∈ P) →
    B = T ⊔ Subgroup.closure {g | ∃ x ∈ P, g ∈ U x} →
    let N := Subgroup.normalizer (T : Set G)
    let D := T.comap N.subtype
    let W := Subgroup.closure (s '' S)
    ∀ (a : N →* (V ≃ₗ[ℚ] V)),
      (∀ g ∈ D, a g = 1) →
      (∀ g : N, ∀ x ∈ R, a g x ∈ R ∧
        ∀ y : G, y ∈ U x ↔ g.val * y * g.val⁻¹ ∈ U (a g x)) →
      (∃ lift : W → N, lift 1 = 1 ∧ (∀ w : W, a (lift w) = w.val) ∧
        ∀ g : G, ∃ b c : B, ∃ w : W, g = b.val * (lift w).val * c.val) →
      (∀ u v : V ≃ₗ[ℚ] V, (∀ x ∈ R, u x = v x) → u = v) ∧
      (∀ g : N, (∀ x ∈ P, a g x ∈ P) ↔ g ∈ D) ∧
      a.ker = D ∧ a.range = W ∧ Finite W ∧ Nat.card a.range ≤ Nat.card W ∧
      (∀ [D.Normal], ∃ e : (N ⧸ D) ≃* W,
        ∀ g : N, (e (QuotientGroup.mk g)).val = a g) ∧
      ∀ (σ : N ≃* N) (δ : V ≃ₗ[ℚ] V),
        (∀ g, a (σ g) = δ * a g * δ⁻¹) →
        (∀ d ∈ D, ∃ t ∈ D, t * (σ t)⁻¹ = d) →
        {w | ∃ g : N, σ g = g ∧ a g = w} = {w | w ∈ W ∧ Commute w δ}) := by
  intro G V _ _ _ T B U R P S h s fr hr hs hp sg cone rule good tb cent re hu eb N D W a ker tr lift
  obtain ⟨p,ret⟩ := re
  obtain ⟨f,f1,fa,br⟩ := lift
  have stab : ∀ g : N, pos P (a g) ↔ g ∈ D :=
    stabilizer hp tb hu eb tr ker (meetT tb cent p ret)
      (fun w => chamber hs hp (h:=h) sg (s:=s) rule good w.property) f f1 fa br
  have ed : a.ker = D := by
    ext g
    rw [MonoidHom.mem_ker]
    refine ⟨fun e => (stab g).mp ?_,ker g⟩
    rw [e]
    exact fun _ hx => hx
  have fin : Finite W := finiteW fr hr fun w x hx => by
    rw [← fa]
    exact (tr _ x hx).1
  have ew : a.range = W := by
    apply le_antisymm
    · rintro _ ⟨g,rfl⟩
      have maps (w : W) (x : V) (hx : x ∈ R) : (a g * w.val) x ∈ R := by
        rw [← fa,← map_mul]
        exact (tr _ x hx).1
      obtain ⟨w,hw⟩ := toChamber hs hp (h:=h) sg (s:=s) rule good cone fin (a g) maps
      have he : a g * w.val = 1 := by
        have eq : a (g * f w) = a g * w.val := (map_mul a _ _).trans (congrArg (a g * ·) (fa w))
        exact eq.symm.trans (ker _ ((stab _).mp (by rw [eq]; exact hw)))
      rw [eq_inv_of_mul_eq_one_left he]
      exact W.inv_mem w.property
    intro w hw
    exact ⟨f ⟨w,hw⟩,fa _⟩
  refine ⟨rootsExt hr,stab,ed,ew,fin,by rw [ew],?_,U05Pin.descend a D W ed ew⟩
  intro inst
  exact U05Pin.quotient a D W ed ew
