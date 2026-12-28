import Conjectures.GaussianBeal.KleinFull.Lattice

namespace GKlein.Cub

structure Cell where
  L : Mat
  prev : G

namespace Cell

def start : Cell := ⟨Mat.id,0⟩

def contains (A : Cell) (p q : G) : Prop :=
  ∃ i j : G, p=A.L.x i j ∧ q=A.L.y i j ∧ (A.prev=0 ∨ ¬A.prev∣j)

lemma mem_start (p q : G) : start.contains p q :=
  ⟨p,q,by simp [start,Mat.x,Mat.id],by simp [start,Mat.y,Mat.id],Or.inl rfl⟩

lemma mem {A : Cell} {p q : G} (h : A.contains p q) : A.L.inL p q := by
  obtain ⟨i,j,hr,hs,_⟩ := h
  exact ⟨i,j,hr,hs⟩

end Cell

namespace Split

inductive Place where
  | ram | right | left | triple

def Place.pr (k : Place) : G :=
  match k with
  | .ram => dy
  | .right => rt
  | .left => lf
  | .triple => 3

def Place.m (k : Place) : ℕ :=
  match k with
  | .ram => 2
  | .right | .left => 5
  | .triple => 3

def Place.digits (k : Place) : List G :=
  match k with
  | .ram => [0,1]
  | .right | .left => [0,1,2,3,4]
  | .triple => [0,⟨0,1⟩,⟨0,2⟩,1,⟨1,1⟩,⟨1,2⟩,2,⟨2,1⟩,⟨2,2⟩]

private def small (k : Place) : Bool :=
  decide (0 < k.m ∧ k.pr ≠ 0) && divides k.pr k.m &&
  ((List.range k.m).all fun i => (List.range k.m).all fun j =>
    let y : G := ⟨i,j⟩
    (k.digits.any fun t => divides k.pr (y-t)) && (divides k.pr y || cop k.pr y))

private theorem small_ok (k : Place) : small k = true := by
  cases k <;> decide +kernel

private theorem basic (k : Place) (z : G) :
    (k.pr ≠ 0) ∧ (∃ t ∈ k.digits, k.pr ∣ z-t) ∧ (¬ k.pr ∣ z → IsCoprime k.pr z) := by
  have hs := small_ok k
  simp only [small,Bool.and_eq_true,decide_eq_true_eq,divides_iff,List.all_eq_true,
    List.any_eq_true,Bool.or_eq_true] at hs
  obtain ⟨⟨⟨hm,hp⟩,hd⟩,ha⟩ := hs
  let m : ℤ := k.m
  let i := (z.re % m).toNat
  let j := (z.im % m).toNat
  let y : G := ⟨i,j⟩
  have h₁ := Int.emod_lt_of_pos z.re (show 0 < m by unfold m;exact_mod_cast hm)
  have h₂ := Int.emod_lt_of_pos z.im (show 0 < m by unfold m;exact_mod_cast hm)
  have h₃ := Int.emod_nonneg z.re (show m ≠ 0 by unfold m;exact_mod_cast hm.ne')
  have h₄ := Int.emod_nonneg z.im (show m ≠ 0 by unfold m;exact_mod_cast hm.ne')
  have hi : i<k.m := by dsimp only [i,m] at *;omega
  have hj : j<k.m := by dsimp only [j,m] at *;omega
  have hz : k.pr ∣ z-y := by
    refine hd.trans ⟨⟨z.re/m,z.im/m⟩,?_⟩
    apply Zsqrtd.ext
    · simp only [y,i,Zsqrtd.re_sub,Zsqrtd.re_mul,Zsqrtd.re_natCast,Zsqrtd.im_natCast,
        zero_mul,mul_zero,add_zero,Int.toNat_of_nonneg h₃]
      change z.re-z.re % m=m*(z.re/m)
      exact sub_eq_of_eq_add' (Int.emod_add_mul_ediv z.re m).symm
    · simp only [y,j,Zsqrtd.im_sub,Zsqrtd.im_mul,Zsqrtd.re_natCast,Zsqrtd.im_natCast,
        zero_mul,mul_zero,add_zero,zero_add,Int.toNat_of_nonneg h₄]
      change z.im-z.im % m=m*(z.im/m)
      exact sub_eq_of_eq_add' (Int.emod_add_mul_ediv z.im m).symm
  obtain ⟨⟨t,ht,ht'⟩,hu⟩ := ha i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
  refine ⟨hp,⟨t,ht,?_⟩,?_⟩
  · rw [show z-t = z-y+(y-t) by ring]
    exact dvd_add hz ht'
  intro hne
  rcases hu with hu|hu
  · exact (hne ((dvd_sub_left hu).mp hz)).elim
  obtain ⟨a,b,hb⟩ := cop_ok hu
  obtain ⟨d,he⟩ := hz
  exact ⟨a-b*d,b,by linear_combination hb + b*he⟩

def pol (f : Form) (r s t u : G) : G :=
  f.a*r^2*t+f.b*(r^2*u+2*r*s*t)+f.d*(s^2*t+2*s*r*u)+f.e*s^2*u

structure Raw where
  a : G
  b : G
  d : G
  e : G

def raw (L : Mat) (f : Form) : Raw :=
  ⟨V f L.a L.b,3*pol f L.a L.b L.d L.e,3*pol f L.d L.e L.a L.b,V f L.d L.e⟩

def Raw.val (w : Raw) (i j : G) : G := ((w.a*i+w.b*j)*i+w.d*j^2)*i+w.e*j^3

def Raw.divBy (w : Raw) (d : G) : Bool :=
  divides d w.a && divides d w.b && divides d w.d && divides d w.e

private theorem expand (L : Mat) (f : Form) (i j : G) :
    (raw L f).val i j=V f (L.x i j) (L.y i j) := by
  unfold Raw.val raw V Mat.x Mat.y pol
  ring

private theorem factor {w : Raw} {d : G} (hd : w.divBy d=true) :
    ∃ f : Raw, ∀ i j : G, w.val i j=d*f.val i j := by
  simp only [Raw.divBy,Bool.and_eq_true,divides_iff] at hd
  obtain ⟨⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,⟨c,hc⟩⟩,⟨e,he⟩⟩ := hd
  refine ⟨⟨a,b,c,e⟩,fun i j => ?_⟩
  unfold Raw.val
  rw [ha,hb,hc,he]
  ring

private lemma project (w : Raw) (p t i j : G) (hj : IsCoprime p j)
    (h : p ∣ w.val (p*i+t*j) j) : p ∣ w.val t 1 := by
  have hd : p ∣ w.val (p*i+t*j) j-w.val t 1*j^3 := by
    refine ⟨i*(w.a*((p*i+t*j)^2+(p*i+t*j)*(t*j)+(t*j)^2)
       +w.b*j*(p*i+t*j+t*j)+w.d*j^2),?_⟩
    unfold Raw.val;ring
  exact hj.pow_right.dvd_of_dvd_mul_right ((dvd_sub_right h).mp hd)

private lemma project_inf (w : Raw) (p i j : G) (hi : IsCoprime p i)
    (h : p ∣ w.val i (p*j)) : p ∣ w.val 1 0 := by
  have hd : p ∣ w.val i (p*j)-w.val 1 0*i^3 := by
    refine ⟨j*(w.b*i^2+w.d*i*p*j+w.e*(p*j)^2),?_⟩
    unfold Raw.val;ring
  exact hi.pow_right.dvd_of_dvd_mul_right ((dvd_sub_right h).mp hd)

def ready (c : G) (f : Form) (A : Cell) (k : Place) (d : G) : Bool :=
  (raw A.L f).divBy d && divides (d*k.pr) (c^2)

def children (c : G) (f : Form) (A : Cell) (k : Place) (d : G) : List Cell :=
  let p := k.pr
  let w := raw A.L f
  let b := k.digits.filterMap fun t =>
    if divides (d*p) (w.val t 1) then some (⟨A.L.sub p 0 t 1,p⟩ : Cell) else none
  if p=A.prev then b else
  b ++ ((if divides (d*p) w.a then [⟨A.L.sub 0 p 1 0,p⟩] else []) ++
         if divides (d*p^3) (c^2) then [⟨A.L.sub p 0 0 p,0⟩] else [])

theorem cover {c x p q : G} {f : Form} (h : Data c x f p q)
    {A : Cell} (ha : A.contains p q) {k : Place} {d : G} (hr : ready c f A k d=true) :
    ∃ B ∈ children c f A k d, B.contains p q := by
  obtain ⟨i,j,hi,hj,hu⟩ := ha
  simp only [ready,Bool.and_eq_true,divides_iff] at hr
  obtain ⟨w,hw⟩ := factor hr.1
  have eq : c^2 = d*w.val i j := by rw [←hw,expand,←hi,←hj,h.value]
  have hd : d ≠ 0 := by
    intro he
    rw [he,zero_mul] at eq
    exact pow_ne_zero 2 ((Metric.nz c).mp h.hc) eq
  have hv : k.pr ∣ w.val i j := by
    have hh := hr.2
    rw [eq] at hh
    exact (mul_dvd_mul_iff_left hd).mp hh
  by_cases h₂ : k.pr ∣ j
  · have hn : ¬ k.pr = A.prev := by
      intro hp
      rcases hu with hu | hu
      · exact (basic k j).1 (hp.trans hu)
      · exact hu (hp ▸ h₂)
    obtain ⟨z,hz⟩ := h₂
    by_cases h₁ : k.pr ∣ i
    · obtain ⟨y,hy⟩ := h₁
      have ht : divides (d*k.pr^3) (c^2)=true := by
        apply divides_iff.mpr
        refine ⟨w.val y z,?_⟩
        rw [eq,hy,hz]
        unfold Raw.val
        ring
      refine ⟨⟨A.L.sub k.pr 0 0 k.pr,0⟩,?_,y,z,?_,?_,Or.inl rfl⟩
      · simp [children,hn,ht]
      · rw [hi,hy,hz];unfold Mat.x Mat.sub;dsimp only [Mat.x];ring
      · rw [hj,hy,hz];unfold Mat.y Mat.sub;dsimp only [Mat.y];ring
    · rw [hz] at hv
      have hv' := project_inf w _ _ _ ((basic k i).2.2 h₁) hv
      have ht : divides (d*k.pr) (raw A.L f).a=true := by
        apply divides_iff.mpr
        have hs := mul_dvd_mul_left d hv'
        rw [←hw] at hs
        simpa [Raw.val] using hs
      refine ⟨⟨A.L.sub 0 k.pr 1 0,k.pr⟩,?_,z,i,?_,?_,Or.inr h₁⟩
      · simp [children,hn,ht]
      · rw [hi,hz];unfold Mat.x Mat.sub;dsimp only [Mat.x];ring
      · rw [hj,hz];unfold Mat.y Mat.sub;dsimp only [Mat.y];ring
  · obtain ⟨u,v,he⟩ := (basic k j).2.2 h₂
    obtain ⟨t,ht,ht'⟩ := (basic k (v*i)).2.1
    obtain ⟨a,ea⟩ := ht'
    have he' : i=k.pr*(u*i+a*j)+t*j := by linear_combination -i*he + j*ea
    have hc := (basic k j).2.2 h₂
    have hv' := project w k.pr t (u*i+a*j) j hc (by rw [← he'];exact hv)
    have hx : divides (d*k.pr) ((raw A.L f).val t 1)=true := by
      apply divides_iff.mpr
      rw [hw]
      exact mul_dvd_mul_left d hv'
    refine ⟨⟨A.L.sub k.pr 0 t 1,k.pr⟩,?_,u*i+a*j,j,?_,?_,Or.inr h₂⟩
    · have hb : (⟨A.L.sub k.pr 0 t 1,k.pr⟩ : Cell) ∈
          (k.digits.filterMap fun t =>
              if divides (d*k.pr) ((raw A.L f).val t 1)
              then some (⟨A.L.sub k.pr 0 t 1,k.pr⟩ : Cell) else none) :=
        List.mem_filterMap.mpr ⟨t,ht,by simp [hx]⟩
      unfold children
      dsimp only
      split
      · exact hb
      · exact List.mem_append_left _ hb
    · rw [hi];conv_lhs => rw [he']
      unfold Mat.x Mat.sub;dsimp only [Mat.x];ring
    · rw [hj];conv_lhs => rw [he']
      unfold Mat.y Mat.sub;dsimp only [Mat.y];ring

end Split
end GKlein.Cub
