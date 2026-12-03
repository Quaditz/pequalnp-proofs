import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135921

open PEqualNP.CircuitLowerBounds

abbrev Fn (m : Nat) := (Fin m → Bool) → Bool

def cn {m : Nat} (b : Bool) : Fn m := fun _ => b
def vr {m : Nat} (i : Fin m) : Fn m := fun x => x i
def ng {m : Nat} (f : Fn m) : Fn m := fun x => !(f x)
def bn {m : Nat} (b : Bool) (f g : Fn m) : Fn m :=
  fun x => if b then f x && g x else f x || g x

def IsC {m : Nat} (f : Fn m) : Prop := ∃ b, f = cn b

def Src {m : Nat} (l : List (Fn m)) (f : Fn m) : Prop :=
  (∃ i, f = vr i) ∨ f ∈ l

def Av {m : Nat} (l : List (Fn m)) (f : Fn m) : Prop :=
  IsC f ∨ ∃ g, Src l g ∧ (f = g ∨ f = ng g)

lemma Av.cn {m : Nat} (l : List (Fn m)) (b : Bool) : Av l (cn b) :=
  Or.inl ⟨b, rfl⟩

lemma Av.vr {m : Nat} (l : List (Fn m)) (i : Fin m) : Av l (vr i) :=
  Or.inr ⟨_, Or.inl ⟨i, rfl⟩, Or.inl rfl⟩

lemma Av.mem {m : Nat} {l : List (Fn m)} {f : Fn m} (h : f ∈ l) : Av l f :=
  Or.inr ⟨_, Or.inr h, Or.inl rfl⟩

lemma Av.addNeg {m : Nat} {l : List (Fn m)} {f : Fn m} (h : Av l f) : Av l (ng f) := by
  rcases h with ⟨b, rfl⟩ | ⟨g, hg, rfl | rfl⟩
  · exact Av.cn _ (!b)
  · exact Or.inr ⟨f, hg, Or.inr rfl⟩
  · have hh : ng (ng g) = g := by funext x; simp [ng]
    rw [hh]
    exact Or.inr ⟨g, hg, Or.inl rfl⟩

lemma Av.mono {m : Nat} {l p : List (Fn m)} {f : Fn m} (h : Av l f)
    (hp : ∀ g ∈ l, Av p g) : Av p f := by
  rcases h with h | ⟨g, (⟨j, rfl⟩ | hg), rfl | rfl⟩
  · exact Or.inl h
  · exact Av.vr _ _
  · exact (Av.vr _ _).addNeg
  · exact hp _ hg
  · exact (hp _ hg).addNeg

lemma Av.keep {m : Nat} {l : List (Fn m)} {f : Fn m} (h : Av l f) (g : Fn m) :
    Av (g :: l) f :=
  h.mono (fun _ hm => Av.mem (List.mem_cons_of_mem _ hm))

def Valid {m : Nat} : List (Fn m) → Prop
  | [] => True
  | f :: l => Valid l ∧ ∃ b u v, Av l u ∧ Av l v ∧ f = bn b u v

def R {m : Nat} (i : Fin m) (b : Bool) (f : Fn m) : Fn m :=
  fun x => f (Function.update x i b)

def Dep {m : Nat} (i : Fin m) (f : Fn m) : Prop :=
  ∃ x, R i true f x ≠ R i false f x

lemma R.restrictConst {m : Nat} (i : Fin m) (b c : Bool) : R i b (cn c) = cn c := rfl
lemma R.restrictSame {m : Nat} (i : Fin m) (b : Bool) : R i b (vr i) = cn b := by
  funext x; simp [R, vr, cn]
lemma R.restrictOther {m : Nat} (i k : Fin m) (b : Bool) (h : k ≠ i) :
    R i b (vr k) = vr k := by
  funext x; simp [R, vr, h]

lemma R.av {m : Nat} (i : Fin m) (b : Bool) {l : List (Fn m)} {f : Fn m} (h : Av l f) :
    Av (l.map (R i b)) (R i b f) := by
  rcases h with ⟨c, rfl⟩ | ⟨g, (⟨k, rfl⟩ | hg), rfl | rfl⟩
  · exact Av.cn _ _
  · by_cases hk : k = i
    · subst k; rw [R.restrictSame]; exact Av.cn _ _
    · rw [R.restrictOther _ _ _ hk]; exact Av.vr _ _
  · change Av _ (ng (R i b (vr k)))
    apply Av.addNeg
    by_cases hk : k = i
    · subst k; rw [R.restrictSame]; exact Av.cn _ _
    · rw [R.restrictOther _ _ _ hk]; exact Av.vr _ _
  · exact Av.mem (List.mem_map_of_mem hg)
  · exact (Av.mem (List.mem_map_of_mem hg)).addNeg

lemma bn.cn_left {m : Nat} (b c : Bool) (f : Fn m) : bn b (cn c) f = cn c ∨
    bn b (cn c) f = f := by cases b <;> cases c <;> first | left; rfl | right; funext x; simp [bn, cn]

lemma bn.comm {m : Nat} (b : Bool) (f g : Fn m) : bn b f g = bn b g f := by
  funext x; simp [bn, Bool.and_comm, Bool.or_comm]

lemma bn.av_left {m : Nat} {l : List (Fn m)} (b : Bool) {f g : Fn m}
    (hc : IsC f) (hg : Av l g) : Av l (bn b f g) := by
  obtain ⟨c, rfl⟩ := hc
  rcases bn.cn_left b c g with hh | hh
  · rw [hh]; exact Av.cn _ _
  · rwa [hh]

lemma R.bn {m : Nat} (i : Fin m) (c b : Bool) (u v : Fn m) :
    R i c (bn b u v) = bn b (R i c u) (R i c v) := rfl

lemma bn.dep {m : Nat} {i : Fin m} {b : Bool} {u v : Fn m}
    (h : Dep i (bn b u v)) : Dep i u ∨ Dep i v := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨x, hx⟩ := h
  have hu : R i true u x = R i false u x := by
    by_contra he; exact hn.1 ⟨x, he⟩
  have hv : R i true v x = R i false v x := by
    by_contra he; exact hn.2 ⟨x, he⟩
  exact hx (by simp only [R.bn, bn, hu, hv])

lemma av_cases {m : Nat} {i : Fin m} {l : List (Fn m)} {f : Fn m}
    (ha : Av l f) (hd : Dep i f) :
    (∃ b : Bool, f = if b then vr i else ng (vr i)) ∨
    ∃ g ∈ l, Dep i g ∧ (f = g ∨ f = ng g) := by
  have neg_dep (g : Fn m) (h : Dep i (ng g)) : Dep i g := by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, fun e => hx (congrArg (fun b : Bool => !b) e)⟩
  have pr (k : Fin m) (h : Dep i (vr k)) : k = i := by
    by_contra hk
    obtain ⟨x, hx⟩ := h
    rw [R.restrictOther _ _ _ hk, R.restrictOther _ _ _ hk] at hx
    exact hx rfl
  rcases ha with ⟨c, rfl⟩ | ⟨g, (⟨k, rfl⟩ | hg), rfl | rfl⟩
  · obtain ⟨x, hx⟩ := hd
    exact False.elim (hx rfl)
  · obtain rfl := pr k hd
    exact Or.inl ⟨true, rfl⟩
  · obtain rfl := pr k (neg_dep _ hd)
    exact Or.inl ⟨false, rfl⟩
  · exact Or.inr ⟨_, hg, hd, Or.inl rfl⟩
  · exact Or.inr ⟨_, hg, neg_dep _ hd, Or.inr rfl⟩


lemma isC_neg {m : Nat} {f : Fn m} (h : IsC f) : IsC (ng f) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨!c, rfl⟩

lemma restricted_literal {m : Nat} (i : Fin m) (b : Bool) {f : Fn m}
    (h : ∃ c : Bool, f = if c then vr i else ng (vr i)) : IsC (R i b f) := by
  obtain ⟨c, rfl⟩ := h
  cases c
  · change IsC (ng (R i b (vr i)))
    rw [R.restrictSame]
    exact isC_neg ⟨b, rfl⟩
  · change IsC (R i b (vr i))
    rw [R.restrictSame]
    exact ⟨b, rfl⟩

lemma force_literal {m : Nat} {i : Fin m} {f g : Fn m} (b : Bool)
    (h : ∃ c : Bool, f = if c then vr i else ng (vr i)) :
    ∃ c, IsC (R i c (bn b f g)) := by
  obtain ⟨c, rfl⟩ := h
  cases c <;> cases b
  · refine ⟨false, true, ?_⟩
    funext x; simp [R, bn, ng, vr, cn]
  · refine ⟨true, false, ?_⟩
    funext x; simp [R, bn, ng, vr, cn]
  · refine ⟨true, true, ?_⟩
    funext x; simp [R, bn, vr, cn]
  · refine ⟨false, false, ?_⟩
    funext x; simp [R, bn, vr, cn]

noncomputable def cut {m : Nat} (i : Fin m) (b : Bool) : List (Fn m) → List (Fn m)
  | [] => []
  | f :: l => by
    classical
    exact if Av (l.map (R i b)) (R i b f) then cut i b l else R i b f :: cut i b l

noncomputable def lost {m : Nat} (i : Fin m) (b : Bool) : List (Fn m) → Nat
  | [] => 0
  | f :: l => by
    classical
    exact lost i b l + if Av (l.map (R i b)) (R i b f) then 1 else 0

lemma cut_size {m : Nat} (i : Fin m) (b : Bool) (l : List (Fn m)) :
    (cut i b l).length + lost i b l = l.length := by
  classical
  induction l with
  | nil => rfl
  | cons f l ih =>
    by_cases h : Av (l.map (R i b)) (R i b f)
    · simpa only [cut, lost, h, ite_true, List.length_cons, ← Nat.add_assoc] using
        congrArg (fun n => n + 1) ih
    · simpa only [cut, lost, h, ite_false, List.length_cons, Nat.add_zero, Nat.succ_add] using
        congrArg (fun n => n + 1) ih

lemma cut_av {m : Nat} (i : Fin m) (b : Bool) (l : List (Fn m)) :
    ∀ f, Av (l.map (R i b)) f → Av (cut i b l) f := by
  classical
  induction l with
  | nil => simp only [List.map_nil, cut, imp_self, implies_true]
  | cons f l ih =>
    intro g hg
    by_cases h : Av (l.map (R i b)) (R i b f)
    · simp only [cut, h, ite_true]
      refine hg.mono ?_
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ih _ h
      · exact ih _ (Av.mem hu)
    · simp only [cut, h, ite_false]
      refine hg.mono ?_
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Av.mem (by simp)
      · exact (ih _ (Av.mem hu)).keep _

lemma cut_valid {m : Nat} (i : Fin m) (b : Bool) (l : List (Fn m)) (h : Valid l) :
    Valid (cut i b l) := by
  classical
  induction l with
  | nil => trivial
  | cons f l ih =>
    obtain ⟨hl, c, u, v, hu, hv, rfl⟩ := h
    by_cases hd : Av (l.map (R i b)) (R i b (bn c u v))
    · simpa only [cut, hd, ite_true] using ih hl
    · simp only [cut, hd, ite_false, Valid]
      exact ⟨ih hl, c, _, _, cut_av _ _ _ _ (R.av _ _ hu), cut_av _ _ _ _ (R.av _ _ hv), rfl⟩

lemma lost_mono {m : Nat} (i : Fin m) (b : Bool) (f : Fn m) (l : List (Fn m)) :
    lost i b l ≤ lost i b (f :: l) := by
  rw [lost]
  exact Nat.le_add_right ..

lemma lost_step {m : Nat} (i : Fin m) (b : Bool) (f : Fn m) (l : List (Fn m))
    (h : Av (l.map (R i b)) (R i b f)) : lost i b (f :: l) = lost i b l + 1 := by
  simp only [lost, h, ite_true]

lemma av_dep_const {m : Nat} (i : Fin m) (b : Bool) (l : List (Fn m))
    (h : ∀ g ∈ l, Dep i g → IsC (R i b g)) {f : Fn m} (ha : Av l f) (hd : Dep i f) :
    IsC (R i b f) := by
  rcases av_cases ha hd with hl | ⟨g, hg, hdg, rfl | rfl⟩
  · exact restricted_literal _ _ hl
  · exact h _ hg hdg
  · exact isC_neg (h g hg hdg)

lemma some_loss {m : Nat} (i : Fin m) (l : List (Fn m)) (hl : Valid l)
    (hd : ∃ f ∈ l, Dep i f) :
    ∃ b, 0 < lost i b l ∧
      (2 ≤ lost i b l ∨ ∀ f ∈ l, Dep i f → IsC (R i b f)) := by
  classical
  induction l with
  | nil => simp at hd
  | cons f l ih =>
    obtain ⟨hl, c, u, v, hu, hv, rfl⟩ := hl
    by_cases htail : ∃ g ∈ l, Dep i g
    · obtain ⟨b, hb, htwo | hconst⟩ := ih hl htail
      · exact ⟨b, hb.trans_le (lost_mono ..), Or.inl (htwo.trans (lost_mono ..))⟩
      refine ⟨b, hb.trans_le (lost_mono ..), ?_⟩
      by_cases hf : Dep i (bn c u v)
      · left
        have hred : Av (l.map (R i b)) (R i b (bn c u v)) := by
          rw [R.bn]
          rcases bn.dep hf with hdu | hdv
          · exact bn.av_left c (av_dep_const _ _ _ hconst hu hdu) (R.av _ _ hv)
          · rw [bn.comm]
            exact bn.av_left c (av_dep_const _ _ _ hconst hv hdv) (R.av _ _ hu)
        rw [lost_step _ _ _ _ hred]
        exact Nat.add_le_add_right hb 1
      · right
        intro g hg hdg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact False.elim (hf hdg)
        · exact hconst _ hg hdg
    · have hf : Dep i (bn c u v) := by
        obtain ⟨g, hg, hdg⟩ := hd
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hdg
        · exact False.elim (htail ⟨g, hg, hdg⟩)
      have force (a : Fn m) (ha : Av l a) (hda : Dep i a) :
          ∃ s : Bool, a = if s then vr i else ng (vr i) :=
        (av_cases ha hda).resolve_right (fun ⟨g, hg, hdg, _⟩ => htail ⟨g, hg, hdg⟩)
      have hex : ∃ b, IsC (R i b (bn c u v)) := by
        rcases bn.dep hf with hdu | hdv
        · exact force_literal c (force _ hu hdu)
        · rw [bn.comm]; exact force_literal c (force _ hv hdv)
      obtain ⟨b, hconst⟩ := hex
      refine ⟨b, ?_, Or.inr ?_⟩
      · rw [lost_step _ _ _ _ (Or.inl hconst)]
        exact Nat.succ_pos _
      · intro g hg hdg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact hconst
        · exact False.elim (htail ⟨g, hg, hdg⟩)


def Same {m : Nat} (S : Finset (Fin m)) (i : Fin m) (x y : Fin m → Bool) : Prop :=
  ∀ t ∈ S, t ≠ i → y t = x t

def Good {m q : Nat} (F : Fin q → Fn m) (V : Fin q → Finset (Fin m)) : Prop :=
  (∀ j k, j ≠ k → Disjoint (V j) (V k)) ∧
  (∀ j, ∀ i ∈ V j, ∀ x, ∃ y, Same (V j) i x y ∧
    F j (Function.update y i true) ≠ F j (Function.update y i false)) ∧
  (∀ j, ∀ i ∈ V j, ∀ x (s : Bool), ∃ y, Same (V j) i x y ∧ F j y ≠ (s ^^ y i)) ∧
  (∀ j, ∀ i ∈ V j, ∀ k, k ≠ j → ∀ x,
    F k (Function.update x i true) = F k (Function.update x i false))

def Drop {m q : Nat} (V : Fin q → Finset (Fin m)) (j : Fin q) (i : Fin m) :
    Fin q → Finset (Fin m) :=
  Function.update V j ((V j).erase i)

lemma drop_subset {m q : Nat} (V : Fin q → Finset (Fin m)) (j : Fin q) (i : Fin m)
    (k : Fin q) : Drop V j i k ⊆ V k := by
  by_cases h : k = j
  · subst k; simpa [Drop] using (Finset.erase_subset i (V j))
  · simp [Drop, Function.update_of_ne h]

lemma drop_ne {m q : Nat} {V : Fin q → Finset (Fin m)} {j k : Fin q} {i t : Fin m}
    (hi : i ∈ V j) (hdis : ∀ a b, a ≠ b → Disjoint (V a) (V b))
    (ht : t ∈ Drop V j i k) : t ≠ i := by
  by_cases h : k = j
  · subst k
    have hh : t ∈ (V j).erase i := by simpa [Drop] using ht
    exact (Finset.mem_erase.mp hh).1
  · intro he
    subst t
    exact Finset.disjoint_left.mp (hdis j k (Ne.symm h)) hi (drop_subset _ _ _ _ ht)

lemma apply_R_eq {m : Nat} {i : Fin m} {f : Fn m} (h : ¬ Dep i f) (b : Bool) :
    R i b f = f := by
  funext x
  have he : f (Function.update x i true) = f (Function.update x i false) := by
    by_contra hn
    exact h ⟨x, hn⟩
  have hself := Function.update_eq_self i x
  change f (Function.update x i b) = f x
  cases b <;> cases hx : x i <;> simp only [hx] at hself
  · rw [hself]
  · rw [← he, hself]
  · rw [he, hself]
  · rw [hself]

lemma apply_R_comm {m : Nat} {i t : Fin m} (h : i ≠ t) (b a : Bool)
    (f : Fn m) (x : Fin m → Bool) :
    R i b f (Function.update x t a) = f (Function.update (Function.update x i b) t a) := by
  change f (Function.update (Function.update x t a) i b) =
    f (Function.update (Function.update x i b) t a)
  rw [Function.update_comm h.symm]

lemma good_cut {m q : Nat} {F : Fin q → Fn m} {V : Fin q → Finset (Fin m)}
    (h : Good F V) {j : Fin q} {i : Fin m} (hi : i ∈ V j) (b : Bool) :
    Good (fun k => R i b (F k)) (Drop V j i) := by
  obtain ⟨hdis, hdep, hlit, hignore⟩ := h
  have transport (k : Fin q) (t : Fin m) (ht : t ∈ Drop V j i k) (x : Fin m → Bool) :
      ∃ z, ∀ y, Same (V k) t z y → Same (Drop V j i k) t x y ∧
        R i b (F k) y = F k y ∧
        ∀ a, R i b (F k) (Function.update y t a) = F k (Function.update y t a) := by
    have htne := drop_ne hi hdis ht
    by_cases hk : k = j
    · subst k
      refine ⟨Function.update x i b, ?_⟩
      intro y hy
      have hyi : y i = b := by simpa using hy i hi htne.symm
      have hR : ∀ w : Fin m → Bool, w i = b → R i b (F j) w = F j w := by
        intro w hw
        change F j (Function.update w i b) = F j w
        rw [← hw, Function.update_eq_self]
      refine ⟨?_, hR y hyi, fun a => hR _ ?_⟩
      · intro u hu hut
        have hu' : u ∈ (V j).erase i := by simpa [Drop] using hu
        rw [hy u (Finset.mem_of_mem_erase hu') hut,
          Function.update_of_ne (Finset.mem_erase.mp hu').1]
      · rw [Function.update_of_ne htne.symm, hyi]
    · have hnot : ¬ Dep i (F k) := fun ⟨x, hx⟩ => hx (hignore j i hi k hk x)
      refine ⟨x, fun y hy => ⟨?_, ?_, ?_⟩⟩
      · exact fun u hu hut => hy u (drop_subset _ _ _ _ hu) hut
      · rw [apply_R_eq hnot]
      · intro a; rw [apply_R_eq hnot]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k l hkl
    exact (hdis k l hkl).mono (drop_subset ..) (drop_subset ..)
  · intro k t ht x
    obtain ⟨z, hz⟩ := transport k t ht x
    obtain ⟨y, hy, hd⟩ := hdep k t (drop_subset _ _ _ _ ht) z
    obtain ⟨hs, _, he⟩ := hz y hy
    exact ⟨y, hs, by simpa only [← he true, ← he false] using hd⟩
  · intro k t ht x s
    obtain ⟨z, hz⟩ := transport k t ht x
    obtain ⟨y, hy, hd⟩ := hlit k t (drop_subset _ _ _ _ ht) z s
    obtain ⟨hs, he, _⟩ := hz y hy
    exact ⟨y, hs, by simpa only [← he] using hd⟩
  · intro k t ht l hkl x
    have hne := (drop_ne hi hdis ht).symm
    simpa only [apply_R_comm hne] using hignore k t (drop_subset _ _ _ _ ht) l hkl (Function.update x i b)


lemma loss_bound {m q : Nat} {F : Fin q → Fn m} {V : Fin q → Finset (Fin m)}
    {j : Fin q} {i : Fin m} (hi : i ∈ V j) (h : Good F V)
    (l : List (Fn m)) (hl : Valid l) (ha : Av l (F j)) :
    ∃ b, 0 < lost i b l ∧
      (1 < (V j).card → 2 ≤ lost i b l) := by
  classical
  have hd : Dep i (F j) := by
    obtain ⟨y, _, hy⟩ := h.2.1 j i hi (fun _ => false)
    exact ⟨y, hy⟩
  have ex : ∃ f ∈ l, Dep i f := by
    rcases av_cases ha hd with ⟨s, hs⟩ | ⟨g, hg, hdg, _⟩
    · obtain ⟨y, _, hn⟩ := h.2.2.1 j i hi (fun _ => false) (!s)
      exfalso
      apply hn
      rw [hs]
      cases s <;> cases hy : y i <;> simp [ng, vr, hy]
    · exact ⟨g, hg, hdg⟩
  obtain ⟨b, hb, htwo | hc⟩ := some_loss i l hl ex
  · exact ⟨b, hb, fun _ => htwo⟩
  refine ⟨b, hb, fun hn => ?_⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hn
  have ht : ∃ t, t ∈ V j ∧ t ≠ i := by
    by_cases hui : u = i
    · exact ⟨v, hv, fun hvi => huv (hui.trans hvi.symm)⟩
    · exact ⟨u, hu, hui⟩
  obtain ⟨t, ht, htne⟩ := ht
  have ht' : t ∈ Drop V j i j := by simp [Drop, Finset.mem_erase, htne, ht]
  obtain ⟨y, _, hy⟩ := (good_cut h hi b).2.1 j t ht' (fun _ => false)
  obtain ⟨c, he⟩ := av_dep_const i b l hc ha hd
  change R i b (F j) (Function.update y t true) ≠ R i b (F j) (Function.update y t false) at hy
  rw [he] at hy
  exact False.elim (hy rfl)

def Weight {m q : Nat} (V : Fin q → Finset (Fin m)) : Nat :=
  Finset.univ.sum (fun j => 2 * (V j).card - 1)

lemma weight_step {m q : Nat} {F : Fin q → Fn m} {V : Fin q → Finset (Fin m)}
    {j : Fin q} {i : Fin m} (hi : i ∈ V j) (h : Good F V)
    (l : List (Fn m)) (hl : Valid l) (ha : Av l (F j)) :
    ∃ b, 0 < lost i b l ∧ Weight V ≤ Weight (Drop V j i) + lost i b l := by
  classical
  obtain ⟨b, hb, htwo⟩ := loss_bound hi h l hl ha
  refine ⟨b, hb, ?_⟩
  let S : Finset (Fin q) := Finset.univ.erase j
  have hsum : S.sum (fun k => 2 * (Drop V j i k).card - 1) =
      S.sum (fun k => 2 * (V k).card - 1) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkj := (Finset.mem_erase.mp hk).1
    rw [Drop, Function.update_of_ne hkj]
  have hv := Finset.sum_erase_add (s := Finset.univ) (fun k => 2 * (V k).card - 1)
    (Finset.mem_univ j)
  have hc := Finset.sum_erase_add (s := Finset.univ) (fun k => 2 * (Drop V j i k).card - 1)
    (Finset.mem_univ j)
  change S.sum _ + _ = _ at hv hc
  change _ ≤ _ + _ 
  rw [Weight, Weight, ← hv, ← hc, hsum]
  have hp := Finset.card_pos.mpr ⟨i, hi⟩
  have he : (Drop V j i j).card = (V j).card - 1 := by
    simp [Drop, Finset.card_erase_of_mem hi]
  rw [he]
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  generalize (V j).card = n at hp htwo ⊢
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ n =>
    cases n with
    | zero =>
      change 1 ≤ 0 + lost i b l
      simpa only [Nat.zero_add] using (show 1 ≤ lost i b l from hb)
    | succ k =>
      change 2 * k + 3 ≤ (2 * k + 1) + lost i b l
      rw [show 2 * k + 3 = (2 * k + 1) + 2 from rfl]
      exact Nat.add_le_add_left (htwo (Nat.succ_lt_succ (Nat.succ_pos k))) _

lemma bound_aux {m q : Nat} (n : Nat) :
    ∀ (l : List (Fn m)), l.length = n → Valid l →
      ∀ (F : Fin q → Fn m) (V : Fin q → Finset (Fin m)),
        (∀ j, Av l (F j)) → Good F V → Weight V ≤ n := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hn hl F V ha hg
    by_cases he : ∃ j, (V j).Nonempty
    · obtain ⟨j, i, hi⟩ := he
      obtain ⟨b, hb, hw⟩ := weight_step hi hg l hl (ha j)
      have hs := cut_size i b l
      have hlt : (cut i b l).length < n := by
        rw [← hn, ← hs]
        exact Nat.lt_add_of_pos_right hb
      have hrec := ih _ hlt (cut i b l) rfl (cut_valid i b l hl)
        (fun k => R i b (F k)) (Drop V j i)
        (fun k => cut_av _ _ _ _ (R.av _ _ (ha k))) (good_cut hg hi b)
      rw [← hn, ← hs]
      exact hw.trans (Nat.add_le_add_right hrec _)
    · have hzero (j : Fin q) : V j = ∅ := by
        by_contra ht
        exact he ⟨j, Finset.nonempty_iff_ne_empty.mpr ht⟩
      simp [Weight, hzero]


def sg {m : Nat} (w : List (Fn m)) (g : Gate) : Fn m :=
  fun x => g.op.eval (g.inputs.map fun i => (w.getD i (cn false)) x)

def sew {m : Nat} (w : List (Fn m)) (g : Gate) : List (Fn m) :=
  w ++ [sg w g]

lemma getD_av {m : Nat} {w l : List (Fn m)}
    (hw : ∀ f ∈ w, Av l f) (i : Nat) : Av l (w.getD i (cn false)) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem w _ hi]
    exact hw _ (List.getElem_mem _)
  · rw [List.getD_eq_default w _ (Nat.le_of_not_gt hi)]
    exact Av.cn _ _

lemma sg_normal {m : Nat} (w l : List (Fn m)) (g : Gate)
    (hw : ∀ f ∈ w, Av l f)
    (ho : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hf : g.inputs.length ≤ 2) :
    Av l (sg w g) ∨ (g.op ≠ GateOp.not ∧
      ∃ c u v, Av l u ∧ Av l v ∧ sg w g = bn c u v) := by
  obtain ⟨op, ins⟩ := g
  cases op with
  | and =>
    cases ins with
    | nil =>
      exact Or.inl (Av.cn _ true)
    | cons a ins =>
      cases ins with
      | nil =>
        left
        have h : sg w ⟨.and, [a]⟩ = w.getD a (cn false) := by
          funext x; simp [sg, GateOp.eval]
        rw [h]
        exact getD_av hw _
      | cons b ins =>
        cases ins with
        | nil =>
          refine Or.inr ⟨(by intro h; cases h), true, _, _, getD_av hw a, getD_av hw b, ?_⟩
          funext x; simp [sg, GateOp.eval, bn]
        | cons d ins =>
          simp at hf
  | or =>
    cases ins with
    | nil =>
      exact Or.inl (Av.cn _ false)
    | cons a ins =>
      cases ins with
      | nil =>
        left
        have h : sg w ⟨.or, [a]⟩ = w.getD a (cn false) := by
          funext x; simp [sg, GateOp.eval]
        rw [h]
        exact getD_av hw _
      | cons b ins =>
        cases ins with
        | nil =>
          refine Or.inr ⟨(by intro h; cases h), false, _, _, getD_av hw a, getD_av hw b, ?_⟩
          funext x; simp [sg, GateOp.eval, bn]
        | cons d ins =>
          simp at hf
  | not =>
    cases ins with
    | nil => exact Or.inl (Av.cn _ true)
    | cons a ins => exact Or.inl (Av.addNeg (getD_av hw a))
  | mod n =>
    simp at ho
  | maj =>
    simp at ho

def CountNot (gs : List Gate) : Nat := PEqualNP.NotBracket.notCount ⟨gs, 0⟩

lemma countNot_step (g : Gate) (gs : List Gate) :
    CountNot (g :: gs) = CountNot gs + (@ite Nat (g.op = GateOp.not) (PEqualNP.CircuitLowerBounds.lineDegreeGateOpDecEq _ _) 1 0) := by
  by_cases h : g.op = GateOp.not <;> simp [CountNot, PEqualNP.NotBracket.notCount, h, Nat.add_comm]

lemma net_size {m : Nat} (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2) :
    ∀ (w l : List (Fn m)), Valid l → (∀ f ∈ w, Av l f) →
      ∃ p, Valid p ∧ (∀ f ∈ gs.foldl sew w, Av p f) ∧
        p.length + CountNot gs ≤ l.length + gs.length := by
  induction gs with
  | nil =>
    intro w l hl hw
    exact ⟨l, hl, hw, by simp [CountNot, PEqualNP.NotBracket.notCount]⟩
  | cons g gs ih =>
    intro w l hl hw
    have hg := hgs g (List.mem_cons_self ..)
    have htail : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
        g.inputs.length ≤ 2 := fun _ h => hgs _ (List.mem_cons_of_mem _ h)
    rcases sg_normal w l g hw hg.1 hg.2 with hav | ⟨hne, c, u, v, hu, hv, he⟩
    · have hws : ∀ f ∈ sew w g, Av l f := by
        intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact hw _ hf
        · obtain rfl : f = sg w g := List.mem_singleton.mp hf
          exact hav
      obtain ⟨p, hp, hpw, hpc⟩ := ih htail _ _ hl hws
      refine ⟨p, hp, hpw, ?_⟩
      rw [countNot_step, List.length_cons]
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      apply Nat.add_le_add hpc
      split
      · exact le_rfl
      · exact Nat.zero_le _
    · have hws : ∀ f ∈ sew w g, Av (sg w g :: l) f := by
        intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact (hw _ hf).keep _
        · obtain rfl : f = sg w g := List.mem_singleton.mp hf
          exact Av.mem (List.mem_cons_self ..)
      have hl' : Valid (sg w g :: l) := ⟨hl, c, u, v, hu, hv, he⟩
      obtain ⟨p, hp, hpw, hpc⟩ := ih htail _ _ hl' hws
      refine ⟨p, hp, hpw, ?_⟩
      rw [countNot_step, List.length_cons]
      simp only [hne, ite_false, Nat.add_zero]
      simpa only [List.length_cons, Nat.succ_add, Nat.add_succ] using hpc

lemma wire_fold {m : Nat} (gs : List Gate) (x : Fin m → Bool) (w : List (Fn m)) :
    (gs.foldl sew w).map (fun f => f x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map (fun f => f x)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, ih, sew, List.map_append, List.map_cons, List.map_nil]
    have he (i : Nat) : (w.map (fun f => f x)).getD i false = (w.getD i (cn false)) x :=
      List.getD_map w (cn false) (fun f => f x)
    simp only [he, sg]

lemma main_bound {m q : Nat} (C : Circuit) (o : Fin q → Nat)
    (V : Fin q → Finset (Fin m))
    (fan : PEqualNP.MetaComplexity.FanInTwo C)
    (hg : Good (fun j x => (C.wires (List.ofFn x)).getD (o j) false) V) :
    Weight V + PEqualNP.NotBracket.notCount C ≤ C.size := by
  let w : List (Fn m) := List.ofFn vr
  have hw : ∀ f ∈ w, Av ([] : List (Fn m)) f := by
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact Av.vr _ _
  obtain ⟨p, hp, hpw, hpc⟩ := net_size C.gates fan w [] trivial hw
  have hB := bound_aux p.length p rfl hp
    (fun j x => (C.wires (List.ofFn x)).getD (o j) false) V (fun j => ?_) hg
  · simp only [List.length_nil, Nat.zero_add] at hpc
    change p.length + PEqualNP.NotBracket.notCount C ≤ C.size at hpc
    exact (Nat.add_le_add_right hB _).trans hpc
  · have hEq : (fun x : Fin m → Bool => (C.wires (List.ofFn x)).getD (o j) false) =
        (C.gates.foldl sew w).getD (o j) (cn false) := by
      funext x
      have hwx : w.map (fun f => f x) = List.ofFn x := by
        rw [show w = List.ofFn vr from rfl, List.map_ofFn]
        rfl
      have he := wire_fold C.gates x w
      rw [hwx, ← Circuit.wires] at he
      rw [← he]
      exact List.getD_map _ (cn false) (fun f => f x)
    rw [hEq]
    exact getD_av hpw _

end PEqualNP.Outside.L_meta_135921


theorem PEqualNP.Outside.L_meta_135921 : ∀ (m q : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin q → Nat)
    (V : Fin q → Finset (Fin m)),
  let F := fun (j : Fin q) (x : Fin m → Bool) =>
    (C.wires (List.ofFn x)).getD (o j) false
  let same := fun (j : Fin q) (i : Fin m) (x y : Fin m → Bool) =>
    ∀ t ∈ V j, t ≠ i → y t = x t
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ j k, j ≠ k → Disjoint (V j) (V k)) →
  (∀ j, ∀ i ∈ V j, ∀ (x : Fin m → Bool), ∃ y, same j i x y ∧
    F j (Function.update y i true) ≠ F j (Function.update y i false)) →
  (∀ j, ∀ i ∈ V j, ∀ (x : Fin m → Bool) (s : Bool), ∃ y,
    same j i x y ∧ F j y ≠ (s ^^ y i)) →
  (∀ j, ∀ i ∈ V j, ∀ k, k ≠ j → ∀ x : Fin m → Bool,
    F k (Function.update x i true) = F k (Function.update x i false)) →
  (Finset.univ.sum (fun j => 2*(V j).card-1)) + PEqualNP.NotBracket.notCount C ≤ C.size := by
  intro m q C o V F same hfan hdis hdep hlit hignore
  exact PEqualNP.Outside.L_meta_135921.main_bound C o V hfan ⟨hdis, hdep, hlit, hignore⟩
