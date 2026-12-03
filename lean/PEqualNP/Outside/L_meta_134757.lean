import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134757

open scoped BigOperators

def geoOff (p : Fin 5 × Fin 5) (l : Fin 6 × Fin 5) : Prop :=
  if l.1.val = 5 then p.1 ≠ l.2 else p.2.val ≠ (l.1.val * p.1.val + l.2.val) % 5

def geoTag (d : Fin 6) (p : Fin 5 × Fin 5) : Fin 5 :=
  if d.val = 5 then p.1 else
    ⟨(p.2.val + 5 - (d.val * p.1.val) % 5) % 5, Nat.mod_lt _ (by decide)⟩

def geoAlong (d : Fin 6) (p : Fin 5 × Fin 5) : Fin 5 :=
  if d.val = 5 then p.2 else p.1

set_option maxHeartbeats 0 in
lemma geoTag_off (d : Fin 6) (p : Fin 5 × Fin 5) (t : Fin 5) :
    ¬ geoOff p (d,t) ↔ geoTag d p = t := by
  obtain ⟨x,y⟩ := p
  fin_cases d <;> fin_cases x <;> fin_cases y <;> fin_cases t <;>
    (unfold geoOff; decide)

set_option maxHeartbeats 0 in
lemma geoAlong_inj : ∀ (d : Fin 6) (p q : Fin 5 × Fin 5),
    geoTag d p = geoTag d q → geoAlong d p = geoAlong d q → p = q := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma geoTags_inj : ∀ (a b : Fin 6) (p q : Fin 5 × Fin 5),
    a ≠ b → geoTag a p = geoTag a q → geoTag b p = geoTag b q → p = q := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma geoTag_exists : ∀ p q : Fin 5 × Fin 5, ∃ d : Fin 6, geoTag d p = geoTag d q := by
  decide +kernel

lemma geoSameCross (a b : Fin 6) (hab : a ≠ b) (p q : Fin 5 × Fin 5)
    (hpq : p ≠ q) (hs : geoTag a p = geoTag a q)
    (B : Finset (Fin 5 × Fin 5)) (hp : p ∉ B) (hq : q ∉ B)
    (hB : ∀ r ∈ B, (geoTag a p = geoTag a r ∨ geoTag b p = geoTag b r) ∧
                    (geoTag a q = geoTag a r ∨ geoTag b q = geoTag b r)) :
    B.card ≤ 3 := by
  let X := insert p (insert q B)
  have he : ∀ r ∈ X, geoTag a r = geoTag a p := by
    intro r hr
    simp only [X, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hr
    · rfl
    · exact hs.symm
    · obtain ⟨hp',hq'⟩ := hB r hr
      rcases hp' with h | h
      · exact h.symm
      · rcases hq' with h' | h'
        · exact h'.symm.trans hs.symm
        · exact (hpq (geoTags_inj a b p q hab hs (h.trans h'.symm))).elim
  have hj : Set.InjOn (geoAlong a) ↑X := by
    intro x hx y hy hyx
    exact geoAlong_inj a x y ((he x hx).trans (he y hy).symm) hyx
  have hx : X.card ≤ 5 := by
    rw [← Finset.card_image_of_injOn hj]
    exact Finset.card_le_univ _
  have hx' : X.card = B.card + 2 := by
    simp [X, hpq, hp, hq, Finset.card_insert_of_notMem]
  omega

lemma geoCrossCount (a b : Fin 6) (hab : a ≠ b) (p q : Fin 5 × Fin 5)
    (hpq : p ≠ q) (B : Finset (Fin 5 × Fin 5)) (hp : p ∉ B) (hq : q ∉ B)
    (hB : ∀ r ∈ B, (geoTag a p = geoTag a r ∨ geoTag b p = geoTag b r) ∧
                    (geoTag a q = geoTag a r ∨ geoTag b q = geoTag b r)) :
    B.card ≤ 3 := by
  by_cases ha : geoTag a p = geoTag a q
  · exact geoSameCross a b hab p q hpq ha B hp hq hB
  by_cases hb : geoTag b p = geoTag b q
  · exact geoSameCross b a hab.symm p q hpq hb B hp hq (by
      intro r hr
      exact ⟨(hB r hr).1.symm, (hB r hr).2.symm⟩)
  let X := B.filter fun r => geoTag a p = geoTag a r ∧ geoTag b q = geoTag b r
  let Y := B.filter fun r => geoTag a q = geoTag a r ∧ geoTag b p = geoTag b r
  have hX : X.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr s hs
    have hr' := (Finset.mem_filter.mp hr).2
    have hs' := (Finset.mem_filter.mp hs).2
    exact geoTags_inj a b r s hab (hr'.1.symm.trans hs'.1) (hr'.2.symm.trans hs'.2)
  have hY : Y.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr s hs
    have hr' := (Finset.mem_filter.mp hr).2
    have hs' := (Finset.mem_filter.mp hs).2
    exact geoTags_inj a b r s hab (hr'.1.symm.trans hs'.1) (hr'.2.symm.trans hs'.2)
  have hcover : B ⊆ X ∪ Y := by
    intro r hr
    obtain ⟨hp',hq'⟩ := hB r hr
    rcases hp' with h | h <;> rcases hq' with h' | h'
    · exact (ha (h.trans h'.symm)).elim
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hr,h,h'⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hr,h',h⟩))
    · exact (hb (h.trans h'.symm)).elim
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le X Y)
  omega

lemma geoCross (d : Fin 4 → Fin 6) (hd : Function.Injective d)
    (A B : Finset (Fin 5 × Fin 5)) (ha : 2 ≤ A.card) (hb : 4 ≤ B.card)
    (hdis : Disjoint A B)
    (hn : ∀ l : Fin 4 × Fin 5, (∃ p ∈ A, ¬ geoOff p (d l.1,l.2)) →
      ¬ ∃ p ∈ B, ¬ geoOff p (d l.1,l.2)) : False := by
  let U := (Finset.univ : Finset (Fin 4)).image d
  have hU : U.card = 4 := by simp [U, Finset.card_image_of_injective _ hd]
  have hdiff : ((Finset.univ : Finset (Fin 6)) \ U).card = 2 := by
    simp [Finset.card_sdiff, hU]
  obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp hdiff
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  have hpB : p ∉ B := fun h => Finset.disjoint_left.mp hdis hp h
  have hqB : q ∉ B := fun h => Finset.disjoint_left.mp hdis hq h
  have H (x : Fin 5 × Fin 5) (hx : x ∈ A) (y : Fin 5 × Fin 5) (hy : y ∈ B) :
      geoTag a x = geoTag a y ∨ geoTag b x = geoTag b y := by
    obtain ⟨t,ht⟩ := geoTag_exists x y
    have hnot : t ∉ U := by
      intro hu
      obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hu
      have hxt : ¬ geoOff x (d i, geoTag t x) :=
        (geoTag_off (d i) x _).mpr (by rw [he])
      have hyt : ¬ geoOff y (d i, geoTag t x) :=
        (geoTag_off (d i) y _).mpr (by rw [he,ht])
      exact hn (i,geoTag t x) ⟨x,hx,hxt⟩ ⟨y,hy,hyt⟩
    have ht' : t ∈ ((Finset.univ : Finset (Fin 6)) \ U) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hnot⟩
    rw [hs] at ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl
    · exact Or.inl ht
    · exact Or.inr ht
  have := geoCrossCount a b hab p q hpq B hpB hqB (fun r hr => ⟨H p hp r hr, H q hq r hr⟩)
  omega
lemma geoPointDeg (d : Fin 4 → Fin 6) (p : Fin 5 × Fin 5)
    [DecidablePred (fun l : Fin 4 × Fin 5 => geoOff p (d l.1,l.2))] :
    (Finset.univ.filter (fun l : Fin 4 × Fin 5 => geoOff p (d l.1,l.2))).card = 16 := by
  let f := fun i : Fin 4 => (i,geoTag (d i) p)
  let hit := (Finset.univ : Finset (Fin 4)).image f
  have hh : hit.card = 4 := by
    rw [Finset.card_image_of_injective _ (fun x y eq => congrArg Prod.fst eq)]
    decide
  have hs : (Finset.univ.filter (fun l : Fin 4 × Fin 5 => geoOff p (d l.1,l.2))) =
      Finset.univ \ hit := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    have hn : l ∈ hit ↔ ¬ geoOff p (d l.1,l.2) := by
      rw [geoTag_off]
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        rfl
      · intro h
        exact Finset.mem_image.mpr ⟨l.1, Finset.mem_univ _, Prod.ext rfl h⟩
    rw [hn, not_not]
  rw [hs]
  simp [Finset.card_sdiff, hh]

set_option maxHeartbeats 0 in
lemma geoLineDegBase : ∀ (a : Fin 6) (b : Fin 5),
    (Finset.univ.filter (fun p : Fin 5 × Fin 5 => geoTag a p ≠ b)).card = 20 := by
  decide +kernel

lemma geoLineDeg (d : Fin 4 → Fin 6) (l : Fin 4 × Fin 5)
    [DecidablePred (fun p : Fin 5 × Fin 5 => geoOff p (d l.1,l.2))] :
    (Finset.univ.filter (fun p : Fin 5 × Fin 5 => geoOff p (d l.1,l.2))).card = 20 := by
  have hh : (Finset.univ.filter (fun p : Fin 5 × Fin 5 => geoOff p (d l.1,l.2))) =
      Finset.univ.filter (fun p : Fin 5 × Fin 5 => geoTag (d l.1) p ≠ l.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_not.symm.trans (not_congr (geoTag_off (d l.1) p l.2))
  rw [hh]
  exact geoLineDegBase (d l.1) l.2

lemma geoPointExt (d : Fin 4 → Fin 6) (hd : Function.Injective d)
    (p q : Fin 5 × Fin 5)
    (he : ∀ l : Fin 4 × Fin 5, geoOff p (d l.1,l.2) ↔ geoOff q (d l.1,l.2)) : p = q := by
  have H (i : Fin 4) : geoTag (d i) p = geoTag (d i) q := by
    have hh := he (i,geoTag (d i) p)
    exact ((geoTag_off _ _ _).mp (mt hh.mpr ((geoTag_off _ _ _).mpr rfl))).symm
  exact geoTags_inj _ _ p q (fun h => (by decide : (0 : Fin 4) ≠ 1) (hd h)) (H 0) (H 1)

set_option maxHeartbeats 0 in
lemma geoRawLineExt : ∀ l l' : Fin 6 × Fin 5,
    (∀ p : Fin 5 × Fin 5, geoTag l.1 p = l.2 ↔ geoTag l'.1 p = l'.2) → l = l' := by
  decide +kernel

lemma geoLineExt (d : Fin 4 → Fin 6) (hd : Function.Injective d)
    (l l' : Fin 4 × Fin 5)
    (he : ∀ p : Fin 5 × Fin 5, geoOff p (d l.1,l.2) ↔ geoOff p (d l'.1,l'.2)) : l = l' := by
  have hh := geoRawLineExt (d l.1,l.2) (d l'.1,l'.2) (by
    intro p
    rw [← geoTag_off, ← geoTag_off]
    exact not_congr (he p))
  exact Prod.ext (hd (congrArg (fun z : Fin 6 × Fin 5 => z.1) hh))
    (congrArg (fun z : Fin 6 × Fin 5 => z.2) hh)
def geoCaps : List (Nat × Nat) :=
  [(8,6),(9,5),(11,4),(6,7),(5,8),(4,10),(13,3),(3,11),(16,2),(2,13),(20,1),(1,16)]


open scoped BigOperators

def caps : List (Nat × Nat) :=
  [(8,6),(9,5),(11,4),(6,7),(5,8),(4,10),(13,3),(3,11),(16,2),(2,13),(20,1),(1,16)]

def cap (tag : Nat) : Nat × Nat := (caps[tag]?).getD (0,0)

def rCap (s : List Nat) (i : Fin 9) : Nat := (cap ((s[i.val]?).getD 12)).1

def cCap (s : List Nat) (i : Fin 9) : Nat := (cap ((s[i.val]?).getD 12)).2

def exceptional : List Nat := [0,0,0,0,0,0,2,5,5]

def deficit (t : Nat) : Nat := 48 - ((cap t).1 * (cap t).2)

def enumerator : Nat → Nat → Nat → List (List Nat)
  | 0, _, _ => [[]]
  | k+1, lower, budget => (List.range 12).flatMap fun t =>
      if lower ≤ t ∧ deficit t ≤ budget then
        (enumerator k t (budget - deficit t)).map (t :: ·)
      else []

def codeSum (a : Fin 9 → Nat) (s : Fin 9 → Bool) : Nat :=
  ∑ i : Fin 9, if s i then a i else 0

def needSum (a w : Fin 9 → Nat) (t T : Nat) : Nat :=
  ∑ s : Fin 9 → Bool, if t ≤ codeSum a s then T - codeSum w s else 0

def validWeights (a b : Fin 9 → Nat) (w : List Nat) (t q T : Nat) : Prop :=
  (∑ i : Fin 9, ((w[i.val]?).getD 0) * b i) +
    needSum a (fun i => (w[i.val]?).getD 0) t T < q * T

lemma needSum_sound {P : Type} [Fintype P]
    (a b w : Fin 9 → Nat) (t T : Nat) (v : P → Fin 9 → Bool)
    (inj : Function.Injective v)
    (elig : ∀ p, t ≤ codeSum a (v p))
    (occ : ∀ i, (Finset.univ.filter fun p : P => v p i = true).card ≤ b i) :
    Fintype.card P * T ≤ (∑ i : Fin 9, w i * b i) + needSum a w t T := by
  classical
  have hd : (∑ p : P, (T - codeSum w (v p))) ≤ needSum a w t T := by
    have he : (∑ p : P, (T - codeSum w (v p))) =
        ∑ x ∈ Finset.univ.image v, (if t ≤ codeSum a x then T - codeSum w x else 0) := by
      rw [Finset.sum_image (fun x _ y _ h => inj h)]
      exact Finset.sum_congr rfl fun p _ => by rw [ite_eq_left (elig p)]
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hw : (∑ p : P, codeSum w (v p)) ≤ ∑ i : Fin 9, w i * b i := by
    unfold codeSum
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    calc
      (∑ p : P, if v p i = true then w i else 0) = w i * (Finset.univ.filter fun p : P => v p i = true).card := by
        rw [← Finset.sum_filter]
        simp [Nat.mul_comm]
      _ ≤ w i * b i := Nat.mul_le_mul_left _ (occ i)
  calc
    Fintype.card P * T = ∑ _ : P, T := by simp
    _ ≤ ∑ p : P, (codeSum w (v p) + (T - codeSum w (v p))) := Finset.sum_le_sum fun p _ => by omega
    _ ≤ _ := by rw [Finset.sum_add_distrib]; omega

def sigSum {n : Nat} (a : Fin n → Nat) (s : Fin n → Bool) : Nat :=
  ∑ i : Fin n, if s i then a i else 0

def needList : List (Nat × Nat) → Nat → Nat → Nat
  | [], t, T => if t = 0 then T else 0
  | (a,w) :: tl, t, T =>
      if T = 0 then 0 else needList tl t T + needList tl (t - a) (T - w)

lemma needList_eq (n : Nat) (a w : Fin n → Nat) (t T : Nat) :
    needList (List.ofFn fun i => (a i, w i)) t T =
      ∑ x : Fin n → Bool, if t ≤ sigSum a x then T - sigSum w x else 0 := by
  induction n generalizing t T with
  | zero => simp [needList, sigSum]
  | succ n ih =>
    by_cases hz : T = 0
    · simp [hz, List.ofFn_succ, needList]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
    rw [Fintype.sum_prod_type]
    have he : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [he, Finset.sum_pair (by decide : false ≠ true), List.ofFn_succ]
    simp [needList, hz, ih, sigSum, Fin.sum_univ_succ, Nat.add_comm, Nat.sub_sub]

lemma needList_special (a w : Fin 9 → Nat) (t T : Nat) :
    needList (List.ofFn fun i => (a i, w i)) t T = needSum a w t T := by
  rw [needList_eq]
  rfl

def validWeightsFast (a b : Fin 9 → Nat) (w : List Nat) (t q T : Nat) : Prop :=
  (∑ i : Fin 9, ((w[i.val]?).getD 0) * b i) +
    needList (List.ofFn fun i => (a i, (w[i.val]?).getD 0)) t T < q * T

lemma validWeightsFast_sound (a b : Fin 9 → Nat) (w : List Nat) (t q T : Nat) :
    validWeightsFast a b w t q T → validWeights a b w t q T := by
  unfold validWeightsFast validWeights
  rw [needList_special]
  exact id

def validEntry (e : List Nat × Bool × List Nat × Nat) : Bool :=
  let (s, tr, w, T) := e
  if s == exceptional then true
  else if tr then
    haveI : Decidable (validWeightsFast (rCap s) (cCap s) w 20 20 T) := by unfold validWeightsFast; infer_instance
    decide (validWeightsFast (rCap s) (cCap s) w 20 20 T)
  else
    haveI : Decidable (validWeightsFast (cCap s) (rCap s) w 16 25 T) := by unfold validWeightsFast; infer_instance
    decide (validWeightsFast (cCap s) (rCap s) w 16 25 T)


def block0 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 0, 0, 0, 0], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 0, 1], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 0, 2], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 0, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 0, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 0, 5], false, [14, 15, 14, 14, 14, 15, 15, 15, 27], 43)
  , ([0, 0, 0, 0, 0, 0, 0, 0, 6], false, [17, 17, 16, 16, 20, 20, 16, 15, 7], 51)
  , ([0, 0, 0, 0, 0, 0, 0, 0, 7], false, [14, 14, 14, 13, 16, 14, 15, 14, 23], 42)
  , ([0, 0, 0, 0, 0, 0, 0, 0, 8], false, [17, 17, 16, 16, 20, 20, 16, 15, 7], 51)
  , ([0, 0, 0, 0, 0, 0, 0, 0, 9], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 0, 10], false, [19, 19, 20, 19, 16, 16, 20, 19, 3], 55)
  , ([0, 0, 0, 0, 0, 0, 0, 0, 11], false, [13, 13, 13, 13, 14, 13, 15, 12, 23], 39)
  , ([0, 0, 0, 0, 0, 0, 0, 1, 1], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 1, 2], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 1, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 1, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 1, 5], false, [14, 15, 14, 15, 15, 15, 15, 14, 28], 44)
  , ([0, 0, 0, 0, 0, 0, 0, 1, 6], false, [17, 17, 16, 16, 20, 20, 16, 15, 7], 51)
  , ([0, 0, 0, 0, 0, 0, 0, 1, 7], false, [14, 14, 14, 13, 16, 14, 15, 13, 23], 41)
  , ([0, 0, 0, 0, 0, 0, 0, 1, 8], false, [17, 17, 16, 16, 20, 20, 16, 15, 7], 51)
  , ([0, 0, 0, 0, 0, 0, 0, 1, 9], false, [14, 14, 14, 13, 16, 14, 15, 13, 23], 41)
  , ([0, 0, 0, 0, 0, 0, 0, 1, 10], false, [19, 19, 20, 19, 16, 16, 20, 19, 3], 55)
  , ([0, 0, 0, 0, 0, 0, 0, 2, 2], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 2, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block0 : block0.all validEntry = true := by decide +kernel

def block1 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 0, 0, 2, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 2, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 2, 6], false, [19, 19, 20, 19, 16, 16, 20, 19, 3], 55)
  , ([0, 0, 0, 0, 0, 0, 0, 2, 7], false, [15, 15, 14, 15, 15, 14, 15, 13, 29], 43)
  , ([0, 0, 0, 0, 0, 0, 0, 2, 8], false, [19, 19, 20, 19, 16, 16, 20, 19, 3], 55)
  , ([0, 0, 0, 0, 0, 0, 0, 2, 9], false, [12, 12, 12, 12, 12, 13, 13, 15, 27], 37)
  , ([0, 0, 0, 0, 0, 0, 0, 2, 10], false, [19, 19, 20, 19, 16, 16, 20, 19, 3], 55)
  , ([0, 0, 0, 0, 0, 0, 0, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 3, 6], false, [16, 16, 15, 15, 19, 17, 14, 15, 7], 46)
  , ([0, 0, 0, 0, 0, 0, 0, 3, 7], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 3, 8], false, [17, 17, 16, 16, 20, 20, 16, 15, 7], 51)
  , ([0, 0, 0, 0, 0, 0, 0, 3, 9], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 4, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 4, 7], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 4, 8], false, [15, 15, 16, 16, 15, 13, 18, 19, 3], 46)
  , ([0, 0, 0, 0, 0, 0, 0, 4, 9], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 5, 5], false, [12, 11, 12, 11, 12, 11, 14, 25, 25], 36)
  , ([0, 0, 0, 0, 0, 0, 0, 5, 6], false, [15, 14, 15, 14, 16, 16, 15, 22, 7], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 5, 7], false, [13, 13, 12, 12, 11, 15, 10, 23, 23], 36)
  , ([0, 0, 0, 0, 0, 0, 0, 5, 8], false, [15, 14, 15, 14, 16, 16, 15, 22, 7], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block1 : block1.all validEntry = true := by decide +kernel

def block2 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 0, 0, 5, 9], false, [13, 13, 12, 12, 11, 15, 10, 23, 23], 36)
  , ([0, 0, 0, 0, 0, 0, 0, 6, 6], false, [18, 18, 18, 18, 19, 19, 16, 7, 7], 52)
  , ([0, 0, 0, 0, 0, 0, 0, 6, 7], false, [15, 15, 15, 15, 16, 15, 15, 7, 23], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 6, 8], false, [18, 18, 18, 18, 19, 19, 16, 7, 7], 52)
  , ([0, 0, 0, 0, 0, 0, 0, 6, 9], false, [14, 14, 14, 14, 15, 15, 15, 7, 23], 43)
  , ([0, 0, 0, 0, 0, 0, 0, 7, 7], false, [13, 13, 12, 12, 11, 15, 10, 23, 23], 36)
  , ([0, 0, 0, 0, 0, 0, 0, 7, 8], false, [15, 15, 15, 15, 16, 15, 15, 23, 7], 45)
  , ([0, 0, 0, 0, 0, 0, 0, 8, 8], false, [18, 18, 18, 18, 19, 19, 16, 7, 7], 52)
  , ([0, 0, 0, 0, 0, 0, 1, 1, 1], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 1, 2], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 1, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 1, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 1, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 1, 6], false, [17, 17, 16, 16, 20, 20, 15, 15, 7], 51)
  , ([0, 0, 0, 0, 0, 0, 1, 1, 7], false, [15, 16, 16, 14, 15, 15, 14, 14, 29], 44)
  , ([0, 0, 0, 0, 0, 0, 1, 1, 8], false, [19, 19, 20, 19, 16, 16, 19, 18, 3], 54)
  , ([0, 0, 0, 0, 0, 0, 1, 1, 9], false, [14, 14, 14, 13, 16, 14, 15, 13, 23], 41)
  , ([0, 0, 0, 0, 0, 0, 1, 2, 2], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 2, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 2, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 2, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 2, 6], false, [17, 17, 19, 18, 19, 18, 16, 14, 3], 52)
  , ([0, 0, 0, 0, 0, 0, 1, 2, 7], false, [14, 14, 14, 14, 14, 14, 12, 12, 26], 40)
  , ([0, 0, 0, 0, 0, 0, 1, 2, 8], false, [17, 17, 19, 18, 19, 18, 16, 14, 3], 52)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block2 : block2.all validEntry = true := by decide +kernel

def block3 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 0, 1, 2, 9], false, [12, 14, 14, 14, 14, 14, 9, 13, 27], 40)
  , ([0, 0, 0, 0, 0, 0, 1, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 3, 6], false, [16, 16, 16, 17, 16, 13, 18, 19, 3], 48)
  , ([0, 0, 0, 0, 0, 0, 1, 3, 7], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 3, 8], false, [17, 17, 16, 16, 20, 20, 15, 15, 7], 51)
  , ([0, 0, 0, 0, 0, 0, 1, 3, 9], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 4, 6], false, [16, 16, 15, 15, 19, 17, 15, 15, 7], 47)
  , ([0, 0, 0, 0, 0, 0, 1, 4, 7], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 4, 8], false, [16, 16, 16, 17, 16, 13, 18, 19, 3], 48)
  , ([0, 0, 0, 0, 0, 0, 1, 5, 5], false, [13, 13, 13, 13, 13, 13, 13, 26, 26], 39)
  , ([0, 0, 0, 0, 0, 0, 1, 5, 6], false, [17, 16, 16, 14, 14, 13, 11, 25, 3], 42)
  , ([0, 0, 0, 0, 0, 0, 1, 5, 7], false, [12, 12, 14, 13, 13, 14, 11, 22, 23], 37)
  , ([0, 0, 0, 0, 0, 0, 1, 5, 8], false, [17, 16, 16, 14, 14, 13, 11, 25, 3], 42)
  , ([0, 0, 0, 0, 0, 0, 1, 6, 6], false, [18, 18, 18, 18, 19, 19, 15, 7, 7], 51)
  , ([0, 0, 0, 0, 0, 0, 1, 6, 7], false, [15, 15, 15, 15, 16, 15, 15, 7, 23], 45)
  , ([0, 0, 0, 0, 0, 0, 1, 6, 8], false, [18, 18, 18, 18, 19, 19, 15, 7, 7], 51)
  , ([0, 0, 0, 0, 0, 0, 2, 2, 2], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 2, 2, 3], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 2, 2, 4], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 2, 2, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block3 : block3.all validEntry = true := by decide +kernel

def block4 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 0, 2, 2, 6], false, [17, 17, 19, 18, 19, 18, 14, 14, 3], 50)
  , ([0, 0, 0, 0, 0, 0, 2, 2, 7], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 2, 2, 8], false, [17, 17, 19, 18, 19, 18, 14, 14, 3], 50)
  , ([0, 0, 0, 0, 0, 0, 2, 2, 9], false, [14, 14, 14, 14, 14, 14, 12, 12, 28], 40)
  , ([0, 0, 0, 0, 0, 0, 2, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 2, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 2, 3, 5], false, [14, 14, 14, 14, 16, 15, 14, 15, 27], 43)
  , ([0, 0, 0, 0, 0, 0, 2, 3, 6], false, [16, 16, 16, 17, 16, 13, 16, 19, 3], 48)
  , ([0, 0, 0, 0, 0, 0, 2, 3, 7], false, [14, 14, 16, 16, 16, 16, 13, 15, 23], 44)
  , ([0, 0, 0, 0, 0, 0, 2, 3, 8], false, [19, 19, 20, 19, 16, 16, 19, 19, 3], 54)
  , ([0, 0, 0, 0, 0, 0, 2, 3, 9], false, [14, 14, 14, 13, 16, 14, 15, 15, 23], 42)
  , ([0, 0, 0, 0, 0, 0, 2, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 2, 4, 5], false, [14, 14, 16, 16, 15, 15, 13, 14, 27], 43)
  , ([0, 0, 0, 0, 0, 0, 2, 4, 6], false, [16, 16, 16, 17, 16, 13, 16, 19, 3], 48)
  , ([0, 0, 0, 0, 0, 0, 2, 4, 7], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 2, 4, 8], false, [16, 16, 16, 17, 16, 13, 16, 19, 3], 48)
  , ([0, 0, 0, 0, 0, 0, 2, 5, 5], false, [], 0)
  , ([0, 0, 0, 0, 0, 0, 2, 5, 6], false, [17, 16, 16, 14, 14, 13, 11, 25, 3], 42)
  , ([0, 0, 0, 0, 0, 0, 2, 5, 7], false, [12, 12, 11, 12, 12, 12, 11, 24, 25], 35)
  , ([0, 0, 0, 0, 0, 0, 2, 5, 8], false, [17, 16, 16, 14, 14, 13, 11, 25, 3], 42)
  , ([0, 0, 0, 0, 0, 0, 2, 6, 6], false, [18, 18, 18, 18, 19, 19, 15, 7, 7], 51)
  , ([0, 0, 0, 0, 0, 0, 2, 6, 7], false, [18, 18, 17, 15, 13, 13, 11, 3, 26], 44)
  , ([0, 0, 0, 0, 0, 0, 2, 6, 8], false, [20, 20, 20, 20, 21, 18, 15, 7, 7], 55)
  , ([0, 0, 0, 0, 0, 0, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block4 : block4.all validEntry = true := by decide +kernel

def block5 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 0, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 3, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 3, 3, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 3, 3, 7], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 3, 3, 8], false, [18, 18, 17, 17, 18, 16, 18, 15, 7], 51)
  , ([0, 0, 0, 0, 0, 0, 3, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 3, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 3, 4, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 3, 4, 7], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 3, 4, 8], false, [17, 16, 16, 15, 17, 17, 16, 15, 7], 48)
  , ([0, 0, 0, 0, 0, 0, 3, 5, 5], false, [13, 13, 12, 12, 11, 15, 12, 23, 23], 37)
  , ([0, 0, 0, 0, 0, 0, 3, 5, 6], false, [14, 14, 14, 14, 16, 15, 15, 22, 7], 43)
  , ([0, 0, 0, 0, 0, 0, 3, 5, 7], false, [15, 15, 15, 15, 15, 11, 11, 19, 19], 41)
  , ([0, 0, 0, 0, 0, 0, 3, 5, 8], false, [15, 14, 15, 14, 16, 16, 15, 22, 7], 45)
  , ([0, 0, 0, 0, 0, 0, 3, 6, 6], false, [18, 17, 17, 16, 16, 16, 18, 7, 7], 48)
  , ([0, 0, 0, 0, 0, 0, 3, 6, 7], false, [15, 14, 15, 14, 15, 15, 15, 7, 23], 44)
  , ([0, 0, 0, 0, 0, 0, 3, 6, 8], false, [18, 18, 18, 18, 19, 19, 18, 7, 7], 51)
  , ([0, 0, 0, 0, 0, 0, 4, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 4, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 4, 4, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 4, 4, 7], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 0, 4, 4, 8], false, [15, 15, 15, 15, 16, 14, 19, 15, 8], 45)
  , ([0, 0, 0, 0, 0, 0, 4, 5, 5], false, [13, 13, 12, 12, 11, 15, 14, 23, 23], 38)
  , ([0, 0, 0, 0, 0, 0, 4, 5, 6], false, [14, 14, 14, 14, 16, 15, 15, 22, 7], 43)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block5 : block5.all validEntry = true := by decide +kernel

def block6 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 0, 4, 5, 7], false, [15, 15, 15, 15, 15, 11, 12, 19, 19], 41)
  , ([0, 0, 0, 0, 0, 0, 4, 5, 8], false, [14, 14, 14, 14, 16, 15, 15, 22, 7], 43)
  , ([0, 0, 0, 0, 0, 0, 4, 6, 6], false, [16, 16, 16, 16, 20, 20, 19, 7, 7], 49)
  , ([0, 0, 0, 0, 0, 0, 4, 6, 7], false, [15, 14, 15, 14, 15, 15, 15, 7, 23], 44)
  , ([0, 0, 0, 0, 0, 0, 5, 5, 5], false, [11, 11, 11, 9, 13, 10, 21, 21, 21], 32)
  , ([0, 0, 0, 0, 0, 0, 5, 5, 6], false, [15, 14, 14, 13, 13, 15, 22, 22, 7], 42)
  , ([0, 0, 0, 0, 0, 0, 5, 5, 7], false, [13, 13, 13, 13, 11, 11, 19, 19, 19], 37)
  , ([0, 0, 0, 0, 0, 0, 5, 5, 8], false, [15, 14, 14, 13, 13, 15, 22, 22, 7], 42)
  , ([0, 0, 0, 0, 0, 0, 5, 6, 6], false, [14, 14, 14, 17, 17, 15, 21, 7, 7], 43)
  , ([0, 0, 0, 0, 0, 0, 5, 6, 7], false, [15, 14, 14, 13, 13, 15, 22, 7, 23], 42)
  , ([0, 0, 0, 0, 0, 0, 6, 6, 6], false, [19, 19, 19, 19, 19, 17, 11, 11, 11], 58)
  , ([0, 0, 0, 0, 0, 1, 1, 1, 1], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 1, 2], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 1, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 1, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 1, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 1, 6], false, [19, 18, 18, 17, 16, 16, 19, 19, 3], 53)
  , ([0, 0, 0, 0, 0, 1, 1, 1, 7], false, [13, 14, 13, 13, 14, 12, 12, 13, 26], 39)
  , ([0, 0, 0, 0, 0, 1, 1, 1, 8], false, [19, 18, 18, 17, 16, 16, 19, 19, 3], 53)
  , ([0, 0, 0, 0, 0, 1, 1, 1, 9], false, [14, 14, 14, 14, 14, 14, 15, 13, 23], 42)
  , ([0, 0, 0, 0, 0, 1, 1, 2, 2], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 2, 3], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 2, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 2, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block6 : block6.all validEntry = true := by decide +kernel

def block7 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 1, 1, 2, 6], false, [19, 19, 19, 18, 20, 16, 13, 14, 3], 51)
  , ([0, 0, 0, 0, 0, 1, 1, 2, 7], false, [15, 14, 15, 15, 15, 12, 14, 2, 27], 42)
  , ([0, 0, 0, 0, 0, 1, 1, 2, 8], false, [19, 19, 19, 18, 20, 16, 13, 14, 3], 51)
  , ([0, 0, 0, 0, 0, 1, 1, 2, 9], false, [14, 14, 14, 14, 14, 12, 11, 7, 27], 39)
  , ([0, 0, 0, 0, 0, 1, 1, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 3, 6], false, [16, 16, 16, 16, 17, 18, 15, 15, 7], 48)
  , ([0, 0, 0, 0, 0, 1, 1, 3, 7], false, [14, 14, 14, 13, 13, 15, 15, 15, 23], 42)
  , ([0, 0, 0, 0, 0, 1, 1, 3, 8], false, [17, 17, 16, 16, 20, 18, 15, 15, 7], 50)
  , ([0, 0, 0, 0, 0, 1, 1, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 4, 6], false, [13, 13, 16, 14, 18, 15, 19, 19, 3], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 4, 7], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 4, 8], false, [17, 17, 16, 16, 13, 14, 19, 19, 3], 47)
  , ([0, 0, 0, 0, 0, 1, 1, 5, 5], false, [13, 13, 14, 13, 13, 12, 13, 25, 24], 39)
  , ([0, 0, 0, 0, 0, 1, 1, 5, 6], false, [16, 15, 15, 14, 14, 14, 15, 20, 7], 44)
  , ([0, 0, 0, 0, 0, 1, 1, 5, 7], false, [13, 13, 12, 14, 13, 14, 11, 20, 23], 38)
  , ([0, 0, 0, 0, 0, 1, 1, 5, 8], false, [12, 14, 13, 16, 15, 15, 13, 24, 3], 42)
  , ([0, 0, 0, 0, 0, 1, 1, 6, 6], false, [18, 18, 18, 18, 19, 17, 15, 7, 7], 51)
  , ([0, 0, 0, 0, 0, 1, 1, 6, 7], false, [15, 15, 15, 15, 15, 14, 15, 7, 23], 45)
  , ([0, 0, 0, 0, 0, 1, 1, 6, 8], false, [19, 19, 18, 18, 19, 17, 15, 7, 7], 52)
  , ([0, 0, 0, 0, 0, 1, 2, 2, 2], false, [18, 18, 19, 18, 19, 9, 9, 9, 10], 46)
  , ([0, 0, 0, 0, 0, 1, 2, 2, 3], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block7 : block7.all validEntry = true := by decide +kernel

def block8 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 1, 2, 2, 4], false, [18, 18, 18, 18, 18, 9, 9, 9, 20], 45)
  , ([0, 0, 0, 0, 0, 1, 2, 2, 5], false, [15, 16, 16, 16, 17, 9, 8, 7, 24], 40)
  , ([0, 0, 0, 0, 0, 1, 2, 2, 6], false, [20, 20, 20, 19, 21, 12, 12, 12, 7], 52)
  , ([0, 0, 0, 0, 0, 1, 2, 2, 7], false, [17, 16, 16, 16, 15, 9, 7, 9, 26], 41)
  , ([0, 0, 0, 0, 0, 1, 2, 2, 8], false, [20, 19, 19, 18, 21, 15, 14, 14, 0], 52)
  , ([0, 0, 0, 0, 0, 1, 2, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 2, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 2, 3, 5], false, [14, 15, 15, 15, 15, 13, 12, 15, 26], 42)
  , ([0, 0, 0, 0, 0, 1, 2, 3, 6], false, [16, 16, 17, 15, 16, 13, 13, 19, 3], 46)
  , ([0, 0, 0, 0, 0, 1, 2, 3, 7], false, [14, 14, 15, 15, 16, 13, 11, 15, 23], 42)
  , ([0, 0, 0, 0, 0, 1, 2, 3, 8], false, [18, 18, 18, 16, 17, 17, 14, 19, 3], 51)
  , ([0, 0, 0, 0, 0, 1, 2, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 2, 4, 5], false, [15, 14, 14, 13, 15, 14, 11, 18, 25], 42)
  , ([0, 0, 0, 0, 0, 1, 2, 4, 6], false, [15, 15, 15, 14, 17, 11, 14, 19, 3], 43)
  , ([0, 0, 0, 0, 0, 1, 2, 4, 7], false, [14, 14, 15, 15, 16, 13, 11, 15, 23], 42)
  , ([0, 0, 0, 0, 0, 1, 2, 4, 8], false, [16, 16, 17, 15, 16, 13, 13, 19, 3], 46)
  , ([0, 0, 0, 0, 0, 1, 2, 5, 5], false, [16, 14, 16, 16, 15, 8, 7, 24, 24], 40)
  , ([0, 0, 0, 0, 0, 1, 2, 5, 6], false, [15, 15, 15, 14, 16, 13, 10, 24, 3], 42)
  , ([0, 0, 0, 0, 0, 1, 2, 5, 7], false, [13, 13, 13, 15, 15, 8, 7, 22, 26], 37)
  , ([0, 0, 0, 0, 0, 1, 2, 5, 8], false, [15, 15, 15, 14, 16, 13, 10, 24, 3], 42)
  , ([0, 0, 0, 0, 0, 1, 2, 6, 6], false, [20, 20, 20, 20, 18, 17, 15, 7, 7], 55)
  , ([0, 0, 0, 0, 0, 1, 2, 6, 7], false, [14, 14, 15, 15, 15, 15, 11, 3, 26], 43)
  , ([0, 0, 0, 0, 0, 1, 2, 6, 8], false, [22, 22, 21, 21, 21, 17, 10, 7, 7], 56)
  , ([0, 0, 0, 0, 0, 1, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block8 : block8.all validEntry = true := by decide +kernel

def block9 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 1, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 3, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 3, 3, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 3, 3, 7], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 3, 3, 8], false, [18, 17, 17, 16, 16, 18, 18, 15, 7], 50)
  , ([0, 0, 0, 0, 0, 1, 3, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 3, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 3, 4, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 3, 4, 7], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 3, 5, 5], false, [13, 13, 12, 14, 13, 13, 15, 22, 22], 39)
  , ([0, 0, 0, 0, 0, 1, 3, 5, 6], false, [14, 14, 14, 16, 15, 13, 15, 21, 7], 42)
  , ([0, 0, 0, 0, 0, 1, 3, 5, 7], false, [12, 12, 14, 13, 13, 12, 15, 22, 23], 38)
  , ([0, 0, 0, 0, 0, 1, 3, 6, 6], false, [18, 17, 17, 16, 20, 16, 18, 7, 7], 49)
  , ([0, 0, 0, 0, 0, 1, 4, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 4, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 4, 4, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 1, 4, 5, 5], false, [13, 13, 13, 13, 13, 14, 16, 22, 22], 40)
  , ([0, 0, 0, 0, 0, 1, 4, 5, 6], false, [14, 14, 14, 15, 15, 14, 15, 21, 8], 43)
  , ([0, 0, 0, 0, 0, 1, 4, 6, 6], false, [16, 16, 16, 16, 20, 18, 19, 7, 7], 48)
  , ([0, 0, 0, 0, 0, 1, 5, 5, 5], false, [12, 12, 12, 12, 12, 9, 21, 21, 21], 33)
  , ([0, 0, 0, 0, 0, 1, 5, 5, 6], false, [14, 13, 13, 15, 17, 14, 21, 21, 7], 42)
  , ([0, 0, 0, 0, 0, 1, 5, 6, 6], false, [16, 15, 15, 14, 14, 16, 20, 7, 7], 43)
  , ([0, 0, 0, 0, 0, 1, 6, 6, 6], false, [19, 19, 19, 19, 19, 16, 11, 11, 11], 57)
  , ([0, 0, 0, 0, 0, 2, 2, 2, 2], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block9 : block9.all validEntry = true := by decide +kernel

def block10 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 2, 2, 2, 3], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 2, 2, 4], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 2, 2, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 2, 2, 6], false, [19, 20, 20, 19, 20, 16, 15, 16, 2], 55)
  , ([0, 0, 0, 0, 0, 2, 2, 2, 7], false, [15, 16, 16, 16, 16, 7, 10, 9, 25], 41)
  , ([0, 0, 0, 0, 0, 2, 2, 2, 8], false, [18, 18, 18, 17, 17, 15, 14, 14, 0], 49)
  , ([0, 0, 0, 0, 0, 2, 2, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 2, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 2, 3, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 2, 3, 6], false, [16, 16, 16, 15, 16, 12, 12, 18, 4], 44)
  , ([0, 0, 0, 0, 0, 2, 2, 3, 7], false, [15, 14, 15, 14, 16, 13, 12, 16, 28], 43)
  , ([0, 0, 0, 0, 0, 2, 2, 3, 8], false, [17, 17, 17, 17, 17, 14, 14, 19, 3], 48)
  , ([0, 0, 0, 0, 0, 2, 2, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 2, 4, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 2, 4, 6], false, [17, 16, 16, 15, 16, 11, 10, 19, 3], 43)
  , ([0, 0, 0, 0, 0, 2, 2, 4, 7], false, [15, 14, 14, 13, 15, 10, 10, 18, 25], 40)
  , ([0, 0, 0, 0, 0, 2, 2, 4, 8], false, [17, 16, 16, 15, 16, 11, 10, 19, 3], 43)
  , ([0, 0, 0, 0, 0, 2, 2, 5, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 2, 5, 6], false, [15, 15, 15, 14, 14, 11, 10, 24, 3], 40)
  , ([0, 0, 0, 0, 0, 2, 2, 5, 7], false, [15, 15, 15, 15, 14, 6, 6, 23, 24], 38)
  , ([0, 0, 0, 0, 0, 2, 2, 5, 8], false, [15, 15, 15, 14, 14, 11, 10, 24, 3], 40)
  , ([0, 0, 0, 0, 0, 2, 2, 6, 6], true, [14, 14, 14, 14, 11, 14, 14, 19, 19], 39)
  , ([0, 0, 0, 0, 0, 2, 2, 6, 7], false, [14, 15, 15, 15, 15, 11, 10, 3, 25], 40)
  , ([0, 0, 0, 0, 0, 2, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block10 : block10.all validEntry = true := by decide +kernel

def block11 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 2, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 3, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 3, 3, 6], false, [14, 14, 15, 15, 15, 14, 21, 18, 2], 44)
  , ([0, 0, 0, 0, 0, 2, 3, 3, 7], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 3, 3, 8], false, [18, 17, 17, 16, 16, 14, 18, 15, 7], 49)
  , ([0, 0, 0, 0, 0, 2, 3, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 3, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 3, 4, 6], false, [14, 14, 14, 14, 13, 15, 18, 19, 7], 43)
  , ([0, 0, 0, 0, 0, 2, 3, 5, 5], false, [13, 13, 12, 14, 13, 11, 15, 22, 22], 38)
  , ([0, 0, 0, 0, 0, 2, 3, 5, 6], false, [13, 13, 13, 13, 13, 12, 19, 24, 3], 39)
  , ([0, 0, 0, 0, 0, 2, 3, 6, 6], false, [16, 16, 17, 17, 16, 13, 22, 9, 9], 48)
  , ([0, 0, 0, 0, 0, 2, 4, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 4, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 2, 4, 4, 6], false, [15, 15, 15, 15, 15, 10, 19, 15, 9], 43)
  , ([0, 0, 0, 0, 0, 2, 4, 5, 5], false, [13, 13, 13, 13, 13, 12, 16, 22, 22], 39)
  , ([0, 0, 0, 0, 0, 2, 4, 5, 6], false, [13, 13, 13, 13, 13, 12, 19, 24, 3], 39)
  , ([0, 0, 0, 0, 0, 2, 4, 6, 6], false, [17, 17, 16, 16, 20, 14, 19, 7, 7], 47)
  , ([0, 0, 0, 0, 0, 2, 5, 5, 5], false, [11, 11, 11, 11, 11, 6, 22, 22, 22], 33)
  , ([0, 0, 0, 0, 0, 2, 5, 5, 6], false, [12, 14, 14, 13, 13, 9, 25, 25, 3], 39)
  , ([0, 0, 0, 0, 0, 2, 5, 6, 6], false, [12, 13, 13, 13, 13, 12, 24, 4, 4], 37)
  , ([0, 0, 0, 0, 0, 2, 6, 6, 6], false, [19, 19, 19, 19, 19, 14, 11, 11, 11], 55)
  , ([0, 0, 0, 0, 0, 3, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 3, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 3, 3, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block11 : block11.all validEntry = true := by decide +kernel

def block12 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 0, 3, 3, 3, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 3, 3, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 3, 3, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 3, 3, 4, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 3, 3, 5, 5], false, [15, 15, 15, 15, 15, 11, 11, 19, 19], 41)
  , ([0, 0, 0, 0, 0, 3, 3, 5, 6], false, [14, 14, 15, 13, 18, 16, 15, 22, 7], 43)
  , ([0, 0, 0, 0, 0, 3, 3, 6, 6], false, [16, 16, 16, 15, 16, 23, 18, 9, 9], 48)
  , ([0, 0, 0, 0, 0, 3, 4, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 3, 4, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 3, 4, 4, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 3, 4, 5, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 3, 4, 5, 6], false, [14, 14, 15, 13, 18, 16, 15, 22, 7], 43)
  , ([0, 0, 0, 0, 0, 3, 4, 6, 6], false, [16, 16, 16, 15, 16, 23, 19, 9, 9], 48)
  , ([0, 0, 0, 0, 0, 3, 5, 5, 5], false, [13, 13, 13, 13, 11, 12, 19, 19, 19], 37)
  , ([0, 0, 0, 0, 0, 3, 5, 5, 6], false, [13, 13, 13, 13, 13, 17, 22, 22, 7], 39)
  , ([0, 0, 0, 0, 0, 3, 5, 6, 6], false, [14, 14, 14, 14, 14, 22, 21, 9, 7], 43)
  , ([0, 0, 0, 0, 0, 4, 4, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 4, 4, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 4, 4, 5, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 0, 4, 5, 5, 5], false, [13, 13, 13, 13, 11, 13, 19, 19, 19], 37)
  , ([0, 0, 0, 0, 0, 5, 5, 5, 5], false, [11, 11, 11, 11, 11, 19, 19, 18, 18], 33)
  , ([0, 0, 0, 0, 1, 1, 1, 1, 1], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 1, 1, 2], false, [18, 18, 17, 17, 16, 16, 16, 16, 1], 50)
  , ([0, 0, 0, 0, 1, 1, 1, 1, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block12 : block12.all validEntry = true := by decide +kernel

def block13 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 1, 1, 1, 1, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 1, 1, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 1, 1, 6], false, [17, 17, 17, 17, 18, 18, 18, 18, 3], 52)
  , ([0, 0, 0, 0, 1, 1, 1, 1, 7], false, [14, 14, 14, 14, 13, 13, 13, 13, 27], 40)
  , ([0, 0, 0, 0, 1, 1, 1, 1, 8], false, [17, 17, 17, 17, 18, 18, 18, 18, 3], 52)
  , ([0, 0, 0, 0, 1, 1, 1, 2, 2], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 1, 2, 3], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 1, 2, 4], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 1, 2, 5], false, [15, 15, 15, 15, 12, 12, 11, 1, 23], 39)
  , ([0, 0, 0, 0, 1, 1, 1, 2, 6], false, [20, 20, 18, 20, 14, 14, 16, 14, 5], 52)
  , ([0, 0, 0, 0, 1, 1, 1, 2, 7], false, [14, 17, 13, 16, 13, 13, 11, 3, 27], 40)
  , ([0, 0, 0, 0, 1, 1, 1, 2, 8], false, [19, 19, 18, 19, 14, 14, 17, 14, 2], 50)
  , ([0, 0, 0, 0, 1, 1, 1, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 1, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 1, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 1, 3, 6], false, [17, 17, 16, 16, 17, 15, 15, 15, 7], 48)
  , ([0, 0, 0, 0, 1, 1, 1, 3, 7], false, [11, 13, 13, 13, 11, 15, 11, 14, 27], 38)
  , ([0, 0, 0, 0, 1, 1, 1, 3, 8], false, [18, 17, 17, 16, 17, 17, 15, 15, 7], 49)
  , ([0, 0, 0, 0, 1, 1, 1, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 1, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 1, 4, 6], false, [14, 13, 13, 15, 13, 18, 17, 19, 3], 44)
  , ([0, 0, 0, 0, 1, 1, 1, 4, 7], false, [14, 14, 14, 14, 14, 11, 15, 15, 23], 40)
  , ([0, 0, 0, 0, 1, 1, 1, 5, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 1, 5, 6], false, [13, 13, 14, 14, 14, 14, 15, 23, 3], 41)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block13 : block13.all validEntry = true := by decide +kernel

def block14 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 1, 1, 1, 5, 7], false, [14, 13, 13, 12, 13, 13, 11, 20, 23], 38)
  , ([0, 0, 0, 0, 1, 1, 1, 6, 6], false, [19, 19, 18, 18, 17, 16, 15, 7, 7], 51)
  , ([0, 0, 0, 0, 1, 1, 2, 2, 2], false, [21, 22, 21, 22, 13, 14, 10, 11, 11], 54)
  , ([0, 0, 0, 0, 1, 1, 2, 2, 3], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 2, 2, 4], false, [16, 16, 16, 16, 10, 11, 9, 10, 21], 42)
  , ([0, 0, 0, 0, 1, 1, 2, 2, 5], false, [16, 16, 15, 16, 10, 10, 8, 10, 23], 41)
  , ([0, 0, 0, 0, 1, 1, 2, 2, 6], false, [20, 21, 20, 19, 18, 14, 14, 15, 5], 54)
  , ([0, 0, 0, 0, 1, 1, 2, 2, 7], false, [16, 16, 16, 15, 11, 11, 9, 6, 26], 42)
  , ([0, 0, 0, 0, 1, 1, 2, 2, 8], false, [18, 17, 19, 20, 15, 15, 12, 12, 3], 49)
  , ([0, 0, 0, 0, 1, 1, 2, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 2, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 2, 3, 5], false, [15, 16, 16, 15, 11, 11, 8, 19, 26], 42)
  , ([0, 0, 0, 0, 1, 1, 2, 3, 6], false, [15, 15, 15, 15, 16, 15, 9, 19, 3], 43)
  , ([0, 0, 0, 0, 1, 1, 2, 3, 7], false, [14, 14, 15, 15, 13, 13, 8, 15, 23], 41)
  , ([0, 0, 0, 0, 1, 1, 2, 3, 8], false, [16, 16, 16, 16, 17, 17, 12, 19, 3], 48)
  , ([0, 0, 0, 0, 1, 1, 2, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 2, 4, 5], false, [16, 16, 15, 15, 14, 14, 9, 16, 25], 45)
  , ([0, 0, 0, 0, 1, 1, 2, 4, 6], false, [15, 15, 15, 16, 13, 13, 12, 19, 3], 43)
  , ([0, 0, 0, 0, 1, 1, 2, 5, 5], false, [14, 14, 14, 14, 12, 12, 8, 20, 20], 40)
  , ([0, 0, 0, 0, 1, 1, 2, 5, 6], false, [14, 14, 14, 17, 14, 14, 9, 23, 3], 40)
  , ([0, 0, 0, 0, 1, 1, 2, 6, 6], false, [22, 22, 21, 21, 17, 16, 10, 7, 7], 54)
  , ([0, 0, 0, 0, 1, 1, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 3, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block14 : block14.all validEntry = true := by decide +kernel

def block15 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 1, 1, 3, 3, 6], false, [16, 16, 16, 16, 14, 14, 18, 15, 7], 46)
  , ([0, 0, 0, 0, 1, 1, 3, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 3, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 3, 4, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 3, 5, 5], false, [14, 14, 14, 13, 11, 13, 15, 21, 20], 40)
  , ([0, 0, 0, 0, 1, 1, 3, 5, 6], false, [15, 15, 14, 14, 14, 14, 15, 20, 7], 43)
  , ([0, 0, 0, 0, 1, 1, 3, 6, 6], false, [19, 18, 18, 17, 16, 16, 18, 7, 7], 50)
  , ([0, 0, 0, 0, 1, 1, 4, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 4, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 4, 4, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 4, 5, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 1, 4, 5, 6], false, [14, 14, 14, 14, 15, 15, 15, 20, 7], 43)
  , ([0, 0, 0, 0, 1, 1, 4, 6, 6], false, [16, 16, 16, 16, 18, 18, 19, 7, 7], 48)
  , ([0, 0, 0, 0, 1, 1, 5, 5, 5], false, [14, 14, 14, 12, 10, 12, 20, 20, 20], 38)
  , ([0, 0, 0, 0, 1, 1, 5, 5, 6], false, [14, 14, 14, 14, 12, 12, 20, 20, 7], 40)
  , ([0, 0, 0, 0, 1, 1, 5, 6, 6], false, [15, 15, 16, 16, 15, 15, 20, 7, 7], 45)
  , ([0, 0, 0, 0, 1, 2, 2, 2, 2], false, [19, 19, 19, 19, 12, 11, 11, 11, 11], 49)
  , ([0, 0, 0, 0, 1, 2, 2, 2, 3], false, [16, 16, 16, 16, 11, 8, 8, 8, 18], 40)
  , ([0, 0, 0, 0, 1, 2, 2, 2, 4], false, [15, 14, 14, 14, 8, 8, 9, 8, 20], 37)
  , ([0, 0, 0, 0, 1, 2, 2, 2, 5], false, [16, 16, 15, 15, 9, 8, 8, 8, 19], 39)
  , ([0, 0, 0, 0, 1, 2, 2, 2, 6], false, [22, 22, 22, 21, 13, 13, 15, 14, 7], 57)
  , ([0, 0, 0, 0, 1, 2, 2, 2, 7], false, [16, 15, 15, 15, 9, 9, 8, 8, 21], 39)
  , ([0, 0, 0, 0, 1, 2, 2, 2, 8], false, [22, 22, 21, 21, 15, 14, 13, 13, 7], 56)
  , ([0, 0, 0, 0, 1, 2, 2, 3, 3], false, [17, 17, 17, 17, 10, 7, 8, 17, 17], 42)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block15 : block15.all validEntry = true := by decide +kernel

def block16 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 1, 2, 2, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 2, 2, 3, 5], false, [14, 14, 14, 15, 8, 9, 6, 19, 22], 37)
  , ([0, 0, 0, 0, 1, 2, 2, 3, 6], false, [17, 17, 17, 17, 10, 12, 11, 20, 3], 44)
  , ([0, 0, 0, 0, 1, 2, 2, 3, 7], false, [15, 15, 15, 13, 13, 8, 8, 15, 22], 38)
  , ([0, 0, 0, 0, 1, 2, 2, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 2, 2, 4, 5], false, [15, 15, 15, 14, 11, 9, 9, 15, 20], 39)
  , ([0, 0, 0, 0, 1, 2, 2, 4, 6], false, [15, 15, 15, 15, 10, 12, 8, 21, 3], 40)
  , ([0, 0, 0, 0, 1, 2, 2, 5, 5], false, [14, 14, 14, 14, 8, 9, 8, 20, 20], 37)
  , ([0, 0, 0, 0, 1, 2, 2, 5, 6], false, [16, 16, 15, 15, 9, 8, 8, 19, 7], 39)
  , ([0, 0, 0, 0, 1, 2, 2, 6, 6], false, [22, 21, 23, 22, 15, 16, 14, 9, 8], 59)
  , ([0, 0, 0, 0, 1, 2, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 2, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 2, 3, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 2, 3, 3, 6], false, [16, 16, 15, 15, 10, 11, 21, 19, 3], 42)
  , ([0, 0, 0, 0, 1, 2, 3, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 2, 3, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 2, 3, 4, 6], false, [16, 16, 16, 15, 14, 11, 22, 15, 7], 45)
  , ([0, 0, 0, 0, 1, 2, 3, 5, 5], false, [14, 13, 13, 12, 11, 9, 15, 21, 21], 38)
  , ([0, 0, 0, 0, 1, 2, 3, 5, 6], false, [15, 15, 15, 15, 11, 9, 18, 20, 7], 41)
  , ([0, 0, 0, 0, 1, 2, 3, 6, 6], false, [19, 18, 18, 18, 11, 13, 22, 7, 7], 49)
  , ([0, 0, 0, 0, 1, 2, 4, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 2, 4, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 2, 4, 4, 6], false, [17, 16, 16, 15, 15, 12, 20, 15, 7], 46)
  , ([0, 0, 0, 0, 1, 2, 4, 5, 5], false, [14, 13, 13, 12, 11, 9, 16, 21, 21], 38)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block16 : block16.all validEntry = true := by decide +kernel

def block17 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 1, 2, 4, 5, 6], false, [15, 15, 15, 16, 10, 9, 19, 20, 7], 41)
  , ([0, 0, 0, 0, 1, 2, 5, 5, 5], false, [15, 15, 14, 14, 8, 9, 20, 20, 20], 38)
  , ([0, 0, 0, 0, 1, 2, 5, 5, 6], false, [14, 14, 14, 14, 8, 12, 20, 20, 7], 40)
  , ([0, 0, 0, 0, 1, 3, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 3, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 3, 3, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 3, 3, 3, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 3, 3, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 3, 3, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 3, 3, 4, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 3, 3, 5, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 1, 3, 3, 5, 6], false, [15, 14, 14, 17, 13, 16, 15, 21, 7], 43)
  , ([0, 0, 0, 0, 2, 2, 2, 2, 2], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 2, 2, 2, 2, 3], false, [16, 19, 19, 18, 9, 10, 9, 9, 19], 46)
  , ([0, 0, 0, 0, 2, 2, 2, 2, 4], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 2, 2, 2, 2, 5], false, [16, 16, 16, 15, 8, 8, 8, 7, 24], 39)
  , ([0, 0, 0, 0, 2, 2, 2, 2, 6], false, [19, 18, 18, 19, 12, 10, 11, 12, 7], 48)
  , ([0, 0, 0, 0, 2, 2, 2, 2, 7], false, [16, 16, 15, 15, 8, 8, 8, 7, 20], 38)
  , ([0, 0, 0, 0, 2, 2, 2, 2, 8], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 2, 2, 2, 3, 3], false, [17, 17, 16, 16, 9, 9, 7, 16, 15], 41)
  , ([0, 0, 0, 0, 2, 2, 2, 3, 4], false, [15, 15, 15, 16, 8, 9, 8, 16, 18], 40)
  , ([0, 0, 0, 0, 2, 2, 2, 3, 5], false, [15, 15, 15, 15, 9, 8, 8, 15, 20], 38)
  , ([0, 0, 0, 0, 2, 2, 2, 3, 6], false, [17, 19, 17, 17, 10, 10, 10, 19, 7], 46)
  , ([0, 0, 0, 0, 2, 2, 2, 4, 4], false, [16, 17, 16, 17, 8, 8, 8, 17, 17], 41)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block17 : block17.all validEntry = true := by decide +kernel

def block18 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 2, 2, 2, 4, 5], false, [14, 14, 15, 14, 7, 9, 5, 18, 22], 37)
  , ([0, 0, 0, 0, 2, 2, 2, 4, 6], false, [15, 15, 15, 16, 10, 11, 11, 21, 5], 42)
  , ([0, 0, 0, 0, 2, 2, 2, 5, 5], false, [14, 14, 14, 14, 9, 8, 7, 20, 20], 37)
  , ([0, 0, 0, 0, 2, 2, 2, 5, 6], false, [17, 17, 15, 15, 8, 10, 9, 24, 2], 40)
  , ([0, 0, 0, 0, 2, 2, 2, 6, 6], false, [22, 22, 22, 22, 11, 11, 11, 11, 11], 55)
  , ([0, 0, 0, 0, 2, 2, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 2, 2, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 2, 2, 3, 3, 5], false, [15, 15, 15, 15, 9, 9, 16, 15, 21], 39)
  , ([0, 0, 0, 0, 2, 2, 3, 3, 6], false, [17, 17, 17, 18, 11, 9, 19, 19, 4], 45)
  , ([0, 0, 0, 0, 2, 2, 3, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 2, 2, 3, 4, 5], false, [15, 15, 15, 15, 10, 10, 15, 15, 21], 40)
  , ([0, 0, 0, 0, 2, 2, 3, 4, 6], false, [17, 17, 16, 16, 10, 11, 18, 19, 3], 44)
  , ([0, 0, 0, 0, 2, 2, 3, 5, 5], false, [14, 13, 13, 12, 8, 8, 15, 21, 21], 36)
  , ([0, 0, 0, 0, 2, 2, 3, 5, 6], false, [16, 15, 15, 16, 9, 9, 14, 24, 3], 40)
  , ([0, 0, 0, 0, 2, 2, 3, 6, 6], false, [20, 20, 20, 20, 13, 13, 25, 9, 9], 54)
  , ([0, 0, 0, 0, 2, 2, 4, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 2, 2, 4, 4, 5], false, [15, 14, 14, 14, 11, 10, 17, 16, 21], 41)
  , ([0, 0, 0, 0, 2, 2, 4, 5, 5], false, [14, 13, 13, 12, 9, 8, 16, 21, 21], 37)
  , ([0, 0, 0, 0, 2, 2, 5, 5, 5], false, [15, 15, 14, 14, 9, 7, 20, 20, 20], 38)
  , ([0, 0, 0, 0, 2, 3, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 2, 3, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 2, 3, 3, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 2, 3, 3, 3, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 2, 3, 3, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block18 : block18.all validEntry = true := by decide +kernel

def block19 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 0, 2, 3, 3, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 2, 3, 3, 5, 5], false, [13, 13, 13, 12, 9, 16, 15, 22, 21], 38)
  , ([0, 0, 0, 0, 3, 3, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 3, 3, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 0, 3, 3, 3, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 1, 1, 1], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 1, 1, 2], false, [20, 20, 19, 15, 15, 15, 15, 15, 7], 50)
  , ([0, 0, 0, 1, 1, 1, 1, 1, 3], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 1, 1, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 1, 1, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 1, 1, 6], false, [20, 20, 19, 15, 15, 15, 15, 15, 7], 50)
  , ([0, 0, 0, 1, 1, 1, 1, 1, 7], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 1, 1, 8], false, [20, 19, 21, 13, 16, 16, 17, 18, 3], 52)
  , ([0, 0, 0, 1, 1, 1, 1, 2, 2], false, [21, 21, 19, 15, 16, 15, 16, 8, 9], 52)
  , ([0, 0, 0, 1, 1, 1, 1, 2, 3], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 1, 2, 4], false, [15, 16, 15, 14, 13, 15, 13, 4, 22], 43)
  , ([0, 0, 0, 1, 1, 1, 1, 2, 5], false, [16, 15, 15, 10, 10, 14, 11, 6, 22], 40)
  , ([0, 0, 0, 1, 1, 1, 1, 2, 6], false, [20, 22, 19, 17, 17, 16, 16, 9, 6], 53)
  , ([0, 0, 0, 1, 1, 1, 1, 2, 7], false, [16, 16, 17, 12, 12, 12, 15, 7, 23], 43)
  , ([0, 0, 0, 1, 1, 1, 1, 2, 8], false, [19, 21, 19, 17, 16, 15, 15, 13, 3], 51)
  , ([0, 0, 0, 1, 1, 1, 1, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 1, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 1, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 1, 3, 6], false, [18, 17, 17, 14, 15, 15, 15, 15, 7], 47)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block19 : block19.all validEntry = true := by decide +kernel

def block20 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 1, 1, 1, 1, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 1, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 1, 4, 6], false, [14, 13, 13, 14, 12, 15, 17, 19, 3], 42)
  , ([0, 0, 0, 1, 1, 1, 1, 5, 5], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 1, 5, 6], false, [15, 15, 14, 12, 12, 15, 11, 22, 3], 40)
  , ([0, 0, 0, 1, 1, 1, 1, 6, 6], false, [21, 21, 20, 19, 19, 20, 19, 11, 11], 60)
  , ([0, 0, 0, 1, 1, 1, 2, 2, 2], false, [19, 19, 19, 15, 15, 15, 11, 11, 11], 52)
  , ([0, 0, 0, 1, 1, 1, 2, 2, 3], false, [15, 14, 15, 12, 13, 12, 6, 7, 19], 40)
  , ([0, 0, 0, 1, 1, 1, 2, 2, 4], false, [14, 14, 14, 10, 10, 10, 9, 9, 19], 38)
  , ([0, 0, 0, 1, 1, 1, 2, 2, 5], false, [16, 16, 16, 13, 13, 11, 7, 7, 18], 40)
  , ([0, 0, 0, 1, 1, 1, 2, 2, 6], false, [18, 18, 18, 18, 18, 17, 12, 10, 7], 53)
  , ([0, 0, 0, 1, 1, 1, 2, 2, 7], false, [17, 17, 17, 12, 12, 12, 10, 10, 22], 44)
  , ([0, 0, 0, 1, 1, 1, 2, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 2, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 2, 3, 5], false, [16, 16, 15, 11, 12, 11, 5, 17, 21], 39)
  , ([0, 0, 0, 1, 1, 1, 2, 3, 6], false, [15, 16, 15, 12, 13, 16, 11, 20, 5], 44)
  , ([0, 0, 0, 1, 1, 1, 2, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 2, 4, 5], false, [15, 15, 15, 14, 13, 11, 10, 15, 19], 41)
  , ([0, 0, 0, 1, 1, 1, 2, 4, 6], false, [13, 15, 15, 12, 11, 15, 10, 21, 5], 41)
  , ([0, 0, 0, 1, 1, 1, 2, 5, 5], false, [15, 15, 14, 12, 12, 12, 10, 19, 19], 41)
  , ([0, 0, 0, 1, 1, 1, 2, 5, 6], false, [14, 14, 14, 11, 11, 12, 9, 22, 3], 37)
  , ([0, 0, 0, 1, 1, 1, 2, 6, 6], false, [19, 19, 19, 17, 17, 15, 11, 11, 11], 55)
  , ([0, 0, 0, 1, 1, 1, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block20 : block20.all validEntry = true := by decide +kernel

def block21 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 1, 1, 1, 3, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 3, 3, 6], false, [16, 16, 16, 14, 14, 14, 19, 15, 7], 45)
  , ([0, 0, 0, 1, 1, 1, 3, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 3, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 3, 4, 6], false, [16, 16, 15, 14, 14, 14, 19, 15, 7], 44)
  , ([0, 0, 0, 1, 1, 1, 3, 5, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 1, 3, 5, 6], false, [15, 15, 15, 14, 12, 12, 16, 19, 8], 42)
  , ([0, 0, 0, 1, 1, 2, 2, 2, 2], false, [19, 19, 19, 14, 14, 11, 11, 11, 11], 50)
  , ([0, 0, 0, 1, 1, 2, 2, 2, 3], false, [16, 16, 16, 14, 14, 8, 8, 8, 19], 43)
  , ([0, 0, 0, 1, 1, 2, 2, 2, 4], false, [16, 16, 15, 13, 13, 8, 8, 8, 20], 42)
  , ([0, 0, 0, 1, 1, 2, 2, 2, 5], false, [15, 15, 15, 14, 14, 11, 9, 8, 21], 43)
  , ([0, 0, 0, 1, 1, 2, 2, 2, 6], false, [19, 19, 20, 17, 16, 13, 12, 13, 8], 53)
  , ([0, 0, 0, 1, 1, 2, 2, 3, 3], false, [16, 16, 16, 13, 12, 7, 7, 19, 21], 42)
  , ([0, 0, 0, 1, 1, 2, 2, 3, 4], false, [14, 13, 13, 11, 11, 10, 10, 20, 19], 41)
  , ([0, 0, 0, 1, 1, 2, 2, 3, 5], false, [14, 14, 14, 11, 9, 6, 10, 21, 23], 39)
  , ([0, 0, 0, 1, 1, 2, 2, 3, 6], false, [19, 19, 19, 13, 13, 10, 10, 22, 7], 48)
  , ([0, 0, 0, 1, 1, 2, 2, 4, 4], false, [15, 15, 15, 12, 11, 8, 8, 19, 19], 42)
  , ([0, 0, 0, 1, 1, 2, 2, 4, 5], false, [15, 15, 15, 14, 13, 10, 7, 20, 19], 42)
  , ([0, 0, 0, 1, 1, 2, 2, 4, 6], false, [18, 18, 18, 14, 14, 11, 11, 23, 7], 48)
  , ([0, 0, 0, 1, 1, 2, 2, 5, 5], false, [15, 15, 15, 13, 12, 7, 7, 21, 19], 40)
  , ([0, 0, 0, 1, 1, 2, 2, 5, 6], false, [18, 17, 17, 14, 11, 10, 9, 23, 7], 44)
  , ([0, 0, 0, 1, 1, 2, 2, 6, 6], false, [20, 19, 19, 17, 16, 13, 13, 11, 11], 56)
  , ([0, 0, 0, 1, 1, 2, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 2, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block21 : block21.all validEntry = true := by decide +kernel

def block22 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 1, 1, 2, 3, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 2, 3, 3, 6], false, [18, 17, 17, 14, 14, 12, 20, 15, 7], 47)
  , ([0, 0, 0, 1, 1, 2, 3, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 2, 3, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 2, 3, 5, 5], false, [15, 15, 15, 12, 12, 8, 18, 20, 20], 42)
  , ([0, 0, 0, 1, 1, 3, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 3, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 1, 3, 3, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 2, 2, 2, 2, 2], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 2, 2, 2, 2, 3], false, [19, 19, 19, 12, 11, 11, 11, 11, 18], 49)
  , ([0, 0, 0, 1, 2, 2, 2, 2, 4], false, [18, 18, 17, 11, 11, 11, 11, 9, 23], 46)
  , ([0, 0, 0, 1, 2, 2, 2, 2, 5], false, [17, 17, 16, 11, 11, 11, 9, 8, 23], 44)
  , ([0, 0, 0, 1, 2, 2, 2, 2, 6], false, [19, 19, 19, 15, 13, 13, 13, 13, 9], 54)
  , ([0, 0, 0, 1, 2, 2, 2, 3, 3], false, [17, 17, 17, 12, 9, 9, 8, 16, 19], 43)
  , ([0, 0, 0, 1, 2, 2, 2, 3, 4], false, [16, 16, 16, 10, 7, 7, 7, 16, 19], 39)
  , ([0, 0, 0, 1, 2, 2, 2, 3, 5], false, [15, 15, 15, 9, 8, 8, 8, 19, 19], 39)
  , ([0, 0, 0, 1, 2, 2, 2, 3, 6], false, [19, 19, 19, 13, 11, 11, 11, 19, 11], 49)
  , ([0, 0, 0, 1, 2, 2, 2, 4, 4], false, [15, 14, 14, 8, 9, 8, 6, 19, 19], 37)
  , ([0, 0, 0, 1, 2, 2, 2, 4, 5], false, [15, 15, 15, 9, 9, 9, 9, 21, 19], 39)
  , ([0, 0, 0, 1, 2, 2, 2, 4, 6], false, [19, 19, 18, 12, 12, 11, 9, 23, 7], 48)
  , ([0, 0, 0, 1, 2, 2, 2, 5, 5], false, [15, 15, 15, 12, 9, 7, 7, 23, 19], 39)
  , ([0, 0, 0, 1, 2, 2, 2, 5, 6], false, [18, 17, 17, 11, 10, 10, 9, 23, 7], 44)
  , ([0, 0, 0, 1, 2, 2, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 1, 2, 2, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block22 : block22.all validEntry = true := by decide +kernel

def block23 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 0, 1, 2, 2, 3, 3, 5], false, [15, 15, 15, 13, 9, 9, 18, 15, 20], 42)
  , ([0, 0, 0, 1, 2, 2, 3, 3, 6], false, [16, 16, 16, 13, 10, 10, 17, 19, 5], 43)
  , ([0, 0, 0, 1, 2, 3, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 2, 2, 2, 2, 2, 2], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 2, 2, 2, 2, 2, 3], false, [19, 19, 19, 11, 11, 11, 11, 11, 18], 49)
  , ([0, 0, 0, 2, 2, 2, 2, 2, 4], false, [19, 19, 19, 9, 10, 10, 10, 10, 27], 48)
  , ([0, 0, 0, 2, 2, 2, 2, 2, 5], false, [16, 15, 16, 7, 7, 8, 10, 10, 27], 40)
  , ([0, 0, 0, 2, 2, 2, 2, 2, 6], false, [21, 21, 21, 13, 12, 12, 13, 14, 9], 55)
  , ([0, 0, 0, 2, 2, 2, 2, 3, 3], false, [18, 18, 17, 11, 9, 8, 8, 17, 15], 43)
  , ([0, 0, 0, 2, 2, 2, 2, 3, 4], false, [15, 15, 15, 6, 6, 8, 8, 13, 19], 36)
  , ([0, 0, 0, 2, 2, 2, 2, 3, 5], false, [16, 15, 15, 8, 8, 8, 7, 17, 19], 39)
  , ([0, 0, 0, 2, 2, 2, 2, 3, 6], false, [19, 19, 19, 11, 11, 11, 11, 19, 11], 49)
  , ([0, 0, 0, 2, 2, 2, 2, 4, 4], false, [14, 14, 13, 9, 9, 9, 7, 20, 19], 38)
  , ([0, 0, 0, 2, 2, 2, 2, 4, 5], false, [15, 15, 15, 10, 10, 9, 7, 21, 19], 40)
  , ([0, 0, 0, 2, 2, 2, 2, 5, 5], false, [15, 15, 15, 10, 9, 7, 7, 23, 19], 39)
  , ([0, 0, 0, 2, 2, 2, 3, 3, 3], false, [17, 17, 17, 9, 8, 8, 17, 16, 15], 41)
  , ([0, 0, 0, 2, 2, 2, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 0, 2, 2, 2, 3, 3, 5], false, [16, 15, 15, 9, 8, 8, 17, 15, 20], 40)
  , ([0, 0, 0, 2, 2, 3, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 1, 1, 1, 1, 1], false, [23, 23, 13, 12, 11, 11, 11, 14, 14], 47)
  , ([0, 0, 1, 1, 1, 1, 1, 1, 2], false, [23, 23, 16, 15, 14, 14, 11, 12, 7], 49)
  , ([0, 0, 1, 1, 1, 1, 1, 1, 3], false, [20, 20, 11, 11, 11, 11, 11, 11, 21], 42)
  , ([0, 0, 1, 1, 1, 1, 1, 1, 4], false, [18, 18, 12, 12, 10, 10, 12, 10, 17], 40)
  , ([0, 0, 1, 1, 1, 1, 1, 1, 5], false, [19, 19, 10, 10, 10, 9, 12, 13, 22], 41)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block23 : block23.all validEntry = true := by decide +kernel

def block24 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 1, 1, 1, 1, 1, 1, 6], false, [21, 21, 12, 13, 16, 15, 15, 16, 7], 50)
  , ([0, 0, 1, 1, 1, 1, 1, 2, 2], false, [19, 19, 15, 15, 15, 15, 15, 11, 11], 52)
  , ([0, 0, 1, 1, 1, 1, 1, 2, 3], false, [15, 15, 12, 12, 12, 11, 11, 5, 20], 39)
  , ([0, 0, 1, 1, 1, 1, 1, 2, 4], false, [14, 14, 11, 11, 10, 10, 15, 4, 19], 38)
  , ([0, 0, 1, 1, 1, 1, 1, 2, 5], false, [16, 16, 11, 11, 11, 13, 13, 7, 17], 40)
  , ([0, 0, 1, 1, 1, 1, 1, 2, 6], false, [22, 22, 17, 16, 16, 15, 14, 7, 7], 52)
  , ([0, 0, 1, 1, 1, 1, 1, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 1, 1, 1, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 1, 1, 1, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 1, 1, 1, 3, 6], false, [15, 20, 11, 12, 14, 15, 14, 19, 3], 44)
  , ([0, 0, 1, 1, 1, 1, 1, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 1, 1, 1, 4, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 1, 1, 1, 4, 6], false, [13, 13, 11, 11, 11, 11, 15, 19, 3], 37)
  , ([0, 0, 1, 1, 1, 1, 1, 5, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 1, 1, 1, 5, 6], false, [16, 16, 11, 11, 11, 13, 13, 17, 7], 40)
  , ([0, 0, 1, 1, 1, 1, 2, 2, 2], false, [19, 19, 18, 17, 17, 14, 11, 11, 11], 54)
  , ([0, 0, 1, 1, 1, 1, 2, 2, 3], false, [17, 16, 14, 14, 12, 16, 7, 7, 20], 44)
  , ([0, 0, 1, 1, 1, 1, 2, 2, 4], false, [17, 16, 14, 13, 13, 15, 7, 7, 21], 44)
  , ([0, 0, 1, 1, 1, 1, 2, 2, 5], false, [17, 16, 14, 13, 15, 14, 7, 7, 22], 44)
  , ([0, 0, 1, 1, 1, 1, 2, 2, 6], false, [19, 19, 18, 18, 17, 15, 11, 11, 11], 55)
  , ([0, 0, 1, 1, 1, 1, 2, 3, 3], true, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 1, 1, 2, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 1, 1, 2, 3, 5], false, [15, 15, 13, 13, 13, 13, 9, 19, 18], 42)
  , ([0, 0, 1, 1, 1, 1, 2, 3, 6], false, [19, 19, 15, 13, 14, 16, 7, 21, 7], 48)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block24 : block24.all validEntry = true := by decide +kernel

def block25 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 1, 1, 1, 1, 2, 4, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 1, 1, 2, 4, 5], false, [15, 15, 13, 13, 13, 13, 9, 20, 18], 42)
  , ([0, 0, 1, 1, 1, 1, 2, 5, 5], false, [15, 15, 11, 11, 11, 11, 11, 21, 18], 40)
  , ([0, 0, 1, 1, 1, 1, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 1, 1, 3, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 1, 1, 3, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 1, 2, 2, 2, 2], false, [21, 21, 16, 18, 18, 12, 13, 13, 11], 57)
  , ([0, 0, 1, 1, 1, 2, 2, 2, 3], false, [19, 18, 12, 14, 13, 9, 9, 9, 23], 46)
  , ([0, 0, 1, 1, 1, 2, 2, 2, 4], false, [18, 17, 12, 13, 13, 10, 10, 9, 23], 45)
  , ([0, 0, 1, 1, 1, 2, 2, 2, 5], false, [17, 17, 14, 14, 14, 9, 9, 8, 23], 45)
  , ([0, 0, 1, 1, 1, 2, 2, 2, 6], false, [21, 21, 18, 18, 18, 13, 14, 11, 13], 59)
  , ([0, 0, 1, 1, 1, 2, 2, 3, 3], false, [15, 16, 12, 13, 12, 9, 9, 20, 20], 43)
  , ([0, 0, 1, 1, 1, 2, 2, 3, 4], false, [16, 15, 14, 13, 13, 6, 6, 18, 19], 40)
  , ([0, 0, 1, 1, 1, 2, 2, 3, 5], false, [15, 15, 12, 12, 12, 10, 10, 22, 18], 43)
  , ([0, 0, 1, 1, 1, 2, 2, 3, 6], false, [19, 19, 15, 15, 15, 9, 9, 23, 7], 49)
  , ([0, 0, 1, 1, 1, 2, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 1, 2, 2, 2, 2, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([0, 0, 1, 1, 2, 2, 2, 2, 3], false, [19, 19, 15, 14, 11, 11, 11, 11, 19], 49)
  , ([0, 0, 1, 1, 2, 2, 2, 2, 4], false, [15, 15, 16, 15, 12, 11, 11, 11, 23], 49)
  , ([0, 0, 1, 1, 2, 2, 2, 2, 5], false, [15, 15, 15, 14, 11, 10, 9, 9, 23], 44)
  , ([0, 0, 1, 1, 2, 2, 2, 2, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([0, 0, 1, 1, 2, 2, 2, 3, 3], false, [15, 14, 11, 13, 8, 8, 8, 19, 19], 40)
  , ([0, 0, 1, 1, 2, 2, 2, 3, 4], false, [15, 15, 10, 13, 7, 7, 7, 17, 19], 38)
  , ([0, 0, 1, 1, 2, 2, 2, 3, 5], false, [15, 15, 12, 12, 8, 8, 8, 20, 18], 40)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block25 : block25.all validEntry = true := by decide +kernel

def block26 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 0, 1, 1, 2, 2, 3, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 0, 1, 2, 2, 2, 2, 2, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([0, 0, 1, 2, 2, 2, 2, 2, 3], false, [19, 19, 15, 11, 11, 11, 11, 11, 19], 49)
  , ([0, 0, 1, 2, 2, 2, 2, 2, 4], false, [15, 15, 14, 13, 13, 12, 12, 10, 23], 49)
  , ([0, 0, 1, 2, 2, 2, 2, 2, 5], false, [15, 15, 11, 12, 11, 11, 11, 9, 23], 45)
  , ([0, 0, 1, 2, 2, 2, 2, 2, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([0, 0, 1, 2, 2, 2, 2, 3, 3], false, [15, 15, 14, 9, 9, 9, 9, 21, 18], 42)
  , ([0, 0, 2, 2, 2, 2, 2, 2, 2], true, [11, 11, 17, 17, 17, 17, 17, 16, 16], 34)
  , ([0, 0, 2, 2, 2, 2, 2, 2, 3], false, [19, 19, 12, 11, 11, 11, 11, 11, 19], 49)
  , ([0, 0, 2, 2, 2, 2, 2, 2, 4], false, [12, 15, 11, 11, 12, 12, 12, 12, 23], 46)
  , ([0, 0, 2, 2, 2, 2, 2, 2, 5], false, [15, 15, 12, 11, 11, 11, 9, 8, 23], 43)
  , ([0, 0, 2, 2, 2, 2, 2, 3, 3], false, [19, 19, 11, 11, 11, 11, 11, 19, 18], 49)
  , ([0, 1, 1, 1, 1, 1, 1, 1, 1], false, [19, 13, 13, 13, 13, 12, 12, 12, 11], 45)
  , ([0, 1, 1, 1, 1, 1, 1, 1, 2], false, [19, 15, 15, 15, 15, 12, 12, 12, 11], 50)
  , ([0, 1, 1, 1, 1, 1, 1, 1, 3], false, [15, 11, 11, 10, 12, 11, 11, 10, 17], 38)
  , ([0, 1, 1, 1, 1, 1, 1, 1, 4], false, [15, 11, 11, 10, 12, 11, 11, 10, 18], 39)
  , ([0, 1, 1, 1, 1, 1, 1, 1, 5], false, [19, 14, 14, 12, 12, 12, 12, 12, 15], 43)
  , ([0, 1, 1, 1, 1, 1, 1, 1, 6], false, [19, 15, 15, 15, 15, 12, 12, 12, 11], 50)
  , ([0, 1, 1, 1, 1, 1, 1, 2, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([0, 1, 1, 1, 1, 1, 1, 2, 3], false, [20, 12, 11, 11, 11, 14, 14, 7, 23], 44)
  , ([0, 1, 1, 1, 1, 1, 1, 2, 4], false, [19, 15, 15, 15, 15, 11, 11, 11, 19], 48)
  , ([0, 1, 1, 1, 1, 1, 1, 2, 5], false, [19, 15, 15, 14, 14, 11, 11, 11, 19], 45)
  , ([0, 1, 1, 1, 1, 1, 1, 2, 6], false, [23, 16, 16, 15, 17, 16, 15, 9, 7], 54)
  , ([0, 1, 1, 1, 1, 1, 1, 3, 3], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block26 : block26.all validEntry = true := by decide +kernel

def block27 : List (List Nat × Bool × List Nat × Nat) :=
  [([0, 1, 1, 1, 1, 1, 1, 3, 4], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 1, 1, 1, 1, 1, 1, 3, 5], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 45)
  , ([0, 1, 1, 1, 1, 1, 2, 2, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([0, 1, 1, 1, 1, 1, 2, 2, 3], false, [19, 15, 15, 15, 15, 15, 11, 11, 19], 49)
  , ([0, 1, 1, 1, 1, 1, 2, 2, 4], false, [19, 15, 15, 15, 15, 15, 11, 11, 19], 49)
  , ([0, 1, 1, 1, 1, 1, 2, 2, 5], false, [19, 15, 15, 15, 14, 14, 11, 11, 19], 48)
  , ([0, 1, 1, 1, 1, 1, 2, 2, 6], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([0, 1, 1, 1, 1, 1, 2, 3, 3], false, [14, 11, 11, 11, 13, 10, 8, 19, 18], 40)
  , ([0, 1, 1, 1, 1, 2, 2, 2, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([0, 1, 1, 1, 1, 2, 2, 2, 3], false, [19, 15, 15, 15, 14, 11, 11, 11, 19], 49)
  , ([0, 1, 1, 1, 1, 2, 2, 2, 4], false, [15, 12, 12, 12, 15, 10, 10, 10, 23], 45)
  , ([0, 1, 1, 1, 1, 2, 2, 2, 5], false, [19, 15, 15, 14, 14, 11, 11, 11, 19], 48)
  , ([0, 1, 1, 1, 1, 2, 2, 3, 3], false, [11, 11, 11, 11, 10, 10, 8, 21, 20], 40)
  , ([0, 1, 1, 1, 2, 2, 2, 2, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([0, 1, 1, 1, 2, 2, 2, 2, 3], false, [17, 15, 15, 15, 11, 11, 11, 11, 19], 48)
  , ([0, 1, 1, 2, 2, 2, 2, 2, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([0, 1, 1, 2, 2, 2, 2, 2, 3], false, [19, 19, 19, 11, 11, 11, 11, 11, 19], 52)
  , ([0, 1, 2, 2, 2, 2, 2, 2, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([0, 2, 2, 2, 2, 2, 2, 2, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([1, 1, 1, 1, 1, 1, 1, 1, 1], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([1, 1, 1, 1, 1, 1, 1, 1, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([1, 1, 1, 1, 1, 1, 1, 1, 3], false, [13, 13, 13, 13, 12, 12, 12, 11, 19], 45)
  , ([1, 1, 1, 1, 1, 1, 1, 1, 4], false, [13, 13, 13, 13, 12, 12, 12, 11, 19], 45)
  , ([1, 1, 1, 1, 1, 1, 1, 1, 5], false, [13, 13, 13, 13, 12, 12, 12, 11, 19], 45)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block27 : block27.all validEntry = true := by decide +kernel

def block28 : List (List Nat × Bool × List Nat × Nat) :=
  [([1, 1, 1, 1, 1, 1, 1, 2, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([1, 1, 1, 1, 1, 1, 1, 2, 3], false, [13, 13, 13, 13, 12, 12, 12, 11, 19], 45)
  , ([1, 1, 1, 1, 1, 1, 2, 2, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([1, 1, 1, 1, 1, 1, 2, 2, 3], false, [13, 13, 13, 13, 12, 12, 11, 11, 19], 45)
  , ([1, 1, 1, 1, 1, 2, 2, 2, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)
  , ([1, 1, 1, 1, 2, 2, 2, 2, 2], false, [15, 15, 15, 15, 15, 15, 15, 15, 15], 60)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma check_block28 : block28.all validEntry = true := by decide +kernel
def proofData : List (List Nat × Bool × List Nat × Nat) :=
  block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28

lemma certTest : proofData.all validEntry = true := by
  simp only [proofData, List.all_append, check_block0, check_block1, check_block2, check_block3, check_block4, check_block5, check_block6, check_block7, check_block8, check_block9, check_block10, check_block11, check_block12, check_block13, check_block14, check_block15, check_block16, check_block17, check_block18, check_block19, check_block20, check_block21, check_block22, check_block23, check_block24, check_block25, check_block26, check_block27, check_block28, Bool.and_self]

lemma enumerator_complete (s : List Nat) (lo budget : Nat)
    (htag : ∀ t ∈ s, t < 12)
    (hlo : ∀ t ∈ s, lo ≤ t)
    (hs : s.Pairwise (· ≤ ·))
    (hdef : (s.map deficit).sum ≤ budget) : s ∈ enumerator s.length lo budget := by
  induction s generalizing lo budget with
  | nil => simp [enumerator]
  | cons t tl ih =>
    have hb : deficit t ≤ budget := by simp at hdef; omega
    obtain ⟨hl, hs⟩ := List.pairwise_cons.mp hs
    simp only [List.length_cons, enumerator, List.mem_flatMap]
    refine ⟨t, List.mem_range.mpr (htag t (by simp)), ?_⟩
    rw [if_pos ⟨hlo t (by simp), hb⟩]
    apply List.mem_map.mpr
    refine ⟨tl, ih t (budget - deficit t) (fun u hu => htag u (by simp [hu])) hl hs ?_, rfl⟩
    simp at hdef
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma certCoverage : enumerator 9 0 32 = proofData.map Prod.fst := by decide +kernel

lemma checkedShapes (s : List Nat) (h : s ∈ enumerator 9 0 32) :
    s = exceptional ∨
    (∃ w T, validWeights (cCap s) (rCap s) w 16 25 T) ∨
    (∃ w T, validWeights (rCap s) (cCap s) w 20 20 T) := by
  rw [certCoverage] at h
  obtain ⟨⟨a, tr, w, T⟩, ha, rfl⟩ := List.mem_map.mp h
  have he := List.all_eq_true.mp certTest _ ha
  by_cases hx : a = exceptional
  · exact Or.inl hx
  · right
    cases tr
    · left
      exact ⟨w, T, validWeightsFast_sound _ _ _ _ _ _ (by simpa [validEntry, hx] using he)⟩
    · right
      exact ⟨w, T, validWeightsFast_sound _ _ _ _ _ _ (by simpa [validEntry, hx] using he)⟩

lemma costEligible {P Q : Type} [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (R : Fin 9 → Finset P) (C : Fin 9 → Finset Q)
    (Edge : P → Q → Prop) [DecidableRel Edge]
    (cover : ∀ p q, Edge p q ↔ ∃ i, p ∈ R i ∧ q ∈ C i)
    (deg : Nat) (degree : ∀ p, (Finset.univ.filter (Edge p)).card = deg)
    (Cbound : Fin 9 → Nat) (hb : ∀ i, (C i).card ≤ Cbound i) (p : P) :
    deg ≤ codeSum Cbound (fun i => decide (p ∈ R i)) := by
  have he : (Finset.univ.filter (Edge p)) =
      (Finset.univ.filter fun i : Fin 9 => p ∈ R i).biUnion C := by
    ext q
    simpa [Finset.mem_biUnion, cover, and_assoc]
  rw [← degree p, he]
  refine le_trans Finset.card_biUnion_le ?_
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro i _
  by_cases hp : p ∈ R i <;> simp [codeSum, hp, hb i]

lemma memberOccupation {P : Type} [Fintype P] [DecidableEq P]
    (R : Fin 9 → Finset P) (B : Fin 9 → Nat) (hR : ∀ i, (R i).card ≤ B i)
    (i : Fin 9) :
    (Finset.univ.filter fun p : P => decide (p ∈ R i) = true).card ≤ B i := by
  have he : (Finset.univ.filter fun p : P => decide (p ∈ R i) = true) = R i := by ext p; simp
  simpa [he] using hR i

lemma code_inj_of_distinct_neighbors {P Q : Type} [DecidableEq P] [DecidableEq Q]
    (R : Fin 9 → Finset P) (C : Fin 9 → Finset Q) (Edge : P → Q → Prop)
    (cover : ∀ p q, Edge p q ↔ ∃ i, p ∈ R i ∧ q ∈ C i)
    (distinct : ∀ p p', (∀ q, Edge p q ↔ Edge p' q) → p = p') :
    Function.Injective (fun p i => decide (p ∈ R i)) := by
  intro p p' h
  apply distinct p p'
  intro q
  have hmem (i : Fin 9) : p ∈ R i ↔ p' ∈ R i := by
    simpa only [decide_eq_true_eq] using congrArg (· = true) (congrFun h i) |>.to_iff
  simp only [cover, hmem]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma exCode : ∀ x : Fin 9 → Bool,
    20 ≤ codeSum (rCap exceptional) x →
    3 ≤ (Finset.univ.filter fun i => x i = true).card ∧
      ((Finset.univ.filter fun i => x i = true).card ≤ 3 → ¬ (x 7 = true ∧ x 8 = true)) := by
  decide +kernel

lemma exceptionImpossible {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (R : Fin 9 → Finset P) (C : Fin 9 → Finset Q)
    (Edge : P → Q → Prop) [DecidableRel Edge]
    (cover : ∀ p q, Edge p q ↔ ∃ i, p ∈ R i ∧ q ∈ C i)
    (point_deg : ∀ p, (Finset.univ.filter (Edge p)).card = 16)
    (line_deg : ∀ q, (Finset.univ.filter fun p => Edge p q).card = 20)
    (total_lines : Fintype.card Q = 20)
    (area : 400 ≤ ∑ i : Fin 9, (R i).card * (C i).card)
    (rB : ∀ i, (R i).card ≤ rCap exceptional i)
    (cB : ∀ i, (C i).card ≤ cCap exceptional i)
    (hCross : ∀ A B : Finset P, 2 ≤ A.card → 4 ≤ B.card → Disjoint A B →
      (∀ q : Q, (∃ p ∈ A, ¬ Edge p q) → ¬ ∃ p ∈ B, ¬ Edge p q) → False) : False := by
  let sel (q : Q) : Finset (Fin 9) := Finset.univ.filter fun i => q ∈ C i
  have he (q : Q) := exCode (fun i => decide (q ∈ C i))
    (costEligible C R (fun q p => Edge p q) (by intro q p; simpa [and_comm] using cover p q)
      20 line_deg _ rB q)
  have low (q : Q) : 3 ≤ (sel q).card := by simpa [sel] using (he q).1
  have hsum : (∑ q : Q, (sel q).card) = ∑ i : Fin 9, (C i).card := by
    simp only [sel, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_filter]
    congr 1
    ext q
    simp
  have capTotal : (∑ i : Fin 9, cCap exceptional i) = 60 := by decide
  have maxSum : (∑ i : Fin 9, (C i).card) ≤ 60 := by
    rw [← capTotal]
    exact Finset.sum_le_sum (fun i _ => cB i)
  have minSum : 60 ≤ ∑ q : Q, (sel q).card := by
    have hl := Finset.sum_le_sum (s := (Finset.univ : Finset Q)) (fun q _ => low q)
    simpa [total_lines] using hl
  have equalThree (q : Q) : (sel q).card = 3 := by
    by_contra hn
    have hq := low q
    have big : 3 < (sel q).card := by omega
    have hh := Finset.sum_lt_sum (s := (Finset.univ : Finset Q)) (fun s _ => low s) ⟨q, by simp, big⟩
    simp [total_lines] at hh
    omega
  have colExact (i : Fin 9) : (C i).card = cCap exceptional i := by
    by_contra hn
    have big : (C i).card < cCap exceptional i := lt_of_le_of_ne (cB i) hn
    have hh := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin 9))) (fun j _ => cB j) ⟨i, by simp, big⟩
    rw [capTotal] at hh
    omega
  have dc : Disjoint (C 7) (C 8) := by
    apply Finset.disjoint_left.mpr
    intro q h7 h8
    have htt := (he q).2
    simp only [decide_eq_true_eq] at htt
    exact htt (le_of_eq (equalThree q)) ⟨h7,h8⟩
  have c7 : (C 7).card = 10 := (colExact 7).trans (by decide)
  have c8 : (C 8).card = 10 := (colExact 8).trans (by decide)
  have dc_union : C 7 ∪ C 8 = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint dc, c7, c8, total_lines]
  have dr : Disjoint (R 7) (R 8) := by
    apply Finset.disjoint_left.mpr
    intro p hp7 hp8
    have hAll (q : Q) : Edge p q := by
      have hm : q ∈ C 7 ∪ C 8 := by rw [dc_union]; simp
      exact (Finset.mem_union.mp hm).elim
        (fun h => (cover p q).mpr ⟨7,hp7,h⟩) (fun h => (cover p q).mpr ⟨8,hp8,h⟩)
    have heall : Finset.univ.filter (Edge p) = Finset.univ := by ext q; simp [hAll q]
    have hdeg := point_deg p
    rw [heall, Finset.card_univ, total_lines] at hdeg
    omega
  have haBound (i : Fin 9) : (R i).card * (C i).card ≤
      (if i = 7 then (R 7).card * 10 else if i = 8 then (R 8).card * 10 else
        rCap exceptional i * cCap exceptional i) := by
    by_cases h7 : i = 7
    · subst i; simp [c7]
    by_cases h8 : i = 8
    · subst i; simpa [c8]
    simpa [h7,h8] using Nat.mul_le_mul (rB i) (cB i)
  have hab := le_trans area (Finset.sum_le_sum (fun i _ => haBound i))
  have ht : 7 ≤ (R 7).card + (R 8).card := by
    simp [Fin.sum_univ_succ, rCap, cCap, cap, caps, exceptional] at hab
    omega
  have hr7 : (R 7).card ≤ 4 := (rB 7).trans (by decide)
  have hr8 : (R 8).card ≤ 4 := (rB 8).trans (by decide)
  have hx (q : Q) (hh7 : ∃ p ∈ R 7, ¬ Edge p q) : ¬ ∃ p ∈ R 8, ¬ Edge p q := by
    rintro ⟨b,hb,hbne⟩
    obtain ⟨a,ha,hane⟩ := hh7
    have hu : q ∈ C 7 ∪ C 8 := by rw [dc_union]; simp
    exact (Finset.mem_union.mp hu).elim
      (fun hh => hane ((cover a q).mpr ⟨7, ha, hh⟩))
      (fun hh => hbne ((cover b q).mpr ⟨8, hb, hh⟩))
  by_cases h8 : 4 ≤ (R 8).card
  · exact hCross _ _ (by omega) h8 dr hx
  · exact hCross _ _ (by omega) (by omega) dr.symm (fun q hb ha => hx q ha hb)

lemma sortTags {n : Nat} (tag : Fin n → Nat) :
    ∃ e : Fin n ≃ Fin n, (List.ofFn (tag ∘ e)).Pairwise (· ≤ ·) := by
  let rel (i j : Fin n) : Bool := decide (tag i ≤ tag j)
  let l := (List.ofFn (fun i : Fin n => i)).mergeSort rel
  have hlen : l.length = n := by simp [l]
  have hd : l.Nodup := by
    apply (List.mergeSort_perm _ rel).nodup_iff.mpr
    exact List.nodup_ofFn_ofInjective (fun _ _ h => h)
  let e0 (i : Fin n) : Fin n := l.get (Fin.cast hlen.symm i)
  have hi : Function.Injective e0 := fun _ _ h => (Fin.cast_injective _).eq_iff.mp (hd.get_inj_iff.mp h)
  let e := Equiv.ofBijective e0 (Finite.injective_iff_bijective.mp hi)
  have he : List.ofFn (tag ∘ e) = l.map tag := by
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk hk'
      simp [e, e0, List.get_eq_getElem]
  refine ⟨e, he ▸ ?_⟩
  apply List.pairwise_map.mpr
  have hh : l.Pairwise (fun i j => rel i j = true) := by
    change ((List.ofFn (fun i : Fin n => i)).mergeSort rel).Pairwise _
    exact List.pairwise_mergeSort (le := rel)
      (fun a b c hab hbc => by simpa [rel] using le_trans (by simpa [rel] using hab : tag a ≤ tag b) (by simpa [rel] using hbc : tag b ≤ tag c))
      (fun a b => by simpa [rel] using le_total (tag a) (tag b)) _
  simpa [rel] using hh

lemma coverArea {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (R : Fin 9 → Finset P) (C : Fin 9 → Finset Q)
    (Edge : P → Q → Prop) [DecidableRel Edge]
    (cover : ∀ p q, Edge p q ↔ ∃ i, p ∈ R i ∧ q ∈ C i)
    (deg : Nat) (degree : ∀ p, (Finset.univ.filter (Edge p)).card = deg) :
    Fintype.card P * deg ≤ ∑ i : Fin 9, (R i).card * (C i).card := by
  let es : Finset (P × Q) := Finset.univ.filter fun pq => Edge pq.1 pq.2
  have he : es = Finset.univ.biUnion (fun i => (R i) ×ˢ (C i)) := by
    ext pq
    simp [es, Finset.mem_biUnion, cover]
  have hcard : es.card = Fintype.card P * deg := by
    rw [Finset.card_eq_sum_ones, show es = Finset.univ.filter (fun pq => Edge pq.1 pq.2) from rfl, Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ _ : P, deg := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, degree p]
      _ = _ := by simp
  rw [← hcard, he]
  simpa using Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin 9))) (t := fun i => (R i) ×ˢ (C i))

lemma cap_max : ∀ i : Fin 12, (cap i).1 * (cap i).2 ≤ 48 := by decide

lemma deficit_total (s : List Nat) (htag : ∀ t ∈ s, t < 12) :
    (s.map deficit).sum + (s.map (fun t => (cap t).1 * (cap t).2)).sum = 48 * s.length := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have hb : (cap a).1 * (cap a).2 ≤ 48 := cap_max ⟨a, htag a (by simp)⟩
    specialize ih (fun t ht => htag t (by simp [ht]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    simp only [deficit] at ih ⊢
    omega

lemma noNineAbstract {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (R : Fin 9 → Finset P) (C : Fin 9 → Finset Q)
    (Edge : P → Q → Prop) [DecidableRel Edge]
    (cover : ∀ p q, Edge p q ↔ ∃ i, p ∈ R i ∧ q ∈ C i)
    (point_deg : ∀ p, (Finset.univ.filter (Edge p)).card = 16)
    (line_deg : ∀ q, (Finset.univ.filter fun p => Edge p q).card = 20)
    (total_points : Fintype.card P = 25) (total_lines : Fintype.card Q = 20)
    (distinctP : ∀ p p', (∀ q, Edge p q ↔ Edge p' q) → p = p')
    (distinctQ : ∀ q q', (∀ p, Edge p q ↔ Edge p q') → q = q')
    (hTag : ∀ i, ∃ t : Nat, t < 12 ∧ (R i).card ≤ (cap t).1 ∧ (C i).card ≤ (cap t).2)
    (hCross : ∀ A B : Finset P, 2 ≤ A.card → 4 ≤ B.card → Disjoint A B →
      (∀ q : Q, (∃ p ∈ A, ¬ Edge p q) → ¬ ∃ p ∈ B, ¬ Edge p q) → False) : False := by
  classical
  choose tag tag_lt pr pc using hTag
  obtain ⟨e, he⟩ := sortTags tag
  let rs := R ∘ e
  let cs := C ∘ e
  let tags := tag ∘ e
  let s := List.ofFn tags
  have hcover (p : P) (q : Q) : Edge p q ↔ ∃ i, p ∈ rs i ∧ q ∈ cs i := by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := (cover p q).mp h
      exact ⟨e.symm i, by simpa [rs,cs] using hi⟩
    · rintro ⟨i, hi⟩
      exact (cover p q).mpr ⟨e i, hi⟩
  have hcovFlip (q : Q) (p : P) : Edge p q ↔ ∃ i, q ∈ cs i ∧ p ∈ rs i := by
    simpa [and_comm] using hcover p q
  have hr (i : Fin 9) : rCap s i = (cap (tags i)).1 := by
    simp only [rCap, s, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
  have hc (i : Fin 9) : cCap s i = (cap (tags i)).2 := by
    simp only [cCap, s, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
  have hb (i : Fin 9) : (rs i).card ≤ rCap s i := by rw [hr]; exact pr _
  have hd (i : Fin 9) : (cs i).card ≤ cCap s i := by rw [hc]; exact pc _
  have harea : 400 ≤ ∑ i : Fin 9, (rs i).card * (cs i).card := by
    have h := coverArea rs cs Edge hcover 16 point_deg
    simpa [total_points] using h
  have hcaparea : 400 ≤ ∑ i : Fin 9, (cap (tags i)).1 * (cap (tags i)).2 := by
    exact le_trans harea (Finset.sum_le_sum (fun i _ => by rw [← hr, ← hc]; exact Nat.mul_le_mul (hb i) (hd i)))
  have ha : 400 ≤ (s.map (fun t => (cap t).1 * (cap t).2)).sum := by
    change 400 ≤ ((List.ofFn tags).map (fun t => (cap t).1 * (cap t).2)).sum
    rw [List.map_ofFn, List.sum_ofFn]
    exact hcaparea
  have hlt : ∀ t ∈ s, t < 12 := by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact tag_lt _
  have hdef := deficit_total s hlt
  have hslen : s.length = 9 := by simp [s]
  rw [hslen] at hdef
  have hle : (s.map deficit).sum ≤ 32 := by omega
  have hm := enumerator_complete s 0 32 hlt (by simp) he hle
  rw [hslen] at hm
  rcases checkedShapes s hm with hx | ⟨w,T,hw⟩ | ⟨w,T,hw⟩
  · rw [hx] at hb hd
    exact exceptionImpossible rs cs Edge hcover point_deg line_deg total_lines harea hb hd hCross
  · unfold validWeights at hw
    have hn := needSum_sound (cCap s) (rCap s) (fun i => (w[i.val]?).getD 0) 16 T
      (fun p i => decide (p ∈ rs i))
      (code_inj_of_distinct_neighbors rs cs Edge hcover distinctP)
      (costEligible rs cs Edge hcover 16 point_deg _ hd)
      (memberOccupation rs _ hb)
    rw [total_points] at hn
    exact Nat.not_lt_of_ge hn hw
  · unfold validWeights at hw
    have hn := needSum_sound (rCap s) (cCap s) (fun i => (w[i.val]?).getD 0) 20 T
      (fun q i => decide (q ∈ cs i))
      (code_inj_of_distinct_neighbors cs rs (fun q p => Edge p q) hcovFlip distinctQ)
      (costEligible cs rs (fun q p => Edge p q) hcovFlip 20 line_deg _ hb)
      (memberOccupation cs _ hd)
    rw [total_lines] at hn
    exact Nat.not_lt_of_ge hn hw

abbrev KPoint := Fin 5 × Fin 5
abbrev KLine := Fin 6 × Fin 5

def kKeep (l : KLine) : Nat :=
  ([32472030, 31389629, 29224827, 24895223, 16236015, 16510910, 31973245, 31407867, 29293047, 25032655, 25083774, 16644861, 32241147, 30928855, 29319087, 28833534, 25128445, 16703451, 32358327, 31193967, 31317502, 29081565, 24640443, 16742263, 32435951, 33554400, 33553439, 33522687, 32538623, 1048575][5*l.1.val + l.2.val]?).getD 0

def kBit (p : KPoint) : Nat := 5*p.1.val + p.2.val

def kPop5 (m : Nat) : Nat := ((2990070413 * 2^64 + 2794556838 * 2^32 + 2439582792) >>> (3*(m % 32))) % 8

def kPop25 (m : Nat) : Nat :=
  kPop5 m + kPop5 (m >>> 5) + kPop5 (m >>> 10) + kPop5 (m >>> 15) + kPop5 (m >>> 20)

def kEnvelope (c : Nat) : Nat :=
  ([0,20,16,13,11,9,8,6,5,4,4,3,2,2,1,1,1][c]?).getD 0

def kCanonical : List KLine := [(1,1), (1,2), (1,3), (1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)]

def kGuard (ls : List KLine) (m n : Nat) : Bool :=
  if m = 0 ∨ n + ls.length = 0 ∨ kPop25 m ≤ kEnvelope (n + ls.length) then true
  else match ls with
    | [] => false
    | l :: tl => kGuard tl m n && kGuard tl (m &&& kKeep l) (n+1)

lemma kGuardStep (l : KLine) (ls : List KLine) (m n : Nat)
    (h0 : kGuard ls m n = true) (h1 : kGuard ls (m &&& kKeep l) (n+1) = true) :
    kGuard (l::ls) m n = true := by simp [kGuard, h0, h1]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_0 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 33554431 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_1 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 16644861 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_0 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 33554431 0 = true := kGuardStep _ _ _ _ kg5_0 kg5_1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_2 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 25032655 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_3 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 8254157 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_1 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 25032655 1 = true := kGuardStep _ _ _ _ kg5_2 kg5_3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg3_0 : kGuard [(1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 33554431 0 = true := kGuardStep _ _ _ _ kg4_0 kg4_1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_4 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 29293047 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_5 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 12384501 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_2 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 29293047 1 = true := kGuardStep _ _ _ _ kg5_4 kg5_5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_6 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 20771271 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_7 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 3993797 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_3 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 20771271 2 = true := kGuardStep _ _ _ _ kg5_6 kg5_7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg3_1 : kGuard [(1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 29293047 1 = true := kGuardStep _ _ _ _ kg4_2 kg4_3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg2_0 : kGuard [(1,3), (1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 33554431 0 = true := kGuardStep _ _ _ _ kg3_0 kg3_1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_8 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 31407867 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_9 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 14498553 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_4 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 31407867 1 = true := kGuardStep _ _ _ _ kg5_8 kg5_9

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_10 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 22886091 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_11 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 6107849 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_5 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 22886091 2 = true := kGuardStep _ _ _ _ kg5_10 kg5_11

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg3_2 : kGuard [(1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 31407867 1 = true := kGuardStep _ _ _ _ kg4_4 kg4_5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_12 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 27146483 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_13 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 10238193 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_6 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 27146483 2 = true := kGuardStep _ _ _ _ kg5_12 kg5_13

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_14 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 18624707 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_15 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 1847489 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_7 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 18624707 3 = true := kGuardStep _ _ _ _ kg5_14 kg5_15

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg3_3 : kGuard [(1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 27146483 2 = true := kGuardStep _ _ _ _ kg4_6 kg4_7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg2_1 : kGuard [(1,3), (1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 31407867 1 = true := kGuardStep _ _ _ _ kg3_2 kg3_3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg1_0 : kGuard [(1,2), (1,3), (1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 33554431 0 = true := kGuardStep _ _ _ _ kg2_0 kg2_1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_16 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 31973245 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_17 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 15063677 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_8 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 31973245 1 = true := kGuardStep _ _ _ _ kg5_16 kg5_17

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_18 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 23451469 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_19 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 6672973 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_9 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 23451469 2 = true := kGuardStep _ _ _ _ kg5_18 kg5_19

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg3_4 : kGuard [(1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 31973245 1 = true := kGuardStep _ _ _ _ kg4_8 kg4_9

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_20 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 27711861 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_21 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 10803317 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_10 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 27711861 2 = true := kGuardStep _ _ _ _ kg5_20 kg5_21

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_22 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 19190085 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_23 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 2412613 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_11 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 19190085 3 = true := kGuardStep _ _ _ _ kg5_22 kg5_23

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg3_5 : kGuard [(1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 27711861 2 = true := kGuardStep _ _ _ _ kg4_10 kg4_11

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg2_2 : kGuard [(1,3), (1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 31973245 1 = true := kGuardStep _ _ _ _ kg3_4 kg3_5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_24 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 29826681 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_25 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 12917369 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_12 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 29826681 2 = true := kGuardStep _ _ _ _ kg5_24 kg5_25

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_26 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 21304905 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_27 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 4526665 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_13 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 21304905 3 = true := kGuardStep _ _ _ _ kg5_26 kg5_27

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg3_6 : kGuard [(1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 29826681 2 = true := kGuardStep _ _ _ _ kg4_12 kg4_13

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_28 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 25565297 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_29 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 8657009 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_14 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 25565297 3 = true := kGuardStep _ _ _ _ kg5_28 kg5_29

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_30 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 17043521 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg5_31 : kGuard [(2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 266305 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg4_15 : kGuard [(2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 17043521 4 = true := kGuardStep _ _ _ _ kg5_30 kg5_31

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg3_7 : kGuard [(1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 25565297 3 = true := kGuardStep _ _ _ _ kg4_14 kg4_15

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg2_3 : kGuard [(1,3), (1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 29826681 2 = true := kGuardStep _ _ _ _ kg3_6 kg3_7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg1_1 : kGuard [(1,2), (1,3), (1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 31973245 1 = true := kGuardStep _ _ _ _ kg2_2 kg2_3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma kg0_0 : kGuard [(1,1), (1,2), (1,3), (1,4), (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (3,3), (3,4), (4,1), (4,2), (4,3), (4,4)] 33554431 0 = true := kGuardStep _ _ _ _ kg1_0 kg1_1

lemma kCanonical_sound : kGuard kCanonical 33554431 0 = true := kg0_0
lemma kPop5_spec (m : Nat) : kPop5 m = ∑ i : Fin 5, if m.testBit i.val then 1 else 0 := by
  have ht : ∀ u : Fin 32, kPop5 u.val = ∑ i : Fin 5, if u.val.testBit i.val then 1 else 0 := by decide +kernel
  have hs : kPop5 m = kPop5 (m % 32) := by simp [kPop5]
  rw [hs]
  refine (ht ⟨m % 32, Nat.mod_lt _ (by decide)⟩).trans ?_
  have hb (i : Fin 5) : (m % 32).testBit i.val = m.testBit i.val := by
    have he := Nat.testBit_mod_two_pow m 5 i.val
    simpa [i.isLt] using he
  simp only [hb]

lemma kPop25_spec (m : Nat) :
    (Finset.univ.filter fun p : KPoint => m.testBit (kBit p) = true).card = kPop25 m := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  have he (i : Fin 5) : (∑ j : Fin 5, if m.testBit (kBit (i,j)) = true then 1 else 0) =
      kPop5 (m >>> (5*i.val)) := by
    simp only [kPop5_spec, Nat.testBit_shiftRight, kBit]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  simp_rw [he]
  unfold kPop25
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [Nat.add_assoc]

lemma kKeep_spec : ∀ p : KPoint, ∀ l : KLine, (kKeep l).testBit (kBit p) = true ↔ geoOff p l := by
  unfold geoOff
  decide +kernel

lemma kEnvCert : ∀ c : Fin 17, 0 < c.val →
    ∃ t : Fin 12, kEnvelope c.val ≤ (cap t.val).1 ∧ c.val ≤ (cap t.val).2 := by decide +kernel

lemma kGuardEarly (ls : List KLine) (m n : Nat)
    (R : Finset KPoint) (F : Finset KLine)
    (hR : R.Nonempty)
    (hpos : 0 < n + F.card) (hMax : n + ls.length ≤ 16)
    (hmem : ∀ l ∈ F, l ∈ ls)
    (hrow : ∀ p ∈ R, m.testBit (kBit p) = true)
    (early : m = 0 ∨ n + ls.length = 0 ∨ kPop25 m ≤ kEnvelope (n + ls.length)) :
    ∃ t : Nat, t < 12 ∧ R.card ≤ (cap t).1 ∧ n + F.card ≤ (cap t).2 := by
  have hc : F.card ≤ ls.length := by
    have hb : F ⊆ ls.toFinset := by intro l hl; exact List.mem_toFinset.mpr (hmem l hl)
    exact le_trans (Finset.card_le_card hb) (List.toFinset_card_le ls)
  have hn : n + F.card ≤ n + ls.length := by omega
  have hsize : R.card ≤ kPop25 m := by
    rw [← kPop25_spec]
    exact Finset.card_le_card fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrow p hp⟩
  have hz : m ≠ 0 := by
    obtain ⟨p,hp⟩ := hR
    intro H
    have hh := hrow p hp
    simp [H] at hh
  have hnpos : 0 < n + ls.length := by omega
  rcases early with h | h | hh
  · exact (hz h).elim
  · omega
  · obtain ⟨t, hrt, hct⟩ := kEnvCert ⟨n+ls.length, by omega⟩ hnpos
    exact ⟨t.val,t.isLt,(hsize.trans hh).trans hrt, hn.trans hct⟩

lemma kGuardSound (ls : List KLine) (m n : Nat)
    (R : Finset KPoint) (F : Finset KLine)
    (ok : kGuard ls m n = true) (hR : R.Nonempty)
    (hpos : 0 < n + F.card) (hMax : n + ls.length ≤ 16)
    (hmem : ∀ l ∈ F, l ∈ ls)
    (hrow : ∀ p ∈ R, m.testBit (kBit p) = true)
    (hoff : ∀ p ∈ R, ∀ l ∈ F, geoOff p l) :
    ∃ t : Nat, t < 12 ∧ R.card ≤ (cap t).1 ∧ n + F.card ≤ (cap t).2 := by
  induction ls generalizing m n F with
  | nil =>
    by_cases early : m = 0 ∨ n + ([] : List KLine).length = 0 ∨ kPop25 m ≤ kEnvelope (n + ([] : List KLine).length)
    · exact kGuardEarly [] m n R F hR hpos hMax hmem hrow early
    · have hFalse : kGuard [] m n = false := by rw [kGuard, ite_eq_right early]
      rw [hFalse] at ok
      cases ok
  | cons l tl ih =>
    by_cases early : m = 0 ∨ n + (l::tl).length = 0 ∨ kPop25 m ≤ kEnvelope (n + (l::tl).length)
    · exact kGuardEarly (l::tl) m n R F hR hpos hMax hmem hrow early
    have hp : (kGuard tl m n && kGuard tl (m &&& kKeep l) (n+1)) = true := by
      simpa only [kGuard, ite_eq_right early] using ok
    obtain ⟨h0,h1⟩ : kGuard tl m n = true ∧ kGuard tl (m &&& kKeep l) (n+1) = true := by
      simpa only [Bool.and_eq_true] using hp
    by_cases hzF : l ∈ F
    · have hcard : (n+1) + (F.erase l).card = n + F.card := by
        rw [Finset.card_erase_of_mem hzF]
        have := Finset.card_pos.mpr ⟨l,hzF⟩
        omega
      have htl : ∀ c ∈ F.erase l, c ∈ tl := by
        intro c hc
        obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hc
        exact (List.mem_cons.mp (hmem c hm)).resolve_left hn
      have hrow' : ∀ p ∈ R, (m &&& kKeep l).testBit (kBit p) = true := by
        intro p hp
        rw [Nat.testBit_and, hrow p hp, (kKeep_spec p l).mpr (hoff p hp l hzF)]
        rfl
      obtain ⟨t, hlt, hr, hc⟩ := ih (m &&& kKeep l) (n+1) (F.erase l) h1
        (by rwa [hcard]) (by simp at hMax; omega) htl hrow'
        (fun p hp c hc => hoff p hp c (Finset.mem_of_mem_erase hc))
      exact ⟨t,hlt,hr,by simpa only [hcard] using hc⟩
    · have htl : ∀ c ∈ F, c ∈ tl := by
        intro c hc
        exact (List.mem_cons.mp (hmem c hc)).resolve_left (fun h => hzF (h ▸ hc))
      exact ih m n F h0 hpos (by simp at hMax; omega) htl hrow hoff

lemma kCanonicalMem : ∀ l : KLine, 1 ≤ l.1.val → l.1.val ≤ 4 → l.2 ≠ 0 → l ∈ kCanonical := by decide +kernel

lemma kCanonicalRow : ∀ p : KPoint, (33554431 : Nat).testBit (kBit p) = true := by decide +kernel

lemma geoCapCanonical (R : Finset KPoint) (F : Finset KLine)
    (hR : R.Nonempty) (hF : F.Nonempty)
    (hAct : ∀ l ∈ F, 1 ≤ l.1.val ∧ l.1.val ≤ 4 ∧ l.2 ≠ 0)
    (off : ∀ p ∈ R, ∀ l ∈ F, geoOff p l) :
    ∃ t : Nat, t < 12 ∧ R.card ≤ (cap t).1 ∧ F.card ≤ (cap t).2 := by
  simpa only [zero_add] using kGuardSound kCanonical 33554431 0 R F kCanonical_sound hR
    (by simpa using Finset.card_pos.mpr hF) (by decide)
    (fun l hl => kCanonicalMem l (hAct l hl).1 (hAct l hl).2.1 (hAct l hl).2.2)
    (fun p _ => kCanonicalRow p) off
def geoPointMap (a b : Fin 6) (p : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  (geoTag b p, geoTag a p)

def geoDirVec (t : Fin 6) : Fin 5 × Fin 5 :=
  if t.val = 5 then (0,1) else (1,Fin.ofNat 5 t.val)

def geoDirMap (a b t : Fin 6) : Fin 6 :=
  let v := geoPointMap a b (geoDirVec t)
  if v.1 = 0 then 5 else Fin.ofNat 6 ((v.2.val * v.1.val ^ 3) % 5)

def geoBasePoint (l : Fin 6 × Fin 5) : Fin 5 × Fin 5 :=
  if l.1.val = 5 then (l.2,0) else (0,l.2)

def geoLineMap (a b : Fin 6) (l : Fin 6 × Fin 5) : Fin 6 × Fin 5 :=
  let t := geoDirMap a b l.1
  (t, geoTag t (geoPointMap a b (geoBasePoint l)))

set_option maxHeartbeats 0 in
lemma geoDirMap_out : ∀ a b t : Fin 6, a ≠ b →
    (geoDirMap a b t = 0 ↔ t = a) ∧ (geoDirMap a b t = 5 ↔ t = b) := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma geoMapHit : ∀ (a b : Fin 6) (p : Fin 5 × Fin 5) (l : Fin 6 × Fin 5),
    a ≠ b →
    (geoTag (geoLineMap a b l).1 (geoPointMap a b p) = (geoLineMap a b l).2 ↔
      geoTag l.1 p = l.2) := by
  decide +kernel

lemma geoMapOff (a b : Fin 6) (hab : a ≠ b) (p : Fin 5 × Fin 5) (l : Fin 6 × Fin 5) :
    geoOff (geoPointMap a b p) (geoLineMap a b l) ↔ geoOff p l := by
  have hh := not_congr (geoMapHit a b p l hab)
  rw [← geoTag_off, ← geoTag_off, not_not, not_not] at hh
  exact hh

lemma geoPointMap_inj (a b : Fin 6) (hab : a ≠ b) : Function.Injective (geoPointMap a b) := by
  intro p q eq
  exact geoTags_inj a b p q hab (congrArg Prod.snd eq) (congrArg Prod.fst eq)

lemma geoLineMap_inj (a b : Fin 6) (hab : a ≠ b) : Function.Injective (geoLineMap a b) := by
  intro l l' eq
  apply geoRawLineExt
  intro p
  rw [← geoMapHit a b p l hab, ← geoMapHit a b p l' hab, eq]

lemma geoCapFromCanonical
    (canonical : ∀ (R : Finset (Fin 5 × Fin 5)) (F : Finset (Fin 6 × Fin 5)),
      R.Nonempty → F.Nonempty →
      (∀ l ∈ F, l.1 ≠ 0 ∧ l.1 ≠ 5) →
      (∀ p ∈ R, ∀ l ∈ F, geoOff p l) →
      ∃ n : Nat, n < 12 ∧ R.card ≤ (geoCaps[n]?.getD (0,0)).1 ∧
        F.card ≤ (geoCaps[n]?.getD (0,0)).2)
    (d : Fin 4 → Fin 6) (hd : Function.Injective d)
    (R : Finset (Fin 5 × Fin 5)) (C : Finset (Fin 4 × Fin 5))
    (hr : R.Nonempty) (hc : C.Nonempty)
    (hoff : ∀ p ∈ R, ∀ l ∈ C, geoOff p (d l.1,l.2)) :
    ∃ n : Nat, n < 12 ∧ R.card ≤ (geoCaps[n]?.getD (0,0)).1 ∧
      C.card ≤ (geoCaps[n]?.getD (0,0)).2 := by
  let U := (Finset.univ : Finset (Fin 4)).image d
  have hU : U.card = 4 := by simp [U, Finset.card_image_of_injective _ hd]
  have hdiff : ((Finset.univ : Finset (Fin 6)) \ U).card = 2 := by simp [Finset.card_sdiff,hU]
  obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp hdiff
  have has : a ∉ U := by
    have hh : a ∈ ((Finset.univ : Finset (Fin 6)) \ U) := by
      rw [hs]
      simp
    exact (Finset.mem_sdiff.mp hh).2
  have hbs : b ∉ U := by
    have hh : b ∈ ((Finset.univ : Finset (Fin 6)) \ U) := by
      rw [hs]
      simp
    exact (Finset.mem_sdiff.mp hh).2
  let f := fun l : Fin 4 × Fin 5 => (d l.1,l.2)
  have hf : Function.Injective f := by
    intro l l' eq
    exact Prod.ext (hd (congrArg (fun z : Fin 6 × Fin 5 => z.1) eq))
      (congrArg (fun z : Fin 6 × Fin 5 => z.2) eq)
  let R' := R.image (geoPointMap a b)
  let F' := C.image (geoLineMap a b ∘ f)
  have hR' : R'.card = R.card := Finset.card_image_of_injective _ (geoPointMap_inj a b hab)
  have hF' : F'.card = C.card := Finset.card_image_of_injective _ ((geoLineMap_inj a b hab).comp hf)
  have hr' : R'.Nonempty := hr.image _
  have hf' : F'.Nonempty := hc.image _
  have hout : ∀ l ∈ F', l.1 ≠ 0 ∧ l.1 ≠ 5 := by
    intro l hl
    change l ∈ C.image (geoLineMap a b ∘ f) at hl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    have H := geoDirMap_out a b (d j.1) hab
    have Hj : d j.1 ∈ U := Finset.mem_image_of_mem d (Finset.mem_univ _)
    exact ⟨fun h => has ((H.1.mp h) ▸ Hj), fun h => hbs ((H.2.mp h) ▸ Hj)⟩
  have ho : ∀ p ∈ R', ∀ l ∈ F', geoOff p l := by
    intro p hp l hl
    change p ∈ R.image (geoPointMap a b) at hp
    change l ∈ C.image (geoLineMap a b ∘ f) at hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    exact (geoMapOff a b hab i (f j)).mpr (hoff i hi j hj)
  simpa only [hR',hF'] using canonical R' F' hr' hf' hout ho
def geoSub (a b : Fin 5) : Fin 5 :=
  ⟨(a.val + 5 - b.val) % 5, Nat.mod_lt _ (by decide)⟩

def geoTranslateP (c p : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  (geoSub p.1 c.1, geoSub p.2 c.2)

def geoTranslateL (c : Fin 5 × Fin 5) (l : Fin 6 × Fin 5) : Fin 6 × Fin 5 :=
  (l.1,geoSub l.2 (geoTag l.1 c))

set_option maxHeartbeats 0 in
lemma geoSub_inj : ∀ (c : Fin 5), Function.Injective (fun a : Fin 5 => geoSub a c) := by
  change ∀ c a b : Fin 5, (geoSub a c = geoSub b c) → a = b
  decide +kernel

lemma geoTranslateP_inj (c : Fin 5 × Fin 5) : Function.Injective (geoTranslateP c) := by
  intro p q eq
  exact Prod.ext (geoSub_inj c.1 (congrArg Prod.fst eq)) (geoSub_inj c.2 (congrArg Prod.snd eq))

lemma geoTranslateL_inj (c : Fin 5 × Fin 5) : Function.Injective (geoTranslateL c) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ eq
  have ha : a = a' := congrArg Prod.fst eq
  subst a'
  exact Prod.ext rfl (geoSub_inj (geoTag a c) (congrArg Prod.snd eq))

set_option maxHeartbeats 0 in
lemma geoTranslate_zero : ∀ c : Fin 5 × Fin 5, geoTranslateP c c = (0,0) := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma geoTranslateHit : ∀ (c p : Fin 5 × Fin 5) (l : Fin 6 × Fin 5),
    (geoTag (geoTranslateL c l).1 (geoTranslateP c p) = (geoTranslateL c l).2 ↔
      geoTag l.1 p = l.2) := by
  decide +kernel

lemma geoTranslateOff (c p : Fin 5 × Fin 5) (l : Fin 6 × Fin 5) :
    geoOff (geoTranslateP c p) (geoTranslateL c l) ↔ geoOff p l := by
  have hh := not_congr (geoTranslateHit c p l)
  rw [← geoTag_off, ← geoTag_off, not_not, not_not] at hh
  exact hh

lemma geoCanonicalFromPointed
    (canonical : ∀ (R : Finset (Fin 5 × Fin 5)) (F : Finset (Fin 6 × Fin 5)),
      (0,0) ∈ R → F.Nonempty →
      (∀ l ∈ F, 1 ≤ l.1.val ∧ l.1.val ≤ 4 ∧ l.2 ≠ 0) →
      (∀ p ∈ R, ∀ l ∈ F, geoOff p l) →
      ∃ n : Nat, n < 12 ∧ R.card ≤ (geoCaps[n]?.getD (0,0)).1 ∧
        F.card ≤ (geoCaps[n]?.getD (0,0)).2)
    (R : Finset (Fin 5 × Fin 5)) (F : Finset (Fin 6 × Fin 5))
    (hr : R.Nonempty) (hf : F.Nonempty)
    (hact : ∀ l ∈ F, l.1 ≠ 0 ∧ l.1 ≠ 5)
    (hoff : ∀ p ∈ R, ∀ l ∈ F, geoOff p l) :
    ∃ n : Nat, n < 12 ∧ R.card ≤ (geoCaps[n]?.getD (0,0)).1 ∧
      F.card ≤ (geoCaps[n]?.getD (0,0)).2 := by
  obtain ⟨c,hc⟩ := hr
  let R' := R.image (geoTranslateP c)
  let F' := F.image (geoTranslateL c)
  have hc' : (0,0) ∈ R' := Finset.mem_image.mpr ⟨c,hc,geoTranslate_zero c⟩
  have hf' : F'.Nonempty := hf.image _
  have hR' : R'.card = R.card := Finset.card_image_of_injective _ (geoTranslateP_inj c)
  have hF' : F'.card = F.card := Finset.card_image_of_injective _ (geoTranslateL_inj c)
  have ho : ∀ p ∈ R', ∀ l ∈ F', geoOff p l := by
    intro p hp l hl
    change p ∈ R.image (geoTranslateP c) at hp
    change l ∈ F.image (geoTranslateL c) at hl
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    exact (geoTranslateOff c i j).mpr (hoff i hi j hj)
  have ha : ∀ l ∈ F', 1 ≤ l.1.val ∧ l.1.val ≤ 4 ∧ l.2 ≠ 0 := by
    intro l hl
    have H := ho (0,0) hc' l hl
    change l ∈ F.image (geoTranslateL c) at hl
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨hn1,hn5⟩ := hact j hj
    have h1 : j.1.val ≠ 0 := fun h => hn1 (Fin.ext h)
    have h5 : j.1.val ≠ 5 := fun h => hn5 (Fin.ext h)
    have h6 := j.1.isLt
    refine ⟨by change 1 ≤ j.1.val; omega, by change j.1.val ≤ 4; omega, ?_⟩
    intro hz
    simp [geoOff, geoTranslateL, h5, show (geoSub j.2 (geoTag j.1 c)) = 0 from hz] at H
  simpa only [hR',hF'] using canonical R' F' hc' hf' ha ho
lemma geoComplete
    (d : Fin 4 → Fin 6) (hd : Function.Injective d)
    (k : ℕ) (rows : Fin k → (Fin 5 × Fin 5) → Prop)
    (cols : Fin k → (Fin 4 × Fin 5) → Prop)
    (cov : ∀ (p : Fin 5 × Fin 5) (l : Fin 4 × Fin 5),
      geoOff p (d l.1,l.2) ↔ ∃ i : Fin k, rows i p ∧ cols i l) :
    10 ≤ k := by
  classical
  by_contra hn
  have hk : k ≤ 9 := by omega
  let r (i : Fin 9) : Finset (Fin 5 × Fin 5) :=
    if hi : i.val < k then Finset.univ.filter (rows ⟨i.val,hi⟩) else ∅
  let c (i : Fin 9) : Finset (Fin 4 × Fin 5) :=
    if hi : i.val < k then Finset.univ.filter (cols ⟨i.val,hi⟩) else ∅
  let R (i : Fin 9) : Finset (Fin 5 × Fin 5) := if (c i).Nonempty then r i else ∅
  let C (i : Fin 9) : Finset (Fin 4 × Fin 5) := if (r i).Nonempty then c i else ∅
  let E := fun (p : Fin 5 × Fin 5) (l : Fin 4 × Fin 5) => geoOff p (d l.1,l.2)
  have hc : ∀ p l, E p l ↔ ∃ i : Fin 9, p ∈ R i ∧ l ∈ C i := by
    intro p l
    constructor
    · intro h
      obtain ⟨i,hi,hj⟩ := (cov p l).mp h
      let j : Fin 9 := ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
      have hir : p ∈ r j := by simp [r,j,i.isLt,hi]
      have hic : l ∈ c j := by simp [c,j,i.isLt,hj]
      have hnr : (r j).Nonempty := ⟨p,hir⟩
      have hnc : (c j).Nonempty := ⟨l,hic⟩
      exact ⟨j, by simp [R,C,hir,hic,hnr,hnc]⟩
    · rintro ⟨i,hi,hj⟩
      by_cases hlt : i.val < k
      · apply (cov p l).mpr
        refine ⟨⟨i.val,hlt⟩, ?_, ?_⟩
        · have hh : p ∈ r i := by
            by_cases h : (c i).Nonempty
            · simpa [R,h] using hi
            · simp [R,h] at hi
          simpa [r,hlt] using hh
        · have hh : l ∈ c i := by
            by_cases h : (r i).Nonempty
            · simpa [C,h] using hj
            · simp [C,h] at hj
          simpa [c,hlt] using hh
      · simp [R,c,hlt] at hi
  have ht (i : Fin 9) : ∃ t : Nat, t < 12 ∧ (R i).card ≤ (cap t).1 ∧ (C i).card ≤ (cap t).2 := by
    by_cases hr : (r i).Nonempty
    · by_cases hh : (c i).Nonempty
      · have hr' : (R i).Nonempty := by simpa [R,hh] using hr
        have hc' : (C i).Nonempty := by simpa [C,hr] using hh
        exact geoCapFromCanonical (geoCanonicalFromPointed (fun rr ff hh hff ha ho => geoCapCanonical rr ff ⟨_,hh⟩ hff ha ho)) d hd (R i) (C i) hr' hc' (fun p hp l hl => (hc p l).mpr ⟨i,hp,hl⟩)
      · have hzero : c i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hh
        refine ⟨0, by decide, ?_, ?_⟩
        · simp [R,hh]
        · simp [C,hzero]
    · have hzero : r i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hr
      refine ⟨0, by decide, ?_, ?_⟩
      · simp [R,hzero]
      · simp [C,hr]
  exact noNineAbstract R C E hc (fun p => geoPointDeg d p) (fun l => geoLineDeg d l)
    (by decide) (by decide) (geoPointExt d hd) (geoLineExt d hd) ht (geoCross d hd)

end PEqualNP.Outside.L_meta_134757

theorem PEqualNP.Outside.L_meta_134757 : ∀ (d : Fin 4 → Fin 6), (∀ i j, d i = d j → i = j) →
  ∀ (k : Nat) (rows : Fin k → (Fin 5 × Fin 5) → Prop)
    (cols : Fin k → (Fin 4 × Fin 5) → Prop),
    (∀ (p : Fin 5 × Fin 5) (l : Fin 4 × Fin 5),
      (if (d l.1).val = 5 then p.1 ≠ l.2
       else p.2.val ≠ ((d l.1).val * p.1.val + l.2.val) % 5) ↔
      ∃ i : Fin k, rows i p ∧ cols i l) →
    10 ≤ k := by
  exact PEqualNP.Outside.L_meta_134757.geoComplete
