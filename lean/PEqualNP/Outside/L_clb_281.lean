import PEqualNP.Defs
import Mathlib.Data.List.GetD

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_clb_281

def edge (x : List Bool) (i : ℕ) (a b : Bool) : Bool :=
  x.getD (4*i + 2*a.toNat + b.toNat) false

def Feas (x : List Bool) (n : ℕ) (b : Bool) : Prop :=
  ∃ a : ℕ → Bool, a n = b ∧ ∀ i < n, edge x i (a i) (a (i+1)) = false

lemma feas_zero (x : List Bool) (b : Bool) : Feas x 0 b :=
  ⟨fun _ => b, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩

lemma feas_succ (x : List Bool) (n : ℕ) (b : Bool) :
    Feas x (n+1) b ↔ ∃ c : Bool, Feas x n c ∧ edge x n c b = false := by
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨a n, ⟨a, rfl, fun i hi => he i (Nat.lt_succ_of_lt hi)⟩, ?_⟩
    rw [← ha]
    exact he n (Nat.lt_succ_self _)
  · rintro ⟨c, ⟨a, ha, he⟩, hc⟩
    let a' : ℕ → Bool := fun i => if i = n+1 then b else a i
    refine ⟨a', by simp [a'], ?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | e
    · have hnext : i+1 < n+1 := Nat.succ_lt_succ hil
      simpa only [a', ite_eq_right (Nat.ne_of_lt hi), ite_eq_right (Nat.ne_of_lt hnext)] using he i hil
    · rw [e]
      simpa only [a', ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self n)), ite_eq_left rfl, ha] using hc

def bad (x : List Bool) : ℕ → Bool → Bool
  | 0, _ => false
  | n+1, b => (bad x n false || edge x n false b) &&
               (bad x n true || edge x n true b)

lemma bool_exists (P : Bool → Prop) : (∃ b, P b) ↔ P false ∨ P true := by
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩

lemma and_false (a b : Bool) : (a && b) = false ↔ a = false ∨ b = false := by
  cases a <;> cases b <;> decide

lemma or_false (a b : Bool) : (a || b) = false ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> decide

lemma bad_correct (x : List Bool) (n : ℕ) (b : Bool) :
    bad x n b = false ↔ Feas x n b := by
  induction n generalizing b with
  | zero => simp [bad, feas_zero]
  | succ n ih =>
    rw [feas_succ, bool_exists]
    simp only [bad, and_false, or_false, ih]

def answer (x : List Bool) (n : ℕ) : Bool :=
  !((bad x n false || (edge x n false false && edge x n false true)) &&
    (bad x n true || (edge x n true false && edge x n true true)))

lemma answer_correct (x : List Bool) (n : ℕ) :
    answer x n = true ↔ ∃ b, Feas x (n+1) b := by
  simp only [answer, Bool.not_eq_true', and_false, or_false, bad_correct,
    feas_succ, bool_exists]
  constructor
  · rintro (⟨hf, hff | hft⟩ | ⟨ht, htf | htt⟩)
    · exact Or.inl (Or.inl ⟨hf, hff⟩)
    · exact Or.inr (Or.inl ⟨hf, hft⟩)
    · exact Or.inl (Or.inr ⟨ht, htf⟩)
    · exact Or.inr (Or.inr ⟨ht, htt⟩)
  · rintro ((⟨hf, hff⟩ | ⟨ht, htf⟩) | (⟨hf, hft⟩ | ⟨ht, htt⟩))
    · exact Or.inl ⟨hf, Or.inl hff⟩
    · exact Or.inr ⟨ht, Or.inl htf⟩
    · exact Or.inl ⟨hf, Or.inr hft⟩
    · exact Or.inr ⟨ht, Or.inr htt⟩

lemma feas_fin (x : List Bool) (n : ℕ) :
    (∃ b, Feas x n b) ↔
      ∃ a : Fin (n+1) → Bool, ∀ i : Fin n,
        x.getD (4*i.val + 2*(a i.castSucc).toNat + (a i.succ).toNat) false = false := by
  constructor
  · rintro ⟨b, a, _, he⟩
    exact ⟨fun j => a j.val, fun i => he i.val i.isLt⟩
  · rintro ⟨a, ha⟩
    let a' : ℕ → Bool := fun j => if h : j < n+1 then a ⟨j,h⟩ else false
    refine ⟨a' n, a', rfl, ?_⟩
    intro i hi
    have h₀ : i < n+1 := Nat.lt_succ_of_lt hi
    have h₁ : i+1 < n+1 := Nat.succ_lt_succ hi
    have e₀ : (⟨i,hi⟩ : Fin n).castSucc = (⟨i,h₀⟩ : Fin (n+1)) := Fin.ext rfl
    have e₁ : (⟨i,hi⟩ : Fin n).succ = (⟨i+1,h₁⟩ : Fin (n+1)) := Fin.ext rfl
    simpa only [edge, a', dite_eq_left h₀, dite_eq_left h₁, e₀, e₁] using ha ⟨i,hi⟩

def read (w : List Bool) (i : ℕ) : Bool := w.getD i false

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map (read w))]) w

def bin (op : GateOp) (p q : ℕ) : Gate := ⟨op, [p,q]⟩

def neg (p : ℕ) : Gate := ⟨.not, [p]⟩

lemma run_nil (w : List Bool) : run [] w = w := rfl

lemma run_cat (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by
  simp only [run, List.foldl_append]

lemma run_and (gs : List Gate) (w : List Bool) (p q : ℕ) :
    run (bin .and p q :: gs) w = run gs (w ++ [read w p && read w q]) := by
  change run gs (w ++ [GateOp.eval .and [read w p, read w q]]) = _
  cases read w p <;> cases read w q <;> rfl

lemma run_or (gs : List Gate) (w : List Bool) (p q : ℕ) :
    run (bin .or p q :: gs) w = run gs (w ++ [read w p || read w q]) := by
  change run gs (w ++ [GateOp.eval .or [read w p, read w q]]) = _
  cases read w p <;> cases read w q <;> rfl

lemma run_not (gs : List Gate) (w : List Bool) (p : ℕ) :
    run (neg p :: gs) w = run gs (w ++ [!read w p]) := rfl

lemma read_before {w : List Bool} (ys : List Bool) {i : ℕ} (h : i < w.length) :
    read (w ++ ys) i = read w i :=
  List.getD_append w ys false i h

lemma read_after (w ys : List Bool) (j : ℕ) :
    read (w ++ ys) (w.length+j) = read ys j := by
  unfold read
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

lemma read_at (w ys : List Bool) : read (w ++ ys) w.length = read ys 0 := by
  simpa only [Nat.add_zero] using read_after w ys 0

def first : List Gate :=
  [bin .and 0 2, bin .and 1 3]

def middle (t p q i : ℕ) : List Gate :=
  [bin .or p (4*i), bin .or q (4*i+2),
   bin .or p (4*i+1), bin .or q (4*i+3),
   bin .and t (t+1), bin .and (t+2) (t+3)]

def last (t p q i : ℕ) : List Gate :=
  [bin .and (4*i) (4*i+1), bin .and (4*i+2) (4*i+3),
   bin .or p t, bin .or q (t+1),
   bin .and (t+2) (t+3), neg (t+4)]

lemma run_first (w : List Bool) (h1 : 1 < w.length) (h3 : 3 < w.length) :
    run first w = w ++ [bad w 1 false, bad w 1 true] := by
  simp (disch := assumption) only [first, run_and, run_nil, read_before,
    List.append_assoc, List.cons_append, List.nil_append]
  rfl

lemma run_middle (w : List Bool) (p q i : ℕ)
    (hp : p < w.length) (hq : q < w.length)
    (_h0 : 4*i < w.length) (h1 : 4*i+1 < w.length)
    (h2 : 4*i+2 < w.length) (h3 : 4*i+3 < w.length) :
    run (middle w.length p q i) w =
      w ++ [read w p || read w (4*i), read w q || read w (4*i+2),
            read w p || read w (4*i+1), read w q || read w (4*i+3),
            (read w p || read w (4*i)) && (read w q || read w (4*i+2)),
            (read w p || read w (4*i+1)) && (read w q || read w (4*i+3))] := by
  simp (disch := assumption) only [middle, run_and, run_or, run_nil, read_before, read_at,
    read_after, List.append_assoc, List.cons_append, List.nil_append]
  rfl

lemma run_last (w : List Bool) (p q i : ℕ)
    (hp : p < w.length) (hq : q < w.length)
    (_h0 : 4*i < w.length) (_h1 : 4*i+1 < w.length)
    (h2 : 4*i+2 < w.length) (h3 : 4*i+3 < w.length) :
    read (run (last w.length p q i) w) (w.length+5) =
      !((read w p || (read w (4*i) && read w (4*i+1))) &&
        (read w q || (read w (4*i+2) && read w (4*i+3)))) := by
  simp (disch := assumption) only [last, run_and, run_or, run_not, run_nil, read_before, read_at,
    read_after, List.append_assoc, List.cons_append, List.nil_append]
  rfl

lemma run_len (gs : List Gate) (x : List Bool) :
    (run gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (x ++ [_])).length = _
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
    ac_rfl

lemma run_old (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    read (run gs x) i = read x i := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    let v := g.op.eval (g.inputs.map (read x))
    change read (run gs (x ++ [v])) i = read x i
    have h : i < (x ++ [v]).length := by
      simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using
        Nat.lt_succ_of_lt hi
    rw [ih _ h, read_before _ hi]

lemma input_lt {i m j : ℕ} (hi : i < m) (hj : j < 4) :
    4*i+j < 4*m := by
  have h : 4*i+4 ≤ 4*m := by
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hi)
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) h

def pos (N k : ℕ) : ℕ := N + 6*k

lemma pos_succ (N k : ℕ) : pos N (k+1) = pos N k + 6 := by
  simp only [pos, Nat.mul_succ, Nat.add_assoc]

def pathGates (N : ℕ) : ℕ → List Gate
  | 0 => first
  | k+1 => pathGates N k ++ middle (pos N k + 2) (pos N k) (pos N k + 1) (k+1)

lemma prefix_len (N k : ℕ) : (pathGates N k).length = 6*k+2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pathGates, List.length_append, ih, Nat.mul_succ]
    change 6*k+2+6 = 6*k+6+2
    rw [Nat.add_right_comm]

lemma wires_len (x : List Bool) (k : ℕ) :
    (run (pathGates x.length k) x).length = pos x.length k+2 := by
  rw [run_len, prefix_len]
  exact (Nat.add_assoc _ _ _).symm

lemma prefix_correct {m : ℕ} (x : List Bool) (hx : x.length = 4*m)
    (k : ℕ) (hk : k < m) :
    read (run (pathGates x.length k) x) (pos x.length k) = bad x (k+1) false ∧
    read (run (pathGates x.length k) x) (pos x.length k+1) = bad x (k+1) true := by
  induction k with
  | zero =>
    have h3 : 3 < x.length := by
      rw [hx]
      exact input_lt (i := 0) hk (by decide : 3 < 4)
    have h1 := Nat.lt_trans (by decide : 1 < 3) h3
    change read (run first x) x.length = bad x 1 false ∧
      read (run first x) (x.length+1) = bad x 1 true
    rw [run_first x h1 h3, read_at, read_after]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    let w := run (pathGates x.length k) x
    let p := pos x.length k
    have hw : w.length = p+2 := wires_len x k
    have hp : p < w.length := hw ▸ Nat.lt_succ_of_lt (Nat.lt_succ_self p)
    have hq : p+1 < w.length := hw ▸ Nat.lt_succ_self (p+1)
    have hi (j : ℕ) (hj : j < 4) : 4*(k+1)+j < x.length := hx ▸ input_lt hk hj
    have hw' (j : ℕ) (hj : j < 4) : 4*(k+1)+j < w.length :=
      Nat.lt_of_lt_of_le (hi j hj) (by rw [show w.length = x.length + _ from run_len _ _]; exact Nat.le_add_right _ _)
    have he (j : ℕ) (hj : j < 4) : read w (4*(k+1)+j) = read x (4*(k+1)+j) :=
      run_old _ _ _ (hi j hj)
    obtain ⟨hf, ht⟩ := ih (Nat.lt_of_succ_lt hk)
    have hf' : read w p = bad x (k+1) false := hf
    have ht' : read w (p+1) = bad x (k+1) true := ht
    rw [pathGates, run_cat, pos_succ]
    change read (run (middle (p+2) p (p+1) (k+1)) w) (p+6) = _ ∧
      read (run (middle (p+2) p (p+1) (k+1)) w) (p+6+1) = _
    have h4 : p+6 = w.length+4 := by rw [hw]
    have he0 : read w (4*(k+1)) = read x (4*(k+1)) := he 0 (by decide)
    rw [← hw, h4]
    change read _ (w.length+4) = _ ∧ read _ (w.length+5) = _
    rw [run_middle w p (p+1) (k+1) hp hq
      (hw' 0 (by decide)) (hw' 1 (by decide)) (hw' 2 (by decide)) (hw' 3 (by decide)),
      read_after, read_after, hf', ht', he0, he 1 (by decide),
      he 2 (by decide), he 3 (by decide)]
    exact ⟨rfl, rfl⟩

def good (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def legal (gs : List Gate) : Prop := ∀ g ∈ gs, good g

lemma legal_nil : legal [] := by simp [legal]

lemma legal_cons {g : Gate} {gs : List Gate} (h : good g) (hs : legal gs) :
    legal (g :: gs) := by
  intro u hu
  rcases List.mem_cons.mp hu with e | e
  · exact e.symm ▸ h
  · exact hs u e

lemma legal_cat {gs hs : List Gate} (hg : legal gs) (hh : legal hs) :
    legal (gs ++ hs) := by
  intro g h
  rcases List.mem_append.mp h with h | h
  · exact hg g h
  · exact hh g h

lemma good_and (p q : ℕ) : good (bin .and p q) := by simp [good, bin]
lemma good_or (p q : ℕ) : good (bin .or p q) := by simp [good, bin]
lemma good_not (p : ℕ) : good (neg p) := by simp [good, neg]

lemma legal_first : legal first := by
  exact legal_cons (good_and _ _) (legal_cons (good_and _ _) legal_nil)

lemma legal_middle (t p q i : ℕ) : legal (middle t p q i) := by
  exact legal_cons (good_or _ _) (legal_cons (good_or _ _) (legal_cons (good_or _ _)
    (legal_cons (good_or _ _) (legal_cons (good_and _ _) (legal_cons (good_and _ _) legal_nil)))))

lemma legal_last (t p q i : ℕ) : legal (last t p q i) := by
  exact legal_cons (good_and _ _) (legal_cons (good_and _ _) (legal_cons (good_or _ _)
    (legal_cons (good_or _ _) (legal_cons (good_and _ _) (legal_cons (good_not _) legal_nil)))))

lemma prefix_legal (N k : ℕ) : legal (pathGates N k) := by
  induction k with
  | zero => exact legal_first
  | succ k ih => exact legal_cat ih (legal_middle _ _ _ _)

def circuit (k : ℕ) : Circuit :=
  let N := 4*(k+2)
  let p := pos N k
  ⟨pathGates N k ++ last (p+2) p (p+1) (k+1), p+2+5⟩

lemma circuit_legal (k : ℕ) : PEqualNP.MetaComplexity.FanInTwo (circuit k) :=
  legal_cat (prefix_legal _ _) (legal_last _ _ _ _)

lemma circuit_size (k : ℕ) : (circuit k).size ≤ 6*(k+2)-4 := by
  change (pathGates _ k ++ last _ _ _ _).length ≤ _
  rw [List.length_append, prefix_len]
  change 6*k+8 ≤ 6*(k+2)-4
  have hh : 6*(k+2) = 6*k+12 := Nat.mul_add _ _ _
  rw [hh, Nat.add_sub_assoc (show 4 ≤ 12 by decide)]

lemma circuit_eval (k : ℕ) (x : List Bool) (hx : x.length = 4*(k+2)) :
    (circuit k).eval x = answer x (k+1) := by
  let w := run (pathGates x.length k) x
  let p := pos x.length k
  have hw : w.length = p+2 := wires_len x k
  have hp : p < w.length := hw ▸ Nat.lt_succ_of_lt (Nat.lt_succ_self p)
  have hq : p+1 < w.length := hw ▸ Nat.lt_succ_self (p+1)
  have hi (j : ℕ) (hj : j < 4) : 4*(k+1)+j < x.length := by
    rw [hx]
    exact input_lt (Nat.lt_succ_self (k+1)) hj
  have hw' (j : ℕ) (hj : j < 4) : 4*(k+1)+j < w.length :=
    Nat.lt_of_lt_of_le (hi j hj) (by rw [show w.length = x.length + _ from run_len _ _]; exact Nat.le_add_right _ _)
  have he (j : ℕ) (hj : j < 4) : read w (4*(k+1)+j) = read x (4*(k+1)+j) :=
    run_old _ _ _ (hi j hj)
  have he0 : read w (4*(k+1)) = read x (4*(k+1)) := he 0 (by decide)
  obtain ⟨hf, ht⟩ := prefix_correct x hx k (Nat.lt_succ_of_lt (Nat.lt_succ_self k))
  have hf' : read w p = bad x (k+1) false := hf
  have ht' : read w (p+1) = bad x (k+1) true := ht
  change read (run (pathGates (4*(k+2)) k ++ last _ _ _ _) x) (pos (4*(k+2)) k+2+5) = _
  rw [← hx, run_cat]
  change read (run (last (p+2) p (p+1) (k+1)) w) (p+2+5) = _
  rw [← hw, run_last w p (p+1) (k+1) hp hq
    (hw' 0 (by decide)) (hw' 1 (by decide)) (hw' 2 (by decide)) (hw' 3 (by decide)),
    hf', ht', he0, he 1 (by decide), he 2 (by decide), he 3 (by decide)]
  rfl

end PEqualNP.Outside.L_clb_281

theorem PEqualNP.Outside.L_clb_281 :
(
  ∀ m : ℕ, 2 ≤ m →
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 6*m-4 ∧
      ∀ x : Fin (4*m) → Bool, (C.eval (List.ofFn x) = true ↔
        ∃ a : Fin (m+1) → Bool, ∀ i : Fin m,
          (List.ofFn x).getD (4*i.val + 2*(a i.castSucc).toNat + (a i.succ).toNat) false = false)
) := by
  intro m hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at hk
  subst m
  refine ⟨PEqualNP.Outside.L_clb_281.circuit k, PEqualNP.Outside.L_clb_281.circuit_legal k,
    PEqualNP.Outside.L_clb_281.circuit_size k, ?_⟩
  intro x
  rw [PEqualNP.Outside.L_clb_281.circuit_eval k _ List.length_ofFn]
  exact (PEqualNP.Outside.L_clb_281.answer_correct _ _).trans
    (PEqualNP.Outside.L_clb_281.feas_fin _ _)
