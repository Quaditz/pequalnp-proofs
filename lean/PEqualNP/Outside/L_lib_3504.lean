import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3504

open PEqualNP.CircuitLowerBounds

variable {α : Type}

def readWire (w : List (α → Bool)) (i : ℕ) : α → Bool :=
  w.getD i (fun _ => false)

def gateWire (w : List (α → Bool)) (g : Gate) : α → Bool :=
  fun x => g.op.eval (g.inputs.map fun i => readWire w i x)

def nextWires (w : List (α → Bool)) (g : Gate) : List (α → Bool) :=
  w ++ [gateWire w g]

lemma wire_fold_map (gs : List Gate) (w : List (α → Bool)) (x : α) :
    (gs.foldl nextWires w).map (fun f => f x) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun f => f x) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    congr 1
    simp only [nextWires, List.map_append, List.map_cons, List.map_nil, gateWire, readWire]
    congr 4
    funext i
    exact (List.getD_map w (fun _ => false) (fun f => f x)).symm

lemma output_eq [DecidableEq α] {m : ℕ} (C : Circuit) (b : Fin m → Finset α) (x : α) :
    readWire (C.gates.foldl nextWires (List.ofFn fun j => fun z => decide (z ∈ b j)))
      C.output x = C.eval (List.ofFn fun j => decide (x ∈ b j)) := by
  let w : List (α → Bool) := List.ofFn fun j => fun z => decide (z ∈ b j)
  have hw : w.map (fun f => f x) = List.ofFn (fun j => decide (x ∈ b j)) := by
    rw [show w = List.ofFn (fun j => fun z => decide (z ∈ b j)) from rfl, List.map_ofFn]
    rfl
  change readWire (C.gates.foldl nextWires w) C.output x = _
  rw [Circuit.eval, Circuit.wires, ← hw, ← wire_fold_map]
  exact (List.getD_map _ (fun _ => false) (fun f => f x)).symm

variable [Fintype α] [DecidableEq α]

def support (A : Finset α) (f : α → Bool) : Finset α :=
  Aᶜ.filter fun x => f x = true

lemma support_sub (A : Finset α) (f : α → Bool) : support A f ⊆ Aᶜ :=
  Finset.filter_subset _ _

def gatePairs (A : Finset α) (w : List (α → Bool)) (g : Gate) :
    List (Finset α × Finset α) :=
  match g.op, g.inputs with
  | .and, [i, j] => [(support A (readWire w i), support A (readWire w j))]
  | _, _ => []

def closedOn (F : Finset α → Prop) (P : List (Finset α × Finset α)) : Prop :=
  ∀ p ∈ P, F p.1 → F p.2 → F (p.1 ∩ p.2)

def good (A : Finset α) (y : α) (F : Finset α → Prop) (f : α → Bool) : Prop :=
  f y = true → F (support A f)

lemma good_read {A : Finset α} {y : α} {F : Finset α → Prop}
    {w : List (α → Bool)} (hw : ∀ f ∈ w, good A y F f) (i : ℕ) :
    good A y F (readWire w i) := by
  by_cases h : i < w.length
  · rw [readWire, List.getD_eq_getElem _ _ h]
    exact hw _ (List.get_mem w ⟨i, h⟩)
  · rw [readWire, List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    simp [good]

lemma support_and (A : Finset α) (f h : α → Bool) :
    support A (fun x => f x && h x) = support A f ∩ support A h := by
  ext x
  simp only [support, Finset.mem_filter, Finset.mem_inter, Bool.and_eq_true]
  tauto

lemma support_or_left (A : Finset α) (f h : α → Bool) :
    support A f ⊆ support A (fun x => f x || h x) := by
  intro x hx
  simp only [support, Finset.mem_filter, Bool.or_eq_true] at *
  exact ⟨hx.1, Or.inl hx.2⟩

lemma support_or_right (A : Finset α) (f h : α → Bool) :
    support A h ⊆ support A (fun x => f x || h x) := by
  intro x hx
  simp only [support, Finset.mem_filter, Bool.or_eq_true] at *
  exact ⟨hx.1, Or.inr hx.2⟩

lemma good_gate {A : Finset α} {y : α} {F : Finset α → Prop}
    {w : List (α → Bool)} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hTop : F Aᶜ)
    (hUp : ∀ S T, F S → S ⊆ T → T ⊆ Aᶜ → F T)
    (hClean : closedOn F (gatePairs A w g))
    (hw : ∀ f ∈ w, good A y F f) : good A y F (gateWire w g) := by
  rcases g with ⟨op, ins⟩
  rcases hg with ⟨hop, hlen⟩
  change op ∈ ({GateOp.and, GateOp.or} : Set GateOp) at hop
  change ins.length ≤ 2 at hlen
  have hop' : op = GateOp.and ∨ op = GateOp.or := by simpa using hop
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩
  · rcases hop' with rfl | rfl
    · simpa [good, gateWire, GateOp.eval, support] using hTop
    · simp [good, gateWire, GateOp.eval]
  · have hi := good_read hw i
    rcases hop' with rfl | rfl
    · have he : gateWire w ⟨GateOp.and, [i]⟩ = readWire w i := by
        funext x
        simp [gateWire, GateOp.eval]
      rwa [he]
    · have he : gateWire w ⟨GateOp.or, [i]⟩ = readWire w i := by
        funext x
        simp [gateWire, GateOp.eval]
      rwa [he]
  · have hi := good_read hw i
    have hj := good_read hw j
    rcases hop' with rfl | rfl
    · have he : gateWire w ⟨GateOp.and, [i, j]⟩ =
          (fun x => readWire w i x && readWire w j x) := by
        funext x
        simp [gateWire, GateOp.eval]
      rw [he]
      intro h
      rw [Bool.and_eq_true] at h
      rw [support_and]
      exact hClean (support A (readWire w i), support A (readWire w j))
        (by simp [gatePairs]) (hi h.1) (hj h.2)
    · have he : gateWire w ⟨GateOp.or, [i, j]⟩ =
          (fun x => readWire w i x || readWire w j x) := by
        funext x
        simp [gateWire, GateOp.eval]
      rw [he]
      intro h
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · exact hUp _ _ (hi h) (support_or_left _ _ _) (support_sub _ _)
      · exact hUp _ _ (hj h) (support_or_right _ _ _) (support_sub _ _)
  · simp at hlen

def pairs (A : Finset α) : List Gate → List (α → Bool) →
    List (Finset α × Finset α)
  | [], _ => []
  | g :: gs, w => gatePairs A w g ++ pairs A gs (nextWires w g)

lemma pairs_sub (A : Finset α) (gs : List Gate) (w : List (α → Bool)) :
    ∀ p ∈ pairs A gs w, p.1 ⊆ Aᶜ ∧ p.2 ⊆ Aᶜ := by
  induction gs generalizing w with
  | nil => simp [pairs]
  | cons g gs ih =>
    intro p hp
    rw [pairs, List.mem_append] at hp
    rcases hp with hp | hp
    · rcases g with ⟨op, ins⟩
      cases op <;>
        (rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩ <;>
          simp [gatePairs] at hp)
      subst p
      exact ⟨support_sub _ _, support_sub _ _⟩
    · exact ih _ _ hp

def isAnd (g : Gate) : Bool :=
  match g.op with
  | .and => true
  | _ => false

lemma isAnd_iff (g : Gate) : isAnd g = true ↔ g.op = GateOp.and := by
  rcases g with ⟨op, ins⟩
  cases op <;> simp [isAnd]

lemma pairs_length (A : Finset α) (gs : List Gate) (w : List (α → Bool)) :
    (pairs A gs w).length ≤ gs.countP isAnd := by
  classical
  induction gs generalizing w with
  | nil => simp [pairs]
  | cons g gs ih =>
    have h : (gatePairs A w g).length ≤ if isAnd g then 1 else 0 := by
      rcases g with ⟨op, ins⟩
      cases op <;> cases ins with
      | nil => simp [gatePairs, isAnd]
      | cons i ins => rcases ins with _ | ⟨j, _ | ⟨k, rest⟩⟩ <;> simp [gatePairs, isAnd]
    calc
      (pairs A (g :: gs) w).length =
          (gatePairs A w g).length + (pairs A gs (nextWires w g)).length := by
        simp [pairs]
      _ ≤ (if isAnd g then 1 else 0) +
            gs.countP isAnd := Nat.add_le_add h (ih _)
      _ = _ := by rw [List.countP_cons, Nat.add_comm]

lemma and_count (gs : List Gate) :
    gs.countP isAnd =
      Nat.card {j : Fin gs.length // (gs.get j).op = GateOp.and} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let v : List.Vector Gate gs.length := ⟨gs, rfl⟩
  change v.toList.countP isAnd = _
  rw [List.Vector.countP_toList]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isAnd_iff]
  rfl

lemma good_all {A : Finset α} {y : α} {F : Finset α → Prop}
    (gs : List Gate) (w : List (α → Bool))
    (hMono : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
      g.inputs.length ≤ 2)
    (hTop : F Aᶜ)
    (hUp : ∀ S T, F S → S ⊆ T → T ⊆ Aᶜ → F T)
    (hClean : closedOn F (pairs A gs w))
    (hw : ∀ f ∈ w, good A y F f) :
    ∀ f ∈ gs.foldl nextWires w, good A y F f := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    rw [List.foldl_cons]
    have hg : good A y F (gateWire w g) :=
      good_gate (hMono g (by simp)) hTop hUp
        (fun p hp => hClean p (by simp [pairs, hp])) hw
    apply ih
    · exact fun g' hg' => hMono g' (by simp [hg'])
    · exact fun p hp => hClean p (by simp [pairs, hp])
    · intro f hf
      simp only [nextWires, List.mem_append, List.mem_singleton] at hf
      rcases hf with hf | rfl
      · exact hw _ hf
      · exact hg

lemma support_input (A B : Finset α) :
    support A (fun x => decide (x ∈ B)) = B \ A := by
  ext x
  simp [support, and_comm]

end PEqualNP.Outside.L_lib_3504

theorem PEqualNP.Outside.L_lib_3504 :
  ∀ (α : Type) [Fintype α] [DecidableEq α] (m a : ℕ) (b : Fin m → Finset α) (A : Finset α),
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    Nat.card {j : Fin C.gates.length //
      (C.gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.and} ≤ a ∧
    ∀ γ : α, C.eval (List.ofFn fun j : Fin m => decide (γ ∈ b j)) = decide (γ ∈ A)) →
  ∃ P : List (Finset α × Finset α),
    P.length ≤ a ∧ (∀ p ∈ P, p.1 ⊆ Aᶜ ∧ p.2 ⊆ Aᶜ) ∧
    ∀ y ∈ A, ∀ F : Finset α → Prop,
      (∃ S, F S) → (∀ S, F S → S ⊆ Aᶜ) → (∀ S T, F S → S ⊆ T → T ⊆ Aᶜ → F T) → ¬ F ∅ →
      (∀ j : Fin m, y ∈ b j → F (b j \ A)) →
      ∃ p ∈ P, F p.1 ∧ F p.2 ∧ ¬ F (p.1 ∩ p.2) := by
  classical
  intro α _ _ m a b A hC
  rcases hC with ⟨C, hMono, hBudget, hEval⟩
  let w : List (α → Bool) := List.ofFn fun j => fun x => decide (x ∈ b j)
  let P := L_lib_3504.pairs A C.gates w
  refine ⟨P, (L_lib_3504.pairs_length A C.gates w).trans ?_, L_lib_3504.pairs_sub A C.gates w, ?_⟩
  · rwa [L_lib_3504.and_count]
  intro y hy F hNonempty hSub hUp hEmpty hInput
  by_contra hKill
  have hClean : L_lib_3504.closedOn F P := by
    intro p hp h₁ h₂
    by_contra h₁₂
    exact hKill ⟨p, hp, h₁, h₂, h₁₂⟩
  have hTop : F Aᶜ := by
    obtain ⟨S, hS⟩ := hNonempty
    exact hUp S Aᶜ hS (hSub S hS) (Finset.Subset.refl _)
  have hw : ∀ f ∈ w, L_lib_3504.good A y F f := by
    intro f hf
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hf
    intro h
    rw [L_lib_3504.support_input]
    exact hInput j (of_decide_eq_true h)
  let f := L_lib_3504.readWire (C.gates.foldl L_lib_3504.nextWires w) C.output
  have hGood : L_lib_3504.good A y F f :=
    L_lib_3504.good_read (L_lib_3504.good_all C.gates w hMono hTop hUp hClean hw) C.output
  have hF : ∀ x, f x = decide (x ∈ A) := fun x =>
    (L_lib_3504.output_eq C b x).trans (hEval x)
  have hs : L_lib_3504.support A f = ∅ := by
    ext x
    simp [L_lib_3504.support, hF]
  have hOut : F (L_lib_3504.support A f) := hGood (by simp [hF, hy])
  exact hEmpty (hs ▸ hOut)
