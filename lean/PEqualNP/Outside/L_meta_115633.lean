import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_115633

private def table (_ : Fin 1) (v : Fin 4) : Bool := !(decide (v = 0))

private def wit : Circuit := ⟨[⟨.not, [1]⟩], 5⟩

private def xs (v : Fin 4) : List Bool := oneEach (0 : Fin 1) v

private lemma xsLen (v : Fin 4) : (xs v).length = 5 := by
  simp [xs, oneEach]

private def clip (i : ℕ) : Fin 6 := ⟨min i 5, Nat.lt_succ_of_le (Nat.min_le_right i 5)⟩

private def bit (i : Fin 6) (v : Fin 4) : Bool := (xs v).getD i.val false

private lemma clipBit (i : ℕ) (v : Fin 4) :
    (xs v).getD i false = bit (clip i) v := by
  by_cases h : i ≤ 5
  · simp [bit, clip, Nat.min_eq_left h]
  · have hge : 5 ≤ i := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have hi : (xs v).length ≤ i := (xsLen v).symm ▸ hge
    have hc : (xs v).length ≤ (clip i).val := by
      simp [xsLen, clip, Nat.min_eq_right hge]
    simp only [bit, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi,
      List.getElem?_eq_none hc]

private lemma appendBit (v : Fin 4) (b : Bool) (o : ℕ) :
    (xs v ++ [b]).getD o false = if o = 5 then b else (xs v).getD o false := by
  by_cases he : o = 5
  · subst o
    rw [ite_eq_left rfl, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [xsLen]), xsLen]
    rfl
  · rw [ite_eq_right he]
    by_cases hlt : o < (xs v).length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    · have hge : (xs v).length ≤ o := Nat.le_of_not_gt hlt
      have hge' : 5 ≤ o := xsLen v ▸ hge
      have hgt : (xs v ++ [b]).length ≤ o := by
        simp only [List.length_append, xsLen, List.length_cons, List.length_nil]
        exact lt_of_le_of_ne hge' (Ne.symm he)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hgt,
        List.getElem?_eq_none hge]

private def op (b : Bool) : GateOp := if b then .and else .or

private lemma miss0 : ∀ b : Bool, ¬ ∀ v, (op b).eval [] = table 0 v := by decide

private lemma miss1 : ∀ i : Fin 6, ¬ ∀ v, bit i v = table 0 v := by decide

private lemma miss2 : ∀ (b : Bool) (i j : Fin 6),
    ¬ ∀ v, (op b).eval [bit i v, bit j v] = table 0 v := by decide

private lemma unary (b x : Bool) : (op b).eval [x] = x := by
  cases b <;> cases x <;> rfl

private lemma missGate (b : Bool) (is : List ℕ) (hlen : is.length ≤ 2) :
    ¬ ∀ v, (op b).eval (is.map fun i => (xs v).getD i false) = table 0 v := by
  intro h
  rcases is with _ | ⟨i, _ | ⟨j, _ | ⟨k, is⟩⟩⟩
  · exact miss0 b h
  · apply miss1 (clip i)
    intro v
    simpa only [List.map_cons, List.map_nil, unary, clipBit] using h v
  · apply miss2 b (clip i) (clip j)
    intro v
    simpa only [List.map_cons, List.map_nil, clipBit] using h v
  · simp at hlen

private lemma noMono : ¬ RepSizeAtMost table 1 := by
  rintro ⟨⟨gs, o⟩, hmono, hs, hrep⟩
  rcases gs with _ | ⟨g, _ | ⟨g', gs⟩⟩
  · apply miss1 (clip o)
    intro v
    exact (clipBit o v).symm.trans (hrep 0 v)
  · obtain ⟨hg, hlen⟩ := hmono g (by simp)
    have hvals (v : Fin 4) :
        (if o = 5 then g.op.eval (g.inputs.map fun i => (xs v).getD i false)
          else (xs v).getD o false) = table 0 v :=
      (appendBit v _ o).symm.trans (hrep 0 v)
    by_cases ho : o = 5
    · have hg' : g.op = GateOp.and ∨ g.op = GateOp.or := by simpa using hg
      rcases hg' with ha | ha
      · apply missGate true g.inputs hlen
        intro v
        simpa [ho, ha, op] using hvals v
      · apply missGate false g.inputs hlen
        intro v
        simpa [ho, ha, op] using hvals v
    · apply miss1 (clip o)
      intro v
      exact (clipBit o v).symm.trans (by simpa only [ite_eq_right ho] using hvals v)
  · simp [Circuit.size] at hs

private lemma witRep : Represents table wit := by decide

private lemma witFan : FanInTwo wit := by
  intro g hg
  have he : g = (⟨.not, [1]⟩ : Gate) := by simpa [wit] using hg
  subst g
  simp

end PEqualNP.Outside.L_meta_115633

open PEqualNP.Outside.L_meta_115633

theorem PEqualNP.Outside.L_meta_115633 :
  ∃ (n m s : ℕ) (A : Fin n → Fin m → Bool),
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ s ∧
      (C.gates.filter (fun g => g.op.eval [true] = false)).length = 1 ∧ PEqualNP.Represents.Represents A C) ∧
    ¬ PEqualNP.Represents.RepSizeAtMost A s := by
  exact ⟨1, 4, 1, table, ⟨wit, witFan, by decide, by decide, witRep⟩, noMono⟩
