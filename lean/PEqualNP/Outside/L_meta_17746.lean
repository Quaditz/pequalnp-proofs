import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17746

open PEqualNP.CircuitLowerBounds PEqualNP.SyntacticFold PEqualNP.FoldExtra

def valAt (vs : List Val) (w : ℕ) : Val := vs.getD w (Val.const false)

def readCount (gs : List Gate) (p : ℕ → Bool) : ℕ :=
  (gs.filter fun g => g.inputs.any p).length

def countVal (vs : List Val) (r : ℕ) : ℕ :=
  (vs.filter fun v => decide (v = Val.wire r)).length

def hit (vs : List Val) (r w : ℕ) : Bool := decide (valAt vs w = Val.wire r)

def ident (r w : ℕ) : Bool := decide (w = r)

def defaultGate : Gate := ⟨GateOp.or, []⟩

lemma readCount_snoc (gs : List Gate) (g : Gate) (p : ℕ → Bool) :
    readCount (gs ++ [g]) p = readCount gs p + if g.inputs.any p then 1 else 0 := by
  simp [readCount, List.filter_append]
  split <;> simp_all

lemma countVal_snoc (vs : List Val) (v : Val) (r : ℕ) :
    countVal (vs ++ [v]) r = countVal vs r + if v = Val.wire r then 1 else 0 := by
  by_cases h : v = Val.wire r <;> simp [countVal, h]

lemma any_congr_in (l : List ℕ) (p q : ℕ → Bool)
    (h : ∀ w ∈ l, p w = q w) : l.any p = l.any q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨w, hw, he⟩
    exact ⟨w, hw, (h w hw).symm.trans he⟩
  · rintro ⟨w, hw, he⟩
    exact ⟨w, hw, (h w hw).trans he⟩

lemma readCount_congr (gs : List Gate) (p q : ℕ → Bool)
    (h : ∀ g ∈ gs, ∀ w ∈ g.inputs, p w = q w) :
    readCount gs p = readCount gs q := by
  unfold readCount
  congr 1
  apply List.filter_congr
  intro g hg
  exact any_congr_in _ _ _ (h g hg)

lemma readCount_ident (gs : List Gate) (out : Option ℕ) (r : ℕ) :
    readers gs out r = readCount gs (ident r) + (if out = some r then 1 else 0) := by
  have h (g : Gate) : decide (r ∈ g.inputs) = g.inputs.any (ident r) := by
    apply Bool.eq_iff_iff.mpr
    simp [ident, List.any_eq_true]
  simp only [readers, readCount, h]

lemma wires_mem (vs : List Val) (r : ℕ) :
    r ∈ wiresOf vs ↔ Val.wire r ∈ vs := by
  simp only [wiresOf, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨v,hv,he⟩
    cases v <;> simp_all [Val.wireOf]
  · intro h
    exact ⟨Val.wire r, h, rfl⟩

def stepSupported (vs : List Val) : Step → Prop
  | Step.val (Val.wire r) => Val.wire r ∈ vs
  | Step.val (Val.const _) => True
  | Step.keep _ ins => ∀ r ∈ ins, Val.wire r ∈ vs

lemma simpSupported (op : GateOp) (vs : List Val) :
    stepSupported vs (simpGate op vs) := by
  have hh (r : ℕ) : r ∈ wiresOf vs → Val.wire r ∈ vs := (wires_mem vs r).mp
  cases op <;> simp only [simpGate]
  all_goals try
    split
    · simp [stepSupported]
    · rename_i h
      generalize he : wiresOf vs = ws
      rcases ws with _ | ⟨a, ws⟩
      · simp [stepSupported]
      · rcases ws with _ | ⟨b, ws⟩
        · exact hh a (by simp [he])
        · exact fun r hr => hh r (by simpa [he] using hr)
  all_goals try
    split
    · intro r hr
      have hw : r ∈ wiresOf vs := by simpa [wiresOf] using hr
      exact hh r hw
    · trivial
  split
  · trivial
  · rename_i v u he
    intro r hr
    simp at hr
    subst r
    rw [← he]
    cases vs <;> simp_all

def ordered (N : ℕ) (gs : List Gate) : Prop :=
  ∀ j (hj : j < gs.length), ∀ w ∈ gs[j].inputs, w < N+j

lemma ordered_init {N : ℕ} {gs : List Gate} {g : Gate} (h : ordered N (gs ++ [g])) :
    ordered N gs ∧ ∀ w ∈ g.inputs, w < N + gs.length := by
  constructor
  · intro j hj
    have hh := h j (by simp; omega)
    rw [List.getElem_append_left hj] at hh
    exact hh
  · simpa using h gs.length (by simp)

lemma ordered_range {N : ℕ} {gs : List Gate} (h : ordered N gs) :
    ∀ g ∈ gs, ∀ w ∈ g.inputs, w < N + gs.length := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  intro w hw
  have := h j hj w hw
  omega

def passProp (N : ℕ) (gs : List Gate) (st : List Gate × List Val) : Prop :=
  st.2.length = N + gs.length ∧ ordered N st.1 ∧
  (∀ w r, valAt st.2 w = Val.wire r → r < N + st.1.length) ∧
  ∀ r, countVal st.2 r + readCount st.1 (ident r) ≤
    readCount gs (hit st.2 r) + if r < N + st.1.length then 1 else 0

lemma pass_data (N : ℕ) (rho : ℕ → Option Bool) (gs : List Gate) (h : ordered N gs) :
    let st := gs.foldl (passStep N) ([], initVals N rho)
    st.2.length = N + gs.length ∧ ordered N st.1 ∧
    (∀ w r, valAt st.2 w = Val.wire r → r < N + st.1.length) ∧
    ∀ r, countVal st.2 r + readCount st.1 (ident r) ≤
      readCount gs (hit st.2 r) + if r < N + st.1.length then 1 else 0 := by
  induction gs using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
    have hlen : (initVals N rho).length = N := by simp [initVals]
    refine ⟨hlen, by simp [ordered], ?_, ?_⟩
    · intro w r he
      by_cases hw : w < N
      · rw [valAt, List.getD_eq_getElem _ _ (by simpa [hlen] using hw)] at he
        simp [initVals] at he
        split at he <;> simp_all
      · simp [valAt, List.getD_eq_default, hlen, show N ≤ w by omega] at he
    · intro r
      simp only [readCount, List.filter_nil, List.length_nil, Nat.add_zero, Nat.zero_add]
      clear h hlen
      induction N with
      | zero => simp [initVals, countVal]
      | succ N ih =>
        rw [show initVals (N+1) rho = initVals N rho ++
            [match rho N with | some b => Val.const b | none => Val.wire N] by
          simp only [initVals, List.range_succ, List.map_append, List.map_cons, List.map_nil] <;> rfl]
        rw [countVal_snoc]
        cases he : rho N <;> simp only [he, Val.wire.injEq, reduceCtorEq, ↓reduceIte, Nat.add_zero] <;>
          (by_cases hn : N = r <;> by_cases hr : r < N <;> by_cases hrr : r < N + 1 <;>
            simp [hn, hr, hrr] at ih ⊢ <;> omega)
  | append_singleton gs g ih =>
    obtain ⟨hold, hg⟩ := ordered_init h
    obtain ⟨hlen, hord, hb, hi⟩ := ih hold
    let st := List.foldl (passStep N) ([], initVals N rho) gs
    change st.2.length = N + gs.length at hlen
    change ordered N st.1 at hord
    change ∀ w r, valAt st.2 w = Val.wire r → r < N + st.1.length at hb
    change ∀ r, countVal st.2 r + readCount st.1 (ident r) ≤
      readCount gs (hit st.2 r) + (if r < N + st.1.length then 1 else 0) at hi
    have appBound (v : Val) (r : ℕ) (hv : ∀ u, v = Val.wire u → u < r)
        (hp : N + st.1.length ≤ r) :
        ∀ w u, valAt (st.2 ++ [v]) w = Val.wire u → u < r := by
      intro w u hu
      by_cases hw : w < st.2.length
      · rw [valAt, List.getD_append _ _ _ _ hw] at hu
        exact lt_of_lt_of_le (hb w u hu) hp
      · rw [valAt, List.getD_append_right _ _ _ _ (by omega)] at hu
        cases hh : w - st.2.length with
        | zero => exact hv u (by simpa [hh] using hu)
        | succ k => simp [hh] at hu
    have appCount (v : Val) (r : ℕ) :
        readCount (gs ++ [g]) (hit (st.2 ++ [v]) r) =
          readCount gs (hit st.2 r) + if g.inputs.any (hit st.2 r) then 1 else 0 := by
      rw [readCount_snoc, readCount_congr gs _ (hit st.2 r)]
      · suffices he : g.inputs.any (hit (st.2 ++ [v]) r) = g.inputs.any (hit st.2 r) by rw [he]
        apply any_congr_in
        intro w hw
        unfold hit valAt
        rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hg w hw)]
      · intro t ht w hw
        unfold hit valAt
        rw [List.getD_append _ _ _ _ (by rw [hlen]; exact ordered_range hold t ht w hw)]
    let vs := g.inputs.map (valAt st.2)
    have anyHit (r : ℕ) (hr : Val.wire r ∈ vs) : g.inputs.any (hit st.2 r) = true := by
      rcases List.mem_map.mp hr with ⟨w, hw, he⟩
      exact List.any_eq_true.mpr ⟨w, hw, by simp [hit, he]⟩
    have bHit (r : ℕ) (hr : Val.wire r ∈ vs) : r < N + st.1.length := by
      rcases List.mem_map.mp hr with ⟨w, hw, he⟩
      exact hb w r he
    rw [List.foldl_append]
    change passProp N (gs ++ [g]) (passStep N st g)
    have hp : passStep N st g =
        match simpGate g.op vs with
        | Step.val v => (st.1, st.2 ++ [v])
        | Step.keep op ws => (st.1 ++ [⟨op, ws⟩], st.2 ++ [Val.wire (N + st.1.length)]) := rfl
    rw [hp]
    have hs := simpSupported g.op vs
    cases he : simpGate g.op vs with
    | val v =>
      rw [he] at hs
      simp only [passProp, List.length_append, List.length_cons, List.length_nil]
      refine ⟨by omega, hord, appBound v _ ?_ le_rfl, ?_⟩
      · intro u hu
        subst v
        exact bHit u hs
      · intro r
        rw [countVal_snoc, appCount]
        have hr := hi r
        split
        · rename_i heq
          subst v
          rw [anyHit r hs]
          simp only [ite_true]
          omega
        · split <;> omega
    | keep op ws =>
      rw [he] at hs
      simp only [passProp, List.length_append, List.length_cons, List.length_nil]
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hprev : j < st.1.length
        · rw [List.getElem_append_left hprev]
          exact hord j hprev
        · have : j = st.1.length := by simp at hj; omega
          subst j
          intro w hw
          exact bHit w (hs w (by simpa using hw))
      · apply appBound
        · intro u hu
          cases hu
          omega
        · omega
      · intro r
        change countVal (st.2 ++ [Val.wire (N + st.1.length)]) r +
            readCount (st.1 ++ [⟨op, ws⟩]) (ident r) ≤
          readCount (gs ++ [g]) (hit (st.2 ++ [Val.wire (N + st.1.length)]) r) +
            (if r < N + (st.1.length + 1) then 1 else 0)
        rw [countVal_snoc, appCount, readCount_snoc]
        simp only [Val.wire.injEq]
        have hr := hi r
        have hnew : (if ws.any (ident r) then 1 else 0) ≤
            (if g.inputs.any (hit st.2 r) then 1 else 0) := by
          by_cases h : ws.any (ident r) = true
          · rcases List.any_eq_true.mp h with ⟨w, hw, hw'⟩
            have heq : w = r := by simpa [ident] using hw'
            subst w
            simp [h, anyHit r (hs r hw)]
          · simp [h]
        have hbudget : (if N + st.1.length = r then 1 else 0) +
            (if r < N + st.1.length then 1 else 0) ≤
            (if r < N + (st.1.length + 1) then 1 else 0) := by
          split <;> split <;> split <;> omega
        omega


def visit (N : ℕ) (gs : List Gate) (need : Finset ℕ) (j : ℕ) : Finset ℕ :=
  if N + j ∈ need then need ∪ (gs.getD j defaultGate).inputs.toFinset else need

def conePrefix (N : ℕ) (gs : List Gate) (m : ℕ) (seed : Finset ℕ) : Finset ℕ :=
  (List.range m).reverse.foldl (visit N gs) seed

lemma visit_sub (N : ℕ) (gs : List Gate) (seed : Finset ℕ) (j : ℕ) :
    seed ⊆ visit N gs seed j := by
  by_cases h : N + j ∈ seed <;> simp [visit, h]

lemma conePrefix_succ (N : ℕ) (gs : List Gate) (m : ℕ) (seed : Finset ℕ) :
    conePrefix N gs (m+1) seed = conePrefix N gs m (visit N gs seed m) := by
  simp [conePrefix, List.range_succ, List.foldl]

lemma conePrefix_props {N : ℕ} {gs : List Gate} (h : ordered N gs)
    (m : ℕ) (hm : m ≤ gs.length) (seed : Finset ℕ) :
    seed ⊆ conePrefix N gs m seed ∧
    (∀ x, N + m ≤ x → (x ∈ conePrefix N gs m seed ↔ x ∈ seed)) ∧
    ∀ j (hj : j < m), N+j ∈ conePrefix N gs m seed →
      ∀ w ∈ (gs.getD j defaultGate).inputs, w ∈ conePrefix N gs m seed := by
  induction m generalizing seed with
  | zero => simp [conePrefix]
  | succ m ih =>
    rw [conePrefix_succ]
    have hm' : m < gs.length := by omega
    obtain ⟨hsub, hhi, hclosed⟩ := ih (by omega) (visit N gs seed m)
    have hvisit (w : ℕ) (hw : N + m ≤ w) :
        w ∈ visit N gs seed m ↔ w ∈ seed := by
      by_cases hl : N + m ∈ seed
      · have hb : w ∉ (gs.getD m defaultGate).inputs := by
          intro hmem
          rw [List.getD_eq_getElem _ _ hm'] at hmem
          exact (not_lt_of_ge hw) (h m hm' w hmem)
        simp only [visit, if_pos hl, Finset.mem_union, List.mem_toFinset, hb, or_false]
      · simp [visit, hl]
    refine ⟨Finset.Subset.trans (visit_sub N gs seed m) hsub, ?_, ?_⟩
    · intro w hw
      exact (hhi w (by omega)).trans (hvisit w (by omega))
    · intro j hj hjmem w hw
      by_cases he : j < m
      · exact hclosed j he hjmem w hw
      · have he' : j = m := by omega
        subst j
        have hseed : N + m ∈ seed :=
          (hvisit _ le_rfl).mp ((hhi _ le_rfl).mp hjmem)
        apply hsub
        simp only [visit, if_pos hseed, Finset.mem_union, List.mem_toFinset, hw, or_true]

lemma length_filter_range_mono (p : ℕ → Bool) :
    Monotone (fun k => ((List.range k).filter p).length) := by
  apply monotone_nat_of_le_succ
  intro k
  simp [List.range_succ, List.filter_append]

def eligible (N : ℕ) (gs : List Gate) (keep : ℕ → Bool) (w : ℕ) : Prop :=
  w < N ∨ (w < N + gs.length ∧ keep (w-N) = true)

lemma renum_bound {N : ℕ} {gs : List Gate} {keep : ℕ → Bool} {w : ℕ}
    (hw : eligible N gs keep w) :
    renum N keep w < N + ((List.range gs.length).filter keep).length := by
  by_cases h : w < N
  · simp [renum, h]
    omega
  · obtain ⟨hb, hk⟩ := hw.resolve_left h
    have hm := length_filter_range_mono keep (show w-N+1 ≤ gs.length by omega)
    simp only [List.range_succ, List.filter_append, List.filter_cons, hk, List.filter_nil,
      List.length_append, if_true, List.length_cons, List.length_nil] at hm
    simp [renum, h]
    omega

lemma renum_strict {N : ℕ} {gs : List Gate} {keep : ℕ → Bool} {w v : ℕ}
    (hw : eligible N gs keep w) (h : w < v) :
    renum N keep w < renum N keep v := by
  by_cases hwN : w < N <;> by_cases hvN : v < N
  · simpa [renum, hwN, hvN]
  · simp [renum, hwN, hvN]
    omega
  · omega
  · obtain ⟨hb, hk⟩ := hw.resolve_left hwN
    have hm := length_filter_range_mono keep (show w-N+1 ≤ v-N by omega)
    simp only [List.range_succ, List.filter_append, List.filter_cons, hk, List.filter_nil,
      List.length_append, if_true, List.length_cons, List.length_nil] at hm
    simp [renum, hwN, hvN]
    omega

lemma renum_inj {N : ℕ} {gs : List Gate} {keep : ℕ → Bool} {w v : ℕ}
    (hw : eligible N gs keep w) (hv : eligible N gs keep v)
    (he : renum N keep w = renum N keep v) : w = v := by
  by_contra hn
  rcases Nat.lt_or_gt_of_ne hn with h | h
  · exact (renum_strict hw h).ne he
  · exact (renum_strict hv h).ne he.symm

lemma map_range_getD (gs : List Gate) :
    (List.range gs.length).map (fun j => gs.getD j defaultGate) = gs := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simpa only [List.getElem_map, List.getElem_range] using List.getD_eq_getElem gs defaultGate hj'

lemma readers_prune_bound (N : ℕ) (gs : List Gate) (o : ℕ) (h : ordered N gs)
    (ho : o < N + gs.length) :
    extra N (prune N ⟨gs, [Val.wire o]⟩).gates
      (foldedOut (prune N ⟨gs, [Val.wire o]⟩)) ≤ extra N gs (some o) := by
  classical
  let cone := coneWires N gs [Val.wire o]
  let keep : ℕ → Bool := fun j => decide (N+j ∈ cone)
  let get : ℕ → Gate := fun j => gs.getD j defaultGate
  let new : ℕ → Gate := fun j => ⟨(get j).op, (get j).inputs.map (renum N keep)⟩
  let js := (List.range gs.length).filter keep
  let ws := (Finset.range (N + gs.length)).filter (eligible N gs keep)
  have ws_mem {w : ℕ} : w ∈ ws ↔ eligible N gs keep w := by
    refine ⟨fun hw => (Finset.mem_filter.mp hw).2, fun hw => ?_⟩
    have hh : w < N + gs.length := by
      rcases hw with hw | ⟨hw, _⟩ <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh, hw⟩
  have hc : cone = conePrefix N gs gs.length (outWires [Val.wire o]) := rfl
  have hcone := conePrefix_props h gs.length le_rfl (outWires [Val.wire o])
  have core_w (w : ℕ) (hb : w < N + gs.length) (hcw : w ∈ cone) :
      eligible N gs keep w := by
    by_cases hw : w < N
    · exact Or.inl hw
    · right
      refine ⟨hb, ?_⟩
      have hh : N + (w - N) = w := by omega
      simp [keep, hh, hcw]
  have hoel : eligible N gs keep o := by
    apply core_w _ ho
    rw [hc]
    apply hcone.1
    simp [outWires, Val.wireOf]
  have hgel (j : ℕ) (hj : j ∈ js) (w : ℕ) (hw : w ∈ (get j).inputs) :
      eligible N gs keep w := by
    have hjb : j < gs.length := List.mem_range.mp (List.mem_filter.mp hj).1
    have hjc : N+j ∈ cone := by simpa [keep] using (List.mem_filter.mp hj).2
    have hwb : w < N + j := by
      apply h j hjb w
      simpa only [get, List.getD_eq_getElem _ _ hjb] using hw
    apply core_w _ (by omega)
    rw [hc]
    apply hcone.2.2 j hjb
    · rwa [← hc]
    · exact hw
  change extra N (js.map new) (some (renum N keep o)) ≤ extra N gs (some o)
  let rr := renum N keep
  have rinj : Set.InjOn rr (↑ws : Set ℕ) := by
    intro w hw v hv he
    exact renum_inj (ws_mem.mp hw) (ws_mem.mp hv) he
  have cmp (w : ℕ) (hw : w ∈ ws) :
      readers (js.map new) (some (rr o)) (rr w) ≤ readers gs (some o) w := by
    have inps (j : ℕ) (hj : j ∈ js) :
        rr w ∈ (new j).inputs ↔ w ∈ (get j).inputs := by
      change rr w ∈ (get j).inputs.map rr ↔ _
      rw [List.mem_map]
      constructor
      · rintro ⟨v, hv, he⟩
        have := rinj (ws_mem.mpr (hgel j hj v hv)) hw he
        rwa [← this]
      · intro hh
        exact ⟨w, hh, rfl⟩
    have outs : (some (rr o) = some (rr w)) ↔ (some o = some w) := by
      simp only [Option.some.injEq]
      exact ⟨fun he => rinj (ws_mem.mpr hoel) hw he, congrArg rr⟩
    unfold readers
    rw [if_congr outs rfl rfl, List.filter_map, List.length_map]
    have eqf : (js.filter fun j => decide (rr w ∈ (new j).inputs)) =
        js.filter (fun j => decide (w ∈ (get j).inputs)) := by
      apply List.filter_congr
      intro j hj
      simp [inps j hj]
    simp only [Function.comp_def] at *
    rw [eqf]
    have heq : (gs.filter fun g => decide (w ∈ g.inputs)).length =
        ((List.range gs.length).filter (fun j => decide (w ∈ (get j).inputs))).length := by
      conv_lhs => rw [← map_range_getD gs]
      simp only [List.filter_map, List.length_map, Function.comp_def]
      rfl
    rw [heq]
    exact Nat.add_le_add_right ((List.filter_sublist (p := keep) (l := List.range gs.length)).filter _).length_le _
  have outside (v : ℕ) (hv : v ∉ ws.image rr) :
      readers (js.map new) (some (rr o)) v = 0 := by
    have hnot (g : Gate) (hg : g ∈ js.map new) : v ∉ g.inputs := by
      rcases List.mem_map.mp hg with ⟨j, hj, rfl⟩
      intro h
      rcases List.mem_map.mp h with ⟨w, hw, he⟩
      exact hv (Finset.mem_image.mpr ⟨w, ws_mem.mpr (hgel j hj w hw), he⟩)
    have hz : (js.map new).filter (fun g => decide (v ∈ g.inputs)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro g hg
      simp [hnot g hg]
    have hout : some (rr o) ≠ some v := by
      intro he
      exact hv (Finset.mem_image.mpr ⟨o, ws_mem.mpr hoel, Option.some.inj he⟩)
    simp [readers, hz, hout]
  have hsub : ws.image rr ⊆ Finset.range (N + (js.map new).length) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
    simpa [rr, js] using renum_bound (ws_mem.mp hw)
  unfold extra
  have hsum : (∑ v ∈ ws.image rr, (readers (js.map new) (some (rr o)) v - 1)) =
      ∑ v ∈ Finset.range (N + (js.map new).length), (readers (js.map new) (some (rr o)) v - 1) := by
    apply Finset.sum_subset hsub
    intro v _ hv
    simp [outside v hv]
  rw [← hsum, Finset.sum_image rinj]
  exact (Finset.sum_le_sum fun w hw => Nat.sub_le_sub_right (cmp w hw) 1).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _))


def fiber (vs : List Val) (r : ℕ) : Finset ℕ :=
  (Finset.range vs.length).filter fun w => valAt vs w = Val.wire r

lemma card_fiber (vs : List Val) (r : ℕ) : (fiber vs r).card = countVal vs r := by
  induction vs using List.reverseRecOn with
  | nil => simp [fiber, countVal]
  | append_singleton vs v ih =>
    rw [countVal_snoc, ← ih]
    unfold fiber
    have hr : Finset.range (vs.length + 1) = insert vs.length (Finset.range vs.length) := by
      ext w
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    rw [show (vs ++ [v]).length = vs.length + 1 by simp, hr]
    have heq : (Finset.range vs.length).filter (fun w => valAt (vs ++ [v]) w = Val.wire r) =
        (Finset.range vs.length).filter (fun w => valAt vs w = Val.wire r) := by
      apply Finset.filter_congr
      intro w hw
      unfold valAt
      rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hw)]
    have hv : valAt (vs ++ [v]) vs.length = v := by
      rw [valAt, List.getD_append_right _ _ _ _ le_rfl]
      simp
    rw [Finset.filter_insert, heq, hv]
    split
    · rw [Finset.card_insert_of_notMem]
      simp
    · simp

lemma count_bound (gs : List Gate) (p : ℕ → Bool) (S : Finset ℕ)
    (h : ∀ g ∈ gs, ∀ w ∈ g.inputs, p w = true → w ∈ S) :
    readCount gs p ≤ ∑ w ∈ S, readCount gs (ident w) := by
  induction gs using List.reverseRecOn with
  | nil => simp [readCount]
  | append_singleton gs g ih =>
    simp only [readCount_snoc, Finset.sum_add_distrib]
    apply Nat.add_le_add (ih (fun g hg => h g (by simp [hg])))
    by_cases ha : g.inputs.any p = true
    · rcases List.any_eq_true.mp ha with ⟨w, hw, hp⟩
      have hwS := h g (by simp) w hw hp
      have hae : g.inputs.any (ident w) = true := List.any_eq_true.mpr ⟨w, hw, by simp [ident]⟩
      rw [if_pos ha]
      nth_rw 1 [← if_pos (t := (1:ℕ)) (e := 0) hae]
      exact Finset.single_le_sum (f := fun t => if g.inputs.any (ident t) = true then 1 else 0)
        (fun _ _ => Nat.zero_le _) hwS
    · simp [ha]

lemma core_bound (N : ℕ) (rho : ℕ → Option Bool) (C : Circuit)
    (h : ordered N C.gates) (ho : C.output < N + C.gates.length) (o : ℕ)
    (he : valAt (pass N rho C).2 C.output = Val.wire o) :
    extra N (pass N rho C).1 (some o) ≤
      ∑ w ∈ (Finset.range (N + C.gates.length)).filter
        (fun w => (valAt (pass N rho C).2 w).wireOf.isSome = true),
        (readers C.gates (some C.output) w - 1) := by
  classical
  let st := pass N rho C
  obtain ⟨hlen, hord, hb, hi⟩ := pass_data N rho C.gates h
  change st.2.length = N + C.gates.length at hlen
  change ∀ w r, valAt st.2 w = Val.wire r → r < N + st.1.length at hb
  change ∀ r, countVal st.2 r + readCount st.1 (ident r) ≤
    readCount C.gates (hit st.2 r) + (if r < N + st.1.length then 1 else 0) at hi
  let f := fun w => readers C.gates (some C.output) w - 1
  have cmp (r : ℕ) (hr : r ∈ Finset.range (N + st.1.length)) :
      readers st.1 (some o) r - 1 ≤ ∑ w ∈ fiber st.2 r, f w := by
    have hrs := hi r
    rw [if_pos (Finset.mem_range.mp hr), ← card_fiber] at hrs
    have hcount : readCount C.gates (hit st.2 r) ≤ ∑ w ∈ fiber st.2 r, readCount C.gates (ident w) := by
      apply count_bound
      intro g hg w hw hew
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr ?_, by simpa [hit] using hew⟩
      rw [hlen]
      exact ordered_range h g hg w hw
    have hout : (if some o = some r then 1 else 0) ≤
        ∑ w ∈ fiber st.2 r, (if some C.output = some w then 1 else 0) := by
      by_cases hor : o = r
      · subst r
        simp only [↓reduceIte]
        have hw : C.output ∈ fiber st.2 o :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hlen]; exact ho), he⟩
        have hh := Finset.single_le_sum
          (f := fun w => if some C.output = some w then (1:ℕ) else 0)
          (fun _ _ => Nat.zero_le _) hw
        simpa using hh
      · simp [hor]
    have hle : (∑ w ∈ fiber st.2 r, readers C.gates (some C.output) w) ≤
        (∑ w ∈ fiber st.2 r, f w) + (fiber st.2 r).card := by
      have hcard : (∑ _w ∈ fiber st.2 r, (1:ℕ)) = (fiber st.2 r).card := by simp
      rw [← hcard, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro w hw
      dsimp only [f]
      omega
    simp only [readCount_ident] at hle ⊢
    rw [Finset.sum_add_distrib] at hle
    omega
  unfold extra
  refine (Finset.sum_le_sum cmp).trans_eq ?_
  simp only [fiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr (by rw [hlen])
  intro w hw
  cases hval : valAt st.2 w with
  | const b => simp [show valAt (pass N rho C).2 w = Val.const b from hval, hval, Val.wireOf]
  | wire u =>
    have hu := Finset.mem_range.mpr (hb w u hval)
    simp [show valAt (pass N rho C).2 w = Val.wire u from hval, hval, f, hu, Val.wireOf]

lemma pass_input (N : ℕ) (rho : ℕ → Option Bool) (gs : List Gate) (h : ordered N gs)
    (w : ℕ) (hw : w < N) :
    valAt (gs.foldl (passStep N) ([], initVals N rho)).2 w =
      match rho w with | some b => Val.const b | none => Val.wire w := by
  induction gs using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, valAt, initVals]
    rw [List.getD_eq_getElem _ _ (by simpa using hw)]
    simp <;> rfl
  | append_singleton gs g ih =>
    have hg := (ordered_init h).1
    have hlen := (pass_data N rho gs hg).1
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, passStep]
    have hh : w < (List.foldl (passStep N) ([], initVals N rho) gs).2.length := by
      rw [hlen]
      omega
    split <;> simp only [valAt, List.getD_append _ _ _ _ hh] <;> exact ih hg

lemma main (N : ℕ) (C : Circuit) (Z : Finset ℕ) (hf : IsFolded N C)
    (hn : foldedOut (fold N (zeroing Z) C [C.output]) ≠ none) :
    foldedExtra N (fold N (zeroing Z) C [C.output]) ≤ circuitExtra N C ∧
    ((∃ w < N + C.gates.length, 2 ≤ readers C.gates (some C.output) w ∧ BecomesZero N Z C w) →
      foldedExtra N (fold N (zeroing Z) C [C.output]) + 1 ≤ circuitExtra N C) := by
  classical
  have hord : ordered N C.gates := by
    intro j hj w hw
    apply (hf.2 j hj).2.2.2.1 w
    simpa only [List.getD_eq_getElem _ _ hj] using hw
  let rho := zeroing Z
  let st := pass N rho C
  have hlen : st.2.length = N + C.gates.length := (pass_data N rho C.gates hord).1
  cases he : valAt st.2 C.output with
  | const b =>
    exfalso
    apply hn
    simp only [fold, foldCore, List.map_cons, List.map_nil]
    rw [show (pass N (zeroing Z) C).2.getD C.output (Val.const false) = Val.const b from he]
    rfl
  | wire o =>
    have hc : foldCore N rho C [C.output] = ⟨st.1, [Val.wire o]⟩ := by
      simp only [foldCore, List.map_cons, List.map_nil]
      rw [show (pass N rho C).2.getD C.output (Val.const false) = Val.wire o from he]
    have hp := pass_data N rho C.gates hord
    have hor : o < N + st.1.length := hp.2.2.1 _ _ he
    have hpr := readers_prune_bound N st.1 o hp.2.1 hor
    have hcore := core_bound N rho C hord hf.1 o he
    let used := (Finset.range (N + C.gates.length)).filter
      (fun w => (valAt st.2 w).wireOf.isSome = true)
    let f := fun w => readers C.gates (some C.output) w - 1
    have hle : foldedExtra N (fold N rho C [C.output]) ≤ ∑ w ∈ used, f w := by
      unfold foldedExtra fold
      rw [hc]
      exact hpr.trans hcore
    have hsub : used ⊆ Finset.range (N + C.gates.length) := Finset.filter_subset _ _
    constructor
    · exact hle.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
    · rintro ⟨w, hw, hr, hz⟩
      have hval : valAt st.2 w = Val.const false := by
        rcases hz with ⟨hwN, hwZ⟩ | ⟨hwN, hb⟩
        · have hi := pass_input N rho C.gates hord w hwN
          change valAt st.2 w = _ at hi
          simpa [rho, zeroing, hwZ] using hi
        · unfold valAt
          change st.2.getD w (Val.const true) = Val.const false at hb
          have hwb : w < st.2.length := by omega
          rw [List.getD_eq_getElem _ _ hwb] at hb ⊢
          exact hb
      have hnot : w ∉ used := by
        intro hmem
        have hh := (Finset.mem_filter.mp hmem).2
        rw [hval] at hh
        contradiction
      have hsub' : insert w used ⊆ Finset.range (N + C.gates.length) :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr hw, hsub⟩
      have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub' (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert hnot] at hh
      dsimp only [f] at hh
      exact (Nat.add_le_add hle (show 1 ≤ readers C.gates (some C.output) w - 1 by omega)).trans
        (by rwa [Nat.add_comm] at hh)


end PEqualNP.Outside.L_meta_17746

theorem PEqualNP.Outside.L_meta_17746 : ∀ (N : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (Z : Finset ℕ), PEqualNP.FoldExtra.IsFolded N C → PEqualNP.FoldExtra.foldedOut (PEqualNP.SyntacticFold.fold N (PEqualNP.FoldExtra.zeroing Z) C [C.output]) ≠ none → PEqualNP.FoldExtra.foldedExtra N (PEqualNP.SyntacticFold.fold N (PEqualNP.FoldExtra.zeroing Z) C [C.output]) ≤ PEqualNP.FoldExtra.circuitExtra N C ∧ ((∃ w < N + C.gates.length, 2 ≤ PEqualNP.FoldExtra.readers C.gates (some C.output) w ∧ PEqualNP.FoldExtra.BecomesZero N Z C w) → PEqualNP.FoldExtra.foldedExtra N (PEqualNP.SyntacticFold.fold N (PEqualNP.FoldExtra.zeroing Z) C [C.output]) + 1 ≤ PEqualNP.FoldExtra.circuitExtra N C) :=
  PEqualNP.Outside.L_meta_17746.main
