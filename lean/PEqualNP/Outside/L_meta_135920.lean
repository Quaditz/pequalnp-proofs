import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135920

abbrev Fn (α : Type*) := α → Bool
def invert {α} (f : Fn α) : Fn α := fun x => !(f x)
def meet {α} (a b : Fn α) : Fn α := fun x => a x && b x

def Avail {α : Type*} (S : Set (Fn α)) (f : Fn α) : Prop :=
  (∃ b : Bool, f = fun _ => b) ∨ ∃ a ∈ S, f = a ∨ f = invert a

lemma Avail.src {α : Type*} {S : Set (Fn α)} {f : Fn α} (h : f ∈ S) : Avail S f :=
  Or.inr ⟨f, h, Or.inl rfl⟩

lemma Avail.const {α : Type*} {S : Set (Fn α)} (b : Bool) : Avail S (fun _ => b) :=
  Or.inl ⟨b, rfl⟩

lemma Avail.invert {α : Type*} {S : Set (Fn α)} {f : Fn α} (h : Avail S f) :
    Avail S (PEqualNP.Outside.L_meta_135920.invert f) := by
  rcases h with ⟨b, eq⟩ | ⟨a, ha, eq | eq⟩
  · rw [eq]
    exact .const (!b)
  · rw [eq]
    exact Or.inr ⟨a, ha, Or.inr rfl⟩
  · rw [eq]
    have eq' : PEqualNP.Outside.L_meta_135920.invert
        (PEqualNP.Outside.L_meta_135920.invert a) = a := by
      funext x
      simp [PEqualNP.Outside.L_meta_135920.invert]
    rw [eq']
    exact .src ha

lemma Avail.cases {α : Type*} {S : Set (Fn α)} {M : Fn α → Prop}
    (src : ∀ a ∈ S, M a) (cst : ∀ b : Bool, M (fun _ => b))
    (iv : ∀ a, M a → M (PEqualNP.Outside.L_meta_135920.invert a)) {f} (h : Avail S f) : M f := by
  rcases h with ⟨b, eq⟩ | ⟨a, ha, eq | eq⟩
  · rw [eq]
    exact cst b
  · rw [eq]
    exact src a ha
  · rw [eq]
    exact iv a (src a ha)

def Has {α : Type*} (S : Set (Fn α)) : Nat → Set (Fn α) → Prop
  | 0, F => ∀ f ∈ F, Avail S f
  | k+1, F => (∀ f ∈ F, Avail S f) ∨
      ∃ a b, Avail S a ∧ Avail S b ∧ Has (insert (meet a b) S) k F

lemma Has.done {α : Type*} {S F : Set (Fn α)} {k}
    (h : ∀ f ∈ F, Avail S f) : Has S k F := by
  cases k
  · exact h
  · exact Or.inl h

lemma Has.step {α : Type*} {S F : Set (Fn α)} {k} {a b : Fn α}
    (ha : Avail S a) (hb : Avail S b) (h : Has (insert (meet a b) S) k F) :
    Has S (k+1) F := Or.inr ⟨a, b, ha, hb, h⟩

lemma Has.elimination {α : Type*} {M : Set (Fn α) → Nat → Set (Fn α) → Prop}
    (done : ∀ {S k F}, (∀ f ∈ F, Avail S f) → M S k F)
    (step : ∀ {S k a b F}, Avail S a → Avail S b → Has (insert (meet a b) S) k F →
      M (insert (meet a b) S) k F → M S (k+1) F)
    {S k F} (h : Has S k F) : M S k F := by
  induction k generalizing S with
  | zero => exact done h
  | succ k ih =>
    rcases h with h | ⟨a, b, ha, hb, h⟩
    · exact done h
    · exact step ha hb h (ih h)

lemma Avail.lift {α : Type*} {S T : Set (Fn α)} (h : ∀g∈S,Avail T g) {f} (p : Avail S f) :
    Avail T f :=
  Avail.cases h Avail.const (fun _ ih => ih.invert) p

lemma Avail.extend {α : Type*} {S : Set (Fn α)} {a f} (p : Avail S f) :
    Avail (insert a S) f := p.lift (fun _ hs=>.src (Set.mem_insert_of_mem _ hs))

lemma Avail.map {α β : Type*} {S : Set (Fn α)} {T : Set (Fn β)} (φ : β→α)
    (h : ∀g∈S,Avail T (g∘φ)) {f} (p : Avail S f) : Avail T (f∘φ) := by
  exact Avail.cases h (fun b => .const b) (fun _ ih => ih.invert) p

lemma Has.map {α β : Type*} {S : Set (Fn α)} {T : Set (Fn β)} (φ : β→α)
    (h : ∀g∈S,Avail T (g∘φ)) {k F} (p : Has S k F) : Has T k ((fun f => f ∘ φ) '' F) := by
  refine Has.elimination (M := fun S k F => ∀ {T : Set (Fn β)},
    (∀ g ∈ S, Avail T (g ∘ φ)) → Has T k ((fun f => f ∘ φ) '' F)) ?_ ?_ p h
  · intro S k F hp T h
    apply Has.done
    rintro _ ⟨f, hf, rfl⟩
    exact (hp f hf).map φ h
  · intro S k a b F ha hb _ ih T h
    apply Has.step (ha.map φ h) (hb.map φ h)
    apply ih
    rintro g (rfl|hg)
    · exact .src (Set.mem_insert _ _)
    · exact (h g hg).extend

def Inputs {n} : Set (Fn (Fin n→Bool)) := {g | ∃ i : Fin n,g=fun x=>x i}

lemma meetFalseR {α} (a : Fn α) : meet a (fun _=>false)=(fun _=>false) := by funext x;simp [meet]
lemma meetTrueR {α} (a : Fn α) : meet a (fun _=>true)=a := by funext x;simp [meet]
lemma meetFalseL {α} (b : Fn α) : meet (fun _=>false) b=(fun _=>false) := by funext x;simp [meet]
lemma meetTrueL {α} (b : Fn α) : meet (fun _=>true) b=b := by funext x;simp [meet]

def Restricted {α} (φ : α→α) (f : Fn α) := f∘φ=f ∨ ∃ b : Bool, f∘φ=fun _=>b

lemma Avail.restricted {α : Type*} {φ : α→α} {S : Set (Fn α)}
    (h : ∀g∈S,Restricted φ g) {f} (p : Avail S f) : Restricted φ f := by
  apply Avail.cases h (fun b => Or.inl rfl) ?_ p
  intro g ih
  rcases ih with eq | ⟨b, eq⟩
  · exact Or.inl (congrArg PEqualNP.Outside.L_meta_135920.invert eq)
  · exact Or.inr ⟨!b, congrArg PEqualNP.Outside.L_meta_135920.invert eq⟩

lemma Has.save {α : Type*} {S T : Set (Fn α)} (φ : α→α) (mapS : ∀g∈S,Avail T (g∘φ))
    (good : ∀g∈S,Restricted φ g) {k F f} (p : Has S k F) (hf : f ∈ F) (hn : ¬Restricted φ f) :
    ∃ t, t+1≤k ∧ Has T t ((fun f => f ∘ φ) '' F) := by
  refine Has.elimination (M := fun S k F => ∀ {T : Set (Fn α)},
    (∀ g ∈ S, Avail T (g ∘ φ)) → (∀ g ∈ S, Restricted φ g) → f ∈ F →
    ∃ t, t+1≤k ∧ Has T t ((fun f => f ∘ φ) '' F)) ?_ ?_ p mapS good hf
  · intro S k F hp T mapS good hf
    exact (hn ((hp f hf).restricted good)).elim
  · intro S k a b F ha hb tail ih T mapS good hf
    have ma := ha.map φ mapS
    have mb := hb.map φ mapS
    have finish (cheap : Avail T ((meet a b)∘φ)) : ∃ t, t+1≤k+1 ∧ Has T t ((fun f => f ∘ φ) '' F) := by
      refine ⟨k,le_rfl,tail.map φ ?_⟩
      rintro g (rfl|hg)
      · exact cheap
      · exact mapS g hg
    rcases ha.restricted good with ea|⟨ba,ea⟩
    · rcases hb.restricted good with eb|⟨bb,eb⟩
      · have join : (meet a b)∘φ=meet a b := congrArg₂ meet ea eb
        obtain ⟨t,ht,sm⟩ := ih (T:=insert (meet (a∘φ) (b∘φ)) T) (by
          rintro g (rfl|hg)
          · exact .src (Set.mem_insert _ _)
          · exact (mapS g hg).extend) (by
          rintro g (rfl|hg)
          · exact Or.inl join
          · exact good g hg) hf
        exact ⟨t+1,by omega,.step ma mb sm⟩
      · apply finish
        change Avail T (meet (a∘φ) (b∘φ))
        rw [eb]
        cases bb
        · rw [meetFalseR];exact .const false
        · rw [meetTrueR];exact ma
    · apply finish
      change Avail T (meet (a∘φ) (b∘φ))
      rw [ea]
      cases ba
      · rw [meetFalseL];exact .const false
      · rw [meetTrueL];exact mb

def PinPattern {α : Type*} (φ : Bool→α→α) (g : Fn α) : Prop :=
  (∀ b,g∘φ b=g) ∨ ∃ q : Bool,∀ b,g∘φ b=(fun _=>decide (b≠q))

lemma PinPattern.restrict {α : Type*} {φ : Bool→α→α} {g : Fn α}
    (h : PinPattern φ g) (b : Bool) : Restricted (φ b) g := by
  rcases h with same|⟨q,eq⟩
  · exact .inl (same b)
  · exact .inr ⟨_,eq b⟩

lemma Avail.pattern {α : Type*} {φ : Bool→α→α} {S : Set (Fn α)} {g : Fn α}
    (h : ∀ f∈S,PinPattern φ f) (a : Avail S g) : PinPattern φ g := by
  apply Avail.cases h (fun _ => Or.inl (fun _ => rfl)) ?_ a
  intro f ih
  rcases ih with same | ⟨q, eq⟩
  · exact Or.inl (fun b => congrArg PEqualNP.Outside.L_meta_135920.invert (same b))
  · refine Or.inr ⟨!q, ?_⟩
    intro v
    have z := congrArg PEqualNP.Outside.L_meta_135920.invert (eq v)
    cases q <;> cases v <;> exact z

lemma Has.saveTwo {α : Type*} {S : Set (Fn α)} {k : Nat} {F : Set (Fn α)} {f : Fn α}
    (p : Has S k F) (hf : f ∈ F) (φ : Bool→α→α) {T : Bool→Set (Fn α)}
    (maps : ∀ v g,g∈S → Avail (T v) (g∘φ v))
    (shapes : ∀g∈S,PinPattern φ g) (nontrivial : ∀v,¬Restricted (φ v) f) :
    ∃ v t,t+2≤k ∧ Has (T v) t ((fun f => f ∘ φ v) '' F) := by
  refine Has.elimination (M := fun S k F => f ∈ F → ∀ {T : Bool → Set (Fn α)},
    (∀ v g, g ∈ S → Avail (T v) (g ∘ φ v)) → (∀ g ∈ S, PinPattern φ g) →
    ∃ v t, t+2≤k ∧ Has (T v) t ((fun f => f ∘ φ v) '' F)) ?_ ?_ p hf maps shapes
  · intro S k F last hf T maps shapes
    exact (nontrivial false (((last f hf).pattern shapes).restrict false)).elim
  · intro S k a b F ha hb tail ih hf T maps shapes
    have finish (v : Bool) (dead : (meet a b)∘φ v=(fun _=>false)) :
        ∃ v t,t+2≤k+1 ∧ Has (T v) t ((fun f => f ∘ φ v) '' F) := by
      obtain ⟨q,sz,net⟩:=tail.save (T:=T v) (φ v) (by
        rintro g (rfl|m)
        · rw [dead];exact .const false
        · exact maps _ _ m) (by
        rintro g (rfl|m)
        · exact .inr ⟨false,dead⟩
        · exact (shapes _ m).restrict v) hf (nontrivial v)
      exact ⟨v,q,by omega,net⟩
    rcases ha.pattern shapes with sa|⟨v,eq⟩
    · rcases hb.pattern shapes with sb|⟨v,eq⟩
      · obtain ⟨v,q,sz,net⟩:=ih hf (T:=fun v=>insert (meet (a∘φ v) (b∘φ v)) (T v))
          (by intro v g m;rcases m with rfl|m
              · exact .src (Set.mem_insert _ _)
              · exact (maps _ _ m).extend)
          (by rintro g (rfl|m)
              · exact .inl (fun v=>congrArg₂ meet (sa v) (sb v))
              · exact shapes _ m)
        exact ⟨v,q+1,by omega,.step (ha.map _ (maps v)) (hb.map _ (maps v)) net⟩
      · apply finish v
        change meet (a∘φ v) (b∘φ v) = _
        rw [eq v];simp [meetFalseR]
    · apply finish v
      change meet (a∘φ v) (b∘φ v) = _
      rw [eq v];simp [meetFalseL]

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def price : GateOp → Nat | .not => 0 | _ => 1
def binaryCount : List Gate → Nat
  | [] => 0
  | g::gs => price g.op + binaryCount gs

lemma Has.bump {α : Type*} {S : Set (Fn α)} {k F} (p : Has S k F) : Has S (k+1) F := by
  refine Has.elimination (M := fun S k F => Has S (k+1) F) ?_ ?_ p
  · intro S k F h
    exact .done h
  · intro S k a b F ha hb _ ih
    exact .step ha hb ih

def applied {α} (g : Gate) (state : List (Fn α)) : Fn α := fun x =>
  g.op.eval (g.inputs.map (fun i => (state.getD i (fun _=>false)) x))
def run {α} (gs : List Gate) (state : List (Fn α)) : List (Fn α) :=
  gs.foldl (fun s g=>s++[applied g s]) state

lemma availGet {α : Type*} {S : Set (Fn α)} {st : List (Fn α)} (hs : ∀f∈st,Avail S f)
    (i : Nat) : Avail S (st.getD i (fun _=>false)) := by
  by_cases h : i<st.length
  · rw [List.getD_eq_getElem _ _ h]; exact hs _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; exact .const false

lemma gateCost {α : Type*} {S : Set (Fn α)} (g : Gate) (st : List (Fn α))
    (old : ∀f∈st,Avail S f)
    (legal : (g.op=.and ∨ g.op=.or ∨ g.op=.not) ∧ g.inputs.length≤2)
    {F k} (tail : ∀ T : Set (Fn α), (∀ a∈st,Avail T a) → Avail T (applied g st) → Has T k F) :
    Has S (price g.op + k) F := by
  have base (A : Avail S (applied g st)) : Has S k F := tail S old A
  have ext (a : Fn α) : ∀u∈st,Avail (insert a S) u := fun u hu=>(old u hu).extend
  obtain ⟨op,len⟩ := legal
  cases g with | mk opg ins =>
  change opg=.and ∨ opg=.or ∨ opg=.not at op
  change ins.length≤2 at len
  match ins,len with
  | [],_ =>
    have free := base (Avail.const (opg.eval []))
    rcases op with rfl|rfl|rfl <;> simp [price,Nat.add_comm] <;> first | exact free.bump | exact free
  | [i],_ =>
    let a := st.getD i (fun _=>false)
    have ha : Avail S a := availGet old i
    rcases op with rfl|rfl|rfl
    · have e : applied ⟨.and,[i]⟩ st=a := by funext x;simp [applied,a,GateOp.eval]
      simpa [price,Nat.add_comm] using (base (e ▸ ha)).bump
    · have e : applied ⟨.or,[i]⟩ st=a := by funext x;simp [applied,a,GateOp.eval]
      simpa [price,Nat.add_comm] using (base (e ▸ ha)).bump
    · simpa [price] using base ha.invert
  | [i,j],_ =>
    let a := st.getD i (fun _=>false)
    let b := st.getD j (fun _=>false)
    have ha : Avail S a := availGet old i
    have hb : Avail S b := availGet old j
    rcases op with rfl|rfl|rfl
    · have e : applied ⟨.and,[i,j]⟩ st=meet a b := by funext x;simp [applied,a,b,meet,GateOp.eval]
      have h := tail (insert (meet a b) S) (ext _) (e ▸ Avail.src (Set.mem_insert _ _))
      simpa [price,Nat.add_comm] using Has.step ha hb h
    · have e : applied ⟨.or,[i,j]⟩ st=invert (meet (invert a) (invert b)) := by
        funext x;simp [applied,a,b,meet,invert,GateOp.eval]
      have h := tail (insert (meet (invert a) (invert b)) S) (ext _)
        (e ▸ (Avail.src (Set.mem_insert _ _)).invert)
      simpa [price,Nat.add_comm] using Has.step ha.invert hb.invert h
    · simpa [price] using base ha.invert

lemma listAIG {α : Type*} (gs : List Gate) (legal : ∀g∈gs,
    (g.op=.and ∨ g.op=.or ∨ g.op=.not) ∧ g.inputs.length≤2)
    (st : List (Fn α)) (S : Set (Fn α)) (old : ∀f∈st,Avail S f) (O : Set Nat) :
    Has S (binaryCount gs) ((fun o => (run gs st).getD o (fun _=>false)) '' O) := by
  induction gs generalizing st S with
  | nil =>
    apply Has.done
    rintro _ ⟨o, _, rfl⟩
    exact availGet old o
  | cons g gs ih =>
    apply gateCost g st old (legal g (by simp))
    intro T prev h
    apply ih (fun u hu=>legal u (by simp [hu])) (st++[applied g st]) T
    intro u hu
    rcases List.mem_append.mp hu with u0|u1
    · exact prev u u0
    · have eq := List.mem_singleton.mp u1;exact eq ▸ h

lemma mapRun {α} (gs : List Gate) (st : List (Fn α)) (x : α) :
    (run gs st).map (fun a=>a x) =
    gs.foldl (fun s g=>s++[g.op.eval (g.inputs.map (fun j=>s.getD j false))]) (st.map (fun a=>a x)) := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih =>
    simp only [run,List.foldl_cons] at ih ⊢
    rw [ih]
    congr 1
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_cancel_left_eq]
    congr 2
    unfold applied
    congr 1
    apply List.map_congr_left
    intro i _
    exact (List.getD_map st (fun _=>false) (n:=i) (fun a : Fn α=>a x)).symm

lemma circuitAIG {n} (C : Circuit) (legal : FanInTwo C) (O : Set Nat) :
    Has Inputs (binaryCount C.gates)
      ((fun o (x : Fin n → Bool) => (C.wires (List.ofFn x)).getD o false) '' O) := by
  let st : List (Fn (Fin n→Bool)) := List.ofFn (fun i x=>x i)
  have h := listAIG C.gates (by simpa [FanInTwo] using legal) st Inputs (by
    intro f hf
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp hf
    exact .src ⟨i,eq.symm⟩) O
  have ee : ∀ o : Nat, (fun x : Fin n → Bool => (C.wires (List.ofFn x)).getD o false) = (run C.gates st).getD o (fun _ => false) := by
    intro o
    funext x
    have hst : st.map (fun a=>a x)=List.ofFn x := by simp [st,List.map_ofFn,Function.comp_def]
    have eq := mapRun C.gates st x
    rw [hst] at eq
    rw [show C.wires (List.ofFn x)=(run C.gates st).map (fun a=>a x) from eq.symm]
    exact List.getD_map _ (fun _=>false) (n:=o) (fun a : Fn (Fin n → Bool)=>a x)
  simpa only [ee] using h

lemma binaryCount_add_notCount (gs : List Gate) :
    binaryCount gs + PEqualNP.NotBracket.notCount ⟨gs, 0⟩ = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold PEqualNP.NotBracket.notCount at ih
    dsimp only at ih
    cases h : g.op <;> simp [binaryCount, PEqualNP.NotBracket.notCount, h, price] <;> omega

lemma Has.mono {α : Type*} {S : Set (Fn α)} {F G : Set (Fn α)} {k}
    (h : Has S k F) (sub : G ⊆ F) : Has S k G := by
  refine Has.elimination (M := fun S k F => G ⊆ F → Has S k G) ?_ ?_ h sub
  · intro S k F h sub
    exact .done (fun f hf => h f (sub hf))
  · intro S k a b F ha hb _ ih sub
    exact .step ha hb (ih sub)

def pin {d : Nat} (i : Fin d) (v : Bool) (x : Fin d → Bool) : Fin d → Bool :=
  Function.update x i v

lemma pin_input_maps {d} (i : Fin d) (v : Bool) :
    ∀ g ∈ (Inputs : Set (Fn (Fin d → Bool))), Avail Inputs (g ∘ pin i v) := by
  rintro _ ⟨j, rfl⟩
  by_cases e : j = i
  · subst j
    have eq : ((fun x : Fin d → Bool => x i) ∘ pin i v) = fun _ => v := by
      funext x
      simp [pin]
    rw [eq]
    exact .const v
  · have eq : ((fun x : Fin d → Bool => x j) ∘ pin i v) = fun x => x j := by
      funext x
      simp [pin, e]
    rw [eq]
    exact .src ⟨j, rfl⟩

lemma pin_input_shapes {d} (i : Fin d) :
    ∀ g ∈ (Inputs : Set (Fn (Fin d → Bool))), PinPattern (pin i) g := by
  rintro _ ⟨j, rfl⟩
  by_cases e : j = i
  · subst j
    refine Or.inr ⟨false, fun b => ?_⟩
    funext x
    cases b <;> simp [pin]
  · exact Or.inl (fun b => by funext x; simp [pin, e])

def row (n q : Nat) (i : Fin n) : Fin (n + n*q) := ⟨i.val, by omega⟩

def cell (n q : Nat) (i : Fin n) (j : Fin q) : Fin (n + n*q) :=
  ⟨n + i.val*q + j.val, by
    have h := Nat.mul_le_mul_right q (show i.val + 1 ≤ n by omega)
    rw [Nat.add_mul, Nat.one_mul] at h
    have hj := j.isLt
    omega⟩

lemma row_ne_cell {n q} (i l : Fin n) (j : Fin q) :
    row n q i ≠ cell n q l j := by
  intro eq
  have v := congrArg Fin.val eq
  have hi := i.isLt
  simp only [row, cell] at v
  omega

lemma cell_eq_iff {n q} (i l : Fin n) (j t : Fin q) :
    cell n q i j = cell n q l t ↔ i = l ∧ j = t := by
  constructor
  · intro eq
    have v := congrArg Fin.val eq
    simp only [cell] at v
    have jlt := j.isLt
    have tlt := t.isLt
    have iv : i.val = l.val := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · have hb := Nat.mul_le_mul_right q (show i.val + 1 ≤ l.val by omega)
        rw [Nat.add_mul, Nat.one_mul] at hb
        omega
      · have hb := Nat.mul_le_mul_right q (show l.val + 1 ≤ i.val by omega)
        rw [Nat.add_mul, Nat.one_mul] at hb
        omega
    exact ⟨Fin.ext iv, Fin.ext (by rw [iv] at v; omega)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def target {n q} (j : Fin q) (k : Nat) (A : Fin n → Bool) (x : Fin (n+n*q) → Bool) : Bool :=
  decide (∃ i : Fin n, x (row n q i) = true ∧
    (if i.val < k then x (cell n q i j) else A i) = true)

def full {n q} (j : Fin q) : Fn (Fin (n+n*q) → Bool) :=
  target j n (fun _ => false)

def outputs (n q m : Nat) : Set (Fn (Fin (n+n*q) → Bool)) :=
  {f | ∃ j : Fin q, j.val < m ∧ f = full j}

lemma full_eq {n q} (x : Fin (n+n*q) → Bool) (j : Fin q) :
    full j x = (List.range n).any (fun i =>
      (List.ofFn x).getD i false && (List.ofFn x).getD (n+i*q+j.val) false) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  simp only [full, target, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hji⟩
    refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
    have t := (cell n q i j).isLt
    simp only [cell] at t
    rw [Bool.and_eq_true]
    have ilt := (row n q i).isLt
    change i.val < n+n*q at ilt
    simpa [i.isLt, ilt, t, row, cell] using And.intro hi hji
  · rintro ⟨i, hi, ht⟩
    let l : Fin n := ⟨i, List.mem_range.mp hi⟩
    have t := (cell n q l j).isLt
    change n+i*q+j.val < n+n*q at t
    have ilt : i < n+n*q := (row n q l).isLt
    refine ⟨l, ?_⟩
    simpa [List.getD_eq_getElem, ilt, t, target, l, List.mem_range.mp hi, row, cell] using ht

lemma target_single {n q} (j : Fin q) (k : Nat) (A : Fin n → Bool)
    (x : Fin (n+n*q) → Bool) (i : Fin n)
    (h : ∀ l : Fin n, x (row n q l) = decide (l = i)) :
    target j k A x = if i.val < k then x (cell n q i j) else A i := by
  apply Bool.eq_iff_iff.mpr
  simp [target, h]

lemma target_zero {n q} (j : Fin q) (k : Nat) (A : Fin n → Bool)
    (x : Fin (n+n*q) → Bool) (h : ∀ l : Fin n, x (row n q l) = false) :
    target j k A x = false := by
  simp [target, h]

lemma pin_full_other {n q} {j t : Fin q} (h : t ≠ j) (i : Fin n) (b : Bool) :
    full (n := n) t ∘ pin (cell n q i j) b = full t := by
  funext x
  have hh (l : Fin n) : cell n q l t ≠ cell n q i j := fun eq =>
    h ((cell_eq_iff ..).mp eq).2
  simp [full, target, pin, row_ne_cell, hh]

lemma pin_target {n q} (j : Fin q) (k : Nat) (A : Fin n → Bool)
    (i : Fin n) (hi : i.val = k) (b : Bool) :
    target j (k+1) A ∘ pin (cell n q i j) b = target j k (Function.update A i b) := by
  funext x
  have hh (l : Fin n) :
      (if l.val < k+1 then pin (cell n q i j) b x (cell n q l j) else A l) =
      (if l.val < k then x (cell n q l j) else Function.update A i b l) := by
    by_cases e : l = i
    · subst l
      simp [hi, pin, Function.update]
    · have hcell : cell n q l j ≠ cell n q i j := fun eq => e ((cell_eq_iff ..).mp eq).1
      have hv : l.val ≠ k := fun he => e (Fin.ext (he.trans hi.symm))
      have he : l.val < k+1 ↔ l.val < k := by omega
      simp [he, pin, hcell, e]
  change target j (k+1) A (pin (cell n q i j) b x) = _
  apply Bool.eq_iff_iff.mpr
  simp only [target, decide_eq_true_eq, hh]
  have hrow (l : Fin n) : pin (cell n q i j) b x (row n q l) = x (row n q l) :=
    by simp [pin, row_ne_cell]
  simp only [hrow]

def spike {n q} (i : Fin n) (b : Bool) (x : Fin (n+n*q)) : Bool :=
  if x.val < n then decide (x.val = i.val) else b

lemma spike_rows {n q} (i l : Fin n) (b : Bool) :
    spike (q:=q) i b (row n q l) = decide (l = i) := by
  have h : l.val = i.val ↔ l = i := ⟨Fin.ext, fun h => congrArg Fin.val h⟩
  simp [spike, row, l.isLt, h]

lemma spike_cells {n q} (i l : Fin n) (j : Fin q) (b : Bool) :
    spike i b (cell n q l j) = b := by
  have h : ¬(cell n q l j).val < n := by change ¬n + l.val*q + j.val < n; omega
  simp [spike, h]

lemma pin_target_not_same {n q} (j : Fin q) (k : Nat) (A : Fin n → Bool)
    (i : Fin n) (hi : i.val = k) (b : Bool) :
    target j (k+1) A ∘ pin (cell n q i j) b ≠ target j (k+1) A := by
  intro eq
  have e := congrFun eq (spike i (!b))
  have h (l : Fin n) : pin (cell n q i j) b (spike i (!b)) (row n q l) = decide (l = i) := by
    rw [pin, Function.update_of_ne (row_ne_cell l i j), spike_rows]
  change target j (k+1) A (pin (cell n q i j) b (spike i (!b))) =
    target j (k+1) A (spike i (!b)) at e
  rw [target_single j _ _ _ i h, target_single j _ _ _ i (fun l => spike_rows i l _)] at e
  cases b <;> simp [hi, pin, spike_cells] at e

lemma pin_target_nonconst {n q} (j : Fin q) (k : Nat) (A : Fin n → Bool)
    (i : Fin n) (hi : i.val = k) (b : Bool) (hn : 0 < k ∨ b = true) :
    ∀ z : Bool, target j (k+1) A ∘ pin (cell n q i j) b ≠ fun _ => z := by
  intro z eq
  have e := congrFun eq (fun _ => false)
  change target j (k+1) A (pin (cell n q i j) b (fun _ => false)) = z at e
  rw [target_zero _ _ _ _ (by intro l; simp [pin, row_ne_cell])] at e
  subst z
  have hh (l : Fin n) (t : Fin n) :
      pin (cell n q i j) b (spike t true) (row n q l) = decide (l = t) := by
    rw [pin, Function.update_of_ne (row_ne_cell l i j), spike_rows]
  rcases hn with hk | hb
  · let t : Fin n := ⟨0, by have := i.isLt; omega⟩
    have ht : t.val < k+1 := by simp [t]
    have hti : t ≠ i := fun e => by
      have he := congrArg Fin.val e
      simp [t, hi] at he
      omega
    have hc : cell n q t j ≠ cell n q i j := fun eq => hti ((cell_eq_iff ..).mp eq).1
    have e := congrFun eq (spike t true)
    change target j (k+1) A (pin (cell n q i j) b (spike t true)) = false at e
    rw [target_single _ _ _ _ t (fun l => hh l t), ite_eq_left ht] at e
    simp [pin, hc, spike_cells] at e
  · have e := congrFun eq (spike i true)
    change target j (k+1) A (pin (cell n q i j) b (spike i true)) = false at e
    rw [target_single _ _ _ _ i (fun l => hh l i)] at e
    simp [hi, pin, hb] at e

lemma pin_family {n q} (j : Fin q) (m k : Nat) (A : Fin n → Bool)
    (i : Fin n) (hi : i.val = k) (hj : j.val = m) (b : Bool) :
    (fun f => f ∘ pin (cell n q i j) b) '' (insert (target j (k+1) A) (outputs n q m)) =
      insert (target j k (Function.update A i b)) (outputs n q m) := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    rcases hg with rfl | ⟨t, ht, rfl⟩
    · dsimp only
      rw [pin_target j k A i hi b]
      exact Set.mem_insert _ _
    · dsimp only
      rw [pin_full_other (show t ≠ j from fun e => by subst t; omega) i b]
      exact Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨_, Set.mem_insert _ _, pin_target j k A i hi b⟩
    · exact ⟨_, Set.mem_insert_of_mem _ ⟨t, ht, rfl⟩,
        pin_full_other (show t ≠ j from fun e => by subst t; omega) i b⟩

lemma column_bound {n q m} (j : Fin q) (hj : j.val = m)
    (base : ∀ k, Has Inputs k (outputs n q m) → m*(2*n-1) ≤ k)
    (r : Nat) (hr : r ≤ n) (A : Fin n → Bool) (cost : Nat)
    (h : Has Inputs cost (insert (target j r A) (outputs n q m))) :
    m*(2*n-1) + (2*r-1) ≤ cost := by
  induction r generalizing A cost with
  | zero =>
    simpa using base cost (h.mono (Set.subset_insert _ _))
  | succ k ih =>
    let i : Fin n := ⟨k, by omega⟩
    have hi : i.val = k := rfl
    have hf : target j (k+1) A ∈ insert (target j (k+1) A) (outputs n q m) :=
      Set.mem_insert _ _
    have nontriv (b : Bool) (hb : 0 < k ∨ b = true) :
        ¬Restricted (pin (cell n q i j) b) (target j (k+1) A) := by
      rintro (eq | ⟨z, eq⟩)
      · exact pin_target_not_same j k A i hi b eq
      · exact pin_target_nonconst j k A i hi b hb z eq
    cases k with
    | zero =>
      obtain ⟨t, ht, net⟩ := h.save (pin (cell n q i j) true) (pin_input_maps _ _)
        (fun g hg => ((pin_input_shapes _ g hg).restrict true)) hf (nontriv true (Or.inr rfl))
      rw [pin_family j m 0 A i hi hj true] at net
      have lb := base t (net.mono (Set.subset_insert _ _))
      omega
    | succ k =>
      obtain ⟨b, t, ht, net⟩ := h.saveTwo hf (pin (cell n q i j)) (pin_input_maps _)
        (pin_input_shapes _) (fun b => nontriv b (Or.inl (Nat.zero_lt_succ k)))
      rw [pin_family j m (k+1) A i hi hj b] at net
      have lb := ih (by omega) _ _ net
      omega

lemma outputs_succ {n q m} (hm : m < q) :
    outputs n q (m+1) = insert (full ⟨m, hm⟩) (outputs n q m) := by
  ext f
  change (∃ j : Fin q, j.val < m+1 ∧ f = full j) ↔
    f ∈ insert (full ⟨m, hm⟩) (outputs n q m)
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases e : j.val = m
    · have eq : j = ⟨m, hm⟩ := Fin.ext e
      rw [eq]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨j, by omega, rfl⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨m, hm⟩, Nat.lt_succ_self _, rfl⟩
    · exact ⟨j, by omega, rfl⟩

lemma outputs_bound (n q m : Nat) (hm : m ≤ q) :
    ∀ k, Has Inputs k (outputs n q m) → m*(2*n-1) ≤ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro k h
    have hj : m < q := by omega
    rw [outputs_succ hj] at h
    have lb := column_bound (n:=n) ⟨m, hj⟩ rfl (ih (by omega)) n le_rfl (fun _ => false) k h
    simpa [Nat.succ_mul] using lb

lemma lower (n q : Nat) (C : Circuit) (o : Fin q → Nat) (hC : FanInTwo C)
    (h : ∀ (x : Fin (n+n*q) → Bool) (j : Fin q),
      (C.wires (List.ofFn x)).getD (o j) false =
        (List.range n).any (fun i =>
          (List.ofFn x).getD i false && (List.ofFn x).getD (n+i*q+j.val) false)) :
    q*(2*n-1) + PEqualNP.NotBracket.notCount C ≤ C.size := by
  have net := circuitAIG (n:=n+n*q) C hC (Set.range o)
  have incl : outputs n q q ⊆
      (fun o (x : Fin (n+n*q) → Bool) => (C.wires (List.ofFn x)).getD o false) '' Set.range o := by
    rintro _ ⟨j, _, rfl⟩
    exact ⟨o j, ⟨j, rfl⟩, funext (fun x => (h x j).trans (full_eq x j).symm)⟩
  have lb := outputs_bound n q q le_rfl _ (net.mono incl)
  have sz : binaryCount C.gates + PEqualNP.NotBracket.notCount C = C.size :=
    binaryCount_add_notCount C.gates
  omega

def push (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def sim (G : List Gate) (w : List Bool) : List Bool := G.foldl push w

lemma sim_append (G H : List Gate) (w : List Bool) :
    sim (G ++ H) w = sim H (sim G w) := by
  simp [sim, List.foldl_append]

lemma sim_length (G : List Gate) (w : List Bool) :
    (sim G w).length = w.length + G.length := by
  induction G generalizing w with
  | nil => simp [sim]
  | cons g G ih =>
    change (sim G (push w g)).length = _
    rw [ih]
    simp [push]
    omega

lemma sim_get (G : List Gate) (w : List Bool) (i : Nat) (hi : i < w.length) :
    (sim G w).getD i false = w.getD i false := by
  induction G generalizing w with
  | nil => rfl
  | cons g G ih =>
    change (sim G (push w g)).getD i false = _
    rw [ih _ (by simp [push]; omega)]
    exact List.getD_append _ _ _ _ hi

def land (a b : Nat) : Gate := ⟨.and, [a,b]⟩
def lor (a b : Nat) : Gate := ⟨.or, [a,b]⟩

lemma push_and (w : List Bool) (a b : Nat) :
    push w (land a b) = w ++ [w.getD a false && w.getD b false] := by
  simp [push, land, GateOp.eval]

lemma push_or (w : List Bool) (a b : Nat) :
    push w (lor a b) = w ++ [w.getD a false || w.getD b false] := by
  simp [push, lor, GateOp.eval]

lemma getD_last (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

def pairGate (n q j i : Nat) : Gate := land i (n+i*q+j)

def col (n q j base : Nat) : Nat → List Gate
  | 0 => [pairGate n q j 0]
  | k+1 => col n q j base k ++ [pairGate n q j (k+1), lor (base + 2*k) (base + 2*k+1)]

lemma col_length (n q j base k : Nat) :
    (col n q j base k).length = 2*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [col, ih]; omega

def term (n q j : Nat) (x : List Bool) (i : Nat) : Bool :=
  x.getD i false && x.getD (n+i*q+j) false

def prefixProduct (n q j r : Nat) (x : List Bool) : Bool :=
  (List.range r).any (term n q j x)

lemma prefixProduct_succ (n q j r : Nat) (x : List Bool) :
    prefixProduct n q j (r+1) x = (prefixProduct n q j r x || term n q j x r) := by
  simp [prefixProduct, List.range_succ, List.any_append]

lemma pairGate_eval {n q j i : Nat} {w x : List Bool} (hx : x.length = n+n*q)
    (hj : j < q) (hi : i < n) (hw : ∀ a < x.length, w.getD a false = x.getD a false) :
    push w (pairGate n q j i) = w ++ [term n q j x i] := by
  have ha : i < x.length := by omega
  have hb : n+i*q+j < x.length := by
    have := (cell n q ⟨i, hi⟩ ⟨j, hj⟩).isLt
    simpa only [hx, cell] using this
  rw [pairGate, push_and, term, hw _ ha, hw _ hb]

lemma col_eval (n q j : Nat) (x w : List Bool) (hx : x.length = n+n*q) (hj : j < q)
    (hw : x.length ≤ w.length) (hget : ∀ a < x.length, w.getD a false = x.getD a false)
    (k : Nat) (hk : k < n) :
    (sim (col n q j w.length k) w).getD (w.length + 2*k) false = prefixProduct n q j (k+1) x := by
  induction k with
  | zero =>
    simp only [col, show 2*0 = 0 by rfl, Nat.add_zero]
    change (push w (pairGate n q j 0)).getD w.length false = _
    rw [pairGate_eval hx hj hk hget, getD_last]
    simp [prefixProduct, List.range_succ]
  | succ k ih =>
    have older := ih (by omega)
    rw [col, sim_append]
    let v := sim (col n q j w.length k) w
    have vl : v.length = w.length + 2*k+1 := by
      simp [v, sim_length, col_length]
      omega
    have carry (a : Nat) (ha : a < x.length) : v.getD a false = x.getD a false := by
      rw [show v.getD a false = w.getD a false from sim_get _ _ _ (by omega)]
      exact hget a ha
    have oldValid : w.length + 2*k < v.length := by omega
    change (push (push v (pairGate n q j (k+1))) (lor (w.length+2*k) (w.length+2*k+1))).getD
      (w.length+2*(k+1)) false = _
    rw [pairGate_eval hx hj hk carry, push_or]
    rw [List.getD_append _ _ _ _ oldValid]
    rw [← vl, getD_last]
    have loc : w.length + 2 * (k+1) = (v ++ [term n q j x (k+1)]).length := by simp; omega
    rw [loc, getD_last]
    rw [show v.getD (w.length+2*k) false = prefixProduct n q j (k+1) x from older]
    exact (prefixProduct_succ n q j (k+1) x).symm

def bank (n q k : Nat) : Nat → List Gate
  | 0 => []
  | m+1 => bank n q k m ++ col n q m (n+n*q+m*(2*k+1)) k

lemma bank_length (n q k m : Nat) : (bank n q k m).length = m*(2*k+1) := by
  induction m with
  | zero => simp [bank]
  | succ m ih => simp [bank, col_length, ih, Nat.succ_mul]

def addr (n q k j : Nat) : Nat := n+n*q+j*(2*k+1)+2*k

lemma mul_block_le {j m k : Nat} (h : j < m) :
    j*(2*k+1) + 2*k+1 ≤ m*(2*k+1) := by
  simpa [Nat.add_mul, Nat.add_assoc] using
    Nat.mul_le_mul_right (2*k+1) (show j+1 ≤ m by omega)

lemma bank_eval (n q k m : Nat) (x : List Bool) (hx : x.length = n+n*q)
    (hm : m ≤ q) (hk : k < n) :
    ∀ j < m, (sim (bank n q k m) x).getD (addr n q k j) false =
      prefixProduct n q j (k+1) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro j hj
    rw [bank, sim_append]
    let w := sim (bank n q k m) x
    have wlen : w.length = n+n*q+m*(2*k+1) := by simp [w, hx, sim_length, bank_length]
    by_cases h : j < m
    · have hmul := mul_block_le (k:=k) h
      have ha : addr n q k j < w.length := by unfold addr; omega
      rw [show (sim (col n q m (n+n*q+m*(2*k+1)) k) w).getD (addr n q k j) false =
        w.getD (addr n q k j) false from sim_get _ _ _ ha]
      exact ih (by omega) j h
    · have eq : j = m := by omega
      subst j
      have wh : x.length ≤ w.length := by omega
      have wg (a : Nat) (ha : a < x.length) : w.getD a false = x.getD a false := sim_get _ _ _ ha
      simpa only [wlen, addr] using col_eval n q m x w hx (by omega) wh wg k hk

def GoodGate (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

lemma pair_good (n q j i : Nat) : GoodGate (pairGate n q j i) :=
  ⟨Or.inl rfl, le_rfl⟩

lemma lor_good (a b : Nat) : GoodGate (lor a b) :=
  ⟨Or.inr rfl, le_rfl⟩

lemma col_good (n q j base k : Nat) : ∀ g ∈ col n q j base k, GoodGate g := by
  induction k with
  | zero =>
    intro g hg
    rw [col, List.mem_singleton] at hg
    subst g
    exact pair_good _ _ _ _
  | succ k ih =>
    intro g hg
    rw [col, List.mem_append] at hg
    rcases hg with hm | hm
    · exact ih g hm
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact pair_good _ _ _ _
      · rw [List.mem_singleton] at hm
        subst g
        exact lor_good _ _

lemma bank_good (n q k m : Nat) : ∀ g ∈ bank n q k m, GoodGate g := by
  induction m with
  | zero => simp [bank]
  | succ m ih =>
    intro g hg
    rw [bank, List.mem_append] at hg
    exact hg.elim (ih g) (col_good _ _ _ _ _ g)

lemma no_not_of_good {G : List Gate} (h : ∀ g ∈ G, GoodGate g) :
    PEqualNP.NotBracket.notCount ⟨G, 0⟩ = 0 := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    have e := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hg := (h g (List.mem_cons_self ..)).1
    unfold PEqualNP.NotBracket.notCount at e ⊢
    rcases hg with hg | hg <;> simpa [hg] using e

lemma upper (n q : Nat) (hn : 0 < n) :
    ∃ (C : Circuit) (o : Fin q → Nat), FanInTwo C ∧
      (∀ (x : Fin (n+n*q) → Bool) (j : Fin q),
        (C.wires (List.ofFn x)).getD (o j) false =
          (List.range n).any (fun i =>
            (List.ofFn x).getD i false && (List.ofFn x).getD (n+i*q+j.val) false)) ∧
      PEqualNP.NotBracket.notCount C = 0 ∧ C.size = q*(2*n-1) := by
  let k := n-1
  have hk : k+1 = n := by omega
  let C : Circuit := ⟨bank n q k q, 0⟩
  have good := bank_good n q k q
  refine ⟨C, fun j => addr n q k j.val, ?_, ?_, no_not_of_good good, ?_⟩
  · intro g hg
    obtain ⟨op, sz⟩ := good g hg
    exact ⟨by rcases op with op | op <;> simp [op], sz⟩
  · intro x j
    have h := bank_eval n q k q (List.ofFn x) (by simp) le_rfl (by omega) j.val j.isLt
    rw [hk] at h
    exact h
  · change (bank n q k q).length = _
    rw [bank_length, show 2*k+1 = 2*n-1 by omega]

end PEqualNP.Outside.L_meta_135920

theorem PEqualNP.Outside.L_meta_135920 :
  ∀ n q : Nat,
    let computes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin q → Nat) =>
      ∀ (x : Fin (n+n*q) → Bool) (j : Fin q),
        (C.wires (List.ofFn x)).getD (o j) false =
          (List.range n).any (fun i =>
            (List.ofFn x).getD i false && (List.ofFn x).getD (n+i*q+j.val) false)
    (∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin q → Nat),
      PEqualNP.MetaComplexity.FanInTwo C → computes C o →
      q*(2*n-1) + PEqualNP.NotBracket.notCount C ≤ C.size) ∧
    (0 < n → ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin q → Nat),
      PEqualNP.MetaComplexity.FanInTwo C ∧ computes C o ∧
      PEqualNP.NotBracket.notCount C = 0 ∧ C.size = q*(2*n-1)) := by
  intro n q
  exact ⟨PEqualNP.Outside.L_meta_135920.lower n q, PEqualNP.Outside.L_meta_135920.upper n q⟩
