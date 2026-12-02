import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128084__k13_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def permN (_l : List Nat) (v : Nat) : Nat := v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b := by
  intro l hl a b h
  exact h
def symOK (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  rw [show (s.map (permN l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def mkKwM (q : KwD) : KwM := q
def kwOK (_T : Nat) (_q : KwD) : Bool := false
def kwFast (_l : List Nat) (_q : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def LiveM (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ LiveM T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        LiveM T n k (m - 1) (insert (neg a) U))
theorem LiveM.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, LiveM T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
theorem LiveM.stop' {T : Sig} (n k m : Nat) (hp : proper T) : LiveM T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
theorem LiveM.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : LiveM T n k m (insert (bin d a b) U)) :
    LiveM T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : LiveM T n k m (insert (neg a) U)) : LiveM T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.mono {T : Sig} : ∀ {n k m S}, LiveM T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → LiveM T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
theorem LiveM.proper_mem {T : Sig} {n k m S} (h : LiveM T n k m S) : ∀ x ∈ S, proper x := by
  refine LiveM.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
  · intro _ _ hp x hx; rw [Finset.mem_singleton.mp hx]; exact hp
  · intro k m U a b d _ _ ha hb _ _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · exact ih x (Finset.mem_insert_of_mem hx)
  · intro k m U a _ ha _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact ih x (Finset.mem_insert_of_mem hx)
theorem LiveM.size {T : Sig} {n k m S} (h : LiveM T n k m S) : S.card ≤ k + 1 := by
  refine LiveM.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
  · intro _ _ _; simp only [Finset.card_singleton]; omega
  · intro k m U a b d _ hk _ _ _ hf ih
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
  · intro k m U a _ _ hf ih
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    omega
theorem LiveM.diff {T : Sig} {n k m S} (h : LiveM T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine LiveM.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [bit_bin, bit_bin, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [bit_neg, bit_neg, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
theorem LeS_two {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [bit_bin] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
theorem LiveM.markov {T : Sig} {n k m S} (h : LiveM T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine LiveM.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (LeS_two hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (LeS_two hd h12) (LeS_two hd h23) (LeS_two hd h34)⟩
  · intro k m U a hm0 _ _ ih
    refine ⟨fun hm => absurd hm (by omega), fun hm r1 r2 r3 r4 h12 h23 h34 t1 t2 t3 t4 => ?_⟩
    have m1 : m - 1 = 0 := by omega
    have mono := ih.1 m1
    have sub : ∀ {r s}, LeS (insert a U) r s → ∀ e ∈ U, bit r e = true → bit s e = true :=
      fun hl e he => hl e (Finset.mem_insert_of_mem he)
    have ha := fun {r s : Row} (hl : LeS (insert a U) r s) => hl a (Finset.mem_insert_self _ _)
    cases e2 : bit r2 a
    · have e1 : bit r1 a = false := by
        cases e1 : bit r1 a
        · rfl
        · have := ha h12 e1; rw [e2] at this; exact Bool.noConfusion this
      have l : LeS (insert (neg a) U) r1 r2 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [bit_neg, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [bit_neg, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (restrictRows f (observe s))
theorem fmass_insert_le (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (restrictRows f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
theorem fmass_insert (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (restrictRows f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
theorem restrict_obs_neg (f : Row → Row) (a : Sig) :
    restrictRows f (observe (neg a)) = inv (restrictRows f (observe a)) := by
  rw [obs_neg]; rfl
theorem LiveM.contract {T : Sig} {n k m S} (h : LiveM T n k m S) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe T))) :
    ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine LiveM.ind (motive := fun k _ S => ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := extend_comb roots d (Or.inl hd) hp ha hb
    rw [← restrict_comb, ← obs_bin] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Available true n1 (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [fmass_insert f hu] at le2
    have m1 := fmass_insert_le f a (insert b U)
    have m2 := fmass_insert_le f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [restrict_obs_neg]; exact avail_inv rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [fmass_insert f hu, restrict_obs_neg, cost_inv] at le2
    have m1 := fmass_insert_le f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def rawOK (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
theorem W_xor_full {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
theorem rawOK_W {T Tp : Nat} (h : rawOK T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [rawOK, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, W_xor_full])
theorem avail_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row) {bank : List (Wire Row)}
    (ha : Available true bank (restrictRows f (observe (W T)))) : Available true bank (restrictRows f (observe (W Tp))) := by
  rcases rawOK_W h with e | e
  · rwa [← e]
  · rw [e, restrict_obs_neg] at ha
    have := avail_inv rfl ha; rwa [inv_inv'] at this
theorem nc_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe (W Tp)))) : ¬Constant (restrictRows f (observe (W T))) := by
  rcases rawOK_W h with e | e
  · rwa [e]
  · rw [e, restrict_obs_neg]; intro hc; exact nc (inv_inv' (restrictRows f (observe (W Tp))) ▸ inv_constant hc)
def cutState (k : Nat) (l : List Nat) (c : CutV) : Bool :=
  match cutRest true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
theorem fmass_list (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
theorem stateCut {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : CutV} (hc : CutP true R Tp c) (hr : rawOK T Tp = true)
    (nd : (l.map W).Nodup) (h : cutState k l c = true) : ∀ n m, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold cutState at h
  cases hr0 : cutRest true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (nc_raw hr f nc) hreach hs
    have hb := lo q nx r2 (avail_raw hr f hT)
    rw [fmass_list f nd] at le2
    have := sumc_ok dom l
    omega
def delN (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: delN w xs
abbrev EntM := List Nat × Nat × Nat
def decSt (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else get16D WS (c % B - 1) :: decSt WS B f (c / B)
def decD (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List EntM :=
  cs.map (fun c => (decSt WS B 16 (c / 4), t - c % 4, c % 4))
def DeadN (T : Nat) (e : EntM) : Prop := ∀ n, ¬LiveM (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def LevelM (T : Nat) (D : List EntM) : Prop := ∀ e ∈ D, DeadN T e
theorem LevelM_nil (T : Nat) : LevelM T [] := fun _ h => by cases h
theorem LevelM_append {T D1 D2} (h1 : LevelM T D1) (h2 : LevelM T D2) : LevelM T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
theorem delN_map {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (delN w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := delN_map hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [delN, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (W_inj (h x (List.mem_cons_self ..)) hw h')
      simp only [delN, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
theorem delN_sub (w : Nat) : ∀ (l : List Nat), ∀ x ∈ delN w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold delN at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (delN_sub w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
theorem bin_comm2 {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
theorem mem1_of {z : Nat} {s : List Nat} (h : z ∈ s) : mem1 z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
theorem kept_ins (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
theorem not_mem1 {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : mem1 z s = false := by
  cases hm1 : mem1 z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
theorem getD_mem_of {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
theorem gate_split (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (isNot g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (isNot g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : isNot g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => nrm_false a)
    have r := gate_rep false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold Repr represented at r; rw [nrm_false] at r
      exact absurd hp (r.resolve_left hn)
    · rw [nrm_false] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [isNot] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := proper_neg hp
      exact ⟨w.getD i zero, getD_mem_of rfl pa.1, pa, rfl⟩
theorem extractM {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, LiveM T n (gs.countP (fun g => !isNot g)) (gs.countP isNot) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, LiveM.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !isNot g) = gs.countP (fun g => !isNot g) + (if isNot g then 0 else 1) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
    have c2 : (g :: gs).countP isNot = gs.countP isNot + (if isNot g then 1 else 0) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
    rw [c1, c2]
    set z := gv w g
    by_cases hz : z ∈ S ∧ z ∉ w
    · obtain ⟨hzS, hzw⟩ := hz
      have zp := run.proper_mem z hzS
      have hU : ∀ a ∈ S.erase z, a ∈ w := by
        intro a ha
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
        exact (List.mem_append.mp (sub a hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
      have hSz : insert z (S.erase z) = S := Finset.insert_erase hzS
      rcases gate_split w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply LiveM.two' hd pa pb hab
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact hb)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hb
          · exact hU v hv
      · rw [hg]; simp only [ite_true, Nat.add_zero]
        refine ⟨n + 1, insert a (S.erase z), ?_, ?_⟩
        · apply LiveM.one' pa
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          · exact hU v hv
    · refine ⟨n, S, run.mono (by split <;> omega) (by split <;> omega), ?_⟩
      intro a ha
      rcases List.mem_append.mp (sub a ha) with h | h
      · exact h
      · have := List.mem_singleton.mp h; subst this
        by_contra hw; exact hz ⟨ha, hw⟩
theorem two_nots_of {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP isNot := by
  classical
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
theorem lowerSplit {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : rawOK T Tp = true) (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true) (hf : LowN true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : LevelM T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := two_nots_of hnm C legal correct
  have hsum := countP_split C.gates
  have b := baseOK_ok hB
  have hT64 : T < 2 ^ 64 := by simp only [rawOK, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases rawOK_W hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply proper_neg; rw [neg_neg']; exact b.2.2.2.2.2
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  obtain ⟨n, S, run, sub⟩ := extractM C.gates theInputs legal pT (getD_mem_of goalEq pT.1)
  have eqS : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases rawOK_W hraw with e | e
        · rwa [e]
        · rw [e, bit_neg, bit_neg]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP isNot
  · have nc : ¬Constant (restrictRows id (observe (W T))) := observe_proper pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (Reach.start (u := true) (roots := theInputs.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (avail_raw hraw id hT)
    omega
  · have m2 : C.gates.countP isNot = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = theInputs.toFinset := by
      simp only [theInputs, rootsW, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro s hs; rcases List.mem_append.mp hs with h | h; exact h1 s h; exact h2 s h

def w0:=0xaaaaaaaaaaaaaaaa
def w1:=0xcccccccccccccccc
def w2:=0xf0f0f0f0f0f0f0f0
def w3:=0xff00ff00ff00ff00
def w4:=0xcc00cc00cc00cc
def w5:=0xa0a0a0a0a0a0a0a
def w6:=0xf000f000f000f00
def w7:=0x3300330033003300
def w8:=0xf000f000f000f000
def w9:=0xffff0000ffff0000
def w10:=0xffaa0000ffaa
def w11:=0xf0f00000f0f0000
def w12:=0x8888888888888888
def w13:=0xffff8888ffff8888
def w14:=0xff00aa00ff00aa
def w15:=0x3300770033007700
def w16:=0x7700770077007700
def w17:=0x7f0f77007f0f7700
def w18:=0xcccc8888cccc8888
def w19:=0xffaaffaaffaaffaa
def w20:=0xffffaaaaffffaaaa
def w21:=0x33ff22aa33ff22aa
def w22:=0x5f0f55005f0f5500
def w23:=0x7777770077777700
def w24:=0xff0fff00ff0fff00
def w25:=0xcc00cc00cc00cc00
def w26:=0xcc0ccc00cc0ccc00
def w27:=0xcf0fcc00cf0fcc00
def w28:=0xffff7700ffff7700
def w29:=0xffffff00ffffff00
def w30:=0xffffcc00ffffcc00
def w31:=0x5500550055005500
def w32:=0xfff0fff0fff0fff0
def w33:=0xcccccc00cccccc00
def w34:=0xffff5500ffff5500
def w35:=0xff00aa00ff00aa00
def w36:=0xaaaa0000aaaa
def w37:=0xcccc0000cccc
def w38:=0xff000000ff00
def w39:=0xf0f00000f0f0
def w40:=0xff00ffaaff00ffaa
def w41:=0x2222222222222222
def w42:=0xccccfcfcccccfcfc
def w43:=0xfffff0f0fffff0f0
def w44:=0xff005500ff005500
def w45:=0xffff00f0ffff00f0
def w46:=0xccfcccfcccfcccfc
def w47:=0xaa00aa00aa00aa
def w48:=0xf000f000f000f0
def w49:=0xa0a0a0a0a0a0a0a0
def w50:=0xaa00aa00aa00aa00
def w51:=0x3333000033330000
def w52:=0x5050505050505050
def w53:=0x3333303033333030
def w54:=0x5555000055550000
def w55:=0x55ff50f055ff50f0
def w56:=0x7777202077772020
def w57:=0xddccdfccddccdfcc
def w58:=0xff00f000ff00f0
def w59:=0xcc00cf00cc00cf00
def w60:=0x55005f0055005f00
def w61:=0xaaaaa0a0aaaaa0a0
def w62:=0xffffa0a0ffffa0a0
def w63:=0x2222202022222020
def w64:=0x88888a8a88888a8a
def w65:=0xccffc0f0ccffc0f0
def w66:=0x3333330033333300
def w67:=0xffcc0000ffcc
def w68:=0xaa88aa88aa88aa88
def w69:=0xfff00000fff0
def w70:=0xffccffccffccffcc
def w71:=0xffff0000ffff00
def w72:=0x3300300033003000
def w73:=0x5544554455445544
def w74:=0xaaaaaa00aaaaaa00
def w75:=0xffff0f00ffff0f00
def w76:=0xbbbbaaaabbbbaaaa
def w77:=0x3311330033113300
def w78:=0x3333220033332200
def w79:=0x5555550055555500
def w80:=0x888888aa888888aa
def w81:=0xff00f000ff00f000
def w82:=0x55aa55aa55aa55aa
def w83:=0xccc0fff0ccc0fff0
def w84:=0xccffccfcccffccfc
def w85:=0xffff00aaffff00aa
def w86:=0xffffaa00ffffaa00
def w87:=0xcceecceecceeccee
def w88:=0x330000003300
def w89:=0xff000000ff0000
def w90:=0xffff3300ffff3300
def w91:=0xeeeeeeeeeeeeeeee
def w92:=0x3330333033303330
def w93:=0x3333222233332222
def w94:=0x5454545454545454
def w95:=0x5500ff005500ff00
def w96:=0x5555505055555050
def w97:=0x8888aaaa8888aaaa
def w98:=0xa8a8a8a8a8a8a8a8
def w99:=0xaa00ff00aa00ff00
def w100:=0xcc00ff00cc00ff00
def w101:=0xccccc0c0ccccc0c0
def w102:=0xccccffccccccffcc
def w103:=0xcfcccfcccfcccfcc
def w104:=0xf000ff00f000ff00
def w105:=0xff000000ff000000
def w106:=0xff33ff00ff33ff00
def w107:=0xff55ff00ff55ff00
def w108:=0xffaaff00ffaaff00
def w109:=0xffffffccffffffcc
def w110:=0xf0fff0f0f0fff0f0
def w111:=0xf3f3f0f0f3f3f0f0
def w112:=0xf5f0f5f0f5f0f5f0
def w113:=0xf5f5f0f0f5f5f0f0
def w114:=0xfafaf0f0fafaf0f0
def w115:=0xfff0f0f0fff0f0f0
def w116:=0xddccddccddccddcc
def w117:=0xaaaa0000aaaa0000
def w118:=0xfafafafafafafafa
def w119:=0xfcfcfcfcfcfcfcfc
def w120:=0xffffccccffffcccc
def w121:=0xffffffff00000000
def s0_T:=0x6666666666666666
def s0_R:=[0,1]
def s0_E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B:baseOK s0_T s0_R s0_E = true:=by decide +kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z, SliceProp true s0_R s0_T s:=by
  intro s hs; cases hs
def s0_C:List (Nat × List (Nat × Nat × Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM:=[0x2,0x4]
def s0_QM:=[0x1,0x8]
set_option maxHeartbeats 0 in
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 0x3 2 2 0x4 0x5 (ofL [0xf]) s0_PM s0_QM (toC16 s0_t.cuts) []:=mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P:List (List Nat):=[]
set_option maxRecDepth 16384 in
def s0_d_2:=[[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L:LowN true s0_R s0_T 3:=lowSearch s0_B s0_l_2 (by decide +kernel)
def s1_T:=0x606060606060606
def s1_R:=[0,1,2]
def s1_E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B:baseOK s1_T s1_R s1_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0:SliceProp true s1_R s1_T (0xf,3,[0,1],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z:List SliceD:=[(0xf,3,[0,1],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z, SliceProp true s1_R s1_T s:=by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s1_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:=[0x2,0x4]
def s1_QM:=[0x1,0x8,0x20,0x40]
set_option maxHeartbeats 0 in
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 0xf 2 4 0x10 0x11 (ofL [0xff]) s1_PM s1_QM (toC16 s1_t.cuts) []:=mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P:=[[0]]
set_option maxRecDepth 16384 in
def s1_d_3:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s1_P 1 [0x2e]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L:LowN true s1_R s1_T 4:=lowSearch s1_B s1_l_3 (by decide +kernel)
def s2_T:=0x1a1a1a1a1a1a1a1a
def s2_R:=[0,1,2]
def s2_E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B:baseOK s2_T s2_R s2_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0:SliceProp true s2_R s2_T (0x33,3,[0,2],false):=mkSlice (w:=0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z:List SliceD:=[(0x33,3,[0,2],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z, SliceProp true s2_R s2_T s:=by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s2_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:=[0x2,0x8,0x10]
def s2_QM:=[0x1,0x4,0x20,0x40,0x80]
set_option maxHeartbeats 0 in
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 1 0x1f 3 5 0x20 0x421 (ofL [0x7fff]) s2_PM s2_QM (toC16 s2_t.cuts) []:=mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P:=[[0]]
set_option maxRecDepth 16384 in
def s2_d_3:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s2_P 1 [0x2e]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L:LowN true s2_R s2_T 4:=lowSearch s2_B s2_l_3 (by decide +kernel)
def s3_T:=0x1e1e1e1e1e1e1e1e
def s3_R:=[0,1,2]
def s3_E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B:baseOK s3_T s3_R s3_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0:SliceProp true s3_R s3_T (0x55,3,[1,2],false):=mkSlice (w:=0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z:List SliceD:=[(0x55,3,[1,2],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z, SliceProp true s3_R s3_T s:=by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s3_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,2,4],[0,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:=[0x2,0x4,0x10]
def s3_QM:=[0x1,0x20,0x40]
set_option maxHeartbeats 0 in
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 1 0x7 3 3 0x8 0x49 (ofL [0x1ff]) s3_PM s3_QM (toC16 s3_t.cuts) []:=mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P:=[[0]]
set_option maxRecDepth 16384 in
def s3_d_3:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s3_P 1 [0x3e]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L:LowN true s3_R s3_T 4:=lowSearch s3_B s3_l_3 (by decide +kernel)
def s4_T:=0x2e2e2e2e2e2e2e2e
def s4_R:=[0,1,2]
def s4_E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B:baseOK s4_T s4_R s4_E = true:=by decide +kernel
def s4_Z:List SliceD:=[]
theorem s4_Z_ok:∀ s ∈ s4_Z, SliceProp true s4_R s4_T s:=by
  intro s hs; cases hs
def s4_C:List (Nat × List (Nat × Nat × Nat)):=[]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,2,5],[0,4,7])
set_option maxHeartbeats 0 in
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:=[0x2,0x4,0x20]
def s4_QM:=[0x1,0x10,0x80]
set_option maxHeartbeats 0 in
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 0 0 0x7 3 3 0x8 0x49 (ofL [0x1ff]) s4_PM s4_QM (toC16 s4_t.cuts) []:=mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P:List (List Nat):=[]
set_option maxRecDepth 16384 in
def s4_d_2:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2:LevelN true s4_T 2 s4_d_2:=levelStep_fast (nl:=0) (nx:=[]) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L:LowN true s4_R s4_T 3:=lowSearch s4_B s4_l_2 (by decide +kernel)
def s5_T:=0x3e3e3e3e3e3e3e3e
def s5_R:=[0,1,2]
def s5_E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B:baseOK s5_T s5_R s5_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0:SliceProp true s5_R s5_T (0x55,3,[1,2],false):=mkSlice (w:=0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z:List SliceD:=[(0x55,3,[1,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z, SliceProp true s5_R s5_T s:=by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s5_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:=[0x2,0x4,0x8,0x10,0x20]
def s5_QM:=[0x1,0x40,0x80]
set_option maxHeartbeats 0 in
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 1 0x7 5 3 0x8 0x1249 (ofL [0x7fff]) s5_PM s5_QM (toC16 s5_t.cuts) []:=mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P:=[[0]]
set_option maxRecDepth 16384 in
def s5_d_3:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s5_P 1 [0x2e]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L:LowN true s5_R s5_T 4:=lowSearch s5_B s5_l_3 (by decide +kernel)
def s6_T:=0x6e6e6e6e6e6e6e6e
def s6_R:=[0,1,2]
def s6_E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s6_B:baseOK s6_T s6_R s6_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0:SliceProp true s6_R s6_T (0xf0,3,[0,1],false):=mkSlice (w:=4) s6_B s0_B s0_L (by decide +kernel)
def s6_Z:List SliceD:=[(0xf0,3,[0,1],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z, SliceProp true s6_R s6_T s:=by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s6_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:=[0x2,0x4,0x8,0x20,0x40]
def s6_QM:=[0x1,0x80]
set_option maxHeartbeats 0 in
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 1 0x3 5 2 0x4 0x155 (ofL [0x3ff]) s6_PM s6_QM (toC16 s6_t.cuts) []:=mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P:=[[0]]
set_option maxRecDepth 16384 in
def s6_d_3:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s6_P 1 [0x2e]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L:LowN true s6_R s6_T 4:=lowSearch s6_B s6_l_3 (by decide +kernel)
def s7_T:=0xacacacacacacacac
def s7_R:=[0,1,2]
def s7_E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B:baseOK s7_T s7_R s7_E = true:=by decide +kernel
def s7_Z:List SliceD:=[]
theorem s7_Z_ok:∀ s ∈ s7_Z, SliceProp true s7_R s7_T s:=by
  intro s hs; cases hs
def s7_C:List (Nat × List (Nat × Nat × Nat)):=[]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5],[0,1,6])
set_option maxHeartbeats 0 in
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:=[0x4,0x8,0x20]
def s7_QM:=[0x1,0x2,0x40]
set_option maxHeartbeats 0 in
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 0 0 0x7 3 3 0x8 0x49 (ofL [0x1ff]) s7_PM s7_QM (toC16 s7_t.cuts) []:=mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P:List (List Nat):=[]
set_option maxRecDepth 16384 in
def s7_d_2:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2:LevelN true s7_T 2 s7_d_2:=levelStep_fast (nl:=0) (nx:=[]) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L:LowN true s7_R s7_T 3:=lowSearch s7_B s7_l_2 (by decide +kernel)
def s8_T:=0xbcbcbcbcbcbcbcbc
def s8_R:=[0,1,2]
def s8_E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B:baseOK s8_T s8_R s8_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0:SliceProp true s8_R s8_T (0x55,3,[1,2],false):=mkSlice (w:=0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z:List SliceD:=[(0x55,3,[1,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z, SliceProp true s8_R s8_T s:=by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s8_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:=[0x4,0x8,0x10,0x20,0x80]
def s8_QM:=[0x1,0x2,0x40]
set_option maxHeartbeats 0 in
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 1 1 0x7 5 3 0x8 0x1249 (ofL [0x7fff]) s8_PM s8_QM (toC16 s8_t.cuts) []:=mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P:=[[0]]
set_option maxRecDepth 16384 in
def s8_d_3:=[[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s8_P 1 [0x2e]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L:LowN true s8_R s8_T 4:=lowSearch s8_B s8_l_3 (by decide +kernel)
def s9_T:=0x6e006e006e006e
def s9_R:=[0,1,2,3]
def s9_E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B:baseOK s9_T s9_R s9_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0:SliceProp true s9_R s9_T (0xf0f0,4,[0,1,3],false):=mkSlice (w:=4) s9_B s1_B s1_L (by decide +kernel)
def s9_Z:List SliceD:=[(0xf0f0,4,[0,1,3],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z, SliceProp true s9_R s9_T s:=by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s9_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,6],[0,7,9,14])
set_option maxHeartbeats 0 in
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:=[0x2,0x4,0x8,0x20,0x40]
def s9_QM:=[0x1,0x80,0x200,0x4000]
set_option maxHeartbeats 0 in
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 1 0xf 5 4 0x10 0x11111 (ofL [0xfffff]) s9_PM s9_QM (toC16 s9_t.cuts) []:=mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P:=[[0]]
set_option maxRecDepth 16384 in
def s9_d_4:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4:LevelN true s9_T 4 s9_d_4:=levelStep_fast (nl:=0) (nx:=[]) (decHints s9_P 1 [0x8e]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L:LowN true s9_R s9_T 5:=lowSearch s9_B s9_l_4 (by decide +kernel)
def s10_T:=0xbc00bc00bc00bc
def s10_R:=[0,1,2,3]
def s10_E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B:baseOK s10_T s10_R s10_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0:SliceProp true s10_R s10_T (0x5555,4,[1,2,3],false):=mkSlice (w:=0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z:List SliceD:=[(0x5555,4,[1,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z, SliceProp true s10_R s10_T s:=by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s10_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,7],[0,1,6,10,13])
set_option maxHeartbeats 0 in
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:=[0x4,0x8,0x10,0x20,0x80]
def s10_QM:=[0x1,0x2,0x40,0x400,0x2000]
set_option maxHeartbeats 0 in
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 0x1f 5 5 0x20 0x108421 (ofL [0x1ffffff]) s10_PM s10_QM (toC16 s10_t.cuts) []:=mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P:=[[0]]
set_option maxRecDepth 16384 in
def s10_d_4:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nl:=0) (nx:=[]) (decHints s10_P 1 [0x8e]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L:LowN true s10_R s10_T 5:=lowSearch s10_B s10_l_4 (by decide +kernel)
def s11_T:=0x1aa01aa01aa01aa
def s11_R:=[0,1,2,3]
def s11_E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B:baseOK s11_T s11_R s11_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0:SliceProp true s11_R s11_T (0x3333,4,[0,2,3],false):=mkSlice (w:=0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z:List SliceD:=[(0x3333,4,[0,2,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z, SliceProp true s11_R s11_T s:=by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s11_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[1,7,8],[0,6,9,10,12,15])
set_option maxHeartbeats 0 in
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:=[0x2,0x80,0x100]
def s11_QM:=[0x1,0x40,0x200,0x400,0x1000,0x8000]
set_option maxHeartbeats 0 in
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 0x3f 3 6 0x40 0x1041 (ofL [0x3ffff]) s11_PM s11_QM (toC16 s11_t.cuts) []:=mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P:=[[0]]
set_option maxRecDepth 16384 in
def s11_d_4:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4:LevelN true s11_T 4 s11_d_4:=levelStep_fast (nl:=0) (nx:=[]) (decHints s11_P 1 [0xbe]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L:LowN true s11_R s11_T 5:=lowSearch s11_B s11_l_4 (by decide +kernel)
def s12_T:=0x35a035a035a035a
def s12_R:=[0,1,2,3]
def s12_E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B:baseOK s12_T s12_R s12_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0:SliceProp true s12_R s12_T (0x5555,4,[2,1,3],false):=mkSlice (w:=0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1:SliceProp true s12_R s12_T (0x3333,4,[0,3,2],false):=mkSlice (w:=0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2:SliceProp true s12_R s12_T (0xcccc,4,[0,2,3],false):=mkSlice (w:=2) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3:SliceProp true s12_R s12_T (0xf0f,3,[0,3,1],false):=mkSlice (w:=0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4:SliceProp true s12_R s12_T (0x33,3,[0,2],false):=mkSlice (w:=0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z:List SliceD:=[(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false),(0x33,3,[0,2],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z, SliceProp true s12_R s12_T s:=by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s12_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[]),(4,[]),(2,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12])
set_option maxHeartbeats 0 in
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:=[0x2,0x8,0x10,0x40,0x100,0x200]
def s12_QM:=[0x1,0x4,0x20,0x80,0x400,0x800,0x1000]
set_option maxHeartbeats 0 in
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 3 3 0x7f 6 7 0x80 0x810204081 (ofL [0x3ffffffffff]) s12_PM s12_QM (toC16 s12_t.cuts) []:=mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P:=[[1,0,2]]
set_option maxRecDepth 16384 in
def s12_d_5:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5:LevelN true s12_T 5 s12_d_5:=levelStep_fast (nl:=0) (nx:=[]) (decHints s12_P 9 [0xae02000e108e]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L:LowN true s12_R s12_T 6:=lowSearch s12_B s12_l_5 (by decide +kernel)
def s13_T:=0x3aa03aa03aa03aa
def s13_R:=[0,1,2,3]
def s13_E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B:baseOK s13_T s13_R s13_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0:SliceProp true s13_R s13_T (0x3333,3,[0,3,2],false):=mkSlice (w:=0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z:List SliceD:=[(0x3333,3,[0,3,2],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z, SliceProp true s13_R s13_T s:=by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s13_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,7,8],[0,6,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:=[0x2,0x8,0x20,0x80,0x100]
def s13_QM:=[0x1,0x40,0x400,0x800,0x1000,0x2000]
set_option maxHeartbeats 0 in
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 1 0x3f 5 6 0x40 0x1041041 (ofL [0x3fffffff]) s13_PM s13_QM (toC16 s13_t.cuts) []:=mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P:=[[0]]
set_option maxRecDepth 16384 in
def s13_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s13_P 1 [0x0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L:LowN true s13_R s13_T 4:=lowSearch s13_B s13_l_3 (by decide +kernel)
def s14_T:=0x3ee03ee03ee03ee
def s14_R:=[0,1,2,3]
def s14_E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B:baseOK s14_T s14_R s14_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0:SliceProp true s14_R s14_T (0x5555,4,[1,2,3],false):=mkSlice (w:=0) s14_B s2_B s2_L (by decide +kernel)
def s14_Z:List SliceD:=[(0x5555,4,[1,2,3],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z, SliceProp true s14_R s14_T s:=by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s14_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,2,5,6,8,9],[0,4,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:=[0x2,0x4,0x20,0x40,0x100,0x200]
def s14_QM:=[0x1,0x10,0x400,0x800,0x1000,0x2000]
set_option maxHeartbeats 0 in
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 1 0x3f 6 6 0x40 0x41041041 (ofL [0xfffffffff]) s14_PM s14_QM (toC16 s14_t.cuts) []:=mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P:=[[0]]
set_option maxRecDepth 16384 in
def s14_d_4:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nl:=0) (nx:=[]) (decHints s14_P 1 [0x6e]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L:LowN true s14_R s14_T 5:=lowSearch s14_B s14_l_4 (by decide +kernel)
def s15_T:=0x7fa07fa07fa07fa
def s15_R:=[0,1,2,3]
def s15_E:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B:baseOK s15_T s15_R s15_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0:SliceProp true s15_R s15_T (0x3333,4,[0,2,3],false):=mkSlice (w:=0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1:SliceProp true s15_R s15_T (0xcccc,4,[0,2,3],false):=mkSlice (w:=2) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2:SliceProp true s15_R s15_T (0xf0f,4,[0,3,1],false):=mkSlice (w:=0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3:SliceProp true s15_R s15_T (0x1111,3,[2,3],false):=mkSlice (w:=0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z:List SliceD:=[(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false),(0x1111,3,[2,3],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z, SliceProp true s15_R s15_T s:=by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s15_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[1,3,4,6,9,10],[0,2,11,12,13])
set_option maxHeartbeats 0 in
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:=[0x2,0x8,0x10,0x40,0x200,0x400]
def s15_QM:=[0x1,0x4,0x800,0x1000,0x2000]
set_option maxHeartbeats 0 in
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 4 4 0x1f 6 5 0x20 0x2108421 (ofL [0x3fffffff]) s15_PM s15_QM (toC16 s15_t.cuts) []:=mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P:=[[0,2,3,1]]
set_option maxRecDepth 16384 in
def s15_d_5:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nl:=0) (nx:=[]) (decHints s15_P 15 [0x5e03001e23e1032e,0x1e13]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L:LowN true s15_R s15_T 6:=lowSearch s15_B s15_l_5 (by decide +kernel)
def s16_T:=0xac80ac80ac80ac8
def s16_R:=[0,1,2,3]
def s16_E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B:baseOK s16_T s16_R s16_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0:SliceProp true s16_R s16_T (0xaaaa,3,[1,3,2],false):=mkSlice (w:=1) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1:SliceProp true s16_R s16_T (0xcccc,3,[0,2,3],false):=mkSlice (w:=2) s16_B s4_B s4_L (by decide +kernel)
def s16_Z:List SliceD:=[(0xaaaa,3,[1,3,2],false),(0xcccc,3,[0,2,3],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z, SliceProp true s16_R s16_T s:=by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s16_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[]),(1,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[3,6,9],[1,2,4,8,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:=[0x8,0x40,0x200]
def s16_QM:=[0x2,0x4,0x10,0x100,0x2000,0x4000]
set_option maxHeartbeats 0 in
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 2 2 0x3f 3 6 0x40 0x1041 (ofL [0x3ffff]) s16_PM s16_QM (toC16 s16_t.cuts) []:=mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P:=[[0,3,1,2]]
set_option maxRecDepth 16384 in
def s16_d_3:=[[w4,w0,w2,w3],[w5,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3:=toC16 s16_d_3
theorem s16_n_3:2 = s16_d_3.length:=rfl
set_option maxRecDepth 16384 in
def s16_d_4:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nl:=2) (nx:=s16_x_3) (decHints s16_P 4 [0x3210]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L:LowN true s16_R s16_T 5:=lowSearch s16_B s16_l_4 (by decide +kernel)
def s17_T:=0xaca0aca0aca0aca
def s17_R:=[0,1,2,3]
def s17_E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s17_B:baseOK s17_T s17_R s17_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0:SliceProp true s17_R s17_T (0xcccc,3,[0,2,3],false):=mkSlice (w:=2) s17_B s4_B s4_L (by decide +kernel)
def s17_Z:List SliceD:=[(0xcccc,3,[0,2,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z, SliceProp true s17_R s17_T s:=by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s17_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,6,11],[0,2,4,5,10,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:=[0x2,0x40,0x800]
def s17_QM:=[0x1,0x4,0x10,0x20,0x400,0x2000,0x4000]
set_option maxHeartbeats 0 in
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 1 0x7f 3 7 0x80 0x4081 (ofL [0x1fffff]) s17_PM s17_QM (toC16 s17_t.cuts) []:=mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P:=[[0]]
set_option maxRecDepth 16384 in
def s17_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s17_P 1 [0x0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L:LowN true s17_R s17_T 4:=lowSearch s17_B s17_l_3 (by decide +kernel)
def s18_T:=0xada0ada0ada0ada
def s18_R:=[0,1,2,3]
def s18_E:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s18_B:baseOK s18_T s18_R s18_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0:SliceProp true s18_R s18_T (0x3333,4,[0,3,2],false):=mkSlice (w:=0) s18_B s2_B s2_L (by decide +kernel)
def s18_Z:List SliceD:=[(0x3333,4,[0,3,2],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z, SliceProp true s18_R s18_T s:=by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s18_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[1,4,6,7,9,11],[0,2,5,10,12,13,15])
set_option maxHeartbeats 0 in
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:=[0x2,0x10,0x40,0x80,0x200,0x800]
def s18_QM:=[0x1,0x4,0x20,0x400,0x1000,0x2000,0x8000]
set_option maxHeartbeats 0 in
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 1 0x7f 6 7 0x80 0x810204081 (ofL [0x3ffffffffff]) s18_PM s18_QM (toC16 s18_t.cuts) []:=mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P:=[[0]]
set_option maxRecDepth 16384 in
def s18_d_4:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4:LevelN true s18_T 4 s18_d_4:=levelStep_fast (nl:=0) (nx:=[]) (decHints s18_P 1 [0x6e]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L:LowN true s18_R s18_T 5:=lowSearch s18_B s18_l_4 (by decide +kernel)
def s19_T:=0xaea0aea0aea0aea
def s19_R:=[0,1,2,3]
def s19_E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s19_B:baseOK s19_T s19_R s19_E = true:=by decide +kernel
def s19_Z:List SliceD:=[]
theorem s19_Z_ok:∀ s ∈ s19_Z, SliceProp true s19_R s19_T s:=by
  intro s hs; cases hs
def s19_C:List (Nat × List (Nat × Nat × Nat)):=[]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[1,3,5,6,9],[0,2,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:=[0x2,0x8,0x20,0x40,0x200]
def s19_QM:=[0x1,0x4,0x2000,0x4000]
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 0 0 0xf 5 4 0x10 0x11111 (ofL [0xfffff]) s19_PM s19_QM (toC16 s19_t.cuts) []:=mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P:List (List Nat):=[]
set_option maxRecDepth 16384 in
def s19_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L:LowN true s19_R s19_T 4:=lowSearch s19_B s19_l_3 (by decide +kernel)
def s20_T:=0xefe0efe0efe0efe
def s20_R:=[0,1,2,3]
def s20_E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s20_B:baseOK s20_T s20_R s20_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0:SliceProp true s20_R s20_T (0x5555,3,[1,2,3],false):=mkSlice (w:=0) s20_B s4_B s4_L (by decide +kernel)
def s20_Z:List SliceD:=[(0x5555,3,[1,2,3],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z, SliceProp true s20_R s20_T s:=by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s20_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[1,2,4,7,11],[0,12,15])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:=[0x2,0x4,0x10,0x80,0x800]
def s20_QM:=[0x1,0x1000,0x8000]
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 1 0x7 5 3 0x8 0x1249 (ofL [0x7fff]) s20_PM s20_QM (toC16 s20_t.cuts) []:=mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P:=[[0]]
set_option maxRecDepth 16384 in
def s20_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s20_P 1 [0x0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L:LowN true s20_R s20_T 4:=lowSearch s20_B s20_l_3 (by decide +kernel)
def s21_T:=0x88fa88fa88fa88fa
def s21_R:=[0,1,2,3]
def s21_E:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B:baseOK s21_T s21_R s21_E = true:=by decide +kernel
def s21_Z:List SliceD:=[]
theorem s21_Z_ok:∀ s ∈ s21_Z, SliceProp true s21_R s21_T s:=by
  intro s hs; cases hs
def s21_C:List (Nat × List (Nat × Nat × Nat)):=[]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,4,6,15],[0,2,9,14])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:=[0x2,0x10,0x40,0x8000]
def s21_QM:=[0x1,0x4,0x200,0x4000]
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 0 0 0xf 4 4 0x10 0x1111 (ofL [0xffff]) s21_PM s21_QM (toC16 s21_t.cuts) []:=mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P:List (List Nat):=[]
set_option maxRecDepth 16384 in
def s21_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L:LowN true s21_R s21_T 4:=lowSearch s21_B s21_l_3 (by decide +kernel)
def s22_T:=0x8afa8afa8afa8afa
def s22_R:=[0,1,2,3]
def s22_E:List (Nat × Nat × Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B:baseOK s22_T s22_R s22_E = true:=by decide +kernel
def s22_Z:List SliceD:=[]
theorem s22_Z_ok:∀ s ∈ s22_Z, SliceProp true s22_R s22_T s:=by
  intro s hs; cases hs
def s22_C:List (Nat × List (Nat × Nat × Nat)):=[]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,4,6,15],[0,2,12,13,14])
set_option maxHeartbeats 0 in
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:=[0x2,0x10,0x40,0x8000]
def s22_QM:=[0x1,0x4,0x1000,0x2000,0x4000]
set_option maxHeartbeats 0 in
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 0 0 0x1f 4 5 0x20 0x8421 (ofL [0xfffff]) s22_PM s22_QM (toC16 s22_t.cuts) []:=mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P:List (List Nat):=[]
set_option maxRecDepth 16384 in
def s22_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L:LowN true s22_R s22_T 4:=lowSearch s22_B s22_l_3 (by decide +kernel)
def s23_T:=0x8bf08bf08bf08bf0
def s23_R:=[0,1,2,3]
def s23_E:List (Nat × Nat × Nat):=[(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B:baseOK s23_T s23_R s23_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0:SliceProp true s23_R s23_T (0x5555,4,[2,1,3],false):=mkSlice (w:=0) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1:SliceProp true s23_R s23_T (0xaaaa,4,[1,2,3],false):=mkSlice (w:=1) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2:SliceProp true s23_R s23_T (0xcccc,3,[0,2,3],false):=mkSlice (w:=2) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3:SliceProp true s23_R s23_T (0xff00,3,[2,1,0],true):=mkSlice (w:=8) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4:SliceProp true s23_R s23_T (0x1111,3,[2,3],false):=mkSlice (w:=0) s23_B s0_B s0_L (by decide +kernel)
def s23_Z:List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xff00,3,[2,1,0],true),(0x1111,3,[2,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z, SliceProp true s23_R s23_T s:=by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s23_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[]),(1,[]),(4,[]),(2,[]),(3,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[4,5,6,8,9,11,15],[0,2,3,10,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:=[0x10,0x20,0x40,0x100,0x200,0x800,0x8000]
def s23_QM:=[0x1,0x4,0x8,0x400,0x2000,0x4000]
set_option maxHeartbeats 0 in
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 5 5 0x3f 7 6 0x40 0x1041041041 (ofL [0x3ffffffffff]) s23_PM s23_QM (toC16 s23_t.cuts) []:=mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P:=[[0,2,4,1,3,6,7,5]]
set_option maxRecDepth 16384 in
def s23_d_4:=[[w6,w0,w1,w2,w3],[w7,w0,w2,w3],[w0,w1,w8,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=0) (nx:=[]) (decHints s23_P 4 [0x21e14]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4:=toC16 s23_d_4
theorem s23_n_4:3 = s23_d_4.length:=rfl
set_option maxRecDepth 16384 in
def s23_d_5:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5:LevelN true s23_T 5 s23_d_5:=levelStep_fast (nl:=3) (nx:=s23_x_4) (decHints s23_P 12 [0x722656e136e033e]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L:LowN true s23_R s23_T 6:=lowSearch s23_B s23_l_5 (by decide +kernel)
def s24_T:=0xaafcaafcaafcaafc
def s24_R:=[0,1,2,3]
def s24_E:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B:baseOK s24_T s24_R s24_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0:SliceProp true s24_R s24_T (0x3333,3,[0,2,3],false):=mkSlice (w:=0) s24_B s7_B s7_L (by decide +kernel)
def s24_Z:List SliceD:=[(0x3333,3,[0,2,3],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z, SliceProp true s24_R s24_T s:=by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s24_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[2,3,4,5,9],[0,1,8,10])
set_option maxHeartbeats 0 in
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:=[0x4,0x8,0x10,0x20,0x200]
def s24_QM:=[0x1,0x2,0x100,0x400]
set_option maxHeartbeats 0 in
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 1 0xf 5 4 0x10 0x11111 (ofL [0xfffff]) s24_PM s24_QM (toC16 s24_t.cuts) []:=mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P:=[[0]]
set_option maxRecDepth 16384 in
def s24_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s24_P 1 [0x0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L:LowN true s24_R s24_T 4:=lowSearch s24_B s24_l_3 (by decide +kernel)
def s25_T:=0xabfcabfcabfcabfc
def s25_R:=[0,1,2,3]
def s25_E:List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B:baseOK s25_T s25_R s25_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0:SliceProp true s25_R s25_T (0x5555,4,[1,2,3],false):=mkSlice (w:=0) s25_B s3_B s3_L (by decide +kernel)
def s25_Z:List SliceD:=[(0x5555,4,[1,2,3],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z, SliceProp true s25_R s25_T s:=by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s25_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[2,3,4,5,8,9,11,13],[0,1,10,12])
set_option maxHeartbeats 0 in
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM:=[0x4,0x8,0x10,0x20,0x100,0x200,0x800,0x2000]
def s25_QM:=[0x1,0x2,0x400,0x1000]
set_option maxHeartbeats 0 in
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 1 0xf 8 4 0x10 0x11111111 (ofL [0xffffffff]) s25_PM s25_QM (toC16 s25_t.cuts) []:=mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P:=[[0]]
set_option maxRecDepth 16384 in
def s25_d_4:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nl:=0) (nx:=[]) (decHints s25_P 1 [0x5e]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L:LowN true s25_R s25_T 5:=lowSearch s25_B s25_l_4 (by decide +kernel)
def s26_T:=0xacfcacfcacfcacfc
def s26_R:=[0,1,2,3]
def s26_E:List (Nat × Nat × Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s26_B:baseOK s26_T s26_R s26_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0:SliceProp true s26_R s26_T (0x5555,3,[1,2,3],false):=mkSlice (w:=0) s26_B s4_B s4_L (by decide +kernel)
def s26_Z:List SliceD:=[(0x5555,3,[1,2,3],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z, SliceProp true s26_R s26_T s:=by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s26_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[2,4,5,10,11,13],[0,9,12])
set_option maxHeartbeats 0 in
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM:=[0x4,0x10,0x20,0x400,0x800,0x2000]
def s26_QM:=[0x1,0x200,0x1000]
set_option maxHeartbeats 0 in
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 1 0x7 6 3 0x8 0x9249 (ofL [0x3ffff]) s26_PM s26_QM (toC16 s26_t.cuts) []:=mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P:=[[0]]
set_option maxRecDepth 16384 in
def s26_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s26_P 1 [0x0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L:LowN true s26_R s26_T 4:=lowSearch s26_B s26_l_3 (by decide +kernel)
def s27_T:=0xaefeaefeaefeaefe
def s27_R:=[0,1,2,3]
def s27_E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s27_B:baseOK s27_T s27_R s27_E = true:=by decide +kernel
def s27_Z:List SliceD:=[]
theorem s27_Z_ok:∀ s ∈ s27_Z, SliceProp true s27_R s27_T s:=by
  intro s hs; cases hs
def s27_C:List (Nat × List (Nat × Nat × Nat)):=[]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,2,4,10,15],[0,8,14])
set_option maxHeartbeats 0 in
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM:=[0x2,0x4,0x10,0x400,0x8000]
def s27_QM:=[0x1,0x100,0x4000]
set_option maxHeartbeats 0 in
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 0 0 0x7 5 3 0x8 0x1249 (ofL [0x7fff]) s27_PM s27_QM (toC16 s27_t.cuts) []:=mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P:List (List Nat):=[]
set_option maxRecDepth 16384 in
def s27_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L:LowN true s27_R s27_T 4:=lowSearch s27_B s27_l_3 (by decide +kernel)
def s28_T:=0xbcfcbcfcbcfcbcfc
def s28_R:=[0,1,2,3]
def s28_E:List (Nat × Nat × Nat):=[(0,14,15),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s28_B:baseOK s28_T s28_R s28_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0:SliceProp true s28_R s28_T (0x5555,4,[1,2,3],false):=mkSlice (w:=0) s28_B s6_B s6_L (by decide +kernel)
def s28_Z:List SliceD:=[(0x5555,4,[1,2,3],false)]
theorem s28_Z_ok:∀ s ∈ s28_Z, SliceProp true s28_R s28_T s:=by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s28_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[2,4,5,6,10,11,12,15],[0,1,9,14])
set_option maxHeartbeats 0 in
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM:=[0x4,0x10,0x20,0x40,0x400,0x800,0x1000,0x8000]
def s28_QM:=[0x1,0x2,0x200,0x4000]
set_option maxHeartbeats 0 in
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 1 1 0xf 8 4 0x10 0x11111111 (ofL [0xffffffff]) s28_PM s28_QM (toC16 s28_t.cuts) []:=mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P:=[[0]]
set_option maxRecDepth 16384 in
def s28_d_4:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4:LevelN true s28_T 4 s28_d_4:=levelStep_fast (nl:=0) (nx:=[]) (decHints s28_P 1 [0xbe]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L:LowN true s28_R s28_T 5:=lowSearch s28_B s28_l_4 (by decide +kernel)
def s29_T:=0xeac8eac8eac8eac8
def s29_R:=[0,1,2,3]
def s29_E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B:baseOK s29_T s29_R s29_E = true:=by decide +kernel
def s29_Z:List SliceD:=[]
theorem s29_Z_ok:∀ s ∈ s29_Z, SliceProp true s29_R s29_T s:=by
  intro s hs; cases hs
def s29_C:List (Nat × List (Nat × Nat × Nat)):=[]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[3,6,13,14],[1,2,10,12])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM:=[0x8,0x40,0x2000,0x4000]
def s29_QM:=[0x2,0x4,0x400,0x1000]
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 0 0 0xf 4 4 0x10 0x1111 (ofL [0xffff]) s29_PM s29_QM (toC16 s29_t.cuts) []:=mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P:List (List Nat):=[]
set_option maxRecDepth 16384 in
def s29_d_3:=[[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L:LowN true s29_R s29_T 4:=lowSearch s29_B s29_l_3 (by decide +kernel)
def s30_T:=0xbcfc0000bcfc
def s30_R:=[0,1,2,3,4]
def s30_E:List (Nat × Nat × Nat):=[(0,14,15),(1,0,2),(2,0,4),(3,6,14),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s30_B:baseOK s30_T s30_R s30_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0:SliceProp true s30_R s30_T (0x55555555,5,[1,2,3,4],false):=mkSlice (w:=0) s30_B s9_B s9_L (by decide +kernel)
def s30_Z:List SliceD:=[(0x55555555,5,[1,2,3,4],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z, SliceProp true s30_R s30_T s:=by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s30_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[2,4,5,6,10,11,12,13,15],[0,1,9,14,18,29])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM:=[0x4,0x10,0x20,0x40,0x400,0x800,0x1000,0x2000,0x8000]
def s30_QM:=[0x1,0x2,0x200,0x4000,0x40000,0x20000000]
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 1 0x3f 9 6 0x40 0x1041041041041 (ofL [0x3fffffffffffff]) s30_PM s30_QM (toC16 s30_t.cuts) []:=mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P:=[[0]]
set_option maxRecDepth 16384 in
def s30_d_5:=[[w0,w1,w2,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5:LevelN true s30_T 5 s30_d_5:=levelStep_fast (nl:=0) (nx:=[]) (decHints s30_P 1 [0x4fe]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L:LowN true s30_R s30_T 6:=lowSearch s30_B s30_l_5 (by decide +kernel)
def s31_T:=0x3eeee0003eeee
def s31_R:=[0,1,2,3,4]
def s31_E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,16,20),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B:baseOK s31_T s31_R s31_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0:SliceProp true s31_R s31_T (0x55555555,5,[1,2,3,4],false):=mkSlice (w:=0) s31_B s11_B s11_L (by decide +kernel)
def s31_Z:List SliceD:=[(0x55555555,5,[1,2,3,4],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z, SliceProp true s31_R s31_T s:=by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s31_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[1,2,13,14,16,17],[0,12,18,19,20,21,24,25,29])
set_option maxHeartbeats 0 in
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM:=[0x2,0x4,0x2000,0x4000,0x10000,0x20000]
def s31_QM:=[0x1,0x1000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x2000000,0x20000000]
set_option maxHeartbeats 0 in
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 1 0x1ff 6 9 0x200 0x201008040201 (ofL [0x3fffffffffffff]) s31_PM s31_QM (toC16 s31_t.cuts) []:=mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P:=[[0]]
set_option maxRecDepth 16384 in
def s31_d_5:=[[w0,w1,w2,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5:LevelN true s31_T 5 s31_d_5:=levelStep_fast (nl:=0) (nx:=[]) (decHints s31_P 1 [0xfe]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L:LowN true s31_R s31_T 6:=lowSearch s31_B s31_l_5 (by decide +kernel)
def s32_T:=0xf77aa000f77aa
def s32_R:=[0,1,2,3,4]
def s32_E:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B:baseOK s32_T s32_R s32_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0:SliceProp true s32_R s32_T (0xf0f0f0f,6,[0,1,4,3],false):=mkSlice (w:=0) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1:SliceProp true s32_R s32_T (0xcccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s32_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2:SliceProp true s32_R s32_T (0xf0f0f0f0,5,[0,3,1,4],false):=mkSlice (w:=4) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3:SliceProp true s32_R s32_T (0x33333333,5,[0,3,2,4],false):=mkSlice (w:=0) s32_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4:SliceProp true s32_R s32_T (0xaaaaaaaa,4,[3,4,2,1],true):=mkSlice (w:=1) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5:SliceProp true s32_R s32_T (0x11111111,4,[3,2,4],false):=mkSlice (w:=0) s32_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6:SliceProp true s32_R s32_T (0xf0f,4,[0,3,1],false):=mkSlice (w:=0) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7:SliceProp true s32_R s32_T (0xf0f0,4,[0,3,1],false):=mkSlice (w:=4) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8:SliceProp true s32_R s32_T (0x330033,3,[0,4,2],false):=mkSlice (w:=0) s32_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9:SliceProp true s32_R s32_T (0xc0c0,3,[0,3],false):=mkSlice (w:=6) s32_B s0_B s0_L (by decide +kernel)
def s32_Z:List SliceD:=[(0xf0f0f0f,6,[0,1,4,3],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f0,5,[0,3,1,4],false),(0x33333333,5,[0,3,2,4],false),(0xaaaaaaaa,4,[3,4,2,1],true),(0x11111111,4,[3,2,4],false),(0xf0f,4,[0,3,1],false),(0xf0f0,4,[0,3,1],false),(0x330033,3,[0,4,2],false),(0xc0c0,3,[0,3],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z, SliceProp true s32_R s32_T s:=by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s32_C:List (Nat × List (Nat × Nat × Nat)):=[(1,[]),(0,[]),(5,[]),(6,[]),(4,[]),(8,[]),(1,[(2,2,3)]),(7,[]),(1,[(3,1,3)]),(5,[(3,1,2)]),(1,[(1,1,2)]),(5,[(1,0,1)]),(9,[]),(0,[(0,1,3)]),(0,[(3,1,3)]),(6,[(0,1,2)]),(0,[(1,0,3)]),(1,[(3,0,2)]),(0,[(3,0,3)]),(1,[(1,0,2)]),(0,[(0,0,1)]),(6,[(0,0,2)]),(0,[(0,0,1),(1,4,2)]),(0,[(0,0,1),(3,4,3)]),(0,[(0,0,1),(1,0,3)]),(0,[(1,0,3),(0,0,1),(1,5,2)])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[1,3,5,7,8,9,10,12,13,14,16,17,18,19],[0,2,4,11,15,20,23,24,25,26,27,29,30])
set_option maxHeartbeats 0 in
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM:=[0x2,0x8,0x20,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000]
def s32_QM:=[0x1,0x4,0x10,0x800,0x8000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 26 26 0x1fff 14 13 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x3]) s32_PM s32_QM (toC16 s32_t.cuts) []:=mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P:=[[2,3,12,5,0,4,7,1,9,8,15,26,29,27,28,30],[31,10,11,21,37,35,34,38,36,20,43,13,32,42,39,44],[33,40,41,46,19,16,25,23,24,14,22,6,17,18,45,47],[48]]
set_option maxRecDepth 16384 in
def s32_d_3:=[[w10,w11,w12,w3],[w10,w2,w3,w13],[w14,w15,w2,w9],[w14,w16,w2,w9],[w17,w0,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3:LevelN true s32_T 3 s32_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3:=toC16 s32_d_3
theorem s32_n_3:5 = s32_d_3.length:=rfl
set_option maxRecDepth 16384 in
def s32_d_4:=[[w10,w11,w0,w1,w3],[w10,w12,w2,w3,w9],[w14,w12,w2,w3,w9],[w14,w18,w2,w3,w9],[w11,w16,w0,w3,w9],[w11,w12,w3,w19,w9],[w15,w2,w3,w9,w20],[w21,w2,w3,w9,w20],[w22,w0,w1,w3,w9],[w16,w2,w3,w9,w20],[w23,w0,w2,w3,w9],[w12,w0,w3,w24,w9],[w0,w25,w3,w24,w9],[w0,w26,w3,w24,w9],[w0,w27,w3,w9],[w0,w2,w3,w9,w28],[w0,w2,w3,w13,w29],[w2,w3,w19,w9,w13],[w2,w3,w20,w30]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nl:=5) (nx:=s32_x_3) (decHints s32_P 35 [0xb94b3b21b20b2b0b,0xb20082241b203b20,0x2a2aa22b3bc08]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_x_4:=toC16 s32_d_4
theorem s32_n_4:19 = s32_d_4.length:=rfl
set_option maxRecDepth 16384 in
def s32_d_5:=[[w10,w0,w1,w2,w3,w9],[w14,w0,w1,w2,w3,w9],[w14,w1,w2,w3,w9,w20],[w11,w31,w0,w1,w3,w9],[w11,w12,w0,w3,w9],[w11,w0,w25,w3,w9],[w11,w0,w1,w3,w19,w9],[w16,w0,w2,w3,w9],[w12,w0,w2,w3,w9,w29],[w12,w0,w3,w32,w9],[w12,w2,w3,w19,w9],[w12,w2,w3,w9,w20],[w0,w25,w2,w3,w9,w29],[w0,w25,w3,w32,w9],[w0,w33,w2,w3,w9,w29],[w0,w1,w2,w3,w9,w34],[w0,w1,w3,w24,w9],[w0,w1,w3,w19,w32,w9],[w0,w2,w3,w9,w13],[w0,w2,w3,w9,w30],[w25,w2,w3,w9,w20],[w18,w2,w3,w9,w20],[w1,w2,w35,w3,w9,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5:LevelN true s32_T 5 s32_d_5:=levelStep_fast (nl:=19) (nx:=s32_x_4) (decHints s32_P 260 [0xb670410b52b76400,0x8282891bb1b61023,0x285b824b8990e29b,0x880e2cb886c82828,0x340b1985b829982,0xab003037c003344,0xeb205db02c4bcc33,0x37b20e3220e36b32,0xdc330fb503022322,0xb25002ab02b5005b,0x320c22003b0e5228,0x32ec20e37b237b7b,0x6704052a24223223,0x773e123c2cb1129b,0x40e0200fb6b37b33,0xc28b22fc228b2042,0x2a21e04c20e03322,0x4c2022e044332a2,0x21c0e02a22a25c0e,0xe01b0e5228b2500,0x5162]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5:=toC16 s32_d_5
theorem s32_n_5:23 = s32_d_5.length:=rfl
set_option maxRecDepth 16384 in
def s32_d_6:=[[w36,w1,w2,w3,w9],[w37,w0,w2,w3,w9],[w38,w0,w1,w2,w3,w9],[w11,w0,w1,w3,w9],[w31,w0,w1,w2,w3,w9],[w12,w0,w2,w3,w9],[w0,w25,w2,w3,w9],[w0,w1,w2,w3,w19,w9],[w0,w1,w2,w3,w9,w20],[w0,w1,w2,w3,w9,w29],[w0,w1,w3,w32,w9],[w1,w2,w3,w9,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6:LevelN true s32_T 6 s32_d_6:=levelStep_fast (nl:=23) (nx:=s32_x_5) (decHints s32_P 388 [0xe010026e0100fe0,0x7e00e42ee0ae1611,0x30550ae16110e01,0x1177116137044340,0xe1630e133110d313,0x4b90e70e12cde132,0x95b93e11b81c81e9,0x70e00e450057e11e,0xe0157c1007755665,0xb2d3301d30050050,0x6e04c005c6e00e41,0xebab230e09b2e0db,0x23bb34b0e2eb23eb,0x3d000e46e08cde0,0xe20c230c0c3c230e,0x52e0db0023cb35b0,0xc454040e09c00550,0x1cac6757acfb09,0x10020e09b0010b51,0x1201012e0505010,0x717170e16454041e,0x112bb002b553651,0x240406c0112cb505,0x1661717171e16614,0xb330e6bab331e131,0x33c311e611e637bf,0x1636616636636b0e,0x11660e1636610e7,0x11011022028c0101,0xe16be161122054d0,0xe03b555d1]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6:=toC16 s32_d_6
theorem s32_n_6:12 = s32_d_6.length:=rfl
set_option maxRecDepth 16384 in
def s32_d_7:=[[w0,w1,w2,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7:LevelN true s32_T 7 s32_d_7:=levelStep_fast (nl:=12) (nx:=s32_x_6) (decHints s32_P 33 [0x4b05c01e71e45b4,0x5e41c2e410b09bbb,0xbab11b5e7db7742b,0x13]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L:LowN true s32_R s32_T 8:=lowSearch s32_B s32_l_7 (by decide +kernel)
def s33_T:=0x8bf0f0008bf0f0
def s33_R:=[0,1,2,3,4]
def s33_E:List (Nat × Nat × Nat):=[(0,18,19),(1,16,18),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B:baseOK s33_T s33_R s33_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0:SliceProp true s33_R s33_T (0xff00ff,6,[0,1,2,4],false):=mkSlice (w:=0) s33_B s23_B s23_L (by decide +kernel)
def s33_Z:List SliceD:=[(0xff00ff,6,[0,1,2,4],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z, SliceProp true s33_R s33_T s:=by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s33_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[4,15,16,19,23],[0,11,18,20,21,22,24,31])
set_option maxHeartbeats 0 in
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM:=[0x10,0x8000,0x10000,0x80000,0x800000]
def s33_QM:=[0x1,0x800,0x40000,0x100000,0x200000,0x400000,0x1000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 9 9 0xff 5 8 0x100 0x101010101 (ofL [0xffffffffff]) s33_PM s33_QM (toC16 s33_t.cuts) []:=mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P:=[[0,8,3,1,2,4,5,6,7]]
set_option maxRecDepth 16384 in
def s33_d_6:=[[w0,w1,w2,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6:LevelN true s33_T 6 s33_d_6:=levelStep_fast (nl:=0) (nx:=[]) (decHints s33_P 24 [0x7e13e0876522430e,0x12e01e11e03e13e0]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L:LowN true s33_R s33_T 7:=lowSearch s33_B s33_l_6 (by decide +kernel)
def s34_T:=0xaacfaa00aacfaa
def s34_R:=[0,1,2,3,4]
def s34_E:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,8,12),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s34_B:baseOK s34_T s34_R s34_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0:SliceProp true s34_R s34_T (0x33333333,4,[0,2,4,3],false):=mkSlice (w:=0) s34_B s13_B s13_L (by decide +kernel)
def s34_Z:List SliceD:=[(0x33333333,4,[0,2,4,3],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z, SliceProp true s34_R s34_T s:=by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s34_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[1,5,7,8,10,15],[0,2,6,12,13,24,25,31])
set_option maxHeartbeats 0 in
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM:=[0x2,0x20,0x80,0x100,0x400,0x8000]
def s34_QM:=[0x1,0x4,0x40,0x1000,0x2000,0x1000000,0x2000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 1 0xff 6 8 0x100 0x10101010101 (ofL [0xffffffffffff]) s34_PM s34_QM (toC16 s34_t.cuts) []:=mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P:=[[0]]
set_option maxRecDepth 16384 in
def s34_d_4:=[[w0,w1,w2,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4:LevelN true s34_T 4 s34_d_4:=levelStep_fast (nl:=0) (nx:=[]) (decHints s34_P 1 [0x0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L:LowN true s34_R s34_T 5:=lowSearch s34_B s34_l_4 (by decide +kernel)
def s35_T:=0xaafcfc00aafcfc
def s35_R:=[0,1,2,3,4]
def s35_E:List (Nat × Nat × Nat):=[(0,16,17),(1,0,2),(2,0,4),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s35_B:baseOK s35_T s35_R s35_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0:SliceProp true s35_R s35_T (0xaaaaaaaa,4,[1,2,4,3],false):=mkSlice (w:=1) s35_B s20_B s20_L (by decide +kernel)
def s35_Z:List SliceD:=[(0xaaaaaaaa,4,[1,2,4,3],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z, SliceProp true s35_R s35_T s:=by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s35_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[2,4,11,13,17],[0,9,16,18,24,29])
set_option maxHeartbeats 0 in
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM:=[0x4,0x10,0x800,0x2000,0x20000]
def s35_QM:=[0x1,0x200,0x10000,0x40000,0x1000000,0x20000000]
set_option maxHeartbeats 0 in
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 1 0x3f 5 6 0x40 0x1041041 (ofL [0x3fffffff]) s35_PM s35_QM (toC16 s35_t.cuts) []:=mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P:=[[0]]
set_option maxRecDepth 16384 in
def s35_d_4:=[[w0,w1,w2,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4:LevelN true s35_T 4 s35_d_4:=levelStep_fast (nl:=0) (nx:=[]) (decHints s35_P 1 [0xe]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L:LowN true s35_R s35_T 5:=lowSearch s35_B s35_l_4 (by decide +kernel)
def s36_T:=0xafbcbc00afbcbc
def s36_R:=[0,1,2,3,4]
def s36_E:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s36_B:baseOK s36_T s36_R s36_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0:SliceProp true s36_R s36_T (0x55555555,6,[1,3,2,4],false):=mkSlice (w:=0) s36_B s12_B s12_L (by decide +kernel)
def s36_Z:List SliceD:=[(0x55555555,6,[1,3,2,4],false)]
theorem s36_Z_ok:∀ s ∈ s36_Z, SliceProp true s36_R s36_T s:=by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s36_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[2,4,7,11,13,15,16,21,23],[0,6,9,14,20,24,27,31])
set_option maxHeartbeats 0 in
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM:=[0x4,0x10,0x80,0x800,0x2000,0x8000,0x10000,0x200000,0x800000]
def s36_QM:=[0x1,0x40,0x200,0x4000,0x100000,0x1000000,0x8000000,0x80000000]
set_option maxHeartbeats 0 in
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 1 1 0xff 9 8 0x100 (ofL [0x101010101010101,0x10]) (ofL [0xfffffffffffffff,0xfff]) s36_PM s36_QM (toC16 s36_t.cuts) []:=mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P:=[[0]]
set_option maxRecDepth 16384 in
def s36_d_6:=[[w0,w1,w2,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_6:LevelN true s36_T 6 s36_d_6:=levelStep_fast (nl:=0) (nx:=[]) (decHints s36_P 1 [0x1dfe]) s36_cfg (LevelN_nil true s36_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L:LowN true s36_R s36_T 7:=lowSearch s36_B s36_l_6 (by decide +kernel)
def s37_T:=0x88aaf8a888aaf8a8
def s37_R:=[0,1,2,3,4]
def s37_E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s37_B:baseOK s37_T s37_R s37_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0:SliceProp true s37_R s37_T (0x33333333,5,[0,2,3,4],false):=mkSlice (w:=0) s37_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1:SliceProp true s37_R s37_T (0xaaaaaaaa,4,[1,2,4,3],false):=mkSlice (w:=1) s37_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2:SliceProp true s37_R s37_T (0xf0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s37_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3:SliceProp true s37_R s37_T (0xffff,4,[0,2,3,1],false):=mkSlice (w:=0) s37_B s29_B s29_L (by decide +kernel)
def s37_Z:List SliceD:=[(0x33333333,5,[0,2,3,4],false),(0xaaaaaaaa,4,[1,2,4,3],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xffff,4,[0,2,3,1],false)]
theorem s37_Z_ok:∀ s ∈ s37_Z, SliceProp true s37_R s37_T s:=by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s37_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(2,1,3)]),(0,[(1,1,3)]),(0,[(2,0,2)])]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[],[[]],[3,5,11,12,13,14,17,19,21,31],[0,1,2,4,6,9,10,16,18,20,25,28,29,30])
set_option maxHeartbeats 0 in
theorem s37_tp:TabsP true s37_R s37_T s37_t:=mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM:=[0x8,0x20,0x800,0x1000,0x2000,0x4000,0x20000,0x80000,0x200000,0x80000000]
def s37_QM:=[0x1,0x2,0x4,0x10,0x40,0x200,0x400,0x10000,0x40000,0x100000,0x2000000,0x10000000,0x20000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s37_cfg:DagCfg true s37_R s37_T s37_E s37_t 7 7 0x3fff 10 14 0x4000 (ofL [0x100040010004001,0x10004001000400,0x40]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffff]) s37_PM s37_QM (toC16 s37_t.cuts) []:=mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P:=[[0,2,3,1,7,4,8,9,11,12,15,13,16,10,17,14],[6,5,18]]
set_option maxRecDepth 16384 in
def s37_d_3:=[[w39,w0,w1,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_3:LevelN true s37_T 3 s37_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3:=toC16 s37_d_3
theorem s37_n_3:1 = s37_d_3.length:=rfl
set_option maxRecDepth 16384 in
def s37_d_4:=[[w36,w39,w0,w1,w3],[w39,w41,w0,w3,w9],[w39,w0,w1,w3,w29],[w39,w0,w42,w3,w9],[w38,w0,w1,w3,w43],[w41,w0,w3,w9,w43],[w0,w1,w2,w44,w9],[w0,w1,w2,w3,w45],[w0,w1,w2,w40,w9],[w0,w42,w2,w3,w9],[w0,w46,w2,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_4:LevelN true s37_T 4 s37_d_4:=levelStep_fast (nl:=1) (nx:=s37_x_3) (decHints s37_P 2 [0x44]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4:=toC16 s37_d_4
theorem s37_n_4:11 = s37_d_4.length:=rfl
set_option maxRecDepth 16384 in
def s37_d_5:=[[w36,w0,w1,w2,w3,w9],[w39,w0,w1,w2,w3,w9],[w39,w0,w1,w3,w9],[w38,w0,w1,w2,w3,w9],[w47,w0,w1,w2,w3,w9],[w48,w0,w1,w2,w3,w9],[w41,w0,w2,w3,w9],[w49,w0,w1,w2,w3,w9],[w50,w0,w1,w2,w3,w9],[w0,w1,w8,w2,w3,w9],[w0,w1,w2,w3,w9,w29],[w0,w1,w3,w9,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_5:LevelN true s37_T 5 s37_d_5:=levelStep_fast (nl:=11) (nx:=s37_x_4) (decHints s37_P 37 [0x2651152b101b40ba,0x24b03b5b827254,0x12118296b769]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_x_5:=toC16 s37_d_5
theorem s37_n_5:12 = s37_d_5.length:=rfl
set_option maxRecDepth 16384 in
def s37_d_6:=[[w0,w1,w2,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_6:LevelN true s37_T 6 s37_d_6:=levelStep_fast (nl:=12) (nx:=s37_x_5) (decHints s37_P 31 [0x32383a3134b00b2e,0x767b121911b9e034,0x22b3b21]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L:LowN true s37_R s37_T 7:=lowSearch s37_B s37_l_6 (by decide +kernel)
def s38_T:=0x88aafaaa88aafaaa
def s38_R:=[0,1,2,3,4]
def s38_E:List (Nat × Nat × Nat):=[(0,0,1),(1,25,27),(2,8,12),(3,4,12),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s38_B:baseOK s38_T s38_R s38_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0:SliceProp true s38_R s38_T (0x33333333,4,[0,2,3,4],false):=mkSlice (w:=0) s38_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1:SliceProp true s38_R s38_T (0xf0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s38_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2:SliceProp true s38_R s38_T (0xff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s38_B s21_B s21_L (by decide +kernel)
def s38_Z:List SliceD:=[(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,4,[0,1,2,4],false)]
theorem s38_Z_ok:∀ s ∈ s38_Z, SliceProp true s38_R s38_T s:=by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s38_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[]),(1,[]),(2,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[],[[]],[3,9,12,14,17,21,27,31],[2,4,6,8,10,20,24,25,29,30])
set_option maxHeartbeats 0 in
theorem s38_tp:TabsP true s38_R s38_T s38_t:=mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM:=[0x8,0x200,0x1000,0x4000,0x20000,0x200000,0x8000000,0x80000000]
def s38_QM:=[0x4,0x10,0x40,0x100,0x400,0x100000,0x1000000,0x2000000,0x20000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s38_cfg:DagCfg true s38_R s38_T s38_E s38_t 3 3 0x3ff 8 10 0x400 (ofL [0x4010040100401,0x401]) (ofL [0xfffffffffffffff,0xfffff]) s38_PM s38_QM (toC16 s38_t.cuts) []:=mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P:=[[2,3,0,1,4,6,5]]
set_option maxRecDepth 16384 in
def s38_d_3:=[[w39,w51,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_3:LevelN true s38_T 3 s38_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s38_P 0 []) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3:=toC16 s38_d_3
theorem s38_n_3:1 = s38_d_3.length:=rfl
set_option maxRecDepth 16384 in
def s38_d_4:=[[w39,w0,w1,w3,w9],[w41,w0,w2,w3,w9],[w51,w0,w2,w3,w9],[w52,w0,w1,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_4:LevelN true s38_T 4 s38_d_4:=levelStep_fast (nl:=1) (nx:=s38_x_3) (decHints s38_P 2 [0x11]) s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_x_4:=toC16 s38_d_4
theorem s38_n_4:4 = s38_d_4.length:=rfl
set_option maxRecDepth 16384 in
def s38_d_5:=[[w0,w1,w2,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_5:LevelN true s38_T 5 s38_d_5:=levelStep_fast (nl:=4) (nx:=s38_x_4) (decHints s38_P 14 [0x133062025342]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L:LowN true s38_R s38_T 6:=lowSearch s38_B s38_l_5 (by decide +kernel)
def s39_T:=0x88bbdff088bbdff0
def s39_R:=[0,1,2,3,4]
def s39_E:List (Nat × Nat × Nat):=[(0,12,13),(1,13,15),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B:baseOK s39_T s39_R s39_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0:SliceProp true s39_R s39_T (0xf0f0f0f,6,[0,1,3,4],false):=mkSlice (w:=0) s39_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1:SliceProp true s39_R s39_T (0x33333333,6,[2,0,4,3],false):=mkSlice (w:=0) s39_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2:SliceProp true s39_R s39_T (0xffff,5,[1,2,3,0],false):=mkSlice (w:=0) s39_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3:SliceProp true s39_R s39_T (0xf0f0f0f0,5,[3,4,1,0],true):=mkSlice (w:=4) s39_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4:SliceProp true s39_R s39_T (0xaaaaaaaa,5,[1,2,4,3],false):=mkSlice (w:=1) s39_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_5:SliceProp true s39_R s39_T (0x55555555,5,[2,3,1,4],false):=mkSlice (w:=0) s39_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_6:SliceProp true s39_R s39_T (0xff00ff00,4,[4,2,0,1],true):=mkSlice (w:=8) s39_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_7:SliceProp true s39_R s39_T (0xff00ff,4,[0,2,4,1],false):=mkSlice (w:=0) s39_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_8:SliceProp true s39_R s39_T (0xcccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s39_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_9:SliceProp true s39_R s39_T (0x11111111,4,[2,3,4],false):=mkSlice (w:=0) s39_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_10:SliceProp true s39_R s39_T (0x22222222,4,[2,4,3],false):=mkSlice (w:=1) s39_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_11:SliceProp true s39_R s39_T (0x5050505,4,[3,1,4],false):=mkSlice (w:=0) s39_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_12:SliceProp true s39_R s39_T (0xa0a0a0a,4,[1,3,4],false):=mkSlice (w:=1) s39_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_13:SliceProp true s39_R s39_T (0xaaaa,4,[1,2,3],false):=mkSlice (w:=1) s39_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_14:SliceProp true s39_R s39_T (0x3333,4,[2,3,0],false):=mkSlice (w:=0) s39_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_15:SliceProp true s39_R s39_T (0xf000f000,3,[4,0,1],true):=mkSlice (w:=12) s39_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_16:SliceProp true s39_R s39_T (0xf0f00000,3,[3,1,0],true):=mkSlice (w:=20) s39_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_17:SliceProp true s39_R s39_T (0xcc00cc,3,[0,2,4],false):=mkSlice (w:=2) s39_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_18:SliceProp true s39_R s39_T (0xc0c0c0c,3,[0,3,4],false):=mkSlice (w:=2) s39_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_19:SliceProp true s39_R s39_T (0x550055,3,[2,4,1],false):=mkSlice (w:=0) s39_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_20:SliceProp true s39_R s39_T (0x1010101,3,[3,4],false):=mkSlice (w:=0) s39_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_21:SliceProp true s39_R s39_T (0x2222,3,[2,3],false):=mkSlice (w:=1) s39_B s0_B s0_L (by decide +kernel)
def s39_Z:List SliceD:=[(0xf0f0f0f,6,[0,1,3,4],false),(0x33333333,6,[2,0,4,3],false),(0xffff,5,[1,2,3,0],false),(0xf0f0f0f0,5,[3,4,1,0],true),(0xaaaaaaaa,5,[1,2,4,3],false),(0x55555555,5,[2,3,1,4],false),(0xff00ff00,4,[4,2,0,1],true),(0xff00ff,4,[0,2,4,1],false),(0xcccccccc,4,[0,2,3,4],false),(0x11111111,4,[2,3,4],false),(0x22222222,4,[2,4,3],false),(0x5050505,4,[3,1,4],false),(0xa0a0a0a,4,[1,3,4],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,3,0],false),(0xf000f000,3,[4,0,1],true),(0xf0f00000,3,[3,1,0],true),(0xcc00cc,3,[0,2,4],false),(0xc0c0c0c,3,[0,3,4],false),(0x550055,3,[2,4,1],false),(0x1010101,3,[3,4],false),(0x2222,3,[2,3],false)]
theorem s39_Z_ok:∀ s ∈ s39_Z, SliceProp true s39_R s39_T s:=by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_21
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s39_C:List (Nat × List (Nat × Nat × Nat)):=[(1,[]),(0,[]),(2,[]),(4,[]),(5,[]),(1,[(2,2,3)]),(14,[]),(0,[(3,2,3)]),(3,[]),(13,[]),(6,[]),(15,[]),(7,[]),(19,[]),(17,[]),(0,[(2,2,3)]),(16,[]),(21,[]),(0,[(1,2,3)]),(0,[(0,2,3)]),(12,[]),(11,[]),(1,[(3,0,3)]),(1,[(1,0,3)]),(9,[]),(0,[(3,1,2)]),(18,[]),(0,[(3,1,3)]),(20,[]),(3,[(2,0,2)]),(3,[(2,1,3)])]
def s39_t:Tabs:=(s39_C.map (mkCut true s39_Z),[],[[]],[4,5,6,7,8,9,10,11,12,14,15,16,17,19,20,21,23,27],[0,1,2,3,13,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s39_tp:TabsP true s39_R s39_T s39_t:=mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM:=[0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x8000000]
def s39_QM:=[0x1,0x2,0x4,0x8,0x2000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
set_option maxHeartbeats 0 in
theorem s39_cfg:DagCfg true s39_R s39_T s39_E s39_t 31 31 0x1fff 18 13 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x20010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x3fffffffffffff]) s39_PM s39_QM (toC16 s39_t.cuts) []:=mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P:=[[2,6,3,9,8,1,4,0,11,10,17,14,16,12,13,21],[20,26,29,7,15,25,31,33,5,24,32,35,39,23,41,28],[38,34,36,37,30,40,45,42,65,46,62,44,43,51,52,50],[47,48,57,87,49,27,56,59,55,64,60,69,70,86,53,54],[72,85,22,83,79,78,58,63,61,66,71,74,76,77,19,18],[84,117,82,80,81,73,68,67,75,128,116,88,104,105,118,126],[119,130,129,101,131,112,120,102,113,108,103,114,133,121,109,98],[132,122,123,110,89,115,124,111,127,90,91,106,93,107,95,97],[96,100,92,94,99,125]]
set_option maxRecDepth 16384 in
def s39_d_3:=[[w53,w54,w55,w3],[w53,w56,w3,w43],[w54,w57,w3,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_3:LevelN true s39_T 3 s39_d_3:=levelStep_fast (nl:=0) (nx:=[]) (decHints s39_P 0 []) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
def s39_x_3:=toC16 s39_d_3
theorem s39_n_3:3 = s39_d_3.length:=rfl
set_option maxRecDepth 16384 in
def s39_d_4:=[[w58,w53,w54,w0,w3],[w58,w53,w0,w59,w9],[w58,w53,w0,w3,w20],[w58,w60,w61,w1,w9],[w58,w54,w61,w1,w3],[w58,w61,w1,w3,w62],[w63,w53,w54,w3,w43],[w53,w54,w50,w3,w43],[w53,w55,w0,w3,w9],[w53,w64,w3,w20,w43],[w53,w0,w65,w3,w9],[w60,w54,w1,w3,w43],[w54,w55,w1,w3,w43],[w61,w1,w65,w3,w9],[w61,w57,w3,w9,w43],[w0,w57,w3,w9,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_4:LevelN true s39_T 4 s39_d_4:=levelStep_fast (nl:=3) (nx:=s39_x_3) (decHints s39_P 13 [0xb3cbfbbbbbafb37b,0xcbcbbb4]) s39_cfg s39_l_3 s39_n_3 rfl (by decide +kernel)
def s39_x_4:=toC16 s39_d_4
theorem s39_n_4:16 = s39_d_4.length:=rfl
set_option maxRecDepth 16384 in
def s39_d_5:=[[w39,w66,w0,w3,w9],[w67,w68,w1,w2,w3,w9],[w67,w0,w1,w3,w43],[w69,w7,w0,w1,w2,w9],[w69,w0,w1,w2,w70,w9],[w58,w53,w0,w1,w3,w9],[w58,w53,w0,w3,w9],[w58,w54,w0,w1,w3,w43],[w58,w61,w0,w1,w3,w9],[w58,w61,w1,w3,w9],[w58,w0,w1,w3,w20,w43],[w71,w0,w1,w2,w3],[w63,w53,w0,w3,w9,w43],[w72,w53,w0,w3,w9,w43],[w72,w0,w1,w3,w9,w43],[w7,w53,w0,w3,w9,w43],[w7,w66,w0,w2,w9,w29],[w7,w73,w2,w3,w9],[w7,w61,w1,w3,w9,w43],[w7,w74,w1,w2,w9,w29],[w7,w0,w1,w2,w9,w75],[w7,w76,w2,w3,w9],[w77,w0,w2,w3,w9],[w78,w0,w2,w3,w9],[w53,w54,w0,w3,w43],[w53,w64,w0,w3,w9,w43],[w53,w50,w0,w3,w9,w43],[w53,w0,w59,w3,w9,w43],[w53,w0,w3,w20,w43],[w66,w79,w2,w3,w9],[w66,w80,w0,w2,w3,w9],[w66,w74,w0,w2,w3,w9],[w66,w74,w1,w2,w3,w9],[w66,w74,w2,w3,w9],[w66,w0,w2,w3,w9],[w66,w0,w3,w9,w43],[w60,w61,w1,w3,w9,w43],[w60,w0,w1,w3,w9,w43],[w54,w50,w1,w3,w43],[w54,w61,w1,w3,w43],[w54,w0,w1,w81,w3,w43],[w82,w1,w2,w3,w9],[w55,w0,w1,w3,w9,w43],[w68,w1,w3,w9,w43],[w61,w1,w3,w62,w43],[w61,w1,w3,w20,w43],[w74,w1,w3,w9,w43],[w0,w59,w1,w3,w9,w43],[w0,w83,w1,w2,w3,w9],[w0,w1,w65,w2,w3,w9],[w0,w1,w65,w3,w9,w43],[w0,w1,w84,w3,w9,w43],[w0,w1,w2,w70,w9,w75],[w0,w1,w81,w3,w20,w43],[w0,w1,w3,w85,w43],[w0,w1,w3,w86,w43],[w0,w87,w3,w9,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_5:LevelN true s39_T 5 s39_d_5:=levelStep_fast (nl:=16) (nx:=s39_x_4) (decHints s39_P 258 [0xb818855338181b1b,0xbcbfb881b441e187,0xc8b33bb0c4b31b8b,0x80c7c6c881b44330,0x7b3c8ca11b8bcb1b,0x93b3ba717b3c447b,0x7b7a7b0d43b9a889,0xb0b3e10b6b11a0b,0xc4c11b0e1a8c1e1b,0x1bac11bbb9ca9ca5,0xb1bacafb145c1c41,0xa81b1bcb0e1b1e11,0x18811b88111b81b8,0xc31ec46ccc34abc8,0xa1d4b33aa4b34b3c,0x33cc4baa4b31b35c,0x3b3b9c34b0c9c9ca,0xe8a4b1c4b1d50433,0x337c2e1b2e3aa8a1,0x831b30e1b2e34b11,0x13c10d707514831e,0x1b3a558838001b8,0x1e8aa551e1b31b30,0x8a]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_x_5:=toC16 s39_d_5
theorem s39_n_5:57 = s39_d_5.length:=rfl
set_option maxRecDepth 16384 in
def s39_d_6:=[[w88,w0,w1,w2,w3,w9],[w39,w38,w0,w1,w3,w9],[w39,w7,w0,w1,w3,w9],[w39,w0,w1,w3,w70,w9],[w39,w0,w1,w3,w9,w29],[w38,w89,w0,w1,w2,w3],[w38,w7,w0,w1,w2,w9],[w38,w0,w1,w2,w3,w9],[w38,w0,w1,w2,w3,w29],[w38,w0,w1,w2,w70,w9],[w38,w0,w1,w3,w9,w43],[w67,w0,w1,w2,w3,w70,w9],[w67,w0,w1,w2,w3,w9],[w69,w0,w1,w2,w3,w9],[w47,w31,w1,w2,w3,w9],[w47,w0,w1,w3,w9,w43],[w14,w0,w1,w2,w3,w9],[w58,w0,w1,w2,w3,w9],[w58,w0,w1,w3,w9,w43],[w6,w7,w0,w1,w2,w9],[w6,w0,w1,w2,w70,w9],[w41,w0,w2,w3,w70,w9],[w7,w51,w0,w2,w3,w9],[w7,w0,w1,w2,w3,w32,w9],[w7,w0,w1,w2,w3,w9,w90],[w7,w0,w1,w2,w3,w9,w43],[w7,w0,w1,w2,w3,w9,w29],[w7,w0,w1,w2,w32,w9],[w7,w0,w1,w2,w9,w29],[w7,w0,w1,w3,w9,w43],[w7,w0,w91,w2,w3,w9],[w7,w0,w2,w3,w70,w9],[w92,w0,w1,w2,w3,w9],[w51,w0,w1,w2,w3,w32,w9],[w93,w0,w2,w3,w9],[w53,w0,w1,w2,w3,w9],[w53,w0,w1,w3,w9,w43],[w53,w0,w2,w3,w9],[w53,w0,w3,w9,w43],[w66,w0,w1,w2,w3,w9],[w66,w0,w1,w2,w3,w9,w29],[w66,w0,w2,w3,w9],[w66,w0,w2,w3,w9,w29],[w94,w1,w2,w3,w9],[w95,w0,w1,w2,w3,w9],[w73,w1,w2,w3,w70,w9],[w73,w1,w2,w3,w9],[w54,w50,w1,w2,w3,w9],[w54,w0,w1,w3,w43],[w96,w1,w2,w3,w9],[w96,w1,w3,w9,w43],[w79,w1,w2,w3,w9],[w79,w1,w2,w3,w9,w29],[w97,w1,w2,w3,w9],[w98,w1,w2,w3,w9],[w50,w0,w1,w2,w3,w9,w29],[w50,w0,w1,w3,w9,w43],[w50,w1,w2,w3,w19,w9],[w99,w0,w1,w2,w3,w9],[w68,w1,w2,w3,w70,w9],[w68,w1,w2,w3,w9],[w61,w0,w1,w3,w9,w43],[w61,w1,w2,w3,w9],[w61,w1,w3,w9,w43],[w74,w0,w1,w2,w3,w9,w29],[w74,w1,w2,w3,w9],[w74,w1,w2,w3,w9,w29],[w0,w100,w1,w2,w3,w9],[w0,w101,w3,w9,w43],[w0,w33,w2,w3,w9,w29],[w0,w1,w102,w2,w3,w9],[w0,w1,w103,w2,w3,w9],[w0,w1,w104,w2,w3,w9],[w0,w1,w2,w105,w3,w32,w9],[w0,w1,w2,w105,w3,w29],[w0,w1,w2,w35,w3,w9],[w0,w1,w2,w81,w3,w9],[w0,w1,w2,w3,w24,w9],[w0,w1,w2,w3,w106,w9],[w0,w1,w2,w3,w107,w9],[w0,w1,w2,w3,w108,w9],[w0,w1,w2,w3,w9,w85],[w0,w1,w2,w3,w9,w75],[w0,w1,w2,w3,w9,w90],[w0,w1,w2,w3,w9,w86],[w0,w1,w2,w3,w9,w29],[w0,w1,w2,w3,w9,w109],[w0,w1,w2,w70,w32,w9],[w0,w1,w2,w70,w9,w29],[w0,w1,w110,w3,w9],[w0,w1,w111,w3,w9],[w0,w1,w112,w3,w9],[w0,w1,w113,w3,w9],[w0,w1,w114,w3,w9],[w0,w1,w81,w3,w9,w43],[w0,w1,w3,w70,w9,w43],[w0,w1,w3,w115,w9],[w0,w1,w3,w9,w43],[w0,w1,w3,w9,w43,w29],[w0,w1,w3,w20,w43],[w0,w87,w2,w3,w9],[w0,w116,w2,w3,w9],[w76,w1,w2,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_6:LevelN true s39_T 6 s39_d_6:=levelStep_fast (nl:=57) (nx:=s39_x_5) (decHints s39_P 2433 [0x12b11544512b6226,0x11e300e9b459b52e,0xb5001b01101b001e,0xa33a10eab1abab5a,0xe16b11a01100e16b,0xaa1186b56b56b6b3,0xb16b0e13a3a34b6b,0x45081b1b01101e16,0x1b5e12e34b1b31b5,0xcc02b1b1e01b00bb,0x7b712b700e7092e0,0x13b012b012b12b2b,0x5445711762262e,0xb0e973e090e01109,0x3b11911887700992,0xe11e300112b10b0b,0x1131b03544508001,0x9b01b1b00801b110,0x1762261998afb071,0x180e190770544571,0x70b0b762261911cb,0x9b44055050e4559b,0x49b1e49b6c0c9b44,0x622a0b0e650f2699,0x888da81383362e23,0x48003360f3803311,0x20028388382e3884,0x20660225445790b7,0x5790b762261e3892,0x48b05504458b0e04,0xb3381b98b441e8b4,0xc480550441871f14,0x8c47c1e4ac41c5c3,0x50e758b8b0e481b8,0x882b2d2c2b72b2b7,0xb0b70f3b3b52b2b5,0xb3b880f889977ab7,0xb2b776b85582b883,0x223b20b222b2b3b3,0x3ba77aa3b6b1120b,0x6b0ba0b11dc10b11,0x1192e13da1e10b77,0x2b94c451e10b6b77,0x2b0b70ba3b02b12b,0xa3b81f442b544571,0xbdb2b7bab7b7b0b7,0x52b52b992b0b79a3,0xb0b3b3b2c6b4c6b,0x7bab7b2b2b6b2c77,0x11a4d1a1db00196c,0xa2b17b7b115d7717,0xf44bc01100e18a33,0xec2e181a9d1a1a91,0x663b3b6ab17b7b11,0x90b93b111e7663b9,0x73b2b3b0ea3b6b11,0x776b8896d93b992e,0x77447446226112b9,0x9442c0b00b1b0755,0x40544b5bab40b2c9,0xb12e20b76b0b90f0,0xe213311e0ba0b1b0,0xe310b5b1b0b1e216,0xe017146226133111,0xb175572b992b710,0xe10b18141141e10b,0x88bc14a33a110b41,0x41a1aa0e10550a0f,0x17c41144e1ec1814,0xb0e10e44c0ba0b4,0x80b1e410b1b10b88,0x14ad1e411b1b10b8,0xdaa1d10b811ad0e4,0x1e11b1b1b0f880db,0x4dd11bcd1b1a887d,0x4ad48c2e411b813e,0x1770075445196226,0x1910b18110b0b171,0x915d9ac0f704e10b,0xb6b880bd0f0ba0b1,0xba886b10b1b0e190,0x1899811b1b10b990,0x5d10b911bb1be0f8,0x8fd9a99ed9fc70e1,0x290b0e191989981b,0xe41e30b880b1e4de,0x45711762261e3435,0xaa0b1e011663e054,0x98896d90b0e90b69,0xfe23a930b0e9a889,0x6d0b99a0b0b88a00,0x22a2627e389981e3,0x35b63225b66a6229,0x3e14b7e03003300f,0x6e11e310f2e300f3,0xfe25c9c9cf0fdd,0x3435e41e3a88a1e4,0xe41e3a88a43400fe,0x8a00fe2432e41e33,0xae389981e3a99aa8,0x833fd9a99a9aa969,0x1e09e691e3933899,0xe03b4b4b3b1e05e1,0xba3b883b1e4de67,0xb44b2e44b1e40b1b,0xaa1380ba26383b83,0x4b003320f34b0331,0xf2e380e3aa1f44,0x50f26225b37da34b,0x571172e23263323b,0xb3b1e011223e0544,0x988993b0e90b29a3,0x69fb9a0b0e96b889,0xba3b993b0b88ade,0x4b4b01f8a89980ba,0x84b1aa14493b93b8,0xa430030e54b0b1f8,0xe311f1e3834b3a3,0x431c0e43430e410f,0xb33b883b1e402fe6,0x344b2e44b1e431b1,0x1f884ba4b4ca33b8,0x43410f31bd1f1b3c,0x833e431b1b39d88a,0x363244b4ac2e431b,0xb993b4b88ade6fca,0x21f83899831b1b33,0x4d920e33b9334b1b,0x81b8ed9c0f99eb9a,0x262693b0e3939899,0x1170070054457117,0xe1a11a88a1e11e0,0x4111e41e149e13e4,0x1dc92e1a9a99eb9a,0xb1911db191189981,0xb12b120b26260b63,0x1707705445112b10,0xb1e426263b3b1171,0x577574470b70f2b2,0x26266b40b401b0b0,0x50050054450e1717,0x91399b2b541e044,0x20223b00cc9090e,0x1b45452b70b72322,0x262633066022332b,0x80e408504052b787,0x262b805504431f44,0xe045454417171126,0x790e126263150053,0x73e04545dc91711,0x1717112e291e2970,0xe67e0454530f917,0x4517171132620e63,0xb70b70600e67e045,0x203945453360f380,0xb72d80f2620e620,0x44541b0e441f40b7,0x64405052b2b451b5,0x71171e121b26261b,0x72b1454511dc1b1,0x600e630e6362b107,0x1b0b70b71b730b30,0x345453320f31b40f,0x23262690e602022b,0x54500dc917171711,0x2926269691e09004,0xc911db454511dc91,0x9792c0b89986b6b2,0x577576b898959597,0x119717911e9a10c9,0x1e19107707090189,0xb1e05e11e01e31e4,0x41e12e0505000e48,0x1e142e11e01e31e,0xde22e0505001e41e,0x35e41e32b882b1e4,0xe11e05e242e21e34,0x62e0505001e41e05,0x5e10e06001e646e,0x34b2e0505001e41e,0x4bc18144f0f51f38,0xf81e41b84805501e,0xa3838301f8aa1431,0x881e1818180e1881,0x18184480cb181001,0xe05e11e01e41e31e,0xe31e105053e01e41,0x1e01e13e40e03001,0x8030e51e41e042e1,0x3e180e12e321f833,0x8080e0880800e0f8,0xe01e31133114545,0x31331a1a11e311f3,0xb51f1e3cda11ba13,0x4bde650e3533c1b1,0xbeb0ba3b993b0b88,0x3b84b4b8d8a89980,0xba1e23ae2a293b9,0x2b1e32b0b0b2b0ba,0x11e0be27e32b5b5b,0xb5b5b0b1e03d6e,0x7e]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
def s39_x_6:=toC16 s39_d_6
theorem s39_n_6:103 = s39_d_6.length:=rfl
set_option maxRecDepth 16384 in
def s39_d_7:=[[w36,w0,w1,w2,w3,w9],[w39,w0,w1,w3,w9],[w38,w0,w1,w2,w3,w9],[w47,w0,w1,w2,w3,w9],[w89,w0,w1,w2,w3,w9],[w5,w0,w1,w2,w3,w9],[w6,w0,w1,w2,w3,w9],[w11,w0,w1,w2,w3,w9],[w41,w0,w1,w2,w3,w9],[w7,w0,w1,w2,w3,w9],[w51,w0,w1,w2,w3,w9],[w31,w0,w1,w2,w3,w9],[w54,w0,w1,w2,w3,w9],[w50,w0,w1,w2,w3,w9],[w117,w0,w1,w2,w3,w9],[w0,w1,w91,w2,w3,w9],[w0,w1,w2,w118,w3,w9],[w0,w1,w2,w119,w3,w9],[w0,w1,w2,w105,w3,w9],[w0,w1,w2,w3,w19,w9],[w0,w1,w2,w3,w70,w9],[w0,w1,w2,w3,w32,w9],[w0,w1,w2,w3,w9,w20],[w0,w1,w2,w3,w9,w120],[w0,w1,w2,w3,w9,w43],[w0,w1,w2,w3,w9,w29],[w0,w1,w3,w9,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_7:LevelN true s39_T 7 s39_d_7:=levelStep_fast (nl:=103) (nx:=s39_x_6) (decHints s39_P 1628 [0x6465670e636760e0,0x660e230e630e650e,0x2200262626261262,0x1103b1a1a11b1020,0x3001e303b5b1b3b0,0xb34b1a31e1fbe503,0x110cb16c1033034,0x63b232362b0fb0c0,0x52b71bb2b82f0b71,0x1c1b0e059b42b41b,0x2b33b33b13b31f1f,0xb10b10b1033033b3,0x1b2b01108c2b1ac0,0xe0fb9b3c1b02b9b,0xeb6671e607c01c1b,0x50e64656771e692f,0x62600e6a2f6060e2,0x2626bc1e26626262,0x83aa33b993b5b88a,0x3b9334b5bec83899,0xe0107060e020e03,0x551e0b2f400507,0x338bdb11db0e0f1f,0xdb1db1db1e01e38b,0x8e088b98b1e01db1,0x570e65b6760e507c,0xb6065b0e65b0e652,0xe520e5262600e65,0xb883b1e526262626,0xe542e545531b1b33,0x746424246433b830,0x4041e54570e4c2f4,0x55b3b0b3b00e4d2f,0x5b3b1b3b2b882b1e,0x70f4d2b82d82b1e5,0xe542e540e50b1b0b,0x60e020e082b82b0,0xe0e1f50570e0107,0x51e10e5f2f0e0e2f,0xe11e50e03001e31e,0xe71e00e504e51e01,0x6a0e650e64656721,0x720e700e6a606a0e,0x126266262626260e,0xb5b4b3b35e73d3e7,0x3b62b13ba111ea13,0x6b52b7fc763b22b2,0x3fdd010e75ab42b4,0xb0e7d0f7701bb2b0,0xba12b3b3b2ba3ba3,0xf2b30f5e7fc4e713,0xfdbd14d2babb0f40,0x18c2bcd7d11cbab,0x70751f61e013f21e,0xe0551e023f40050,0xe3734e743f0e033f,0x730f2e7ad2e71e05,0xe00b6bed0b0e700e,0x771e253fa2271e27,0x622551e263f42252,0x2bcbe2a200e23202,0xb0b2b0ba0ba1e23,0x7e32b5b5b2b1e32b,0x4005070e01070200,0xe083f0e0551e073f,0x25b2211e20e093f0,0x5e1022e01e2a0f2e,0x90f05b001e5b1e0,0x65670e6eb671e65e,0xe6a3f6060e250e64,0xf0e2626eb2626600,0xbaa0f26266226602,0xa0b32b0b0b2b0ba0,0x5b8d4b32b5b4b2b3,0x7060032b20f334b,0x1e0b3f4005070e01,0xe0d1f0e0c3f0e055,0x2663262662661260,0x3b1e05e12e020326,0x2e721e77e03b5b4b,0xd0f6e72771e216e2,0xe2eb25240e2521e7,0xb0b0230e200e2eb0,0xe2133111e310b5b5,0x721e55e22e521e51,0x2551e3a88aa270e2,0x24b0e24b20e543e5,0x51e71e30230e200e,0xf424642460f4641e,0xe711b1b10b880b01,0x542e54558e757753,0xe401444c0e44c40e,0x1e32e10b81014c0,0x1e11e01e3006020e,0x52e01e100701070,0x12f2b005050d3f04,0x22f1e05c5e02b31f,0xa88a8e202f7e22e0,0xe3a270e2723b993b,0x3e34250e25289981,0xe70230e2021e3262,0xb0b990ba88eb73d1,0x1f2a6929f3fe3f6e,0xc77fc7e71aa121f1,0x9582d8932f981e7f,0x716c6b42f8148594,0xf9011ac0b52f910e,0x5b4b5b4b011dcc61,0x424645b994b541e5,0xe54555b1b1b4b246,0x74b0f40f932f92c0,0xed1b1b2cc0f470e4,0x12f3e545545543e5,0x212040d0e40491b9,0x1a11b12e0220209e,0x270e272720110a1a,0x5b301b5b1b5bdc2a,0x4250e252303362f3,0x2625d2e204f20330,0x1103a30b31b3a1e7,0x770be7216121610,0x15101e100b6b1b0b,0x161f0e1011011514,0x540e51a310e711bb,0x5b035b303834b554,0x81f424642414f464,0x110bd181551540e5,0x1f4e0f4714474710,0x5505e540e540e5b,0xe56d2e424f401b80,0x9320f38341f1a310,0x354f44f634f03303,0x1f18171f80f23692,0x10110cd7d152f914,0xff0f7161f9764f7,0x72f80899850fa1f1,0x2f04859495800c1b,0x11c5c1b2e01c1b02,0x362f303ec38d1a3,0x191f34484f74f90f,0x1494f10110fd142f,0xa4f03c72f000fc1f,0xe59d44]) s39_cfg s39_l_6 s39_n_6 rfl (by decide +kernel)
def s39_x_7:=toC16 s39_d_7
theorem s39_n_7:27 = s39_d_7.length:=rfl
set_option maxRecDepth 16384 in
def s39_d_8:=[[w0,w1,w2,w3,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_8:LevelN true s39_T 8 s39_d_8:=levelStep_fast (nl:=27) (nx:=s39_x_7) (decHints s39_P 42 [0x4d0d57c5d571cec7,0x6d71dbb30fbccc6c,0x53c740f7ac72d757,0xd5cfb57ddd58c53d,0xccbbd9]) s39_cfg s39_l_7 s39_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L:LowN true s39_R s39_T 9:=lowSearch s39_B s39_l_8 (by decide +kernel)
def stop_T:=0xfee00ee036603ee
def stop_R:=[0,1,2,3,4,5]
def stop_E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8),(4,3,19),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,9,[4,5,0,1,3],false):=mkSlice (w:=0) stop_B s39_B s39_L (by decide +kernel)
def stop_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,9,[4,5,0,1,3],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z, SliceProp true stop_R stop_T s:=by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C:List (Nat × List (Nat × Nat × Nat)):=[(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,7,8,21,22,33,34,53,55,56,59],[0,10,12,19,23,32,40,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:=[0x2,0x4,0x8,0x80,0x100,0x200000,0x400000,0x200000000,0x400000000,0x20000000000000,0x80000000000000,0x100000000000000,0x800000000000000]
def stop_QM:=[0x1,0x400,0x1000,0x80000,0x800000,0x100000000,0x10000000000,0x2000000000000000,0x8000000000000000]
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 5 5 0x1ff 13 9 0x200 (ofL [0x40201008040201,0x1008040201008]) (ofL [0xfffffffffffffff,0x1ffffffffffffff]) stop_PM stop_QM (toC16 stop_t.cuts) []:=mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P:=[[4,0,1,2,3]]
set_option maxRecDepth 16384 in
def stop_d_9:=[[w0,w1,w2,w3,w9,w121]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9:LevelN true stop_T 9 stop_d_9:=levelStep_fast (nl:=0) (nx:=[]) (decHints stop_P 19 [0x9e01e1be01e14321,0x9e05e102e1]) stop_cfg (LevelN_nil true stop_T 8) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 10:=lowSearch stop_B stop_l_9 (by decide +kernel)
def cap_T:Nat:=0xf011ff11fc99fc11
set_option maxHeartbeats 0 in
theorem cap_T64:cap_T < 2 ^ 64:=by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_raw:rawOK cap_T stop_T = true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem cs0:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,9,[4,5,0,1,3],false):=mkSlice (w:=0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs1:SliceProp true stop_R stop_T (0xffffffff,8,[0,4,2,1,3],false):=mkSlice (w:=0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs2:SliceProp true stop_R stop_T (0xffff0000ffff0000,7,[5,0,1,2,3],false):=mkSlice (w:=16) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs3:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,7,[3,2,1,4,5],true):=mkSlice (w:=1) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs4:SliceProp true stop_R stop_T (0x5555555555555555,7,[4,5,1,2,3],false):=mkSlice (w:=0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs5:SliceProp true stop_R stop_T (0xffff0000ffff,6,[0,1,2,5,3],false):=mkSlice (w:=0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs6:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,6,[5,0,1,4,3],false):=mkSlice (w:=4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs7:SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[3,2,0,4,5],true):=mkSlice (w:=2) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs8:SliceProp true stop_R stop_T (0xffff0000,6,[0,2,1,3],false):=mkSlice (w:=16) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs9:SliceProp true stop_R stop_T (0x505050505050505,6,[4,5,1,3],false):=mkSlice (w:=0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs10:SliceProp true stop_R stop_T (0xf0f0f0f,6,[0,4,3,1],false):=mkSlice (w:=0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs11:SliceProp true stop_R stop_T (0x3333333333333333,5,[0,4,5,3,2],false):=mkSlice (w:=0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs12:SliceProp true stop_R stop_T (0xffffffff00000000,5,[4,0,1,2,3],false):=mkSlice (w:=32) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs13:SliceProp true stop_R stop_T (0x555500005555,5,[1,2,5,3],false):=mkSlice (w:=0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs14:SliceProp true stop_R stop_T (0xffff,5,[0,1,2,3],false):=mkSlice (w:=0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs15:SliceProp true stop_R stop_T (0xf0f0f0f0,5,[0,1,4,3],false):=mkSlice (w:=4) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs16:SliceProp true stop_R stop_T (0xf0f00000f0f00000,5,[5,0,1,3],false):=mkSlice (w:=20) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs17:SliceProp true stop_R stop_T (0xf0f00000f0f0000,5,[5,0,3,1],false):=mkSlice (w:=16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs18:SliceProp true stop_R stop_T (0xf0f00000f0f,5,[0,1,5,3],false):=mkSlice (w:=0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs19:SliceProp true stop_R stop_T (0xf000f000f000f0,5,[5,0,1,4],false):=mkSlice (w:=4) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs20:SliceProp true stop_R stop_T (0xf000f000f000f,5,[5,0,1,4],false):=mkSlice (w:=0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs21:SliceProp true stop_R stop_T (0x5555000055550000,5,[1,5,3,2],false):=mkSlice (w:=16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs22:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,5,[1,3,5,4],true):=mkSlice (w:=1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs23:SliceProp true stop_R stop_T (0xffff000000000000,4,[0,1,3,2],false):=mkSlice (w:=48) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs24:SliceProp true stop_R stop_T (0x8888888888888888,4,[3,2,4,5],true):=mkSlice (w:=3) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs25:SliceProp true stop_R stop_T (0xf0f0f0f00000000,4,[4,0,1,3],false):=mkSlice (w:=32) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs26:SliceProp true stop_R stop_T (0x5500550055005500,4,[2,1,5,4],true):=mkSlice (w:=8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs27:SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,4,[2,1,5,4],true):=mkSlice (w:=9) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs28:SliceProp true stop_R stop_T (0x3333333300000000,4,[0,4,3,2],false):=mkSlice (w:=32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs29:SliceProp true stop_R stop_T (0xcccc0000cccc0000,4,[3,2,0,5],true):=mkSlice (w:=18) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs30:SliceProp true stop_R stop_T (0xaaaaaaaa,4,[1,3,2,4],true):=mkSlice (w:=1) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs31:SliceProp true stop_R stop_T (0x5555555500000000,4,[1,4,3,2],false):=mkSlice (w:=32) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs32:SliceProp true stop_R stop_T (0x303030303030303,4,[4,0,3,5],false):=mkSlice (w:=0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs33:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[3,0,4,5],true):=mkSlice (w:=2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs34:SliceProp true stop_R stop_T (0x333300003333,4,[0,2,5,3],false):=mkSlice (w:=0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs35:SliceProp true stop_R stop_T (0x5555,4,[1,2,3],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs36:SliceProp true stop_R stop_T (0x50500000505,4,[1,5,3],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs37:SliceProp true stop_R stop_T (0x505000005050000,4,[5,1,3],false):=mkSlice (w:=16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs38:SliceProp true stop_R stop_T (0x55550000,4,[1,2,3],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs39:SliceProp true stop_R stop_T (0xf0000000f0000,4,[5,0,1],false):=mkSlice (w:=16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs40:SliceProp true stop_R stop_T (0xf0000000f00000,4,[5,0,1],false):=mkSlice (w:=20) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs41:SliceProp true stop_R stop_T (0xf000f,4,[0,1,4],false):=mkSlice (w:=0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs42:SliceProp true stop_R stop_T (0xf000f0,4,[0,1,4],false):=mkSlice (w:=4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs43:SliceProp true stop_R stop_T (0xf0f,4,[0,1,3],false):=mkSlice (w:=0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs44:SliceProp true stop_R stop_T (0xf0f00000,4,[0,1,3],false):=mkSlice (w:=20) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs45:SliceProp true stop_R stop_T (0x500050005000500,3,[1,5,4],true):=mkSlice (w:=8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs46:SliceProp true stop_R stop_T (0xa000a000a000a00,3,[1,5,4],true):=mkSlice (w:=9) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs47:SliceProp true stop_R stop_T (0x808080808080808,3,[3,4,5],true):=mkSlice (w:=3) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs48:SliceProp true stop_R stop_T (0x505050500000000,3,[4,1,3],false):=mkSlice (w:=32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs49:SliceProp true stop_R stop_T (0x3333000000000000,3,[0,3,2],false):=mkSlice (w:=48) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs50:SliceProp true stop_R stop_T (0x30300000303,3,[0,3,5],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs51:SliceProp true stop_R stop_T (0x3333,3,[0,3,2],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs52:SliceProp true stop_R stop_T (0x505,3,[1,3],false):=mkSlice (w:=0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cs53:SliceProp true stop_R stop_T (0xf00000,3,[0,1],false):=mkSlice (w:=20) stop_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,9,[4,5,0,1,3],false),(0xffffffff,8,[0,4,2,1,3],false),(0xffff0000ffff0000,7,[5,0,1,2,3],false),(0xaaaaaaaaaaaaaaaa,7,[3,2,1,4,5],true),(0x5555555555555555,7,[4,5,1,2,3],false),(0xffff0000ffff,6,[0,1,2,5,3],false),(0xf0f0f0f0f0f0f0f0,6,[5,0,1,4,3],false),(0xcccccccccccccccc,6,[3,2,0,4,5],true),(0xffff0000,6,[0,2,1,3],false),(0x505050505050505,6,[4,5,1,3],false),(0xf0f0f0f,6,[0,4,3,1],false),(0x3333333333333333,5,[0,4,5,3,2],false),(0xffffffff00000000,5,[4,0,1,2,3],false),(0x555500005555,5,[1,2,5,3],false),(0xffff,5,[0,1,2,3],false),(0xf0f0f0f0,5,[0,1,4,3],false),(0xf0f00000f0f00000,5,[5,0,1,3],false),(0xf0f00000f0f0000,5,[5,0,3,1],false),(0xf0f00000f0f,5,[0,1,5,3],false),(0xf000f000f000f0,5,[5,0,1,4],false),(0xf000f000f000f,5,[5,0,1,4],false),(0x5555000055550000,5,[1,5,3,2],false),(0xa0a0a0a0a0a0a0a,5,[1,3,5,4],true),(0xffff000000000000,4,[0,1,3,2],false),(0x8888888888888888,4,[3,2,4,5],true),(0xf0f0f0f00000000,4,[4,0,1,3],false),(0x5500550055005500,4,[2,1,5,4],true),(0xaa00aa00aa00aa00,4,[2,1,5,4],true),(0x3333333300000000,4,[0,4,3,2],false),(0xcccc0000cccc0000,4,[3,2,0,5],true),(0xaaaaaaaa,4,[1,3,2,4],true),(0x5555555500000000,4,[1,4,3,2],false),(0x303030303030303,4,[4,0,3,5],false),(0xc0c0c0c0c0c0c0c,4,[3,0,4,5],true),(0x333300003333,4,[0,2,5,3],false),(0x5555,4,[1,2,3],false),(0x50500000505,4,[1,5,3],false),(0x505000005050000,4,[5,1,3],false),(0x55550000,4,[1,2,3],false),(0xf0000000f0000,4,[5,0,1],false),(0xf0000000f00000,4,[5,0,1],false),(0xf000f,4,[0,1,4],false),(0xf000f0,4,[0,1,4],false),(0xf0f,4,[0,1,3],false),(0xf0f00000,4,[0,1,3],false),(0x500050005000500,3,[1,5,4],true),(0xa000a000a000a00,3,[1,5,4],true),(0x808080808080808,3,[3,4,5],true),(0x505050500000000,3,[4,1,3],false),(0x3333000000000000,3,[0,3,2],false),(0x30300000303,3,[0,3,5],false),(0x3333,3,[0,3,2],false),(0x505,3,[1,3],false),(0xf00000,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_Z_ok:∀ p ∈ cap_Z, SliceProp true stop_R stop_T p:=by
  intro p hp; unfold cap_Z at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs0
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs1
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs2
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs3
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs4
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs5
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs6
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs7
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs8
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs9
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs10
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs11
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs12
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs13
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs14
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs15
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs16
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs17
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs18
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs19
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs20
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs21
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs22
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs23
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs24
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs25
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs26
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs27
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs28
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs29
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs30
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs31
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs32
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs33
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs34
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs35
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs36
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs37
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs38
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs39
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs40
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs41
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs42
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs43
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs44
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs45
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs46
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs47
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs48
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs49
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs50
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs51
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs52
  rcases List.mem_cons.mp hp with rfl | hp
  · exact cs53
  exact absurd hp (by simp)
set_option maxRecDepth 16384 in
def cap_C:List (Nat × List (Nat × Nat × Nat)):=([(0,[]),(1,[]),(21,[]),(17,[]),(16,[]),(2,[]),(4,[]),(8,[]),(39,[]),(0,[(1,0,4)]),(9,[]),(3,[]),(13,[]),(35,[]),(19,[]),(5,[]),(18,[]),(0,[(0,0,4)]),(14,[]),(41,[]),(36,[]),(0,[(0,0,3)]),(43,[]),(1,[(0,1,3)]),(7,[]),(0,[(1,0,3)]),(10,[]),(42,[]),(0,[(1,1,4)]),(1,[(1,0,3)]),(0,[(1,2,3)]),(0,[(1,1,3)]),(0,[(1,2,4)]),(1,[(1,0,4)]),(0,[(1,1,2)]),(0,[(1,0,1)]),(1,[(0,0,1)]),(20,[]),(0,[(0,3,4)]),(0,[(1,0,2)]),(0,[(1,3,4)]),(1,[(1,3,4)]),(0,[(1,3,4),(0,5,0)]),(6,[]),(34,[]),(0,[(0,0,3),(1,5,4)]),(24,[]),(29,[]),(27,[]),(23,[]),(11,[]),(28,[]),(26,[]),(4,[(0,2,4)]),(0,[(0,3,4),(1,3,4)]),(3,[(0,0,2)]),(40,[]),(45,[]),(1,[(0,0,1),(1,3,4)]),(31,[]),(1,[(0,0,1),(1,5,4)]),(22,[]),(0,[(1,2,4),(0,5,0)]),(53,[]),(1,[(1,0,4),(0,5,1)]),(15,[]),(12,[]),(0,[(1,2,4),(0,5,1)]),(52,[]),(0,[(1,2,4),(0,5,3)]),(49,[]),(51,[]),(30,[]),(1,[(0,0,1),(1,0,4)]),(0,[(1,1,3),(0,5,0)]),(33,[]),(0,[(1,3,4),(1,1,3)]),(47,[]),(3,[(0,2,3)]),(0,[(1,2,4),(1,3,4)]),(3,[(0,0,3)]),(1,[(1,3,4),(0,5,1)]),(3,[(1,2,4)]),(38,[]),(0,[(0,0,4),(1,5,3)]),(0,[(1,3,4),(0,5,1)]),(32,[]),(37,[]),(0,[(1,0,4),(0,5,3)]),(0,[(0,0,4),(1,5,2)]),(0,[(1,2,4),(1,0,4)]),(25,[]),(3,[(1,3,4)]),(1,[(1,0,4),(0,5,3)]),(1,[(0,0,1),(1,0,3)]),(0,[(1,2,3),(1,1,3)]),(0,[(0,0,3),(1,3,4)]),(1,[(0,1,3),(1,3,4)]),(1,[(0,1,3),(1,5,4)]),(46,[]),(0,[(0,0,3),(1,0,3)]),(0,[(1,1,2),(0,5,0)]),(0,[(1,1,3),(1,5,4)]),(0,[(1,2,4),(1,1,3)]),(0,[(0,3,4),(1,5,2)]),(0,[(0,0,3),(1,2,4)]),(1,[(0,1,3),(1,0,4)]),(0,[(1,2,3),(0,3,4)]),(0,[(0,3,4),(1,2,3)]),(44,[]),(50,[]),(48,[]),(0,[(1,2,4),(1,3,4),(0,6,0)]),(0,[(1,2,4),(0,0,3)]),(1,[(1,0,4),(0,1,3)]),(0,[(1,2,4),(2,5,1)]),(0,[(1,3,4),(0,0,3)]),(1,[(1,3,4),(0,1,3)]),(0,[(1,3,4),(2,5,0)]),(0,[(1,2,4),(0,0,3),(1,6,4)]),(0,[(1,3,4),(1,2,4)]),(1,[(1,3,4),(0,0,1)]),(1,[(1,0,3),(0,0,1),(1,6,4)]),(0,[(1,3,4),(2,5,1)]),(0,[(1,2,4),(1,1,3),(0,6,0)]),(0,[(1,2,4),(2,5,0)]),(1,[(1,0,4),(2,5,3)]),(0,[(1,2,4),(2,5,3)])] ++ [(1,[(1,0,4),(0,0,1)]),(3,[(2,3,4)]),(3,[(2,2,3)]),(3,[(2,0,3)]),(3,[(2,2,3),(1,5,4)]),(3,[(2,3,4),(1,2,4)]),(3,[(2,0,3),(0,0,1)]),(3,[(2,2,3),(1,5,1)])])
set_option maxRecDepth 16384 in
def cap_cuts:List CutV:=cap_C.map (mkCut true cap_Z)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_cuts_ok:∀ x ∈ cap_cuts, CutP true stop_R stop_T x:=cutsGood cap_Z_ok (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_WS:List (List Nat):=[[w0,w1,w2,w3,w9,w121,0x55ffff0055ffff,0xccccffeeccccffee,0xffffffff0044cccc,w10,0x44cccc0044cccc,0x55ffff0044cccc,w19,0xffffffff0055ffff,w8,0xf044fcccf044fccc],[0xf0f4fcfcf0f4fcfc,0xf0f3f0fff0f3f0ff,0xffff000000330000,0xffffffff003300ff,0xf0f5f0fff0f5f0ff,0xffff000000550000,0xffffffff005500ff,0xcccc0000cccc0000,0xf055f055f055f055,0xffffffff00550055,0xff550055ff550055,0xcccccccc00440044,0xccdd0055ccdd0055,w105,0xffff000000000000,0xffff005500550055],[w43,0xffaa0000ffaa0000,w108,0xffcc0000ffcc0000,0xffdd0055ffdd0055,0xff003300ff,0xffff0000cccc0000,w38,0xffeeccccffeecccc,0xffaa3322ffaa,0xffff3333ffff,0xffff0033ffff,0xaaaaffaabbaaffaa,0xeeaaeeaaeeaaeeaa,0xffaaffaaeeaaeeaa,0xffffff00ffccff00],[0xffffffff3333ffff,0xffffffffcccccccc,0xffff3377ffff,0xffff5555ffff,0xffffffff4444cccc,0xf0f0fcfcf4f4fcfc,0xffff7777ffff,w91,0x22ffaa0022ffaa,0x33ffff0033ffff,0x33003300330033,0xffaa0022ffaa0022,0x330033ffffffff,0x3300ff003300ff,0xffffffff0000cccc,0xf0f0fcfcf0f0fcfc],[0xaaaaeeeeaaaaeeee,0xaaaaffaaaaaaffaa,0xaaaaffeeaaaaffee,0xffaaffaa00000000,0xffccffcc00000000,0x44ffcc0044ffcc,0x55005500550055,0xcc440044cc440044,0xcc88cc00cc88cc00,w33,0xfffffffff0f0f0f0,0xfffffffff0f5f0f5,0xcccccccccc44cc44,0xcccccccccccc0000,0xcccccccccccc0044,0xccddcc00ccddcc00],[0xccddcc55ccddcc55,0xccddccddccdd0055,w29,0xff55ff55cc44cc44,0xff880000ff880000,0xffaa0000cc880000,0xffaacc00ffaacc00,0xffcc0044ffcc0044,0xffccffcc00440044,0xffffffffccddccdd,0xffff000088880000,0xffff0000cc880000,0xffff0055ccdd0055,0xffff0000ccdd0000,0xffff0000ff550000,0xffff0000ffcc0000],[0xffffff0000550000,0xffffffffcc44cc44,0xffffffffccdd0055,0xffffffffcc55cc55,0xffffffffcccc0000,0xffffffffff550055,0xffff0055cccc0044,0xf0f5f0f5f0f5f0f5,0x55005511551155,0x550055ffffffff,0x5500ff005500ff,0x5533ff005533ff,0xcc44cccccc44cccc,0xcc88ffaacc88ffaa,0xcccccccc0044cccc,0xcccceeeecccceeee],[0x55ffff3377ffff,0x77ffff0077ffff,0xaaaa0022aaaa0022,0xffff0033ffff0033,0xffffffff00330033,0xffff0077ffff0077,0xffffffff00770077,0xffff00ffffff00ff,0xf0f3f0f3f0f3f0f3,0xf0f7f0f7f0f7f0f7,0xcc88cc88cc88cc88,0xff005500ff,0xffff0000aaaa0000,0x333311113333,w36,w37],[0xcccc4444cccc,0xff003300ff00,0xff005500ff00,w67,0xffffffffff00ff00,0xffff0055ffff,w25,0xff00ff00cc00cc00,w70,0xffffcccceeeecccc,0xffffff00ffaaff00,0x1100ff001100ff,0x11333300113333,w117,0xff330000ff330000,0xff330033ff330033],[0xffffffffaaaa0000,0xffaaaaaaffaaaaaa,0x330033003300ff,0x33003300770077,0x33007700330077,0xffccff0000000000,0x3300ffffffffff,0xffccff00ffccff00,0x33333300333333,0xffffffff0033ffff,w12,0xccddccddccddccdd,0xcc44cc44cc44cc44,0xcc55cc55cc55cc55,0xcc880000cc880000,0xffffffffffff0000],[0xffff0055ffff0055,0xcccc0044cccc0044,0xccdd0000ccdd0000,0xeecceecceecceecc,0xeeeecccceeeecccc,0xff550000ff550000,0xff55ff55ff55ff55,0xff88ff88ff88ff88,w120,0xffffffffffaa0000,0xffaacc88ffaacc88,0xffaaffaacc88cc88,0xffaaffaaffaa0000,0xffccccccffcccccc,0xffffffffff55ff55,0xffffffff88888888],[0xffffffffcc88cc88,0xffffffffffccffcc,0xffffffffffff0055,0x5500550055ffff,0x55005533773377,0xccddccffccddccff,0xffaaff0000000000,0x5500ffffffffff,0x55337700553377,0x55555500555555,0xccddffffccddffff,0xff55ffffff55ffff,0x77007700770077,0xff88ff8800000000,0x770077ffffffff,0xff33ff33ff33ff33],[0xff00cc00ff00cc00,0xcccccccccc00cc00,0xeeaacc00eeaacc00,0xeeeeee00eeeeee00,0xffffffffcc00cc00,0xffccff88ffccff88,0xffccffccff88ff88,0xffccffccffccff00,0xffeeff00ffeeff00,0xffff0000ffaa0000,0xffffffffff88ff88,0xffffffffffaaff00,0xffffffffffccff00,0xffff00ffffff,w50,w68],[0xaabbaabbaabbaabb,w20,0xffffffffaaaaaaaa,0xccffccffccffccff,0xaaaaaaaa88888888,0xcc000000cc000000,w18,0xcccccccc88888888,0xee00ee00ee00ee00,0xeeee0000eeee0000,w35,0xff00ff00aa00aa00,0xff00ff00ff000000,0xffff0000ff000000,0xffffffffaa00aa00,0xffffffffff000000],[0xffffffffffaaffaa]]
def decD16 (WS : List (List Nat)) (B t : Nat) (bs : List (List Nat)) : List (List EntM) := bs.map (decD WS B t)
abbrev PairV := Nat × Nat
abbrev ChainV := Nat × Nat × Nat × Nat
def PairP (T : Nat) (x : PairV) : Prop :=
  ∃ p q, p < 64 ∧ q < 64 ∧ p ≠ q ∧ T.testBit p = true ∧ T.testBit q = false ∧
    x.1 = Nat.pow 2 p ∧ x.2 = Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)
def ChainP (T : Nat) (x : ChainV) : Prop :=
  ∃ r1 r2 r3 r4, r1 < 64 ∧ r2 < 64 ∧ r3 < 64 ∧ r4 < 64 ∧
    r1 ≠ r2 ∧ r1 ≠ r3 ∧ r1 ≠ r4 ∧ r2 ≠ r3 ∧ r2 ≠ r4 ∧ r3 ≠ r4 ∧
    T.testBit r1 = true ∧ T.testBit r2 = false ∧ T.testBit r3 = true ∧ T.testBit r4 = false ∧
    x = (Nat.lor (Nat.pow 2 r1) (Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4))),
         Nat.pow 2 r4,
         Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4),
         Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4)))
def pairRawOK (T : Nat) (p : Nat × Nat) : Bool :=
  Nat.blt p.1 64 && Nat.blt p.2 64 && !(Nat.beq p.1 p.2) && T.testBit p.1 && !(T.testBit p.2)
def mkPairV (p : Nat × Nat) : PairV :=
  (Nat.pow 2 p.1, Nat.lor (Nat.pow 2 p.1) (Nat.pow 2 p.2))
theorem mkPairV_ok {T : Nat} {p : Nat × Nat} (h : pairRawOK T p = true) : PairP T (mkPairV p) := by
  simp only [pairRawOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, hne⟩, htp⟩, htq⟩ := h
  refine ⟨p.1, p.2, hp, hq, ?_, htp, htq, rfl, rfl⟩
  intro he; rw [he, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def chainRawOK (T : Nat) (c : Nat × Nat × Nat × Nat) : Bool :=
  let r1 := c.1; let r2 := c.2.1; let r3 := c.2.2.1; let r4 := c.2.2.2
  Nat.blt r1 64 && Nat.blt r2 64 && Nat.blt r3 64 && Nat.blt r4 64 &&
  !(Nat.beq r1 r2) && !(Nat.beq r1 r3) && !(Nat.beq r1 r4) &&
  !(Nat.beq r2 r3) && !(Nat.beq r2 r4) && !(Nat.beq r3 r4) &&
  T.testBit r1 && !(T.testBit r2) && T.testBit r3 && !(T.testBit r4)
def mkChainV (c : Nat × Nat × Nat × Nat) : ChainV :=
  let m4 := Nat.pow 2 c.2.2.2
  let m34 := Nat.lor (Nat.pow 2 c.2.2.1) m4
  let m234 := Nat.lor (Nat.pow 2 c.2.1) m34
  let m1234 := Nat.lor (Nat.pow 2 c.1) m234
  (m1234, m4, m34, m234)
theorem mkChainV_ok {T : Nat} {c : Nat × Nat × Nat × Nat} (h : chainRawOK T c = true) : ChainP T (mkChainV c) := by
  simp only [chainRawOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, n12⟩, n13⟩, n14⟩, n23⟩, n24⟩, n34⟩, t1⟩, t2⟩, t3⟩, t4⟩ := h
  have ne_of : ∀ {a b : Nat}, Nat.beq a b = false → a ≠ b := fun hf he => by rw [he, Nat.beq_refl] at hf; exact Bool.noConfusion hf
  exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, h1, h2, h3, h4, ne_of n12, ne_of n13, ne_of n14, ne_of n23, ne_of n24, ne_of n34, t1, t2, t3, t4, rfl⟩
def pair1 (m mp mpq e : Nat) : Bool :=
  bif Nat.beq m 0 then !(Nat.beq (Nat.land e mpq) mp)
  else let v := Nat.land e mpq; Nat.beq v 0 || Nat.beq v mpq
def pairF (m mp mpq : Nat) (l : List Nat) : Bool :=
  bif Nat.beq m 0 then l.all (fun e => !(Nat.beq (Nat.land e mpq) mp))
  else l.all (fun e => let v := Nat.land e mpq; Nat.beq v 0 || Nat.beq v mpq)
theorem pairF_cons {m mp mpq e : Nat} {l : List Nat}
    (he : pair1 m mp mpq e = true) (hl : pairF m mp mpq l = true) :
    pairF m mp mpq (e :: l) = true := by
  unfold pair1 at he; unfold pairF at hl ⊢
  cases hm : Nat.beq m 0
  · rw [hm] at he hl; simp only [Bool.cond_false, List.all_cons, Bool.and_eq_true] at he hl ⊢; exact ⟨he, hl⟩
  · rw [hm] at he hl; simp only [Bool.cond_true, List.all_cons, Bool.and_eq_true] at he hl ⊢; exact ⟨he, hl⟩
theorem pow2_tb (k i : Nat) : (Nat.pow 2 k).testBit i = decide (k = i) := by
  change (2 ^ k).testBit i = decide (k = i)
  exact Nat.testBit_two_pow
theorem pairF_ok {T k m : Nat} {x : PairV} {l : List Nat}
    (hP : PairP T x) (h : pairF m x.1 x.2 l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  obtain ⟨p, q, hp, hq, hne, htp, htq, hx1, hx2⟩ := hP
  rw [hx1, hx2] at h
  intro n run
  let r : Row := ⟨p, hp⟩; let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (bit_W r T).trans htp
  have ts : bit s (W T) = false := (bit_W s T).trans htq
  unfold pairF at h
  cases hm : Nat.beq m 0
  · rw [hm] at h; simp only [Bool.cond_false, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨v, hv, hne'⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hc := h e he
    have hp_tb : (Nat.land e (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))).testBit p = e.testBit p := by
      rw [tb_land, tb_lor, pow2_tb, pow2_tb]; simp
    have hq_tb : (Nat.land e (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))).testBit q = e.testBit q := by
      rw [tb_land, tb_lor, pow2_tb, pow2_tb]; simp
    rcases hc with hc | hc
    · have eq0 := Nat.eq_of_beq_eq_true hc
      apply hne'; rw [bit_W, bit_W, ← hp_tb, ← hq_tb, eq0]; simp only [Nat.zero_testBit]
    · have eq1 := Nat.eq_of_beq_eq_true hc
      apply hne'; rw [bit_W, bit_W, ← hp_tb, ← hq_tb, eq1, tb_lor, tb_lor, pow2_tb, pow2_tb, pow2_tb, pow2_tb]; simp
  · rw [hm] at h; simp only [Bool.cond_true, List.all_eq_true, Bool.not_eq_true'] at h
    have lr : LeS (l.map W).toFinset r s := by
      intro v hv hre
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      rw [bit_W] at hre ⊢
      cases hqe : e.testBit q
      · exfalso
        have eqp : Nat.land e (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
          apply Nat.eq_of_testBit_eq; intro i
          rw [tb_land, tb_lor, pow2_tb, pow2_tb]
          by_cases hip : p = i
          · subst hip; simp only [decide_true, Bool.true_or, Bool.and_true]; exact hre
          · by_cases hiq : q = i
            · subst hiq; simp only [hqe, Bool.false_and, decide_eq_false hne]
            · simp only [decide_eq_false hip, decide_eq_false hiq, Bool.or_false, Bool.and_false]
        have hc := h e he; rw [eqp, Nat.beq_refl] at hc; exact Bool.noConfusion hc
      · rfl
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def chain1 (m1234 m4 m34 m234 e : Nat) : Bool :=
  let v := Nat.land e m1234
  Nat.beq v 0 || Nat.beq v m4 || Nat.beq v m34 || Nat.beq v m234 || Nat.beq v m1234
def chainF (m m1234 m4 m34 m234 : Nat) (l : List Nat) : Bool :=
  Nat.ble m 1 && l.all (chain1 m1234 m4 m34 m234)
theorem chainF_ok {T k m : Nat} {x : ChainV} {l : List Nat}
    (hC : ChainP T x) (h : chainF m x.1 x.2.1 x.2.2.1 x.2.2.2 l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  obtain ⟨r1, r2, r3, r4, h1, h2, h3, h4, n12, n13, n14, n23, n24, n34, t1, t2, t3, t4, rfl⟩ := hC
  simp only [chainF, chain1, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨hm, hl⟩ := h
  intro n run
  let p1 : Row := ⟨r1, h1⟩; let p2 : Row := ⟨r2, h2⟩; let p3 : Row := ⟨r3, h3⟩; let p4 : Row := ⟨r4, h4⟩
  have tb_v : ∀ e i, (Nat.land e (Nat.lor (Nat.pow 2 r1) (Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4))))).testBit i =
      (e.testBit i && (decide (r1 = i) || decide (r2 = i) || decide (r3 = i) || decide (r4 = i))) := by
    intro e i; rw [tb_land, tb_lor, tb_lor, tb_lor, pow2_tb, pow2_tb, pow2_tb, pow2_tb]; simp [Bool.or_assoc]
  have mono_e : ∀ e ∈ l, (e.testBit r1 = true → e.testBit r2 = true) ∧
      (e.testBit r2 = true → e.testBit r3 = true) ∧ (e.testBit r3 = true → e.testBit r4 = true) := by
    intro e he
    have hc := hl e he
    have e1 : (Nat.land e (Nat.lor (Nat.pow 2 r1) (Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4))))).testBit r1 = e.testBit r1 := by rw [tb_v]; simp
    have e2 : (Nat.land e (Nat.lor (Nat.pow 2 r1) (Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4))))).testBit r2 = e.testBit r2 := by rw [tb_v]; simp
    have e3 : (Nat.land e (Nat.lor (Nat.pow 2 r1) (Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4))))).testBit r3 = e.testBit r3 := by rw [tb_v]; simp
    have e4 : (Nat.land e (Nat.lor (Nat.pow 2 r1) (Nat.lor (Nat.pow 2 r2) (Nat.lor (Nat.pow 2 r3) (Nat.pow 2 r4))))).testBit r4 = e.testBit r4 := by rw [tb_v]; simp
    rcases hc with (((hc | hc) | hc) | hc) | hc
    · have eq := Nat.eq_of_beq_eq_true hc
      rw [eq] at e1 e2 e3 e4; simp only [Nat.zero_testBit] at e1 e2 e3 e4
      exact ⟨(fun h => by rw [← e1] at h; cases h), (fun h => by rw [← e2] at h; cases h), (fun h => by rw [← e3] at h; cases h)⟩
    · have eq := Nat.eq_of_beq_eq_true hc
      rw [eq, pow2_tb] at e1 e2 e3 e4
      have b1 : e.testBit r1 = false := by rw [← e1]; simp [n14.symm]
      have b2 : e.testBit r2 = false := by rw [← e2]; simp [n24.symm]
      have b3 : e.testBit r3 = false := by rw [← e3]; simp [n34.symm]
      exact ⟨(fun h => by rw [b1] at h; cases h), (fun h => by rw [b2] at h; cases h), (fun h => by rw [b3] at h; cases h)⟩
    · have eq := Nat.eq_of_beq_eq_true hc
      rw [eq, tb_lor, pow2_tb, pow2_tb] at e1 e2 e3 e4
      have b1 : e.testBit r1 = false := by rw [← e1]; simp [n13.symm, n14.symm]
      have b2 : e.testBit r2 = false := by rw [← e2]; simp [n23.symm, n24.symm]
      have b4 : e.testBit r4 = true := by rw [← e4]; simp
      exact ⟨(fun h => by rw [b1] at h; cases h), (fun h => by rw [b2] at h; cases h), (fun _ => b4)⟩
    · have eq := Nat.eq_of_beq_eq_true hc
      rw [eq, tb_lor, tb_lor, pow2_tb, pow2_tb, pow2_tb] at e1 e2 e3 e4
      have b1 : e.testBit r1 = false := by rw [← e1]; simp [n12.symm, n13.symm, n14.symm]
      have b3 : e.testBit r3 = true := by rw [← e3]; simp
      have b4 : e.testBit r4 = true := by rw [← e4]; simp
      exact ⟨(fun h => by rw [b1] at h; cases h), (fun _ => b3), (fun _ => b4)⟩
    · have eq := Nat.eq_of_beq_eq_true hc
      rw [eq, tb_lor, tb_lor, tb_lor, pow2_tb, pow2_tb, pow2_tb, pow2_tb] at e2 e3 e4
      exact ⟨(fun _ => by rw [← e2]; simp), (fun _ => by rw [← e3]; simp), (fun _ => by rw [← e4]; simp)⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [bit_W] at hre ⊢; exact hij x hx hre
  exact (run.markov).2 hm p1 p2 p3 p4
    (le p1 p2 fun x hx => (mono_e x hx).1)
    (le p2 p3 fun x hx => (mono_e x hx).2.1)
    (le p3 p4 fun x hx => (mono_e x hx).2.2)
    ((bit_W _ _).trans t1) ((bit_W _ _).trans t2) ((bit_W _ _).trans t3) ((bit_W _ _).trans t4)
theorem pairF_sub {m mp mpq : Nat} {l sub : List Nat} (hsub : ∀ x ∈ sub, x ∈ l)
    (h : pairF m mp mpq l = true) : pairF m mp mpq sub = true := by
  unfold pairF at h ⊢
  cases hm : Nat.beq m 0
  · rw [hm] at h; simp only [Bool.cond_false, List.all_eq_true] at h ⊢; exact fun x hx => h x (hsub x hx)
  · rw [hm] at h; simp only [Bool.cond_true, List.all_eq_true] at h ⊢; exact fun x hx => h x (hsub x hx)
theorem chainF_sub {m m1 m2 m3 m4 : Nat} {l sub : List Nat} (hsub : ∀ x ∈ sub, x ∈ l)
    (h : chainF m m1 m2 m3 m4 l = true) : chainF m m1 m2 m3 m4 sub = true := by
  simp only [chainF, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun x hx => h.2 x (hsub x hx)⟩
def autoK2 (m : Nat) (ps : List PairV) (cs : List ChainV) (z x : Nat) : Bool :=
  ps.any (fun p => pair1 m p.1 p.2 z && pair1 m p.1 p.2 x) ||
  cs.any (fun c => chain1 c.1 c.2.1 c.2.2.1 c.2.2.2 z && chain1 c.1 c.2.1 c.2.2.1 c.2.2.2 x)
def autoK1 (m : Nat) (ps : List PairV) (cs : List ChainV) (z : Nat) : Bool :=
  ps.any (fun p => pair1 m p.1 p.2 z) ||
  cs.any (fun c => chain1 c.1 c.2.1 c.2.2.1 c.2.2.2 z)
theorem autoK2_ok {T k m z x : Nat} {AP : List PairV} {AC : List ChainV} {rest : List Nat}
    (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (h : autoK2 m (AP.filter (fun p => pairF m p.1 p.2 rest))
                  (if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []) z x = true) :
    (∀ n, ¬LiveM (W T) n k m ((z :: x :: rest).map W).toFinset) ∧
    (∀ n, ¬LiveM (W T) n k m ((z :: rest).map W).toFinset) := by
  simp only [autoK2, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨p, hp, hz, hx⟩ | ⟨c, hc, hz, hx⟩
  · rw [List.mem_filter] at hp
    have hpr := pairF_cons hz (pairF_cons hx hp.2)
    have hps := pairF_cons hz hp.2
    exact ⟨pairF_ok (hAP p hp.1) hpr, pairF_ok (hAP p hp.1) hps⟩
  · cases hm : Nat.ble m 1
    · rw [hm] at hc; simp only [Bool.false_eq_true, ite_false, List.not_mem_nil] at hc
    · rw [hm] at hc; simp only [ite_true, List.mem_filter] at hc
      have hcr : chainF m c.1 c.2.1 c.2.2.1 c.2.2.2 (z :: x :: rest) = true := by
        simp only [chainF, hm, List.all_cons, hz, hx, hc.2, Bool.and_self]
      have hcs : chainF m c.1 c.2.1 c.2.2.1 c.2.2.2 (z :: rest) = true := by
        simp only [chainF, hm, List.all_cons, hz, hc.2, Bool.and_self]
      exact ⟨chainF_ok (hAC c hc.1) hcr, chainF_ok (hAC c hc.1) hcs⟩
theorem autoK1_ok {T k m z : Nat} {AP : List PairV} {AC : List ChainV} {rest : List Nat}
    (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (h : autoK1 m (AP.filter (fun p => pairF m p.1 p.2 rest))
                  (if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []) z = true) :
    ∀ n, ¬LiveM (W T) n k m ((z :: rest).map W).toFinset := by
  simp only [autoK1, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨p, hp, hz⟩ | ⟨c, hc, hz⟩
  · rw [List.mem_filter] at hp
    exact pairF_ok (hAP p hp.1) (pairF_cons hz hp.2)
  · cases hm : Nat.ble m 1
    · rw [hm] at hc; simp only [Bool.false_eq_true, ite_false, List.not_mem_nil] at hc
    · rw [hm] at hc; simp only [ite_true, List.mem_filter] at hc
      have hcs : chainF m c.1 c.2.1 c.2.2.1 c.2.2.2 (z :: rest) = true := by
        simp only [chainF, hm, List.all_cons, hz, hc.2, Bool.and_self]
      exact chainF_ok (hAC c hc.1) hcs
theorem get16_mem_of {α : Type} {cs : List (List α)} {i : Nat} {x : α}
    (h : get16 cs i = some x) : ∃ b ∈ cs, x ∈ b := by
  unfold get16 at h
  cases hb : nth cs (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact ⟨blk, nth_mem hb, nth_mem h⟩
def LevelM16 (T : Nat) (X : List (List EntM)) : Prop := ∀ b ∈ X, ∀ e ∈ b, DeadN T e
theorem LevelM16_nil (T : Nat) : LevelM16 T [] := fun _ h => by cases h
theorem LevelM16_append {T X1 X2} (h1 : LevelM16 T X1) (h2 : LevelM16 T X2) : LevelM16 T (X1 ++ X2) := by
  intro b hb e he; rcases List.mem_append.mp hb with h | h
  · exact h1 b h e he
  · exact h2 b h e he
abbrev HSt := List Nat
def popH : HSt → Option (Nat × HSt)
  | [] => none
  | h :: hs => some (h, hs)
def hintOKF (cuts : List (List CutV)) (cLen : Nat)
    (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat)
    (D : List (List EntM)) (kid : List Nat) (k m h : Nat) : Nat :=
  bif Nat.blt h cLen then
    match get16 cuts h with
    | some c => bif cutState k kid c then 1 else 0
    | none => 0
  else
  let h1 := Nat.sub h cLen
  bif Nat.blt h1 pLen then
    match get16 PM h1 with
    | some p => bif pairF m p.1 p.2 kid then 2 else 0
    | none => 0
  else
  let h2 := Nat.sub h1 pLen
  bif Nat.blt h2 chLen then
    match get16 CM h2 with
    | some c => bif chainF m c.1 c.2.1 c.2.2.1 c.2.2.2 kid then 2 else 0
    | none => 0
  else
  match get16 D (Nat.sub h2 chLen) with
  | some e =>
    bif Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => mem1 x e.1)
    then 1 else 0
  | none => 0
theorem hintOKF_ok {R : List Nat} {Tp T : Nat}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hraw : rawOK T Tp = true)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x)
    (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x)
    (hD : LevelM16 T D)
    {kid : List Nat} {k m h : Nat}
    (hr : Nat.beq (hintOKF cuts cLen PM pLen CM chLen D kid k m h) 0 = false) :
    ((kid.map W).Nodup → ∀ n, ¬LiveM (W T) n k m (kid.map W).toFinset) ∧
    (Nat.beq (hintOKF cuts cLen PM pLen CM chLen D kid k m h) 2 = true →
      ∀ sub : List Nat, (∀ x ∈ sub, x ∈ kid) → ∀ n, ¬LiveM (W T) n k m (sub.map W).toFinset) := by
  unfold hintOKF at hr ⊢
  cases hc : Nat.blt h cLen
  · rw [hc] at hr; simp only [Bool.cond_false] at hr ⊢
    cases hp : Nat.blt (Nat.sub h cLen) pLen
    · rw [hp] at hr; simp only [Bool.cond_false] at hr ⊢
      cases hch : Nat.blt (Nat.sub (Nat.sub h cLen) pLen) chLen
      · rw [hch] at hr; simp only [Bool.cond_false] at hr ⊢
        cases hd : get16 D (Nat.sub (Nat.sub (Nat.sub h cLen) pLen) chLen) with
        | none => rw [hd] at hr; exact Bool.noConfusion hr
        | some e =>
          rw [hd] at hr; dsimp only at hr ⊢
          cases hev : (Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => mem1 x e.1))
          · rw [hev] at hr; exact Bool.noConfusion hr
          · rw [hev] at hr; simp only [Bool.cond_true] at hr ⊢
            refine ⟨fun nd n run => ?_, fun h2 => Bool.noConfusion h2⟩
            obtain ⟨blk, hblk, heblk⟩ := get16_mem_of hd
            have de := hD blk hblk e heblk
            simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hev
            obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := hev
            have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
              intro v hv
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
              obtain ⟨y', hy', e'⟩ := List.any_eq_true.mp (hsub x hx)
              rw [← Nat.eq_of_beq_eq_true e']
              exact List.mem_toFinset.mpr (List.mem_map_of_mem hy')
            have eq : (kid.map W).toFinset = (e.1.map W).toFinset := by
              apply Finset.eq_of_subset_of_card_le sub
              rw [List.toFinset_card_of_nodup nd, List.length_map, ← Nat.eq_of_beq_eq_true hl]
              exact (List.toFinset_card_le _).trans (by rw [List.length_map])
            exact de n (eq ▸ run.mono hk hm)
      · rw [hch] at hr; simp only [Bool.cond_true] at hr ⊢
        cases hgc : get16 CM (Nat.sub (Nat.sub h cLen) pLen) with
        | none => rw [hgc] at hr; exact Bool.noConfusion hr
        | some c =>
          rw [hgc] at hr; dsimp only at hr ⊢
          cases hcf : chainF m c.1 c.2.1 c.2.2.1 c.2.2.2 kid
          · rw [hcf] at hr; exact Bool.noConfusion hr
          · rw [hcf] at hr; simp only [Bool.cond_true] at hr ⊢
            obtain ⟨blk, hblk, hcblk⟩ := get16_mem_of hgc
            have hC := hCM blk hblk c hcblk
            exact ⟨fun _ => chainF_ok hC hcf, fun _ sub hsub => chainF_ok hC (chainF_sub hsub hcf)⟩
    · rw [hp] at hr; simp only [Bool.cond_true] at hr ⊢
      cases hgp : get16 PM (Nat.sub h cLen) with
      | none => rw [hgp] at hr; exact Bool.noConfusion hr
      | some p =>
        rw [hgp] at hr; dsimp only at hr ⊢
        cases hpf : pairF m p.1 p.2 kid
        · rw [hpf] at hr; exact Bool.noConfusion hr
        · rw [hpf] at hr; simp only [Bool.cond_true] at hr ⊢
          obtain ⟨blk, hblk, hpblk⟩ := get16_mem_of hgp
          have hP := hPM blk hblk p hpblk
          exact ⟨fun _ => pairF_ok hP hpf, fun _ sub hsub => pairF_ok hP (pairF_sub hsub hpf)⟩
  · rw [hc] at hr; simp only [Bool.cond_true] at hr ⊢
    cases hgu : get16 cuts h with
    | none => rw [hgu] at hr; exact Bool.noConfusion hr
    | some c =>
      rw [hgu] at hr; dsimp only at hr ⊢
      cases hcs : cutState k kid c
      · rw [hcs] at hr; exact Bool.noConfusion hr
      · rw [hcs] at hr; simp only [Bool.cond_true] at hr ⊢
        obtain ⟨blk, hblk, hcblk⟩ := get16_mem_of hgu
        exact ⟨fun nd n => stateCut (hcuts blk hblk c hcblk) hraw nd hcs n m, fun h2 => Bool.noConfusion h2⟩
def chkOneF (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (kid : List Nat) (k m : Nat) (st : HSt) : Option (Bool × HSt) :=
  match popH st with
  | none => none
  | some (h, st') =>
    let r := hintOKF cuts cLen PM pLen CM chLen D kid k m h
    bif Nat.beq r 0 then none else some (Nat.beq r 2, st')
theorem chkOneF_ok {R : List Nat} {Tp T : Nat}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hraw : rawOK T Tp = true)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x)
    (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x)
    (hD : LevelM16 T D)
    {kid : List Nat} {k m : Nat} {st st' : HSt} {subFlag : Bool}
    (hc : chkOneF cuts cLen PM pLen CM chLen D kid k m st = some (subFlag, st')) :
    ((kid.map W).Nodup → ∀ n, ¬LiveM (W T) n k m (kid.map W).toFinset) ∧
    (subFlag = true → ∀ sub : List Nat, (∀ x ∈ sub, x ∈ kid) → ∀ n, ¬LiveM (W T) n k m (sub.map W).toFinset) := by
  unfold chkOneF at hc
  cases hp : popH st with
  | none => rw [hp] at hc; cases hc
  | some pair =>
    rcases pair with ⟨h0, st0⟩; rw [hp] at hc; dsimp only at hc
    cases hr : Nat.beq (hintOKF cuts cLen PM pLen CM chLen D kid k m h0) 0
    · rw [hr] at hc; simp only [Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at hc
      have hok := hintOKF_ok hraw hcuts hPM hCM hD hr
      exact ⟨hok.1, fun hf => hok.2 (hc.1.trans hf)⟩
    · rw [hr] at hc; simp only [Bool.cond_true] at hc; cases hc
def chkOpF (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (ps : List PairV) (cs : List ChainV)
    (s rest : List Nat) (a b o k1 m : Nat) (needTT needTF needFF : Bool) (st : HSt) : Option HSt :=
  let z := nb o a b
  bif Nat.beq z 0 || Nat.beq z full || mem1 z s then some st else
  let st1 := if needTT then
    match chkOneF cuts cLen PM pLen CM chLen D (z :: a :: b :: rest) k1 m st with
    | none => none
    | some (_, st') => some st'
    else some st
  match st1 with
  | none => none
  | some st1 =>
  let st2 := if needTF then
    let rA := if autoK2 m ps cs z a then some (true, st1)
      else chkOneF cuts cLen PM pLen CM chLen D (z :: a :: rest) k1 m st1
    match rA with
    | none => none
    | some (sub1, st1') =>
      let rB := if autoK2 m ps cs z b then some (true, st1')
        else chkOneF cuts cLen PM pLen CM chLen D (z :: b :: rest) k1 m st1'
      match rB with
      | none => none
      | some (sub2, st2') => some (sub1 || sub2, st2')
    else some (false, st1)
  match st2 with
  | none => none
  | some (ffDead, st2) =>
  if needFF && !ffDead then
    if autoK1 m ps cs z then some st2
    else match chkOneF cuts cLen PM pLen CM chLen D (z :: rest) k1 m st2 with
      | none => none
      | some (_, st3) => some st3
  else some st2
def chkPairF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (s : List Nat) (a b k1 m : Nat) (needTT needTF needFF : Bool) (st : HSt) : Option HSt :=
  let rest := delN b (delN a s)
  let ps := AP.filter (fun p => pairF m p.1 p.2 rest)
  let cs := if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []
  match chkOpF cuts cLen PM pLen CM chLen D ps cs s rest a b 0 k1 m needTT needTF needFF st with
  | none => none
  | some st1 => chkOpF cuts cLen PM pLen CM chLen D ps cs s rest a b 1 k1 m needTT needTF needFF st1
def goBsF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (s : List Nat) (a k1 m : Nat) (needTT needTF needFF : Bool) : List Nat → HSt → Option HSt
  | [], st => some st
  | b :: bs, st =>
    match chkPairF AP AC cuts cLen PM pLen CM chLen D s a b k1 m needTT needTF needFF st with
    | none => none
    | some st1 => goBsF AP AC cuts cLen PM pLen CM chLen D s a k1 m needTT needTF needFF bs st1
def goPairsF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (s : List Nat) (k1 m : Nat) (needTT needTF needFF : Bool) : List Nat → HSt → Option HSt
  | [], st => some st
  | a :: bs, st =>
    match goBsF AP AC cuts cLen PM pLen CM chLen D s a k1 m needTT needTF needFF bs st with
    | none => none
    | some st1 => goPairsF AP AC cuts cLen PM pLen CM chLen D s k1 m needTT needTF needFF bs st1
def goNotsF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (s : List Nat) (k m1 : Nat) (needT needF : Bool) : List Nat → HSt → Option HSt
  | [], st => some st
  | a :: as, st =>
    let z := Nat.xor a full
    let stNext :=
      bif mem1 z s then some st else
      let rest := delN a s
      let ps := AP.filter (fun p => pairF m1 p.1 p.2 rest)
      let cs := if Nat.ble m1 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []
      let st1 := if needT then
        if autoK2 m1 ps cs z a then some (true, st)
        else chkOneF cuts cLen PM pLen CM chLen D (z :: a :: rest) k m1 st
        else some (false, st)
      match st1 with
      | none => none
      | some (fDead, st1') =>
        if needF && !fDead then
          if autoK1 m1 ps cs z then some st1'
          else match chkOneF cuts cLen PM pLen CM chLen D (z :: rest) k m1 st1' with
            | none => none
            | some (_, st2) => some st2
        else some st1'
    match stNext with
    | none => none
    | some st' => goNotsF AP AC cuts cLen PM pLen CM chLen D s k m1 needT needF as st'
def stOKF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM))
    (T : Nat) (e : EntM) (st : HSt) : Option HSt :=
  let s := e.1; let k := e.2.1; let m := e.2.2
  bif asc s && !(mem1 T s) then
    let len := s.length
    let st1 := if Nat.blt 0 k then
      let k1 := k - 1
      goPairsF AP AC cuts cLen PM pLen CM chLen D s k1 m
        (Nat.ble (len + 1) (k1 + 1)) (Nat.ble len (k1 + 1)) (Nat.ble (len - 1) (k1 + 1)) s st
    else some st
    match st1 with
    | none => none
    | some st1 =>
      if Nat.blt 0 m then
        goNotsF AP AC cuts cLen PM pLen CM chLen D s k (m - 1)
          (Nat.ble (len + 1) (k + 1)) (Nat.ble len (k + 1)) s st1
      else some st1
  else none
def loopBlkF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM)) (T : Nat) : List EntM → HSt → Option HSt
  | [], st => some st
  | e :: es, st =>
    match stOKF AP AC cuts cLen PM pLen CM chLen D T e st with
    | none => none
    | some st' => loopBlkF AP AC cuts cLen PM pLen CM chLen D T es st'
def loopF (AP : List PairV) (AC : List ChainV)
    (cuts : List (List CutV)) (cLen : Nat) (PM : List (List PairV)) (pLen : Nat)
    (CM : List (List ChainV)) (chLen : Nat) (D : List (List EntM)) (T : Nat) : List (List EntM) → HSt → Bool
  | [], _ => true
  | b :: bs, st =>
    match loopBlkF AP AC cuts cLen PM pLen CM chLen D T b st with
    | none => false
    | some st' => loopF AP AC cuts cLen PM pLen CM chLen D T bs st'
theorem delN_len {w : Nat} : ∀ (l : List Nat), w ∈ l → (delN w l).length + 1 = l.length
  | [], h => by cases h
  | x :: xs, h => by
    unfold delN
    by_cases e : x = w
    · subst e; simp only [Nat.beq_refl, Bool.cond_true, List.length_cons]
    · simp only [nbeq e, Bool.cond_false, List.length_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl e
      · have ih := delN_len xs h; omega
theorem delN_mem_of_ne {w x : Nat} (hne : x ≠ w) : ∀ (l : List Nat), x ∈ l → x ∈ delN w l
  | [], h => by cases h
  | y :: ys, h => by
    unfold delN
    by_cases e : y = w
    · subst e; simp only [Nat.beq_refl, Bool.cond_true]
      rcases List.mem_cons.mp h with rfl | h
      · exact absurd rfl hne
      · exact h
    · simp only [nbeq e, Bool.cond_false]
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (delN_mem_of_ne hne ys h)
theorem mem_suffix_pair {a b : Nat} : ∀ (l : List Nat), asc l = true → a ∈ l → b ∈ l → a < b →
    ∃ bs, (a :: bs) <:+ l ∧ b ∈ bs := by
  intro l; induction l with
  | nil => intro _ ha; cases ha
  | cons x xs ih =>
    intro hasc ha hb hab
    have hasc' : asc xs = true := by
      cases xs with | nil => rfl | cons y ys => unfold asc at hasc; simp only [Bool.and_eq_true] at hasc; exact hasc.2
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · omega
      · exact ⟨xs, List.suffix_refl _, hb'⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exfalso
        have hlt : ∀ y ∈ xs, b < y := by
          have : ∀ (u : Nat) (us : List Nat), asc (u :: us) = true → ∀ y ∈ us, u < y := by
            intro u us; induction us generalizing u with
            | nil => intro _ _ hy; cases hy
            | cons v vs ih2 =>
              intro h y hy; unfold asc at h; simp only [Bool.and_eq_true, Nat.blt_eq] at h
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact h.1
              · exact Nat.lt_trans h.1 (ih2 v h.2 y hy')
          exact this b xs hasc
        have := hlt a ha'; omega
      · obtain ⟨bs, hsuf, hbs⟩ := ih hasc' ha' hb' hab
        exact ⟨bs, hsuf.trans (List.suffix_cons x xs), hbs⟩
theorem goBsF_mem {AP AC cuts cLen PM pLen CM chLen D s a k1 m needTT needTF needFF} :
    ∀ {bs : List Nat} {st st' : HSt},
      goBsF AP AC cuts cLen PM pLen CM chLen D s a k1 m needTT needTF needFF bs st = some st' →
      ∀ b ∈ bs, ∃ st0 st1, chkPairF AP AC cuts cLen PM pLen CM chLen D s a b k1 m needTT needTF needFF st0 = some st1
  | [], _, _, _, _, hb => by cases hb
  | b0 :: bs, st, st', h, b, hb => by
    unfold goBsF at h
    cases hc : chkPairF AP AC cuts cLen PM pLen CM chLen D s a b0 k1 m needTT needTF needFF st with
    | none => rw [hc] at h; cases h
    | some st1 =>
      rw [hc] at h
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨st, st1, hc⟩
      · exact goBsF_mem h b hb'
theorem goPairsF_mem {AP AC cuts cLen PM pLen CM chLen D s k1 m needTT needTF needFF} :
    ∀ {l : List Nat} {st st' : HSt},
      goPairsF AP AC cuts cLen PM pLen CM chLen D s k1 m needTT needTF needFF l st = some st' →
      ∀ {a bs}, (a :: bs) <:+ l →
      ∃ st0 st1, goBsF AP AC cuts cLen PM pLen CM chLen D s a k1 m needTT needTF needFF bs st0 = some st1
  | [], _, _, _, a, bs, hsuf => by obtain ⟨p, hp⟩ := hsuf; cases p <;> simp at hp
  | x :: xs, st, st', h, a, bs, hsuf => by
    unfold goPairsF at h
    cases hg : goBsF AP AC cuts cLen PM pLen CM chLen D s x k1 m needTT needTF needFF xs st with
    | none => rw [hg] at h; cases h
    | some st1 =>
      rw [hg] at h; obtain ⟨p, hp⟩ := hsuf
      cases p with
      | nil => simp only [List.nil_append, List.cons.injEq] at hp; obtain ⟨rfl, rfl⟩ := hp; exact ⟨st, st1, hg⟩
      | cons p0 ps => simp only [List.cons_append, List.cons.injEq] at hp; exact goPairsF_mem h ⟨ps, hp.2⟩
theorem goNotsF_mem {AP AC cuts cLen PM pLen CM chLen D s k m1 needT needF} :
    ∀ {l : List Nat} {st st' : HSt},
      goNotsF AP AC cuts cLen PM pLen CM chLen D s k m1 needT needF l st = some st' →
      ∀ a ∈ l, ∃ st0 st1,
        (bif mem1 (Nat.xor a full) s then some st0 else
          let rest := delN a s
          let ps := AP.filter (fun p => pairF m1 p.1 p.2 rest)
          let cs := if Nat.ble m1 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []
          let st1 := if needT then
            if autoK2 m1 ps cs (Nat.xor a full) a then some (true, st0)
            else chkOneF cuts cLen PM pLen CM chLen D (Nat.xor a full :: a :: rest) k m1 st0
            else some (false, st0)
          match st1 with
          | none => none
          | some (fDead, st1') =>
            if needF && !fDead then
              if autoK1 m1 ps cs (Nat.xor a full) then some st1'
              else match chkOneF cuts cLen PM pLen CM chLen D (Nat.xor a full :: rest) k m1 st1' with
                | none => none
                | some (_, st2) => some st2
            else some st1') = some st1
  | [], _, _, _, _, ha => by cases ha
  | x :: xs, st, st', h, a, ha => by
    unfold goNotsF at h; dsimp only at h
    generalize hstep : (bif mem1 (Nat.xor x full) s then some st else _) = res at h
    cases res with
    | none => cases h
    | some st1 =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨st, st1, hstep⟩
      · exact goNotsF_mem h a ha'
theorem chkAutoOrOne_ok {R : List Nat} {Tp T : Nat}
    {AP : List PairV} {AC : List ChainV}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hraw : rawOK T Tp = true) (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x) (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x) (hD : LevelM16 T D)
    {z x k m : Nat} {rest : List Nat} {st st' : HSt} {subFlag : Bool}
    (hc : (if autoK2 m (AP.filter (fun p => pairF m p.1 p.2 rest))
               (if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []) z x
           then some (true, st)
           else chkOneF cuts cLen PM pLen CM chLen D (z :: x :: rest) k m st) = some (subFlag, st')) :
    (((z :: x :: rest).map W).Nodup → ∀ n, ¬LiveM (W T) n k m ((z :: x :: rest).map W).toFinset) ∧
    (subFlag = true → ∀ n, ¬LiveM (W T) n k m ((z :: rest).map W).toFinset) := by
  cases ha : autoK2 m (AP.filter (fun p => pairF m p.1 p.2 rest))
      (if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []) z x
  · rw [ha] at hc; simp only [Bool.false_eq_true, ite_false] at hc
    have hok := chkOneF_ok hraw hcuts hPM hCM hD hc
    exact ⟨hok.1, fun hf => hok.2 hf (z :: rest) (fun u hu => by rcases List.mem_cons.mp hu with rfl | hu; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))⟩
  · have hok := autoK2_ok (k := k) hAP hAC ha
    exact ⟨fun _ => hok.1, fun _ => hok.2⟩
theorem chkOpF_dead {R : List Nat} {Tp T : Nat}
    {AP : List PairV} {AC : List ChainV}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hraw : rawOK T Tp = true) (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x) (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x) (hD : LevelM16 T D)
    {s rest : List Nat} {a b o k1 m : Nat} {st st' : HSt}
    (hlen : rest.length + 2 = s.length)
    (hz : (Nat.beq (nb o a b) 0 || Nat.beq (nb o a b) full || mem1 (nb o a b) s) = false)
    (hchk : chkOpF cuts cLen PM pLen CM chLen D
      (AP.filter (fun p => pairF m p.1 p.2 rest))
      (if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else [])
      s rest a b o k1 m
      (Nat.ble (s.length + 1) (k1 + 1)) (Nat.ble s.length (k1 + 1)) (Nat.ble (s.length - 1) (k1 + 1)) st = some st')
    (ka kb : Bool) (nd : ((nb o a b :: kept ka a (kept kb b rest)).map W).Nodup) :
    ∀ n, ¬LiveM (W T) n k1 m ((nb o a b :: kept ka a (kept kb b rest)).map W).toFinset := by
  unfold chkOpF at hchk; dsimp only at hchk
  rw [hz] at hchk; simp only [Bool.cond_false] at hchk
  set z := nb o a b
  generalize h1 : (if Nat.ble (s.length + 1) (k1 + 1) = true then _ else some st) = r1 at hchk
  cases r1 with
  | none => cases hchk
  | some st1 =>
    dsimp only at hchk
    generalize h2 : (if Nat.ble s.length (k1 + 1) = true then _ else some (false, st1)) = r2 at hchk
    cases r2 with
    | none => cases hchk
    | some p2 =>
      rcases p2 with ⟨ffDead, st2⟩; dsimp only at hchk
      intro n run
      have hsize := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at hsize
      have ble_false : ∀ {u v : Nat}, Nat.ble u v = false → ¬(u ≤ v) := fun hf hle => by
        rw [Nat.ble_eq.mpr hle] at hf; exact Bool.noConfusion hf
      cases ka <;> cases kb
      · simp only [kept, Bool.false_eq_true, ite_false] at hsize nd run
        have hl : (z :: rest).length = s.length - 1 := by simp only [List.length_cons]; omega
        cases hnf : Nat.ble (s.length - 1) (k1 + 1)
        · have := ble_false hnf; omega
        · cases hff : ffDead
          · rw [hnf, hff] at hchk; simp only [Bool.not_false, Bool.and_self, ite_true] at hchk
            cases ha1 : autoK1 m (AP.filter (fun p => pairF m p.1 p.2 rest))
                (if Nat.ble m 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []) z
            · rw [ha1] at hchk; simp only [Bool.false_eq_true, ite_false] at hchk
              cases ho3 : chkOneF cuts cLen PM pLen CM chLen D (z :: rest) k1 m st2 with
              | none => rw [ho3] at hchk; cases hchk
              | some p3 => exact (chkOneF_ok hraw hcuts hPM hCM hD ho3).1 nd n run
            · exact autoK1_ok hAP hAC ha1 n run
          · cases hntf : Nat.ble s.length (k1 + 1)
            · rw [hntf] at h2; simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at h2
              rw [hff] at h2; exact Bool.noConfusion h2.1
            · rw [hntf] at h2; simp only [ite_true] at h2
              generalize hrA : (if autoK2 m _ _ z a = true then some (true, st1) else chkOneF cuts cLen PM pLen CM chLen D (z :: a :: rest) k1 m st1) = qA at h2
              cases qA with
              | none => cases h2
              | some pA =>
                rcases pA with ⟨sub1, st1'⟩; dsimp only at h2
                generalize hrB : (if autoK2 m _ _ z b = true then some (true, st1') else chkOneF cuts cLen PM pLen CM chLen D (z :: b :: rest) k1 m st1') = qB at h2
                cases qB with
                | none => cases h2
                | some pB =>
                  rcases pB with ⟨sub2, st2'⟩; simp only [Option.some.injEq, Prod.mk.injEq] at h2
                  rw [hff] at h2
                  rcases Bool.or_eq_true_iff.mp h2.1 with hs1 | hs2
                  · exact (chkAutoOrOne_ok hraw hAP hAC hcuts hPM hCM hD hrA).2 hs1 n run
                  · exact (chkAutoOrOne_ok hraw hAP hAC hcuts hPM hCM hD hrB).2 hs2 n run
      · simp only [kept, Bool.false_eq_true, ite_false, ite_true] at hsize nd run
        have hl : (z :: b :: rest).length = s.length := by simp only [List.length_cons]; omega
        cases hntf : Nat.ble s.length (k1 + 1)
        · have := ble_false hntf; omega
        · rw [hntf] at h2; simp only [ite_true] at h2
          generalize hrA : (if autoK2 m _ _ z a = true then some (true, st1) else chkOneF cuts cLen PM pLen CM chLen D (z :: a :: rest) k1 m st1) = qA at h2
          cases qA with
          | none => cases h2
          | some pA =>
            rcases pA with ⟨sub1, st1'⟩; dsimp only at h2
            generalize hrB : (if autoK2 m _ _ z b = true then some (true, st1') else chkOneF cuts cLen PM pLen CM chLen D (z :: b :: rest) k1 m st1') = qB at h2
            cases qB with
            | none => cases h2
            | some pB => exact (chkAutoOrOne_ok hraw hAP hAC hcuts hPM hCM hD hrB).1 nd n run
      · simp only [kept, Bool.false_eq_true, ite_false, ite_true] at hsize nd run
        have hl : (z :: a :: rest).length = s.length := by simp only [List.length_cons]; omega
        cases hntf : Nat.ble s.length (k1 + 1)
        · have := ble_false hntf; omega
        · rw [hntf] at h2; simp only [ite_true] at h2
          generalize hrA : (if autoK2 m _ _ z a = true then some (true, st1) else chkOneF cuts cLen PM pLen CM chLen D (z :: a :: rest) k1 m st1) = qA at h2
          cases qA with
          | none => cases h2
          | some pA => exact (chkAutoOrOne_ok hraw hAP hAC hcuts hPM hCM hD hrA).1 nd n run
      · simp only [kept, ite_true] at hsize nd run
        have hl : (z :: a :: b :: rest).length = s.length + 1 := by simp only [List.length_cons]; omega
        cases hntt : Nat.ble (s.length + 1) (k1 + 1)
        · have := ble_false hntt; omega
        · rw [hntt] at h1; simp only [ite_true] at h1
          cases ho0 : chkOneF cuts cLen PM pLen CM chLen D (z :: a :: b :: rest) k1 m st with
          | none => rw [ho0] at h1; cases h1
          | some q0 => exact (chkOneF_ok hraw hcuts hPM hCM hD ho0).1 nd n run
theorem state_deadF {R : List Nat} {Tp T : Nat}
    {AP : List PairV} {AC : List ChainV}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x) (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x) (hD : LevelM16 T D)
    {e : EntM} {st st' : HSt}
    (h : stOKF AP AC cuts cLen PM pLen CM chLen D T e st = some st') : DeadN T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold stOKF at h; dsimp only at h
  cases hst : (asc s && !(mem1 T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := asc_nodup hasc
  have s64 := (asc_ok hasc).2
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  generalize hp1 : (if Nat.blt 0 k = true then _ else some st) = r1 at h
  cases r1 with
  | none => cases h
  | some st1 =>
    dsimp only at h
    have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := fun hA => List.mem_map.mp (List.mem_toFinset.mp hA)
    intro n run
    cases n with
    | zero =>
      obtain ⟨eq, _⟩ := run
      have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
      obtain ⟨a, ha, ea⟩ := memS this
      rw [W_inj (s64 a ha) hT ea] at ha; rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
    | succ n =>
    rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
    · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
      obtain ⟨a, ha, ea⟩ := memS this
      rw [W_inj (s64 a ha) hT ea] at ha; rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
    · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
      obtain ⟨b, hb, rfl⟩ := memS (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hab : a ≠ b := fun e => hAB (by rw [e])
      have zp := tail.proper_mem _ (Finset.mem_insert_self _ _)
      have hgp : goPairsF AP AC cuts cLen PM pLen CM chLen D s (k - 1) m
          (Nat.ble (s.length + 1) (k - 1 + 1)) (Nat.ble s.length (k - 1 + 1)) (Nat.ble (s.length - 1) (k - 1 + 1)) s st = some st1 := by
        rw [Nat.blt_eq.mpr hk] at hp1; simpa only [ite_true] using hp1
      have key : ∀ x y : Nat, x ∈ s → y ∈ s → x < y → (W x = W a ∧ W y = W b ∨ W x = W b ∧ W y = W a) → False := by
        intro x y hx hy hxy hcase
        have Seq : (s.map W).toFinset = insert (W x) (insert (W y) U) := by
          rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
          · rw [ex, ey]; exact hS
          · rw [ex, ey, hS, Finset.insert_comm]
        have Zeq : bin d (W a) (W b) = W (nb d x y) := by
          rw [W_nb]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
          · rw [ex, ey]
          · rw [ex, ey, bin_comm2 hd]
        have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
        let rest := delN y (delN x s)
        let ka := decide (W x ∈ U); let kb := decide (W y ∈ U)
        have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
          have h1 := delN_map (s64 x hx) s s64'
          have h2 := delN_map (s64 y hy) (delN x s) (fun t ht => s64 t (delN_sub _ _ t ht))
          rw [h1] at h2; exact h2
        have hlen : rest.length + 2 = s.length := by
          have h1 := delN_len s hx
          have h2 := delN_len (delN x s) (delN_mem_of_ne (Nat.ne_of_gt hxy) s hy)
          dsimp only [rest]; omega
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || mem1 (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, W_full])⟩, not_mem1 hf'⟩
        have kmap : (nb d x y :: kept ka x (kept kb y rest)).map W =
            W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
          simp only [List.map_cons, map_kept, ← rest_map]
        have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
          rw [erase_fin (swnd.erase _), erase_fin swnd, Seq]
          ext j; simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
                 fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
        have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (W_inj (s64 x hx) (s64 y hy) e)
        have kfin : ((nb d x y :: kept ka x (kept kb y rest)).map W).toFinset = insert (bin d (W a) (W b)) U := by
          rw [kmap, List.toFinset_cons, kept_fin, kept_fin, restS, Zeq]; congr 1; exact kept_insert_erase (W x) (W y) U
        have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
        have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
        have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
        have nd : ((nb d x y :: kept ka x (kept kb y rest)).map W).Nodup := by
          rw [kmap]
          refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (kept_nd kb _ _ rnd yr) ?_⟩
          · intro hz; apply hf'; apply List.mem_toFinset.mpr
            rcases mem_kept hz with e | hz
            · rw [e]; exact List.mem_map_of_mem hx
            rcases mem_kept hz with e | hz
            · rw [e]; exact List.mem_map_of_mem hy
            · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
          · intro hz
            rcases mem_kept hz with e | hz
            · exact hxy' e
            · exact xr hz
        obtain ⟨bs, hsuf, hbs⟩ := mem_suffix_pair s hasc hx hy hxy
        obtain ⟨st0, st0', hgb⟩ := goPairsF_mem hgp hsuf
        obtain ⟨sp0, sp1, hcp⟩ := goBsF_mem hgb y hbs
        unfold chkPairF at hcp; dsimp only at hcp
        have hd01 : d = 0 ∨ d = 1 := by omega
        rcases hd01 with rfl | rfl
        · cases ho0 : chkOpF cuts cLen PM pLen CM chLen D _ _ s rest x y 0 (k - 1) m _ _ _ sp0 with
          | none => rw [ho0] at hcp; cases hcp
          | some spm => exact chkOpF_dead hraw hAP hAC hcuts hPM hCM hD hlen c1 ho0 ka kb nd n (kfin ▸ tail)
        · cases ho0 : chkOpF cuts cLen PM pLen CM chLen D _ _ s rest x y 0 (k - 1) m _ _ _ sp0 with
          | none => rw [ho0] at hcp; cases hcp
          | some spm =>
            rw [ho0] at hcp
            exact chkOpF_dead hraw hAP hAC hcuts hPM hCM hD hlen c1 hcp ka kb nd n (kfin ▸ tail)
      rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
      · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
      · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
    · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
      have hgn : goNotsF AP AC cuts cLen PM pLen CM chLen D s k (m - 1)
          (Nat.ble (s.length + 1) (k + 1)) (Nat.ble s.length (k + 1)) s st1 = some st' := by
        rw [Nat.blt_eq.mpr hm] at h; simpa only [ite_true] using h
      have Zeq : neg (W a) = W (Nat.xor a full) := W_xor_full.symm
      have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := delN a s; let ka := decide (W a ∈ U)
      have rest_map : rest.map W = (s.map W).erase (W a) := delN_map (s64 a ha) s s64'
      have hlen : rest.length + 1 = s.length := delN_len s ha
      have kmap : (Nat.xor a full :: kept ka a rest).map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
        simp only [List.map_cons, map_kept, ← rest_map]
      have kfin : ((Nat.xor a full :: kept ka a rest).map W).toFinset = insert (neg (W a)) U := by
        rw [kmap, List.toFinset_cons, kept_fin, erase_fin swnd, hS, Zeq]; congr 1; rw [Finset.erase_insert_eq_erase]; exact kept_ins (W a) U
      have nd : ((Nat.xor a full :: kept ka a rest).map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
        intro hz; apply hf'; apply List.mem_toFinset.mpr
        rcases mem_kept hz with e | hz
        · rw [e]; exact List.mem_map_of_mem ha
        · exact List.mem_of_mem_erase hz
      obtain ⟨sn0, sn1, hstep⟩ := goNotsF_mem hgn a ha
      rw [not_mem1 hf'] at hstep; simp only [Bool.cond_false] at hstep
      have run' : LiveM (W T) n k (m - 1) ((Nat.xor a full :: kept ka a rest).map W).toFinset := kfin ▸ tail
      have hsize := run'.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at hsize
      have ble_false : ∀ {u v : Nat}, Nat.ble u v = false → ¬(u ≤ v) := fun hf hle => by
        rw [Nat.ble_eq.mpr hle] at hf; exact Bool.noConfusion hf
      generalize hnt : (if Nat.ble (s.length + 1) (k + 1) = true then _ else some (false, sn0)) = rn at hstep
      cases rn with
      | none => cases hstep
      | some pn =>
        rcases pn with ⟨fDead, sn1'⟩; dsimp only at hstep
        cases hka : ka
        · simp only [hka, kept, Bool.false_eq_true, ite_false] at hsize nd run'
          have hl : (Nat.xor a full :: rest).length = s.length := by simp only [List.length_cons]; dsimp only [rest] at hlen ⊢; omega
          cases hnf : Nat.ble s.length (k + 1)
          · have := ble_false hnf; omega
          · cases hfd : fDead
            · rw [hnf, hfd] at hstep; simp only [Bool.not_false, Bool.and_self, ite_true] at hstep
              cases ha1 : autoK1 (m - 1) (AP.filter (fun p => pairF (m - 1) p.1 p.2 rest))
                  (if Nat.ble (m - 1) 1 then AC.filter (fun c => rest.all (chain1 c.1 c.2.1 c.2.2.1 c.2.2.2)) else []) (Nat.xor a full)
              · rw [ha1] at hstep; simp only [Bool.false_eq_true, ite_false] at hstep
                cases ho2 : chkOneF cuts cLen PM pLen CM chLen D (Nat.xor a full :: rest) k (m - 1) sn1' with
                | none => rw [ho2] at hstep; cases hstep
                | some q2 => exact (chkOneF_ok hraw hcuts hPM hCM hD ho2).1 nd n run'
              · exact autoK1_ok hAP hAC ha1 n run'
            · cases hntb : Nat.ble (s.length + 1) (k + 1)
              · rw [hntb] at hnt; simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hnt
                rw [hfd] at hnt; exact Bool.noConfusion hnt.1
              · rw [hntb] at hnt; simp only [ite_true] at hnt
                exact (chkAutoOrOne_ok hraw hAP hAC hcuts hPM hCM hD hnt).2 hfd n run'
        · simp only [hka, kept, ite_true] at hsize nd run'
          have hl : (Nat.xor a full :: a :: rest).length = s.length + 1 := by simp only [List.length_cons]; dsimp only [rest] at hlen ⊢; omega
          cases hntb : Nat.ble (s.length + 1) (k + 1)
          · have := ble_false hntb; omega
          · rw [hntb] at hnt; simp only [ite_true] at hnt
            exact (chkAutoOrOne_ok hraw hAP hAC hcuts hPM hCM hD hnt).1 nd n run'
theorem loopBlkF_ok {R : List Nat} {Tp T : Nat}
    {AP : List PairV} {AC : List ChainV}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x) (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x) (hD : LevelM16 T D) :
    ∀ (es : List EntM) (st st' : HSt),
      loopBlkF AP AC cuts cLen PM pLen CM chLen D T es st = some st' → ∀ e ∈ es, DeadN T e
  | [], _, _, _, _, he => by cases he
  | e :: es, st, st', h, x, hx => by
    unfold loopBlkF at h
    cases hst : stOKF AP AC cuts cLen PM pLen CM chLen D T e st with
    | none => rw [hst] at h; cases h
    | some st1 =>
      rw [hst] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact state_deadF hT hraw hAP hAC hcuts hPM hCM hD hst
      · exact loopBlkF_ok hT hraw hAP hAC hcuts hPM hCM hD es st1 st' h x hx'
theorem loopF_ok {R : List Nat} {Tp T : Nat}
    {AP : List PairV} {AC : List ChainV}
    {cuts : List (List CutV)} {cLen : Nat} {PM : List (List PairV)} {pLen : Nat}
    {CM : List (List ChainV)} {chLen : Nat} {D : List (List EntM)}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hAP : ∀ p ∈ AP, PairP T p) (hAC : ∀ c ∈ AC, ChainP T c)
    (hcuts : ∀ b ∈ cuts, ∀ x ∈ b, CutP true R Tp x)
    (hPM : ∀ b ∈ PM, ∀ x ∈ b, PairP T x) (hCM : ∀ b ∈ CM, ∀ x ∈ b, ChainP T x) (hD : LevelM16 T D) :
    ∀ (X : List (List EntM)) (st : HSt),
      loopF AP AC cuts cLen PM pLen CM chLen D T X st = true → LevelM16 T X
  | [], _, _ => LevelM16_nil T
  | b :: bs, st, h => by
    unfold loopF at h
    cases hb : loopBlkF AP AC cuts cLen PM pLen CM chLen D T b st with
    | none => rw [hb] at h; exact Bool.noConfusion h
    | some st1 =>
      rw [hb] at h
      intro blk hblk e he
      rcases List.mem_cons.mp hblk with rfl | hblk'
      · exact loopBlkF_ok hT hraw hAP hAC hcuts hPM hCM hD blk st st1 hb e he
      · exact loopF_ok hT hraw hAP hAC hcuts hPM hCM hD bs st1 h blk hblk' e he

def cap_cuts16:List (List CutV):=toC16 cap_cuts
theorem cap_cuts16_ok:∀ b ∈ cap_cuts16, ∀ c ∈ b, CutP true stop_R stop_T c:=fun _ hb c hc => cap_cuts_ok c (toC16_mem hb hc)
def cap_AP_raw:List (Nat × Nat):=[(0,1),(12,8),(0,2),(19,51),(19,3),(40,56),(10,3),(10,8),(40,8),(26,58),(0,8),(19,18),(60,56),(62,58),(28,24),(12,5),(32,33),(10,2),(32,34),(23,55),(4,5),(19,17),(23,7),(11,3),(4,6),(13,9),(26,24),(42,58),(40,33),(10,58),(16,17),(11,9)]
theorem cap_AP_raw_ok:cap_AP_raw.all (pairRawOK cap_T) = true:=by decide +kernel
def cap_AP:List PairV:=[(0x1,0x3),(0x1000,0x1100),(0x1,0x5),(0x80000,0x8000000080000),(0x80000,0x80008),(0x10000000000,0x100010000000000),(0x400,0x408),(0x400,0x500),(0x10000000000,0x10000000100),(0x4000000,0x400000004000000),(0x1,0x101),(0x80000,0xc0000),(0x1000000000000000,0x1100000000000000),(0x4000000000000000,0x4400000000000000),(0x10000000,0x11000000),(0x1000,0x1020),(0x100000000,0x300000000),(0x400,0x404),(0x100000000,0x500000000),(0x800000,0x80000000800000),(0x10,0x30),(0x80000,0xa0000),(0x800000,0x800080),(0x800,0x808),(0x10,0x50),(0x2000,0x2200),(0x4000000,0x5000000),(0x40000000000,0x400040000000000),(0x10000000000,0x10200000000),(0x400,0x400000000000400),(0x10000,0x30000),(0x800,0xa00)]
theorem cap_AP_eq:cap_AP = cap_AP_raw.map mkPairV:=by decide +kernel
theorem cap_AP_ok:∀ x ∈ cap_AP, PairP cap_T x:=by
  intro x hx; rw [cap_AP_eq] at hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact mkPairV_ok (List.all_eq_true.mp cap_AP_raw_ok p hp)
def cap_AC_raw:List (Nat × Nat × Nat × Nat):=[(0,1,11,59),(0,1,19,51),(0,2,10,58),(0,1,10,58),(0,1,41,57),(32,33,41,57),(16,17,19,51),(0,1,23,55),(0,1,40,56),(0,2,42,58),(0,2,19,51),(32,33,40,56),(10,58,62,54),(0,1,19,3),(19,25,27,59),(0,8,40,56),(0,2,26,58),(12,7,23,55),(19,24,26,58),(0,2,23,55),(40,56,48,49),(12,6,23,55),(19,35,42,58),(0,2,19,3)]
theorem cap_AC_raw_ok:cap_AC_raw.all (chainRawOK cap_T) = true:=by decide +kernel
def cap_AC:List ChainV:=[(0x800000000000803,0x800000000000000,0x800000000000800,0x800000000000802),(0x8000000080003,0x8000000000000,0x8000000080000,0x8000000080002),(0x400000000000405,0x400000000000000,0x400000000000400,0x400000000000404),(0x400000000000403,0x400000000000000,0x400000000000400,0x400000000000402),(0x200020000000003,0x200000000000000,0x200020000000000,0x200020000000002),(0x200020300000000,0x200000000000000,0x200020000000000,0x200020200000000),(0x80000000b0000,0x8000000000000,0x8000000080000,0x80000000a0000),(0x80000000800003,0x80000000000000,0x80000000800000,0x80000000800002),(0x100010000000003,0x100000000000000,0x100010000000000,0x100010000000002),(0x400040000000005,0x400000000000000,0x400040000000000,0x400040000000004),(0x8000000080005,0x8000000000000,0x8000000080000,0x8000000080004),(0x100010300000000,0x100000000000000,0x100010000000000,0x100010200000000),(0x4440000000000400,0x40000000000000,0x4040000000000000,0x4440000000000000),(0x8000b,0x8,0x80008,0x8000a),(0x80000000a080000,0x800000000000000,0x800000008000000,0x80000000a000000),(0x100010000000101,0x100000000000000,0x100010000000000,0x100010000000100),(0x400000004000005,0x400000000000000,0x400000004000000,0x400000004000004),(0x80000000801080,0x80000000000000,0x80000000800000,0x80000000800080),(0x400000005080000,0x400000000000000,0x400000004000000,0x400000005000000),(0x80000000800005,0x80000000000000,0x80000000800000,0x80000000800004),(0x103010000000000,0x2000000000000,0x3000000000000,0x103000000000000),(0x80000000801040,0x80000000000000,0x80000000800000,0x80000000800040),(0x400040800080000,0x400000000000000,0x400040000000000,0x400040800000000),(0x8000d,0x8,0x80008,0x8000c)]
theorem cap_AC_eq:cap_AC = cap_AC_raw.map mkChainV:=by decide +kernel
theorem cap_AC_ok:∀ x ∈ cap_AC, ChainP cap_T x:=by
  intro x hx; rw [cap_AC_eq] at hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact mkChainV_ok (List.all_eq_true.mp cap_AC_raw_ok c hc)
set_option maxRecDepth 16384 in
def cap_PM_raw:List (Nat × Nat):=[(44,1),(10,18),(12,21),(16,1),(13,21),(10,24),(19,49),(0,49),(42,56),(16,2),(16,18),(14,2),(40,49),(32,51),(60,53),(0,18),(48,50),(26,18),(48,56),(13,5),(41,33),(40,9),(60,37),(48,49),(29,21),(23,21),(36,34),(62,55),(42,34),(42,35),(36,6),(28,21),(0,37),(42,51),(4,37),(48,51),(16,49),(14,18),(32,37),(48,18),(48,34),(32,49),(36,38),(12,7),(29,25),(61,5),(4,54),(0,50),(16,54),(45,1),(41,57),(16,53),(60,5),(0,38),(60,17),(16,24),(26,25),(61,53),(41,9),(63,55),(30,22),(62,54),(14,6),(27,59),(45,37),(61,55),(41,56),(19,35),(60,55),(40,35),(43,35),(14,7),(43,58),(16,8),(41,49),(62,59),(28,25),(0,3),(10,35),(32,2),(20,6),(44,37),(20,22),(27,58),(36,37),(20,53),(14,22),(42,50),(15,7),(20,54),(16,50),(36,54),(32,50),(13,1),(32,38),(10,9),(63,59),(13,7),(27,25),(12,6),(19,22),(10,34),(23,22),(11,25),(19,25),(40,34),(28,22),(43,59),(43,51),(27,51),(19,24),(10,25),(19,34),(11,24),(20,21),(26,56),(61,57),(19,50),(11,35),(46,38)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_PM_raw_ok:cap_PM_raw.all (pairRawOK cap_T) = true:=by decide +kernel
set_option maxRecDepth 16384 in
def cap_PM:List (List PairV):=[[(0x100000000000,0x100000000002),(0x400,0x40400),(0x1000,0x201000),(0x10000,0x10002),(0x2000,0x202000),(0x400,0x1000400),(0x80000,0x2000000080000),(0x1,0x2000000000001),(0x40000000000,0x100040000000000),(0x10000,0x10004),(0x10000,0x50000),(0x4000,0x4004),(0x10000000000,0x2010000000000),(0x100000000,0x8000100000000),(0x1000000000000000,0x1020000000000000),(0x1,0x40001)],[(0x1000000000000,0x5000000000000),(0x4000000,0x4040000),(0x1000000000000,0x101000000000000),(0x2000,0x2020),(0x20000000000,0x20200000000),(0x10000000000,0x10000000200),(0x1000000000000000,0x1000002000000000),(0x1000000000000,0x3000000000000),(0x20000000,0x20200000),(0x800000,0xa00000),(0x1000000000,0x1400000000),(0x4000000000000000,0x4080000000000000),(0x40000000000,0x40400000000),(0x40000000000,0x40800000000),(0x1000000000,0x1000000040),(0x10000000,0x10200000)],[(0x1,0x2000000001),(0x40000000000,0x8040000000000),(0x10,0x2000000010),(0x1000000000000,0x9000000000000),(0x10000,0x2000000010000),(0x4000,0x44000),(0x100000000,0x2100000000),(0x1000000000000,0x1000000040000),(0x1000000000000,0x1000400000000),(0x100000000,0x2000100000000),(0x1000000000,0x5000000000),(0x1000,0x1080),(0x20000000,0x22000000),(0x2000000000000000,0x2000000000000020),(0x10,0x40000000000010),(0x1,0x4000000000001)],[(0x10000,0x40000000010000),(0x200000000000,0x200000000002),(0x20000000000,0x200020000000000),(0x10000,0x20000000010000),(0x1000000000000000,0x1000000000000020),(0x1,0x4000000001),(0x1000000000000000,0x1000000000020000),(0x10000,0x1010000),(0x4000000,0x6000000),(0x2000000000000000,0x2020000000000000),(0x20000000000,0x20000000200),(0x8000000000000000,0x8080000000000000),(0x40000000,0x40400000),(0x4000000000000000,0x4040000000000000),(0x4000,0x4040),(0x8000000,0x800000008000000)],[(0x200000000000,0x202000000000),(0x2000000000000000,0x2080000000000000),(0x20000000000,0x100020000000000),(0x80000,0x800080000),(0x1000000000000000,0x1080000000000000),(0x10000000000,0x10800000000),(0x80000000000,0x80800000000),(0x4000,0x4080),(0x80000000000,0x400080000000000),(0x10000,0x10100),(0x20000000000,0x2020000000000),(0x4000000000000000,0x4800000000000000),(0x10000000,0x12000000),(0x1,0x9),(0x400,0x800000400),(0x100000000,0x100000004)],[(0x100000,0x100040),(0x100000000000,0x102000000000),(0x100000,0x500000),(0x8000000,0x400000008000000),(0x1000000000,0x3000000000),(0x100000,0x20000000100000),(0x4000,0x404000),(0x40000000000,0x4040000000000),(0x8000,0x8080),(0x100000,0x40000000100000),(0x10000,0x4000000010000),(0x1000000000,0x40001000000000),(0x100000000,0x4000100000000),(0x2000,0x2002),(0x100000000,0x4100000000),(0x400,0x600)],[(0x8000000000000000,0x8800000000000000),(0x2000,0x2080),(0x8000000,0xa000000),(0x1000,0x1040),(0x80000,0x480000),(0x400,0x400000400),(0x800000,0xc00000),(0x800,0x2000800),(0x80000,0x2080000),(0x10000000000,0x10400000000),(0x10000000,0x10400000),(0x80000000000,0x800080000000000),(0x80000000000,0x8080000000000),(0x8000000,0x8000008000000),(0x80000,0x1080000),(0x400,0x2000400)],[(0x80000,0x400080000),(0x800,0x1000800),(0x100000,0x300000),(0x4000000,0x100000004000000),(0x2000000000000000,0x2200000000000000),(0x80000,0x4000000080000),(0x800,0x800000800),(0x400000000000,0x404000000000)]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_PM_eq:cap_PM = toC16 (cap_PM_raw.map mkPairV):=by decide +kernel
theorem cap_PM_ok:∀ b ∈ cap_PM, ∀ x ∈ b, PairP cap_T x:=by
  intro b hb x hx; rw [cap_PM_eq] at hb; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (toC16_mem hb hx); exact mkPairV_ok (List.all_eq_true.mp cap_PM_raw_ok p hp)
set_option maxRecDepth 16384 in
def cap_CM_raw:List (Nat × Nat × Nat × Nat):=[(48,18,19,3),(48,50,19,3),(40,56,60,37),(0,34,42,58),(0,18,19,2),(40,56,48,50),(40,49,16,18),(40,49,48,50),(0,24,26,58),(40,56,16,18),(10,18,19,3),(12,21,23,7),(19,51,43,59),(40,56,42,58),(19,51,42,58),(0,18,19,51),(0,6,23,55),(10,18,19,51),(12,21,23,55),(48,34,42,58),(10,25,27,59),(48,50,32,33),(19,51,63,39),(28,22,23,7),(26,58,62,38),(19,51,62,39),(0,1,27,59),(0,18,19,3),(0,1,13,7),(19,51,27,59),(0,1,11,35),(0,1,13,37),(0,2,10,3),(48,18,19,51),(0,2,32,33),(48,17,19,51),(48,17,19,3),(10,24,26,58),(40,56,60,53),(0,1,42,58),(40,56,60,21),(0,1,26,58),(40,56,60,49),(10,56,60,53),(19,35,43,59),(0,1,12,7),(0,1,19,24),(12,22,23,55),(0,8,12,22),(0,2,10,18),(28,22,23,55),(19,51,48,50),(19,49,48,50),(40,24,26,58),(40,56,60,54),(0,2,16,18),(40,56,26,58),(19,49,16,18),(0,2,32,34),(10,25,26,58),(12,21,20,22),(19,51,26,58),(10,35,42,58),(40,56,27,58),(40,25,27,58),(19,49,48,18),(0,33,32,2),(19,49,32,34),(0,3,10,58),(0,1,16,18),(0,1,32,34),(0,1,10,24),(10,58,62,55),(40,56,32,33),(12,21,23,22),(0,8,12,21),(0,1,16,17),(0,1,13,21),(41,56,43,58),(11,24,26,58),(0,8,12,6),(41,56,26,58),(26,58,62,55),(0,1,16,2),(0,1,16,8),(0,1,10,35),(0,1,43,59),(48,24,26,58),(0,1,19,35),(10,9,11,59),(10,58,43,59),(0,3,11,59),(40,56,52,53),(10,58,27,59),(0,1,32,33),(10,34,42,58),(0,1,19,25),(0,2,16,17),(0,2,11,59),(10,35,43,59),(19,51,43,58),(19,35,43,58)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_CM_raw_ok:cap_CM_raw.all (chainRawOK cap_T) = true:=by decide +kernel
set_option maxRecDepth 16384 in
def cap_CM:List (List ChainV):=[[(0x10000000c0008,0x8,0x80008,0xc0008),(0x5000000080008,0x8,0x80008,0x4000000080008),(0x1100012000000000,0x2000000000,0x1000002000000000,0x1100002000000000),(0x400040400000001,0x400000000000000,0x400040000000000,0x400040400000000),(0xc0005,0x4,0x80004,0xc0004),(0x105010000000000,0x4000000000000,0x5000000000000,0x105000000000000),(0x2010000050000,0x40000,0x50000,0x2000000050000),(0x7010000000000,0x4000000000000,0x5000000000000,0x7000000000000),(0x400000005000001,0x400000000000000,0x400000004000000,0x400000005000000),(0x100010000050000,0x40000,0x50000,0x100000000050000),(0xc0408,0x8,0x80008,0xc0008),(0xa01080,0x80,0x800080,0xa00080),(0x808080000080000,0x800000000000000,0x800080000000000,0x808080000000000),(0x500050000000000,0x400000000000000,0x400040000000000,0x500040000000000),(0x408040000080000,0x400000000000000,0x400040000000000,0x408040000000000),(0x80000000c0001,0x8000000000000,0x8000000080000,0x80000000c0000)],[(0x80000000800041,0x80000000000000,0x80000000800000,0x80000000800040),(0x80000000c0400,0x8000000000000,0x8000000080000,0x80000000c0000),(0x80000000a01000,0x80000000000000,0x80000000800000,0x80000000a00000),(0x401040400000000,0x400000000000000,0x400040000000000,0x400040400000000),(0x80000000a000400,0x800000000000000,0x800000008000000,0x80000000a000000),(0x5000300000000,0x200000000,0x300000000,0x4000300000000),(0x8008008000080000,0x8000000000,0x8000008000000000,0x8008008000000000),(0x10c00080,0x80,0x800080,0xc00080),(0x4400004004000000,0x4000000000,0x4000004000000000,0x4400004000000000),(0x4008008000080000,0x8000000000,0x4000008000000000,0x4008008000000000),(0x800000008000003,0x800000000000000,0x800000008000000,0x800000008000002),(0xc0009,0x8,0x80008,0xc0008),(0x2083,0x80,0x2080,0x2082),(0x808000008080000,0x800000000000000,0x800000008000000,0x808000008000000),(0x800000803,0x800000000,0x800000800,0x800000802),(0x2000002003,0x2000000000,0x2000002000,0x2000002002)],[(0x40d,0x8,0x408,0x40c),(0x90000000c0000,0x8000000000000,0x8000000080000,0x80000000c0000),(0x300000005,0x200000000,0x300000000,0x300000004),(0x90000000a0000,0x8000000000000,0x8000000080000,0x80000000a0000),(0x10000000a0008,0x8,0x80008,0xa0008),(0x400000005000400,0x400000000000000,0x400000004000000,0x400000005000000),(0x1120010000000000,0x20000000000000,0x1020000000000000,0x1120000000000000),(0x400040000000003,0x400000000000000,0x400040000000000,0x400040000000002),(0x1100010000200000,0x200000,0x1000000000200000,0x1100000000200000),(0x400000004000003,0x400000000000000,0x400000004000000,0x400000004000002),(0x1102010000000000,0x2000000000000,0x1002000000000000,0x1102000000000000),(0x1120000000000400,0x20000000000000,0x1020000000000000,0x1120000000000000),(0x800080800080000,0x800000000000000,0x800080000000000,0x800080800000000),(0x1083,0x80,0x1080,0x1082),(0x1080003,0x1000000,0x1080000,0x1080002),(0x80000000c01000,0x80000000000000,0x80000000800000,0x80000000c00000)],[(0x401101,0x400000,0x401000,0x401100),(0x40405,0x40000,0x40400,0x40404),(0x80000010c00000,0x80000000000000,0x80000000800000,0x80000000c00000),(0xd000000080000,0x4000000000000,0x5000000000000,0xd000000000000),(0x7000000080000,0x4000000000000,0x5000000000000,0x7000000000000),(0x400010005000000,0x400000000000000,0x400000004000000,0x400000005000000),(0x1140010000000000,0x40000000000000,0x1040000000000000,0x1140000000000000),(0x50005,0x40000,0x50000,0x50004),(0x500010004000000,0x400000000000000,0x400000004000000,0x500000004000000),(0x20000000d0000,0x40000,0x50000,0x2000000050000),(0x500000005,0x400000000,0x500000000,0x500000004),(0x400000006000400,0x400000000000000,0x400000004000000,0x400000006000000),(0x701000,0x400000,0x500000,0x700000),(0x408000004080000,0x400000000000000,0x400000004000000,0x408000004000000),(0x400040800000400,0x400000000000000,0x400040000000000,0x400040800000000),(0x500010008000000,0x400000000000000,0x400000008000000,0x500000008000000)],[(0x40001000a000000,0x400000000000000,0x400000008000000,0x40000000a000000),(0x30000000c0000,0x40000,0x1000000040000,0x3000000040000),(0x300000005,0x4,0x100000004,0x300000004),(0x2000500080000,0x400000000,0x500000000,0x2000500000000),(0x400000000000409,0x400000000000000,0x400000000000400,0x400000000000408),(0x50003,0x40000,0x50000,0x50002),(0x500000003,0x400000000,0x500000000,0x500000002),(0x1000403,0x1000000,0x1000400,0x1000402),(0x4480000000000400,0x80000000000000,0x4080000000000000,0x4480000000000000),(0x100010300000000,0x200000000,0x300000000,0x100000300000000),(0xe01000,0x400000,0xc00000,0xe00000),(0x201101,0x200000,0x201000,0x201100),(0x30003,0x20000,0x30000,0x30002),(0x202003,0x200000,0x202000,0x202002),(0x5000a0000000000,0x400000000000000,0x400080000000000,0x500080000000000),(0x400000005000800,0x400000000000000,0x400000004000000,0x400000005000000)],[(0x1141,0x40,0x1040,0x1140),(0x500020004000000,0x400000000000000,0x400000004000000,0x500000004000000),(0x4480000004000000,0x80000000000000,0x4080000000000000,0x4480000000000000),(0x10007,0x4,0x10004,0x10006),(0x10103,0x100,0x10100,0x10102),(0x800000403,0x800000000,0x800000400,0x800000402),(0x800080000000003,0x800000000000000,0x800080000000000,0x800080000000002),(0x401000005000000,0x400000000000000,0x400000004000000,0x400000005000000),(0x800080003,0x800000000,0x800080000,0x800080002),(0x800000000000e00,0x800000000000000,0x800000000000800,0x800000000000a00),(0xc00080000000400,0x800000000000000,0x800080000000000,0xc00080000000000),(0x800000000000809,0x800000000000000,0x800000000000800,0x800000000000808),(0x130010000000000,0x20000000000000,0x30000000000000,0x130000000000000),(0xc00000008000400,0x800000000000000,0x800000008000000,0xc00000008000000),(0x300000003,0x200000000,0x300000000,0x300000002),(0x400040400000400,0x400000000000000,0x400040000000000,0x400040400000000)],[(0x2080003,0x2000000,0x2080000,0x2080002),(0x30005,0x20000,0x30000,0x30004),(0x800000000000805,0x800000000000000,0x800000000000800,0x800000000000804),(0x800080800000400,0x800000000000000,0x800080000000000,0x800080800000000),(0x408080000080000,0x400000000000000,0x400080000000000,0x408080000000000),(0x400080800080000,0x400000000000000,0x400080000000000,0x400080800000000)]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_CM_eq:cap_CM = toC16 (cap_CM_raw.map mkChainV):=by decide +kernel
theorem cap_CM_ok:∀ b ∈ cap_CM, ∀ x ∈ b, ChainP cap_T x:=by
  intro b hb x hx; rw [cap_CM_eq] at hb; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (toC16_mem hb hx); exact mkChainV_ok (List.all_eq_true.mp cap_CM_raw_ok c hc)
theorem capStepF {D X:List (List EntM)} (hD:LevelM16 cap_T D) (hs:List Nat) (h:loopF cap_AP cap_AC cap_cuts16 136 cap_PM 120 cap_CM 102 D cap_T X hs = true):LevelM16 cap_T X:=loopF_ok cap_T64 cap_raw cap_AP_ok cap_AC_ok cap_cuts16_ok cap_PM_ok cap_CM_ok hD X hs h
def cap_P:List (List Nat):=[[8,46,12,13,2,11,19,24,7,48,16,10,156,6,155,14],[63,20,167,47,44,1,153,160,163,4,22,5,27,152,52,186],[3,0,191,164,33,78,159,56,61,195,235,32,137,141,41,165],[154,146,199,42,139,40,150,142,161,49,178,140,55,269,198,92],[77,62,51,268,64,309,172,193,202,231,274,80,197,72,138,145],[57,179,270,293,261,180,312,170,177,71,68,203,206,82,23,45],[143,106,207,200,233,238,196,112,93,234,359,168,174,194,282,284],[237,358,308,325,240,363,370,372,369,365,360,273,294,311,29,364],[361,366,367,374,376,373,314,69,362,379,224,232,256,259,368,176],[192,130,503,300,467,457,219,441,241,81,79,132,371,377,378,380],[394,471,400,420,423,463,290,495,466,449,410,450,454,427,429,433],[434,437,458,438,220,74,26,105,144,70,383,476,477,421,460,384],[459,424,385,435,439,446,474,475,504,485,389,213,396,452,453,401],[407,412,411,413,216,318,426,428,432,447,440,218,448,406,408,496],[461,472,491,507,115,157,375,263,83,271,469,393,462,418,479,436],[473,381,382,285,124,489,494,492,208,209,478,480,388,481,451,214],[397,501,398,402,403,405,409,126,502,392,317]]
def cx5:=decD16 cap_WS 512 5 [[0x2408030401d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl5:LevelM16 cap_T cx5:=capStepF (LevelM16_nil cap_T) (decHints cap_P 0 []) (by decide +kernel)
def cx6:=decD16 cap_WS 512 6 [[0x4810060203829,0x301006080382d,0x7034080301031,0x4834080f0101d,0x303408100101d,0x483408110101d,0xa04c081201005,0xb858081501005,0xd014081901061,0xd06c080301061,0x3014081901071,0xd014081901071,0xd014080f0e809,0x301408190e809,0xd0103c030e809,0xd07c08030e809],[0xd05808030e809,0x308008030e809,0xd08408030e809,0xd0142c040c809,0x1846220c809,0xd094480401809,0x684a0401809]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl6:LevelM16 cap_T cx6:=capStepF cl5 (decHints cap_P 31 [0xd880df5b63fcc63f,0xdcd912d00f9d31f1,0xfd7f12d02d52f2dc,0x390df06d52f41f52,0x996b51f]) (by decide +kernel)
def cx7_0:=decD16 cap_WS 512 7 [[0x613834080301099,0x30341e02038a1,0x60200c040705829,0x614810060203829,0x6068100602158a9,0x30340803010b1,0x30100602168ad,0x3010062e010ad,0x30bc0803010ad,0x6180340803010ad,0x32188340803010ad,0x30340803010cd,0x1a8100602008d1,0x30106c02008d1,0x30100638010dd,0x30340803010dd],[0x60681006021d0e5,0x30f00803010ed,0x120340803010f5,0x14098100602008f9,0x1f8100602008e9,0x30108002008e9,0x30100602208e9,0x30100602210e9,0x30100602218e9,0x3010062e010e9,0x69100803010e9,0x228340803010e9,0x6068101e020382d,0x90681006020382d,0x60681022020382d,0x320303408030382d],[0x60200c040103919,0x606810060203919,0x60281006022411d,0x61101006022491d,0x60281006022491d,0x1a028101e020c11d,0x1a0207806020c11d,0x60d81006020c11d,0x1a0b01006020c11d,0x1a1081006020c11d,0x61101006022511d,0x1a0281006022511d,0x6028101e020e11d,0x1a028101e020e11d,0x4b0281006020e11d,0x4c0281006020e11d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl7_0:LevelM16 cap_T cx7_0:=capStepF cl6 (decHints cap_P 205 [0xdf06b0e0490df6b,0xdf63fccf2f55b068,0x6bbd790dfbd51590,0x2c6b2bbbb2c15f6b,0xaafbd2c1b3b5b25d,0x36b6b15f23b5baaf,0xcbd2c5bcd5be90df,0xbcbbc101df6b6b1b,0x9bcbbc3bfbdd06f9,0x5dbc21b5b2a0df5b,0xbd2c1b3b6b139b6b,0x10db101df6b6b1bc,0x8cdb01025f1201df,0xdbed44f3db1934d3,0xb3b06a0df0bb1d1d,0x300bb1b02a0df0b,0xb401df00bbbb1b3b,0xb1b3b00db0100bbb,0xd4f334d193db193d,0xf780df06fa3f54f9,0xb457bcb512a0dfa3,0xf2d952f64fb3fdbd,0x2d9a0df174f03fc3,0x152f03f84f474fcc,0x3fdb52fc1f94f41f,0xfd3fcd94d35f52f0,0xcd52fcdcd4d52]) (by decide +kernel)
def cx7_1:=decD16 cap_WS 512 7 [[0x1a0281006022691d,0x1a0281006022711d,0x1a0281006022791d,0x6028101e1d0111d,0x602078061d0111d,0x60f810061d0111d,0x610810061d0111d,0x60281006500111d,0x60281006510111d,0x60281006520111d,0x1a02858080f0111d,0x308c440f0111d,0x314c440f0111d,0x60295008030111d,0x315408030111d,0x315808030111d],[0x62b88808030111d,0x1211008030111d,0x2289008030111d,0x61289008030111d,0x1a0289008030111d,0x1a0309008030111d,0xd09008030111d,0x316008030111d,0x296408030111d,0x309408030111d,0x320285808030111d,0x5a0285808030111d,0x1a2985808030111d,0x316c08030111d,0x317008030111d,0x1a0289c08030111d],[0x62e89c08030111d,0x61809c08030111d,0xd09c08030111d,0x1a0297808030111d,0x317808030111d,0x1a0317808030111d,0xd17808030111d,0x1a0297c08030111d,0x318008030111d,0x62e81408030111d,0x3081408030111d,0x620301408030111d,0x630301408030111d,0x640d01408030111d,0x650d01408030111d,0x630d01408030111d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl7_1:LevelM16 cap_T cx7_1:=capStepF cl6 (decHints cap_P 181 [0xf03f52f03f52f03f,0x3f091f2db3f16f52,0xfa4fbaf9a0df42dc,0x6f4ba0df6d94f1d7,0xdf601df6db0fb0f2,0x1e6b90036f6b9601,0xe090cafda0df099,0x121db6b144191f06,0xdb9311317bbd6b21,0x2fdaf03fe4f930e1,0xfe4f1c1f1daf13f5,0xdd16110101411946,0x946fdaf11801df91,0x601dfb0f03fb0fbc,0xe16b2c0e131f31f,0xa0dfbcb0f03f6b2c,0xdf6bcaf45fbc2df,0xffa0dfbc1c1f1349,0x12d6db0fb0f03f50,0xc1f1d1f13f6b6d0e,0xfb0f03f50f6db0f1,0x99422db0f6b141b0,0x1f13f52f03f296d6,0x152f03f51d]) (by decide +kernel)
def cx7_2:=decD16 cap_WS 512 7 [[0x660d01408030111d,0x319c08030111d,0x317408030111d,0x309008680111d,0x309c08680111d,0x309c0803011a5,0x120340803011a9,0x170b0100602009ad,0x3034440f011ad,0x320301408031c1ad,0x6068880803011b1,0x606810060203831,0x481006020081d,0x301022020081d,0x60681006023681d,0x60681006022481d],[0x301006023701d,0x60681006022501d,0x60681006023781d,0x301006700101d,0x61101006080101d,0x301006080101d,0x3034460f0101d,0x314c1a0f0101d,0x90688808030101d,0x60695c08030101d,0x90283408030101d,0x90303408030101d,0x483408030101d,0x320703408030101d,0x60688808110101d,0x303408110101d],[0x30340803011c5,0x30100638011c9,0x30340803011c9,0x3a9d00803011cd,0x3a9d0080f01005,0x3b9d8080301005,0xa1e0080301005,0xb9e0080301005,0x750284c087901005,0xa014081201005,0xb814081501005,0x7703014087a01005,0x3b814087a01005,0x1a02810061d01061,0x1a0301408030e809,0xd01408030e809]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl7_2:LevelM16 cap_T cx7_2:=capStepF cl6 (decHints cap_P 260 [0x5bfdd1f0e152f03f,0xf116b50fd1f11d1f,0x116b2c13f116b013,0xdb1933aaf5baaf2c,0x901df9d31fede3f3,0xb96b9006b900f00f,0xca70df00f91f90e6,0xd06f9bcb3f3f06fc,0xa0dfcc9bcba3bfbd,0x7b24961fdb51b02,0x6f5961f5db6b327b,0x1b3b003007b52cd0,0x7b1007b5f2f7b51,0xb00996b96b006b01,0xd0e7b091d6b01d06,0x6f54f06fdd63f7b9,0x580dff3fd1f7b5b0,0xdfcc7b7b06f5bcd,0x12bd25b002a0df78,0x3b6b136bdb236b6b,0xdfa1f36b6b14db1b,0x3c7b0df6b0df95b0,0xdf51f3c99ed25f8b,0x9eded1151f51f7b0,0xa01df8b98b95b0df,0xfed9eded9cb9edbb,0xdf8b0dfedcbb01d,0xb9b0df80f8b4c99b,0xb0df4c9cb3c944fb,0x80f51f901dfcb3cb,0x3c13c1e3fcb9b0df,0xfa4f2d1f2d52f2d,0xfb3f6b0facc1f6d2,0x84fc3f94]) (by decide +kernel)
def cx7_3:=decD16 cap_WS 512 7 [[0xd014360401809,0x3a9d01a0401809,0x3a8141a043c809]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl7_3:LevelM16 cap_T cx7_3:=capStepF cl6 (decHints cap_P 24 [0x6b0f5b71fc1f674f,0x97b0df7b0df6b0df,0xeaf5b25f4dcb0df1,0xdeb0df25f0edb0df,0x11df14]) (by decide +kernel)
def cx7:List (List EntM):=((cx7_0 ++ cx7_1) ++ (cx7_2 ++ cx7_3))
theorem cl7:LevelM16 cap_T cx7:=(LevelM16_append (LevelM16_append cl7_0 cl7_1) (LevelM16_append cl7_2 cl7_3))
def cx8_0:=decD16 cap_WS 512 8 [[0x606888080301126,0x602834080301126,0x301408031c126,0x6298141a0f011ee,0x60688808030112a,0x309008031700a,0x309c08031700a,0x315408031c00a,0x316c08031c00a,0x303446220780a,0x314c1a220780a,0x3034aa040180a,0x3034ac040180a,0x60695c44040180a,0x1203488040180a,0x309c5e040180a],[0x228901a040180a,0x316c1a040180a,0x31701a040180a,0x61809c1a040180a,0x31801a040180a,0x32030144604018e2,0x613810060200899,0x602810060200899,0x63e8100602009f1,0x6028100602009f1,0x63e8100602009f9,0x30100602039fd,0x60200c04011d201,0x60200c04011a205,0x60200c04011d0a1,0x60200c0401038a1],[0xc0d110100602038a1,0x6068100602038a1,0x60200c040115a09,0x60200c04011a20d,0x611010060203829,0x3010060203829,0x60200c04011d211,0x30100602008b1,0x85030100602008b1,0x8503010060200a19,0x60200c0487008ad,0x6022200602008ad,0x6068100602008ad,0x6180100602008ad,0x32188100602008ad,0x6138340803010ad]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl8_0:LevelM16 cap_T cx8_0:=capStepF cl7 (decHints cap_P 727 [0x1fdb0bffaf961fdb,0x993b70fdbdd56f96,0xaf99b1b7c9be7f3b,0x5f76f66f961f5dbc,0x2cf7f9b1bdb3b005,0x6be3f9b1b5d3b5b2,0x1bdb3b6b21355f9b,0xbbc1329b6b7e1df2,0x6b96bc3f21b5d3b6,0xdf91bf908f6b990e,0xb091d6b6001d01a1,0x3db6b6b12bf918f6,0x6b6b1286f18e1df2,0xf7b28f16e1df23bd,0xb1936a1df0d1df3b,0x2c48f396f138f33d,0x1aaf11bd23b5baaf,0x4ddb19364fe1f58f,0x194f378f368f10e3,0x88f13bc2bd6b6b2c,0xbc2bd6b6b2c1a4f2,0xdf6b6bd3f24bf13,0x6b6b63f74f98f349,0x1f7ba3f2a8f132bd,0xa6fa70dfe1f300ff,0xc4c63fc0f8b8b28b,0xb28b2bb04f80faa2,0x4f80faa4c9c0f8b8,0x4c9cb0e929bc2bb0,0x9bc2cbf0f80faabc,0x80faabc4c9cb0e92,0x19b2c9b2bc2cbf0f,0x2c411df311dfddbc,0x23f04004045bf04a,0x331e02247b40022,0x46f2001b1e03b0e,0xbb036f31e0e4f0e,0xa9ba559b41b3b030,0xfbcb3f39b499b16f,0xcdd65f9b2ccb511d,0xe0706bf2001b3ba2,0x1df0ecbb2611df30,0x411fbbb2f0bbbb71,0x2611df434041450e,0xccb0cb811df380df,0xb06b9c0fcbcba00e,0x5b4911df5b0e0107,0x7bf2f00380dfdb7b,0x7844f28b25bbd7b0,0xfbb2611df2c38aa,0xdbbb2fabbbb5d5bc,0xfbc34aa19b55ed45,0xbcb5de7f233f611d,0xf5dcbcba5d11fcb5,0x54f227b55007bb8,0x7b404c8f04327b2e,0x2347b4002f3f0400,0x7bf16e05b31e0d1f,0xb11df5b0e0bb0070,0xf0743f00ed33fbb,0x22a3f6e2bb4e28c3,0x1b1e33b0ea3377aa,0xb327d91b8c231b5d,0xafb82ffb1b79b8c1,0xdbce11df8bffbafb,0xb527d91b8c9231b5,0xafb82ffb1b19b8c1,0xc28e11df8bffbafb,0xa5b3b7e3f9b125d2,0xc1b3b5b743fed85b,0x64f5b127e1f8b282,0xa15f743f87875b3b,0x22f11dfed83b5b5b,0x21df6b210e2c0f2c,0x6ba3b6b79b3b3220,0x22bb2c3815f1b6ba,0x78bb5d2274fc0fbb,0x8835dbb1eab2fabb,0xf35f30e88bbb32c3,0xbfb815f8b6a0df23,0xbd2c0e8e1fbbfb33,0xd74f26b26b6b2c12,0x32121df12b]) (by decide +kernel)
def cx8_1:=decD16 cap_WS 512 8 [[0x6406138340803010ad,0x6028340803010ad,0x6406028340803010ad,0x30340803010ad,0x32030340803010ad,0x60200c0487008d1,0xc7d448100602008d1,0xc05448100602008d1,0x6448100602008d1,0x6450100602008d1,0x6458100602008d1,0x30100602008dd,0x602810060200a31,0x611010060200a35,0xc0506888080301235,0x606888080301235],[0x602834080301235,0x6406028100601470ed,0x6028100602398ed,0x63a0100602398ed,0x602810067b008ed,0xc040f00c0418008ed,0x602810064a008ed,0xc24020780602008ed,0xea05020780602008ed,0xc05478100602008ed,0xc05480100602008ed,0xc05110100602008ed,0x6110100602008ed,0xc05098100602008ed,0xea05098100602008ed,0xc053e8100602008ed],[0x63e8100602008ed,0x12206028100602008ed,0x60283408033d8ed,0xc050681006020c0ed,0x602810062e010ed,0xc05068880803010ed,0x6068880803010ed,0x602a480803010ed,0x5069100803010ed,0xc05120340803010ed,0x6120340803010ed,0x5228340803010ed,0xea06028340803010ed,0x75028340803010ed,0x63a0340803010ed,0x6028340879010ed]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl8_1:LevelM16 cap_T cx8_1:=capStepF cl7 (decHints cap_P 526 [0x122bd2c62fbdcd2c,0x127b5b26b26b6b2c,0x2f31fcd2c32121df,0x2bd5b26b22c5b126,0x130e15b16b232d4f,0x5b319bf6b5b9bf6b,0xb35fbd2c115f35b3,0xb150fb6f15f11fd5,0xb29bbc1115f15b16,0x5ba10f3b9b59b54c,0xc51b3b5b43fed7d8,0xa9d5321df1211fab,0xed11fbc321df421d,0x30f9143f15154112,0x2bc18421df8c1a1a,0x2cddbc5419b2c2cb,0xcbbc381b19baa3ba,0x1fcbbc549cb5d922,0x5dcb1eacba5d19b1,0x5d1e22c22bc43883,0x4a4f2424c3f20e42,0x1e33b0ea3319baa2,0xcb4c9cb8b8b28b1b,0xb0e2bb04f80faabb,0xb3ba381f2dd219b9,0x29d7b7b81f81f1bc,0xb150f0e181f1dd11,0x150f181f11dd1217,0xdf9d9c0dfa1f117b,0xca1f25f8b08b0a30,0xb0eaf5b0e08b0e0e,0xeca1fabfed8b33f8,0x914b4e15b0e08b00,0xb08b02d1d7d0f33f,0x3f5b80f008b04c08,0x3f1d15be7f1c1d13,0x9d00e7f33f4b33f3,0xec94e114f1011dec,0xd3dbbf02f78b068c,0xbc4e19dbc02f8b7e,0xe114f0e102f9d911,0x2ddb114ddb1914b0,0x9ddbdb00601104b0,0x14ddb194e114f10,0xf006d0f01014f4b,0x114f1c6d0f18cdbd,0xdbdb1db4d661661,0xc6114ddb191e1011,0x166db4d0e6160e11,0x721df64d4d015b1c,0xb125f821dfd8f1c1,0x114ddb19611c75f5,0x1eaf921df201df10,0x14ddb0011075f5b,0x11df4ba21df01baf,0xdb101c10d8f1c110,0x1c14d]) (by decide +kernel)
def cx8_2:=decD16 cap_WS 512 8 [[0x32030141a04018ed,0x602810060200a4d,0x602810060200a51,0x120100602008f5,0x5448340803010f5,0x602810060200a55,0x6120100602008f9,0x54b0100602008f9,0x2806028100602008f9,0x14028100602008f9,0x63c0100602008f9,0x6028102402008f9,0xc050681006020c0f9,0x6028340803010f9,0x54c010060200a5d,0x602a48080301265],[0x602834080301265,0x60200c0487008e9,0xc89020780602008e9,0x6068100602008e9,0x64c0100602008e9,0x228100602008e9,0x13406448100602008e9,0x6298100602008e9,0x85030100602008e9,0xc89120340803010e9,0x6120340803010e9,0xc05448340803010e9,0x6448340803010e9,0x6028340803010e9,0x30340803010e9,0x60200c04010382d],[0xc0d1101006020382d,0xc050681006020382d,0x60681006020382d,0xc050200c04874d91d,0x60207806024711d,0x64060281006024711d,0xc050200c044a0091d,0x61201006020091d,0x61381006020091d,0xc050200c047b4391d,0xc050200d38024391d,0x61101006024391d,0x1a0281006024391d,0x60281006024e91d,0x60281006024f11d,0xc050200c047b4f91d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl8_2:LevelM16 cap_T cx8_2:=capStepF cl7 (decHints cap_P 638 [0xdf4b66011b21df1c,0x8b16161dc0dfcc0,0x85f00b6f4c012f8b,0x39b6f2e1385fbb8c,0xfbfb3394f6e38c6e,0x6bb1e33b0efb3377,0x1e21dfd21df0e64d,0x94f31e1db2e672f6,0xc9ec8b028b001011,0x4f80faabbf21df4,0x4c39ec8b8b38b2bb,0xfbbfbfbbb3f21df,0xbbb1ddbed5b304f8,0xbc6f51f8b2260dfb,0xf8b94c9eccbf8b8,0xfed8b8b26fbb04f8,0x1df80f004c00eccb,0xcc6f5b8b8ba3bba0,0xbbb04f80f8b04c9e,0x14f926b2ddb14f5,0xdb770df00db14f9,0x335b99db0db071f0,0x4c339ecbb33bb11f,0xb2ffbbb68bb031df,0xbb131df3fbfb6fb6,0x381f281f0e080e3,0xe0dbf21bdbdbf03b,0xf2061db00681f110,0xb1e03bf7f010711d,0xec223011b3b043f5,0xb320021df6b010e2,0x1b6ba6b03b6b79b3,0xdf229ecbb02bb1e3,0xa0b2fabb79bbb231,0xf6e3bb8e311fbb0e,0xfb0e377fbfb0e378,0xa8bedbb8c1e33b0e,0xfebf200fbb5b3bb,0xebf09bbb00f0200,0x2d0df00f0a0000f,0xd91b8c231b11f033,0x2ffb1b79b8c1b327,0x11df8bffbafb0fb8,0xb06b6b12db3db6be,0x302db032312db906,0x172f911d21df10db,0x178f31e14d1c2f10,0x1e02302db4e022db,0xe101023284f2db02,0xcc01c2f00c2f0130,0xa9b0559b4148f390,0xcb22d6f39b39495f,0x1df1b3ba3dd65f9b,0xf055cc7b2fbf514e,0xe8fcc1cf09d7b20c,0xcf381df35565f090,0x5fddf3f7b22e1df2,0xf65f281dff8f65f6,0x3c443c03d0df5465,0xe071ff0f505a1f2,0x40dfcd147b4d0df1,0x1214101bd0f95429,0x121e16b30e2106b0,0x9f6b2c30e2126b2,0xa1df0e010f00e10f,0xfc1f1c10f7b05b06,0x65b0e6b0f10f901d,0x10f331df057b63cf,0x2dde6f342500b00e,0xf04b04b10f0b73f,0xfdb0634040e052b1,0x41f20]) (by decide +kernel)
def cx8_3:=decD16 cap_WS 512 8 [[0x61101006024f91d,0x60281006024f91d,0xc050200c04183d91d,0xc050207806023d91d,0xc530281006023d91d,0x10a060281006023d91d,0x140060281006023d91d,0x602a2408033d91d,0xc050200c3a020c11d,0xc050200d38020c11d,0xc0d0207806020c11d,0x60207806020c11d,0x61101006020c11d,0x52201006020c11d,0xc054c01006020c11d,0xc054481006020c11d],[0x34060281006020c11d,0x64060281006020c11d,0x1a0281006020c11d,0x65081006020c11d,0x602810d0020c11d,0x60281006025111d,0x65081006025111d,0xc050681006022511d,0x60281006022511d,0x60281006020e11d,0x1a0281006020e11d,0xc050681006022711d,0x60281006022711d,0xc050200d38a30111d,0x60281006a30111d,0x602810061d0111d],[0xc0502078069c0111d,0xc5302810069c0111d,0x10a0602810069c0111d,0x1400602810069c0111d,0x60281006a40111d,0x60281006a50111d,0x6110103c030111d,0x1a028103c030111d,0x602a9808030111d,0x60286c08030111d,0x640602a9c08030111d,0x602aa008030111d,0xc051188808030111d,0x61188808030111d,0xc054488808030111d,0x64488808030111d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl8_3:LevelM16 cap_T cx8_3:=capStepF cl7 (decHints cap_P 613 [0x9db06b0acac2acac,0x27b26b6b81f20f32,0xb04b0acac91facac,0xb26b6b6d20f322bd,0x121041fdb20f0227,0xf6ddb456fdb7b31f,0x4d164dd2f31fdcca,0x31df1143a0f4cfdc,0x6d14ddb1914b1156,0xf41f09f02d3f1df1,0xf6f302d29a0df120,0xf2c2f0219f25cfcc,0xacac50e081f20f71,0x255229db06b0ac02,0x527b06b6b81f20f3,0x9db31c35bac35bac,0x7b35b5b24f20f0e3,0x2d32206b2d631df3,0xf6d1f13f4f1df320,0xfb1f262f2d07f229,0xdfac5262f7d0dfd7,0xb0facc1fac6cf3f1,0x4f20f39f21f961c6,0xcf19ff81dfb81df2,0x5b1e0d1facccac57,0xcc6bac530e020f5b,0xf5b6904bcc13fac,0xacac55bcccc024f2,0xf005b3043e0ac0cc,0xcac55b0e05b81f20,0x5b5b1e0d1faccca,0xdb5b0e05b81f20f0,0x91df55b76f09556f,0x5b342e049f0cc9e,0xe21f655b71f0024f,0xdd5521f342904b01,0x1f491df8cf73fb1f,0xc1f21f21f9c5a0f2,0x5b21f961c6b0f21f,0xacf9cf931dfb1fdd,0xdf5330534da0f21f,0xf3342e059f0ccf91,0xf6d6d09f00b4f24,0x6d20f6d501eac02,0x1eac226b6b32404b,0x6d20f506cf4f1df,0xbcf07f304ac2404b,0x240109f79ff6f69f,0xaf489f7b6d09f31f,0xdc4609fccf31fdcc,0x4b15143a0f09f4cf,0xe105106342e06010,0x45100b01b31dfdd0,0x1001f0201fcc0b13,0xc1f1cf0f71f31e02,0xf16b0f5b3dcf601f,0xc31df71f17f1e619,0x4040024201f440cc,0x44b04b801df4271f,0x5cf4ecfdcf601f,0x3f1c4300e471f404,0x1243a1df0691fcd7,0xdb0b00b00b051144,0xf06b1631486f214d,0x7b90029307bf0ff0,0x7b1a1df96b10bfdb,0xd7bf0f71f9dc90cc,0x12dbdb0990f395bb,0xc1090e12500e1302,0xf31186f124ddb1d,0x19]) (by decide +kernel)
def cx8_4:=decD16 cap_WS 512 8 [[0xc051488808030111d,0x61488808030111d,0x64060288808030111d,0x65488808030111d,0x62988808030111d,0x320308808030111d,0x850308808030111d,0xaa0308808030111d,0xa00308808030111d,0x602aac08030111d,0x60288c08030111d,0x54491008030111d,0x602ab008030111d,0x602ab408030111d,0xc051203408030111d,0x61203408030111d],[0xc051383408030111d,0x61383408030111d,0xca060283408030111d,0xc054489008030111d,0x64489008030111d,0x60289008030111d,0x309008030111d,0x602ab808030111d,0x602a6008030111d,0x54491408030111d,0x340602a2408030111d,0x1a02a2408030111d,0x650a2408030111d,0x6028a408030111d,0x60285808030111d,0x1a0285808030111d],[0x60289c08030111d,0x64060289c08030111d,0x309c08030111d,0x320309c08030111d,0x1a5481408030111d,0x1a2981408030111d,0xb41a0301408030111d,0x15e1a0301408030111d,0xb00301408030111d,0x910301408030111d,0xb10301408030111d,0x650301408030111d,0x5a0301408030111d,0xaa0301408030111d,0xb20301408030111d,0x320d01408030111d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl8_4:LevelM16 cap_T cx8_4:=capStepF cl7 (decHints cap_P 839 [0x1211057b7b81f81f,0x50f181f20fdd105,0xb7bcd45f113107b1,0x544141f0290f1267,0xe045f41f20f99f10,0xb7b90544903007b0,0xc0e07b2bf0e076fd,0x6bd7b7bf0f71f0d,0x11fd1511311090f3,0xf107b1050fb4fb1f,0x4d259039128f1290,0x9dc90cc9d0df915b,0x5b240f92a9ffcfbd,0x5bf1f13a0f0540f,0x40f44cca0f907bcc,0xa0f007b2e03a0f05,0xb2b1e020f1510441,0xdb7b904491345017,0x71f2e07b0b00156f,0x6394509bd7b7bf0f,0x4d4e6135111c15b9,0x655e196f310e63db,0x2b04b050fb1f6d61,0xcd2f1551428f217b,0xb2e0a0f1340f044c,0xb0a0f355345037b2,0x91e1213025231fd,0xf31186f21db1c2f1,0x5231fbd6b2d2c196,0x16b50f2c1e121312,0x2f31128f21bd19bf,0x1e1300150e3f1f16,0x68f311c2f1090e12,0x7e0200b9f0245cc1,0xdf22a5fcc0110232,0xc9f27f3fa1df9a1,0x6b00c2f01312101,0x10454b1329090cc,0x4c2f012e0681f20f,0xf1e0631df9045963,0x2f090071f2e0770d,0x613111c15b96394c,0x11d1f13f168f314e,0x5c1f11421f1627f6,0x11cdc16911cb0f11,0xea1df21f11c9fb9f,0x12e010d1f1450e1,0x11450e15b5b1437f,0x4b050f181f20fdd,0xf5bbc605b1345511,0xb4b06bd9f26d1221,0x21fa0f552035b406,0xfb0f21fb0f9c5c1f,0xa1df47f7cf6d121,0x5ba0f357f965b1c6,0x122c6067f5b2e9f5,0x5b2906b24b06b2c,0xe162f6cd2c2c323,0xc1df87f2277f5b6b,0x1215b16bf9f62f38,0xb36b25b9bf6b132c,0x2e173f325b398f25,0x6b50fb4fb1f2c1fd,0xf1c1f16d62f15b1,0x5b6d24f20f0af15b,0xf9c1f9121f161c6,0xc9601df149f7b95b,0xbc31df71f1cdc961,0xf13f91af21f957f7,0xd1f13fbb1df73fd1,0x31df150e1a9fa9f6,0x32210b5f0b00b65f,0x1df0540f5b5b488f,0x90b5f0b00b0b1304,0x50e173f4535041df,0x4b050f65b1f6d11,0x9f5b5b44bf12d2f1,0x5b5b60b1f2c07f52,0x173f462f322904b0,0xf404b050fb1f6d1e,0xf5b5b4ab1df12cc,0x4b05b5b13a0f454,0xfd45111c4535a0f9,0x41df4a8f124b0606,0xf1241df5bc197f11,0x1dfb1ffa0df16a0d,0x67fd9f161c650f14,0x15151f9f1]) (by decide +kernel)
def cx8_5:=decD16 cap_WS 512 8 [[0x5a0d01408030111d,0x850d01408030111d,0xaf0d01408030111d,0xa00d01408030111d,0xb30d01408030111d,0x320328408030111d,0x602a2408680111d,0x320301408680111d,0x602a2408034e11d,0x320301512040191d,0x6028340803012d1,0x32030140803011a5,0x602810060200ad5,0x6028340803012d5,0x50681006020c1a9,0x5448340803011a9],[0xc050200c0449009ad,0xc050200d6c02009ad,0x6110100602009ad,0x55b8100602009ad,0x2e06028100602009ad,0x6406028100602009ad,0x17028100602009ad,0x63c0100602009ad,0x6028102a02009ad,0x6028100638011ad,0xc05068880803011ad,0x6068880803011ad,0x6028340803011ad,0x511810060200ae1,0x602810060200ae5,0x6028340803012e5],[0x602ab80803012e9,0x602a240803012e9,0x32030140803012e9,0x60200c04870081d,0xc891101006020081d,0x61181006020081d,0xc054481006020081d,0x64481006020081d,0x61481006020081d,0x65481006020081d,0x62981006020081d,0x320301006020081d,0x850301006020081d,0xc0d1101006024381d,0x60681006024381d,0x60681006024f81d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl8_5:LevelM16 cap_T cx8_5:=capStepF cl7 (decHints cap_P 837 [0x6d1b0f1c1f1931df,0x161c650f931dfb1f,0xf1c1cb1df1c5f47f,0xdc664b61695bc997,0xf992b0596a9ffcf6,0xc961c912afb0f9c1,0xb9db1dfa9ffcf1cd,0xf5b5b0f5bdd0df5,0xf961c61c5b159fa,0xb0f5bc1f5b5b535a,0x961c65b5b13afa0f,0xd15d1f11341dfa0f,0x10105bb4fb1f5b1f,0xb54b147c1df15b5b,0xdc14b01c4b13f110,0x1c1c61c0a5fcc10b,0xc73f1513f111c73f,0xc04b1c6b4fb1f2c1,0x331df1077f15b1c1,0x1912b054b11441df,0xfd660e173f1c16d1,0x416060b4f62c14b,0x83f37b0e0a0f40f3,0x151173fa0f641df3,0x4b06b4fb1f2c6fd,0x122f3e1058f15b66,0x1f50fb1f6d1641df,0x150fb1f6d22f4e1e,0xc3e3d2f641df117b,0xb741df20f539db31,0x3664d637b35bf1f5,0x72f61e21dfd21df6,0x90138f31151db2e6,0xf91fececcb9d7b,0x9000f91fcb9d7b49,0xb24c9cb841df9944,0xbf0f80facb0eaecc,0x1df0e93932c0fcbc,0x3eccb83f4c39cb84,0x80fc0fcbfbcb0efb,0xf49d7bed5b3cbf0f,0xf2c30dfcbcb00f91,0xcb00f91fcd9d7ba6,0xd94af51f992c30df,0xc83f4c9cb9de1dfe,0xf80f51f9901dfcb3,0xe1dfed9945afcbf0,0x941dfcb4c40cb9d,0x90b03cbb01df80f4,0x83f4c9cb094af5b9,0xcbf0f80fcc091fcb,0x41dfa6fcbdd2e95b,0xf71f0b0b91f83f9a,0xf0f6ba70dfcba41d,0x7b900299d7bf0f7b,0x1f9cc7b1bf96b9db,0x44995bbd7b7bf0f7,0xf007b0b009db7b90,0x983f9bd7b7bf0f71,0x41df933cbc0f335b,0xbc41df4c69389cbb,0xfb6cb0efb9e1fecc,0xe3cbd41df3fbfb6,0x110409b83f09b448,0xdf00452183f17b00,0xf1e03b03f41dfe41,0x5dbf3342021bdbdb,0x30f06d0f051df004,0x3642018cdbd0f1e0,0xf6fd253373fd0f63,0x3b6b4f151df2cd0,0x2d0f3601b7bd0f4b,0x3b9b5054cb240423,0xa511b3b043f5b1e0,0x251df944cb0312ec,0xea19beccb59549cb,0x51e3c0fcb0ea0cb0,0x681dfec03421d09d,0x30f9143f15154114,0xb2cb2213318c1a10,0xa03ba3dd59b5419,0x409b2cb41f4331b1,0x3b045f99f351df4,0x1d921dcb4431b404,0xb1debf451df440cb,0x1d4a40ed0df01d49,0x233cb334334fd0df,0xbb6f31fd54122f13,0x1bc0f0101bfb03bf,0x8c1b547d91b8c943,0xafb0fb82ffb1b19b,0x7b3bf0e11df8bffb,0xfd21df5b1e07b20,0xb06b027b2210f001,0x36b6bac329d]) (by decide +kernel)
def cx8_6:=decD16 cap_WS 512 8 [[0x60681006020c01d,0x60681006bb0101d,0x6068103c030101d,0x606af008030101d,0xc0d1188808030101d,0xc890688808030101d,0xc290688808030101d,0xca90688808030101d,0xc530688808030101d,0x64060688808030101d,0x10a060688808030101d,0xc050688c08030101d,0x60688c08030101d,0xc054483408030101d,0x64483408030101d,0xc051483408030101d],[0x61483408030101d,0x64060283408030101d,0x65483408030101d,0x62983408030101d,0xe0303408030101d,0x320303408030101d,0x850303408030101d,0xaa0303408030101d,0xa00303408030101d,0xc050200c048700af5,0x62a810060200af5,0x55f010060200af5,0xee0602810060200af5,0x7702810060200af5,0x63b010060200af5,0x602810f40200af5],[0x6028100638012f5,0x6028340803012f5,0x554010060200afd,0x6540100602009c9,0x30100602009c9,0x753a014080301005,0x75031d0080301005,0x3a9d0080301005,0x602b00087901005,0x7503014087901005,0x3a814087901005,0x30154e0434009]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl8_6:LevelM16 cap_T cx8_6:=capStepF cl7 (decHints cap_P 637 [0x5229db06b007b225,0x127b236b6bac325,0xf326d1df12207b2,0x1f10e0236b6b29,0x4d1df4911df2332e,0x230e06b2dc206b92,0x23512db6b326b6b3,0xb06b6b9d7b41f57b,0x290f7bcd22f139d7,0x7b206b924cfbd6b1,0xafdb7b0027b9d305,0x9dc907b08f96b91f,0x5db09990f39bd7b9,0xf12781df0db3029d,0xdc10172f90e1d21d,0xb2190f31151514d1,0xd65f54f7b2059d57,0x51511010150f0e1d,0xf9d7bcd45f22f131,0x99f65f47b41f0290,0x51df013e045f141f,0xb7b380df447b0313,0xe07b18f0e066f9d,0x9451df09bd7b0dc,0xd1f5b25b7b2090f3,0xb26af3e1df180df2,0x5b25b327b03200e6,0xd1df3e1df5b7bf8f,0xfb6f122f0e1fd21,0xd25b0bd50e101015,0x90cc99d0df915b94,0x7b599551dffcf9dc,0xf1ff1f13340f323,0x340f3247b53390cc,0x20e1441210334e03,0x9331e131312fec6b,0xf114ed1f1dfec12f,0xc117afed12f1df51,0xb94117afed11493,0xb12f1df1f1df110b,0x4f10b110b2e10b10,0x3114ddb0b0b0e141,0x61331021df1312f3,0xec1c616f4f96143f,0x41021df14ec280e3,0xf6b19b43f8e1df12,0x241e312f6ba6baf4,0x47e1df24224ec43e,0x319baa248e1df242,0x13c5b1b1e33b0ea3,0x51df771e0df8b25f,0xb1c8b51f5b2e0df6,0x13ced5b3d8bed8b5,0xf4e0df773e0dfeaf,0x3f95bed51f5b4e0d,0x5f1913c77ed8bed3,0xb0df7713c1abf3c7,0xe1df51f7b0df3e76,0x8b5bed51f8b51f9a,0xdf4b5e0df8bed95b,0x5e0dfad94b770011,0xf011df10e1c5e0df,0x6e0df6e0df776e0d,0xf11c1c3c778b4e1c,0x7db0df7713c13cd8,0x1c51f1c1cdb0df3e,0xbbbf91c8b1c1c51f,0xb0b0b4b91f04b4b8,0xb4b0b0b91f01c606,0xdf04b4b04b0b0d0,0xb00b4b390df0039,0x613f0b]) (by decide +kernel)
def cx8:List (List EntM):=((cx8_0 ++ (cx8_1 ++ cx8_2)) ++ ((cx8_3 ++ cx8_4) ++ (cx8_5 ++ cx8_6)))
theorem cl8:LevelM16 cap_T cx8:=(LevelM16_append (LevelM16_append cl8_0 (LevelM16_append cl8_1 cl8_2)) (LevelM16_append (LevelM16_append cl8_3 cl8_4) (LevelM16_append cl8_5 cl8_6)))
def cx9_0:=decD16 cap_WS 512 9 [[0xc0506810060243a6e,0x602810063843a6e,0x640602a24080300a3a,0x60207806380123a,0x10a060281006380123a,0x6068103c030123a,0x64060283408030123a,0x320301408031c23a,0xc050200c701843806,0xc0554010060243806,0x611010060243806,0x612010060243806,0x63e810060243806,0x613810060243806,0x602aa0060243806,0x602a60060243806],[0x644890080343806,0xc0511810060224806,0x602810060224806,0x602a2408033d806,0xc890207806020c006,0x60230406020c006,0x602078060225006,0xc0506810060225006,0x602810063825006,0x602a24080325006,0xc050200c700261006,0x60281006c301006,0x10a060281006a501006,0x60281006c401006,0x18a0602810063801006,0x6118103c0301006],[0xc89120103c0301006,0x64c0103c0301006,0x613811100301006,0x654154080301006,0x3154080301006,0x5542f8080301006,0x611888080301006,0xc0544888080301006,0x644888080301006,0x614888080301006,0x654888080301006,0x629888080301006,0x3203088080301006,0x8503088080301006,0x602aac080301006,0x511adc080301006]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl9_0:LevelM16 cap_T cx9_0:=capStepF cl8 (decHints cap_P 971 [0xe0fabf7113d0df54,0xb92f99bdd05f59b5,0xfe0f650dfe0f70f9,0x650df73b70fe0f55,0xf79c0dfa1f1b7c3b,0xa30df8cdfc9d8be2,0x300f92525a1f296f,0x23b6b6b3c23e2fdd,0x1b9b5fc0fce0df1b,0x2505a1f2253f1b0b,0x1df3c31e03c331f0,0xcd8b147b4d0df1ae,0xba2fa1f7af2940df,0xbf1f432c8b33e4fc,0x50df331b7c3dd8b3,0xc93ffe0df43b9b3e,0x50f092f019141ff,0x3b9b5054f92df69b,0x3b0fc09b5b09b2e0,0x3f010972df9b1bcb,0xfc075b09b1e03b7a,0xb5466f9b1b9b3b00,0xb25babc10f3b9b59,0xb3b5bfc99bed7d89,0x744f9b1279f9b1bc,0xfc77ed8825ba5b3b,0x476f9b1b5d3b5b2c,0xfecf4f13b9b92f9b,0x17c9b3b16d92f012,0xbb4c3b93f0ecbb1b,0xf93f011fbbbb0b2f,0x9b1b8b7c9b03b093,0x5b07092ffc0f21df,0x5ffc93ffc0fc093f,0xceccb9df2f7b907d,0xb00f650dfe60df9e,0xb909b04662dfe1f9,0xeb6c4cf2f3bf3f9,0xdf6d9ecedab424ec,0x9b1b7c9be7f3b650,0xfc910fc4b5151fc1,0x9f116d1d5f2f0df1,0x27f80fc2d1d7d0fb,0x29b9b03b04cfe0df,0xc941b83b0eb2d72d,0xeb01d0801d003b04,0xec3bd0f9541b83b0,0x9b3b5c1b8b92f59b,0x493ba2fe0f44cbf8,0xb948b3b8bbbdd94c,0x92ffcdaf1b7c943,0xc0bb8bbb0fc04c8b,0x48bd5ffcbbfc0e0f,0x5f3b9b5c9f8b5b8b,0x3b0e049b3b92f8cb,0xce2fec49b03f0df0,0x3b0edab404cb0eb6,0x1be2fe2f9b1b7c00,0x9cb4453f0b1b768c,0x442bb0eb6cbb444c,0xdaf5d7c94cb98bab,0x63b392f5b5f3b70f,0xf04000f404c91b56,0x2d0df09b4f0df00,0xf332d0df00f0000f,0xc37f6af31d0fc180,0xc1d0404f0df1d04,0xdf1d00ed0df01d0,0xba4f5b12780f33fd,0xba72cfc7787875b3,0x5bed8bed8823b5b5,0xd3f124214149fe1f,0x6ba6baf4f6b19b9b,0xf19a2df21e312fec,0xd3f2424e3f240a2d,0xea332219baa24224,0x21b33ec2233223b0,0x1610e3131aa2df0e,0xc12f1c616f4f9613,0xa2df18a2df380e3e,0xccb595424c9cb491,0x200ea0acb0ea19be,0x2df21e32c0fcb00f,0xc0fc9d50862df9b7,0x47fc72df342741de,0xf91fc09b151540e1,0x3112128cec1a1030,0x57f1d72dfa72df13,0x32d22dd59b54219b,0xdf2331b10cba03ba,0xe4009b3a1df9be72,0x3b045f41f299f9d0,0xf72df2431b40cb40,0xbf9d0e404c0cb1d9,0xebed0df01d49b1de,0xfd0df1dcb1d44a40,0x22f13082df243348,0x3bfbcd0e31fd5431,0xf332323101bcbfb0,0xb547d391b8c9182d,0xfb82ffb1b19b8c1,0x253f30c0f1bfbafb,0x54004409b282df33,0x1bcb44eb6c3b09b2,0x9472df9b1ab4549b,0xeccb34c693839cb3,0xb6fb6cb0efb9e1f3,0x3cb00f33c0fcbfbf,0x962df9372df381e]) (by decide +kernel)
def cx9_1:=decD16 cap_WS 512 9 [[0x64060288c080301006,0x602ab0080301006,0x612034080301006,0x613834080301006,0x64c090080301006,0x22890080301006,0x629890080301006,0x8503090080301006,0x54c258080301006,0x602b18080301006,0x602b1c080301006,0x602b20080301006,0xc053ea24080301006,0x63ea24080301006,0x1220602a24080301006,0x602b24080301006],[0x316c080301006,0x6451f4080301006,0x6459f4080301006,0x61809c080301006,0x8503328080301006,0x3180080301006,0x8503180080301006,0x645814080301006,0x618014080301006,0xb103014080301006,0xcb03014080301006,0xcc03014080301006,0xcd03014080301006,0xc050681006023da1e,0x602a24062e0121e,0x60688808030121e],[0x602a241a030121e,0xc050681006023da7e,0x60688808030127e,0x60283408030127e,0xc050681006020c1ee,0xc05068103c03011ee,0xc53028340803011ee,0x10a06028340803011ee,0x14006028340803011ee,0x602a241a04019ee,0x602810062e01062,0x6068103c0301062,0x606888080301062,0x506910080301062,0xc054c034080301062,0xc0544834080301062]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl9_1:LevelM16 cap_T cx9_1:=capStepF cl8 (decHints cap_P 1096 [0xcd79c0df9d67be4f,0x1fab3c0fcb00f6fb,0xf11b62df2c30df7e,0xdab1ab5110104122,0xb7c40eb6c3b50f16,0xf1e1f1abab142211,0xb30e2026b012262d,0xec6ba6b03b6b79b3,0xf2de1df11e31e21b,0x79b3b32e26b2125b,0xbc0f6ba6ba3b6b2c,0x8cf2bbf138831e21,0x79bbb9b224c9ecbb,0xb1d200ea0ab2fabb,0x8f8bb8f21e3211fb,0x77fbfb2e384f3e33,0x33bb3e33b0efb2e3,0xfebfa5f3c8f0e38c,0xf09bbb00f024c000,0xf40a00eb00f0eb,0x2033082d0df00fbb,0x8c1b327d91b8c18f,0xafb0fb82ffb1b79b,0xf33253f3011f1bfb,0xbb8b4c0e39ecbbfb,0xfb6fb6b2ffbbb683,0x1e3bb1d3311fbbfb,0x40bb5af8b4d1df38,0xbeb6c06cf4f00405,0xf13abab3420212fb,0x93059b515418c158,0x38c11feb6c16cf4f,0xb8c1df13abab3422,0xb304bb04c54012fb,0x8c00eb6c06cb2f0b,0x3abab342038cbbbb,0xffc9dbc57c1df8b3,0x67f842721d11fae2,0xc99b1bc51541189f,0x11f1a1a30f91e2ff,0x9f87f1188112218c,0xe2ffc9d40fe91df6,0x2f73828c5f0df0b,0xbcb4c549cbbb98f1,0xaeb6ca6ccbabb74b,0x34552c0fbbbb1d22,0x64f242bf8b23abab,0xbaa24bc24baf2424,0x3223b0ea332c2219,0xa1df0e21b335d223,0x2fddbc54bc19b2c1,0xbaa3ba2cfe0df22e,0x9bf91df2381b19bc,0xc54bc4c9cb5d948f,0xeacba5d19b11fcbb,0x2388325dcb00f222,0x6fc0fbb7bf90a1df,0xabb782cbb5d224c2,0x325dbb1d222eab2f,0xb8c946f8b9cf2388,0xb19b8c1b527dbc91,0x1bfbafbafb82ffb1,0x2f81df33253f335d,0x332277aa1e236f3e,0xb33bb2233223b0ea,0x327d91b8c5cf0e21,0xfb82ffb1b79b8c1b,0x253f335d1bfbafba,0x4bc4c9cb5d97cf33,0xcba5d79b11fcbbc5,0xbcb00f22eb6ca6ca,0xf93abab3245255dc,0xbb5d544c9c0fbbf7,0xeb6ca6cab2fabb64,0x3240e25dbbbb1d22,0x122f116bf8b3abab,0xc3b50fab59b6d154,0x142129b301b7ceb6,0x16cf4f9651b5418c,0xb8c942321b5deb6c,0xb79b8ccb54bc4c9c,0x3eb6cfb6cfbcbfb1,0xbbb453531bcbcb1b,0xfbbb64bb1b544c91,0x1b3eb6cfb6cfbb2f,0x10f11423231bbbbb,0xf92ffc4ddb72fc6f,0x3bd5ffc93ffcfc93,0x16f0e01b67c9b3b0,0xf7b0010f61f015b0,0xf10f482df382df10,0x6f0df4ddb72f1f1d,0xf6f0df61f61f161f,0x67b161100dc0df61,0xb06b06cf41fac1db,0xb20e6bac2d21329d,0xb0dcfac582df2327,0xe6b6d1ac322bdb04,0xb00275fac2327b20,0x1f1210d8f41fac5d,0xf2fdb7b9f1df31f0,0x2f31fdc54f6d9db4,0xfdc94d164daf1dfd,0xdf02f40f4338af4c,0x172f9161f014bcf1,0xf116d0e15154ddb1,0xdb0e059bf9f1df1d,0x4c07f0df0070f60,0x2c2f029b1b7c003b,0x31e02d01329a0df0,0xdb06b0102df002df,0xc2d2132552255229,0x682df2327b00e6ba,0xe39db31c3202dfac,0xb35bf1f5b2d31350,0x302dfac462df0e37,0x6f402df32206b2d0,0x502df3202d61fdbd,0xc5f]) (by decide +kernel)
def cx9_2:=decD16 cap_WS 512 9 [[0x640602834080301062,0x654834080301062,0x60283408030112a,0x60283408030113a,0x602a2408031700a,0x320301408031700a,0x60283408035200a,0x60283408035280a,0x602aa008031c00a,0x60288c08031c00a,0xb00301408031c00a,0x910301408031c00a,0x606888081e0180a,0x60283550040180a,0xc050688c44040180a,0x60688c44040180a],[0xc054483444040180a,0x64483444040180a,0xc051483444040180a,0x61483444040180a,0x64060283444040180a,0x65483444040180a,0x62983444040180a,0x320303444040180a,0x850303444040180a,0xaa0303444040180a,0xa00303444040180a,0x602ab924040180a,0x602a2524040180a,0x320301524040180a,0x60283556040180a,0x60283446040180a],[0x54483488040180a,0x60283558040180a,0x32030145e040180a,0x6028355a040180a,0xc05448901a040180a,0x6448901a040180a,0x6028901a040180a,0x30901a040180a,0x602ab81a040180a,0x602a601a040180a,0x5449141a040180a,0x6028a41a040180a,0x60289c1a040180a,0x64060289c1a040180a,0x309c1a040180a,0x320309c1a040180a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl9_2:LevelM16 cap_T cx9_2:=capStepF cl8 (decHints cap_P 1124 [0xf262f7d0dfd7f6db,0xd41f99f2d1db702d,0x111e0d7f2d2d41f2,0x405f2f0db0e020f3,0xd4f7b1e0490db5b3,0xe0e02dfd02df5b5b,0xb1e03433405304d0,0x1212df112df0e37,0x72f05100655ffc0e,0x1e60a3f014ddb1e0,0xcd662c6fd1ab1df1,0x601b7c4b03b65166,0x655f10e044f19b6,0xf1617b006340511e,0xb012155fdda12d,0xe1cb0b0b1345501,0x51592f99b0bb12df,0xa2f0b72f0b2e155f,0xa2df0e1e3f214ddb,0xe4ff3f99bdbcbdd6,0xf0bcb0e0b40e9cb9,0xc0fcbcb00f290ba2,0xf62df9a70df99559,0x5fe0fe0f70f0be0f,0xb3313e0f53e0f35,0x32211bb5f7ca2f3b,0xb33bc40f0e3dd64f,0x1bb5f7c3a2f0b3b0,0x2105358f0df32cb9,0xf23331f2032e001f,0x1051c12df01f882d,0xddb0b0b00b072f0b,0x2df1e16314d3f214,0x7b2006b122df17a,0x2df072df192df9d3,0x4f96b9163fdb7b22,0x31f2099dc90cc7b7,0x2df9990f395bbd7b,0xdf9172df9292dfa8,0x9d512dbdb061f322,0x1df422df392df302,0x172f90e161f011bb,0x11d3f124ddb1dc10,0xfb82df190f311515,0xcb1df1522df1492d,0x592df059d57b7b22,0xe12d21dd86f622df,0x15151107b10150f0,0x2df1692dfc82df13,0xbcd45f22f128f172,0x2df0290f9d1267b7,0x1f41f199f822df79,0xd401007b1e045f14,0xf1892dfd82df0319,0xf0e0d4f9db7b922d,0xb31f0e0dc1e07b35,0xf3099d4096bd7b7,0x2df9992dfe82df09,0xfcd3122f1e1fda2,0xb3f1290f107b1015,0xf1b92dff82df50e1,0x9d0df915b94db22d,0x24cf30bd9dc90cc9,0xf9c92df092df50e9,0xf5bf1f13340fc22d,0x302f32907b3cc0f1,0xd22df40fd92df353,0x2f32007b4e03340f,0x2df40fe92df30330,0x3b039f0df02200e2,0x2022521bdbdbf2e0,0xaf9b672df2dbf334,0xe030f06d0ffc0e0f,0x642011528cdbd0f2,0x1df1772df1d0f633,0x6cd332cd0f36fddb,0x3601b7bd0f64b03b,0x72df34232d0f3523,0x45017b2b2e00e158,0x22df1572df114113,0x7b0b0091f2fdb7bf,0x4509bd7b7b31f5e0,0x9272df95b9499639,0x2f61661f0e6032df,0x11510e63db4d2e67,0x32df1562df61c3f3,0xd22f1161651a8f11,0x217b2b014b050f16,0xdf1d2f1e15514b3f,0x62c16fd232df1362,0x61607c64b03b6cd6,0x162df10a4f15b651,0x37b02b3e0340f13,0x302f303343355345,0x61f332df40f062df,0xf2cf932df30dbdb0,0x172f91161f011e9,0x84f32e14ddb1c2f1,0x12e1df3bfa32df11,0x2db00db6e02001af,0x2df432df02323025,0x120e10103e1df2b3,0x6b01c2f00c2f013,0x3f31d3f290db90cc,0xcfc32df532df321c,0xe062d011004e1df0,0x1634c2f016151db3,0xe0db06d1df1d32df,0x9a0df5e0db770df1,0x4c2f00e952bdb0db,0x95f9e32df95b9639,0xd2e672f66161f0e6,0xdf1184f31e166db4,0x211dde6f177f6f32,0x507b104b0150f12d,0xf1342df1134550e1,0x6b6b2c122c606a1d,0x27b5b2bd906b24b0,0x2df632df32303125,0x1fbdcd2c2c59f264,0x6b3af742df162f63,0xbf6b132c120e15b1,0x25b36b219bf6b5b9,0x2f31b3f25b3bd26f,0xcf842df732df3216,0xfcd312c11fdbcfa,0x162f2e15bbd16b15,0xf6f2af942df]) (by decide +kernel)
def cx9_3:=decD16 cap_WS 512 9 [[0xb0030141a040180a,0x91030141a040180a,0xb1030141a040180a,0x65030141a040180a,0xaa030141a040180a,0xb2030141a040180a,0x3203015120d0200e,0x602810060200b39,0x6138100602008ad,0x6406138100602008ad,0x6028100602008ad,0x6406028100602008ad,0x30100602008ad,0x32030100602008ad,0x63e8100602008d1,0x6028100602008d1],[0x30100602008d1,0xc050200c04014d8ed,0xc050200c0401678ed,0xc050200c0401680ed,0xc050200c0401470ed,0xc050200c04d1008ed,0xc050200c0487008ed,0xc050200c0418008ed,0x180a89020780602008ed,0xc05020780602008ed,0xc05600100602008ed,0xc05068100602008ed,0xc05120100602008ed,0x6120100602008ed,0x5228100602008ed,0xc74028100602008ed],[0xcd2028100602008ed,0xc53028100602008ed,0xea06028100602008ed,0x1a606028100602008ed,0x10a06028100602008ed,0x14006028100602008ed,0x75028100602008ed,0x63a0100602008ed,0x602810f202008ed,0x60281006d4008ed,0x32030140803008ed,0xc05448340803010ed,0x6028340803010ed,0x5448100602008f5,0xc050200c0418008f9,0xc054c0100602008f9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl9_3:LevelM16 cap_T cx9_3:=capStepF cl8 (decHints cap_P 1457 [0xb5f7b0b00b0b6531,0xdf14baf32250e310,0xb00e0b13340fe42,0x32503bc390b5fcb3,0x1f42df40f453502f,0xb0150f6516d22f0e,0x94f12d2f51e107b4,0x1f5b6032c052df14,0x250e3907b34b05bf,0xf832df462f3202f3,0xbf1f5b13340f152d,0x2503bc3907b34b05,0x352df40f453502f3,0x61bd4b060672f6fd,0x6452df1436f1252b,0xdfcc0df4bfd6672f,0x62c1161161f60dc0,0xf1f52df116060cd3,0x2885d8200e2bc217,0x7d0e828620202288,0xe83b0a00e82860a0,0x1b8751df85d0e8a1,0xe282c822851df88,0xa281e2acf4e282bb,0xea382c32f0e279ba,0xb9cf0e238a0e23b0,0x383bb2c32881b38b,0x2c32f37fd32332af,0xafb33bfbb6f121df,0xf837e1f1bbb8b3fb,0x82bb0e282c822332,0xaa1e82859f3e2882,0x3b0ea882c882879b,0xe81b887c8822e828,0x32833af3833bb2c1,0xbb6f121df2c837fd,0x5b1b7c83fba833bf,0x8220e8238832f887,0x272282bbecf2a82c,0x76f7a38bcf8cf26b,0xb83ba7fa7fa32f87,0x3fb82c8331b32f8f,0x7388491df383bb8b,0xfb772338f6f13137,0xffbb6f15f80e7fd7,0x877afbfb83ba7fa7,0x28bc87749f71b32f,0xaa58bc9e5282cb2e,0xa38f91df0e269f9b,0x1df0e238a0e23b0e,0x8bc432881b38cb0a,0x454550e4582cb2e2,0x9f9baa84bc845455,0x84283b0ea0e84288,0x884881b887c8421e,0xcb0bf2a2381df8bc,0x9f560dfa585e5282,0xdfa420df8e91df7,0xdf8fb83b560df56,0xc104b05f03e71b42,0xc73c717951df1603,0x4c0e070904b093,0xc104b05e7060067d,0xc08b3c7977171603,0xf69ec04ba1f071e3,0xc41dfa51df3c8b98,0x30df3c51f3c96fcc,0x4b00712e7b51df7a,0x704b079771603c10,0x63e03cab1df010,0x4cc5f13c0e70e06,0x81f20f078b68b04b,0x160df27f8b060df7,0x9f4b0637f1d0133f,0xf010ea1df09b33fd,0xe0627f7003c0db1d,0xb7085f8c04f80f61,0x9914f733f7ea2df4,0xad90c51df97074b1,0x1960fa1dfe1f9b4b,0x3c04b02e1714f101,0xd10917b9f114b160,0x57f47f112fec4ba,0xce9f0e7077013d61,0xd8d4b08d3e713c13,0xbe5f8b68b37f8b08,0x13c1af198d8dde78,0xf8b37f4e8d7e713c,0x8e70e6778be5f9e5,0x13c3d3d6e6f161c6,0x6550df61e7676776,0xeaf3d68b0e61c1e,0x3c0ba2dfed7733f7,0xe0707070068f03c0,0xf0df1070100605b6,0xc0bcc41dfa51df0a,0x64c004c0e01014,0xb0094c0ec8b0708b,0xf0ad1e08b0c9f08,0x625f03d606bb04f8,0xed7fa2df1c7651df,0x713c13d07f7ca2df,0xdf3db70df06062e,0x8f8b3d9093d4b0b7,0xbc197f1170e16108,0xd23f1ce51dfd51df,0x7f23f107d4b09713,0x12f96991c0087f16,0xd604b67664b167d6,0x6f51df8bf8c4ba,0xf003c4c0078b08b,0xa0f0085f2e08b3da,0x7651df0e725f785f,0xf1e70b2dfb70df0e,0x1913c77da2dfba2d,0xf51f7e713c13c3cf,0xdf51f8b51f9b70d,0xb4bf93d8bea1dfb7,0x733f0e70e07eaf78,0x1077da2dfca2df0e,0x13c09a1df3c29f10,0x670df00e70770770,0x1df705b90e0cc1e0,0x3e7ea2df74b4b701,0x4b3c770b2dffa2df,0xe4b711c13c39f14b,0x1c4bcc4bad4b3e70,0x778b1c1c4b8b4b4b,0x667e07661e04b00,0x667763e767704fe,0x73d6196f17f161c6,0xb70e61c66c40df67,0xe73d3d670e68b64,0xbf5f1019114b1e10,0x101afe9f2e14ddb4,0x4f939f4b0e01e6f6,0x3cf07f629f00e11,0x60c5f1f9f1104b4b,0x4bf5f00f5f017f1,0xb1df4d60db004b0e,0x3d061a8f60cb1dfb,0xd3d768c1e63d763d,0x773777f161c67763,0x7061df43f677613c,0x7f76630f6550df67,0x5f377bb8b61c677b,0xcd6fec220e8b087a,0x61df20f3242f0a04,0xb8b28b2bb04f2aa1,0x8bf21df4c8b29ec8,0x80f1e42f042fbb8b,0xf38b038f28bbb04f,0x260df8b5a]) (by decide +kernel)
def cx9_4:=decD16 cap_WS 512 9 [[0x6028100602008f9,0xc0502078060200a65,0x602810060200a65,0xc89120100602008e9,0x6120100602008e9,0xc05448100602008e9,0x6448100602008e9,0x6028100602008e9,0x30100602008e9,0x60281006024d91d,0x60281006026791d,0x60281006024711d,0xc050200c04870091d,0xc050200c04180091d,0xc050207806020091d,0xc054481006020091d],[0xca90281006020091d,0xc530281006020091d,0x64060281006020091d,0x10a060281006020091d,0x140060281006020091d,0xc050681006024391d,0x60281006024391d,0x60281006023d91d,0xc050681006020c11d,0x60281006020c11d,0x602810069c0111d,0xc05068103c030111d,0x6028103c030111d,0x602a9c08030111d,0x60288808030111d,0x308808030111d],[0x291008030111d,0xc054483408030111d,0xca90283408030111d,0xc530283408030111d,0x64060283408030111d,0x10a060283408030111d,0x140060283408030111d,0x602a2408030111d,0x65081408030111d,0x65481408030111d,0x62981408030111d,0x1a0301408030111d,0x320301408030111d,0x850301408030111d,0xa00301408030111d,0xd01408030111d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl9_4:LevelM16 cap_T cx9_4:=capStepF cl8 (decHints cap_P 1899 [0x221d1df42f0e092,0x8b2a6f1bf30d1df,0x324c0295fec906b,0x42f08b3028b042f,0x4f80f0fb042f0e,0x9b00260df29bb0,0x381f270020faf02,0x1bd41df80f303b0e,0x3702704b0e07285f,0x2026d1df104b0727,0x73081f72704b4b03,0x60e04b1e0450df07,0xf77213c3bf8bbb02,0x7a8d8d30f8d0e743,0x8be5f8cbb8b6af7a,0x20cf6e2bb4e27337,0xea3370e279baa3e,0xbbb8f0e233a0e23b,0x22cf70bb30e21b33,0x30f8d0e743f713c7,0xcbb8b6af8d8d7a70,0x8be5f73377072278,0xf79bb8b8d8d7718b,0xf198d8d7708f8b19,0x3f1e713c77272e1d,0x8d7a730f0e8d0e74,0xf3778c9e5f8d8d77,0x4e2bb020e02277c8,0xe20223e1df2020,0x203b0a033702270a,0x1b30bb18f02030a0,0xcf2a2281df223022,0xf5bf26b272232bb1,0xda73766f7a324e1d,0x2b1bfbf3fb33b8d8,0xb41e545450b0b0e5,0x2df2b2b40b05f2b2,0x42df2b2b4042b412,0xe0b13421abf0b0be,0x52b423c3420b0b41,0xe5040450055261df,0x2b2b4a12df2b2b40,0x67d2b2b404c42b40,0xe040e041e06342e0,0xe545450b05502b40,0x2b2b4b12df2b2b41,0x32dfcb2b2b40ba1f,0xc00b0f42df2b2b40,0xb4000b07af3423,0xdf23c04ae1df00b,0x10f091f4b10f0494,0x3e010fabf5052b04,0x1bcb01b6040e066,0xac25252b241eac5,0x904b03204c2ac06b,0xb0226b6b24f20f32,0xb040001f201f0444,0x320ae1df02005052,0xf1bf0f80f31e0210,0x4104b01e14511085,0x914b1603c5152b1,0xc314de1df214b0b1,0x40414145416d019,0x20f0af140442b1e4,0x549043404002c24f,0xe44c40cb4049494,0x91f4cbfcb940442b,0x6cbf0f80f40b4040,0x22f1e151e1649c34,0xb149c617af9c61c6,0xfb4fb1f2c1fd5152,0x4bbf129c104b050,0x61b04b093c45991c,0x1b5652b6467d603c,0xf1b4b0b604b61b16,0x40f4cc042361df8b,0x3444c4040440f445,0x404043a0f0442b44,0x4b10f85fa0f4085f,0xfc6f62e010f010f,0x1f1df010f7b2e01,0x4af10f4f1df01e6,0xf1df660e091f04b0,0x7b6e0662e068e02,0xb10dc3e591f6e51e,0x5f6cf122df10c6f4,0x1dc052df16d2f017,0xf6d1d8fdf1df1c6f,0xc4fdcc4fc4fdc1d2,0xbaf1df9f1dfc4fdc,0x5cf1dfd2f8afd2f7,0x9db04b0acac2acac,0x832df655ac75fac2,0xc0c7f24f20facd8f,0x7b002dfc7fccc7fa,0x2df3ac0202df2ac,0x2dfef1df5262fac3,0x2dfcc0ff1dfac51,0xf602df3902df022a,0x2df004b6b00802d,0xc0152df362e32df4,0xf324f20f0502df0c,0xc0c7f0e0c7f0702d,0x62f25b00102df0c,0xdc7e5441df331df5,0x1ff1dfe52df14af1,0x4af4b10dc1ccf6d,0xf01412df312df2b1,0xf70dfdc252df16cc,0xdfdcf70dfdcf70df,0xccf712df612dff70,0xf4b912dfccf812df,0x1f9f1df1001f0201,0xf0f71f65e0002df0,0x1f66360c12df001f,0xf12df04b00612df0,0xf2e0d12df630e020,0x630102df0e0d32d,0x51e0c31df71f06be,0xe5451b2df0b50b05,0x3f1df2b991f00b01,0xb91f0022df3422b4,0xb0402b40d2b02b00,0x2b4e12df46304200,0x1e5055422b462b,0x2422df0cc01e5055,0xdf2342df622df75f,0x822df3922df0202,0xf0dc04b6b0e060f,0x32df222df00cc06,0x7ba22df0c12df07b,0x90f2352df3625b0,0x1df60fdc9e5e22df,0xf722dfdcf522df1f,0xc60f60fdcb22df90,0xdfc12df60fdc60fd,0x90fc22df90f7b322,0x32df61c69e5d22df,0xdf65b302df9c9c61,0x67b5b0e61c1e6340,0xdf114b112b50e19c,0xd104bf5f10911df1,0x15122df114ddb4b0,0xf610522df422df15,0x532df432df11132d,0xaf1050416d19c610,0x4e02c24f20f16d10,0xdf014922df01007b,0x490615b5b1040f22,0xf9af1dfdb7b92b50,0xe07ba50df0e0d02d,0x9bd7bf0f71f00d4,0x40032df094a22df,0x152e109c60695b69,0xb4fb1f2c22f1e1fd,0xb4b01c760df1650f,0xc1b22df822df1107,0x515232df119c9c69,0x1c0732df1632df9c,0xf61698af4d2b50e9,0xb0d604b4b6609d0d,0x22df5b9a9ffcfbd4,0xf04cc065654e60c,0xdfa0f40fcf1df054,0xdf040f007b6e0112,0xf040f9c9c39c4e22,0x52df11a0f040332d,0x12b1519c52df4b0e,0x42df042df6242df0,0xf160502df04b4b01,0xdf5f0e0f5f0f52d,0x2df60e04b0e04b4b,0x32dfb32dfa32df93,0x2df19c6f32df600c,0xbc1e504500550645,0xb02df004902df2e0,0xe040e042e05b5b04,0x45b0e02b40e042,0x404cc006d11046,0xaf00a42df5b1045,0xe02c15b24f20f0e0,0x41e040041e040041,0x4cc00712df90460,0xb42df5b62b45004,0x604e02df04007b0e,0x40d1e040e0caf05b,0x7b0c31df71f1e0,0x597f2e5049c60046,0xf042df61c655bc1e,0x552df9c9c65b602d,0x2dfc42dff02df21f,0xaf69c61c669af625,0xdf69c65b64b1c069,0xc9c62bd42df06752,0x5b442df21f952df9,0xdfd52df1c6173f10,0xdf9c6b52df5b1022,0xfd1c6252df151552,0x62c1702dff52df16,0x1c66760df6b4fb1f,0x100e65b64b1c00e6,0xf742df9c9c6452df,0x1842df942df642d,0x5b0961c4b0812df9,0x4b02b656752df66,0xe060452df2e605b6,0xe04b4b0d6004b4b1,0x40f006606a9ffcf0,0x9c30404cc00912df,0xa0f343e0450952df,0x2e042e04212df09c,0x2e5a0f0041e04004,0xdf9afdcb0f1e5c1f,0x2df802df142df2f1,0xafdc652df012dfa4,0xdf9afdc9afdc9af9,0xf852df9cb42dfd12,0xa52df542d]) (by decide +kernel)
def cx9_5:=decD16 cap_WS 512 9 [[0x328408030111d,0x301408680111d,0x28340803011a9,0xc05118100602009ad,0x6028100602009ad,0x6028103c03012e9,0x30140803012e9,0x61101006020081d,0x60281006020081d,0x301006020081d,0xc050688808030101d,0x60688808030101d,0x60283408030101d,0x303408030101d,0xc0554010060200af5,0x602810060200af5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl9_5:LevelM16 cap_T cx9_5:=capStepF cl8 (decHints cap_P 598 [0x2df0cc0d1f3e5055,0xb52df5b0c02df24,0xb5b0e0cc1e0d70df,0x13f3e51b2df0e505,0xa02dfc52df4b4bdc,0xc4b0d4bd52df1ccc,0xc1c4bcc4b4b1c4bc,0x69c9c52e69c9ccc1,0x462df55562df61c6,0x61c60e56340df65b,0xdf0e9492b0e57b5b,0xc272df92b49cb841,0xb9662dfeccb83f4,0xbf0f80f1e0b0cb0e,0x394862df29c0fcbc,0x2b2b4c30df9962df,0x24e62df0b0762df9,0x62dfa62df3d62df4,0xb2b42b4f62df2b4c,0x2b483f4c44272dfc,0xb62df3429cb00b0,0xf00b00b4000b91f,0x4c30df29cb04f0f8,0xdf2e0222e020e022,0x3b4e033020e0672,0x131df461df034e,0x5505055561df001b,0xf2772df04b00e50,0xb0950df0872df30d,0xb607bd0f004b0e03,0xe2cb2e2525d0f021,0xe2a72df9baade50,0xa0e23b0ea33e72df,0x1b33cbb72df0e233,0x54cb4202200430e2,0xf545455454554225,0xf422c72df0a05483,0xa4203b0a033f72d,0x21b30cb082df4203,0x8f2a2e8f578f5342,0x2df60fa7e5232cbf,0xfa182df3d72df97,0xb282df3fb33b60f6,0x2df25592df2507b1,0x92df06b256b06bd8,0x3f5327be82df27b1,0x1df26b26e1df3258,0x60f6b2356f527b68,0x582df2b82df382df,0xdf30e5692dfc82df,0x6bdc260f60f6bf82,0x882df260f30e560f,0x2df37b292dfa82df,0xf0e5d92df390f209,0x3550027b02027e1d,0xdf20e5392df0cc02,0x792df3892df0682,0xc060f0dc0550060f,0x7b992df0882df0c,0x90f20e583f50555b,0x782df8e1dfe92df0,0x82df7b781df60fdc,0xca92df90fb81df59,0xe5492df482df60fd,0xf60fdcb92df90f0,0x92df90f60fdc0e56,0xf12b41e1412b0e5c,0x112fec2e0b117a2d,0x411a2df3140a2df2,0x45a2df0b0b112b2b,0x2df2a2df34a2df42,0x2b42b46a2df2b43a,0xdf0b0b2b0e47a2df,0xb0b41e0b13421f92,0x4293420]) (by decide +kernel)
def cx9:List (List EntM):=((cx9_0 ++ (cx9_1 ++ cx9_2)) ++ (cx9_3 ++ (cx9_4 ++ cx9_5)))
theorem cl9:LevelM16 cap_T cx9:=(LevelM16_append (LevelM16_append cl9_0 (LevelM16_append cl9_1 cl9_2)) (LevelM16_append cl9_3 (LevelM16_append cl9_4 cl9_5)))
def cx10_0:=decD16 cap_WS 512 10 [[0xc050200c048700a6e,0xc0544810060200a6e,0x640602810060200a6e,0x10a0602810060200a6e,0x60281006380126e,0x60283408030126e,0xc0544810060200b3e,0x640602810060200b3e,0x60283408030133e,0xc0544810060200b42,0xc050200c048700a3a,0x602078060200a3a,0xc0544810060200a3a,0x640602810060200a3a,0x10a0602810060200a3a,0x60281006380123a],[0x60283408030123a,0x640602810060200b56,0x60281006026b006,0xc050200c041843806,0xc050200c5c0243806,0xc050200c700243806,0xc0506810060243806,0xc0544810060243806,0x1a60602810060243806,0x640602810060243806,0x602a24060243806,0x602a24080343806,0x60281006023d806,0xc050200c70020c006,0x60207806020c006,0xc050681006020c006],[0xc054c01006020c006,0xc054481006020c006,0x64060281006020c006,0x10a060281006020c006,0x65481006020c006,0x60281006026b806,0x602810060225006,0x60281006026c006,0x602810060261006,0x602810060227006,0x60281006d901006,0x60281006a401006,0x60281006da01006,0x60281006a501006,0xc0502078063801006,0xc5302810063801006]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl10_0:LevelM16 cap_T cx10_0:=capStepF cl9 (decHints cap_P 2212 [0x9b04b05f059b5404,0xb5470f609bc3f74f,0x63f3bf2f7530df59,0x3c770f342650df0b,0x1b7c3b650df6dfc,0xf771603c104b05f,0xf3c7fc3c7757541e,0x42278cbb70b70b30,0x1c05f3702df77337,0x7fd5417733ab8313,0xb3bf1fbf0df332c,0xf0423237e1f1b7c7,0xdab83912f01b4b05,0xf70f3d9f9343437,0xb8c1b547d3c1b8ce,0xf0b70f82f3c1b79,0x253f335d1b70f0b7,0x1bf2b4a2f05f2b44,0xf0b0d1df2b442b4,0xf2e0f7f2f70b0be,0x50b0b77e0f355f4e,0xb40b3b0e0b5541e,0xb4421b70f37c420b,0x95f2b2b40b05f2b2,0xb0bdcf2b2b4042b4,0x4e0b13420e5163f0,0x54553c37b420b0b4,0xc0e070f22df5420e,0x6fc0e0540167d004,0x642098cbb1e030f0,0x3637733802df9633,0x3377343437dab84c,0x30f6cd332c6fd546,0xb442323608c7c4b0,0x42b402b2b438f2b2,0x551e067d2b2b404c,0xe07b40e044e06340,0x77032df5400e5450,0x92e7171603c104b0,0xcbb70b70b30f97fc,0x4902df7733742278,0xa1f079b78f09b40,0x3b9b505470f60cb0,0x30df840eb5c9d0e0,0xb1b7c003b0fc09bb,0x2452524a1f242249,0x454f2432400ff8f2,0x24a3f24d0f25242,0x3b0a0a00383c020a,0x7e2f3c1b3828838,0x73c43c49ec04ba1f,0x158b543c8b86f67,0xf3cf3ffc09bcc9d,0xbb3c51feb0b3c5c3,0xdf3c883c4223c8c,0x1f37733a02df3ca3,0x34348ab2afcb3fba,0x49d8844fe3f8b377,0x3bfbcd882cf3ffd5,0xf883c01b7c3eb5c8,0xf0281df34238420d,0x87dab9c0f01b4ba1,0xc1b8cd4f47f93434,0xc9b8c1b547d9d883,0xbfb5cfb882ffb1b3,0x38853f885d1b3eb0,0xa2fa1f2b42b2b442,0x1d1df2b4a6fcb2b4,0xf8b3428b9bdd0b0b,0xe0b55441e50b0be3,0xc454f20e0b40b3b0,0xb44e50df21bd4f37,0xba1f2b2b45af2b2,0xf2b2b4e8fcb2b2b4,0x4f3420e53c00b075,0xb00b400b0b000b04,0x544553c0cb4a3f00,0x3132df54940df20e,0x3131ccf0df3abab3,0xc7fd773317733ab8,0xb7c70b3bf1fcd332,0x505040423237e1f1,0xab0eb06c0224e022,0xc3e03b0e0333e030,0x9b1af0ac4001b007,0xc1e04c03b64f10f,0x70f80c400eb5c0c,0xfc0770f6a4f09b0e,0x9b1b7c003b041f00,0xe03b0e010f9b0e0,0xe0fc0179b62e066,0x541b7c3b0660e03b,0xa2ff2f7530df510f,0x60df0b70f9b10f3b,0x4f92f77dd1cf342b,0xdf7609b73b04b076,0x5052b041b7c3bb60,0x40e0663e010f63f,0xe03b01b79b92f016,0x35f010f1b3bcb3b1,0xf010232df10f1e60,0x530df87f01073c77,0x30df00661e062e07,0xf71e60d3f0765e06,0x3b97f70f5654c02d,0xb4260bdf0df66bc6,0x3ffc6155603067da,0x1b7d7c4b03b679b2,0xb3f70f9b23f3b60,0x7530df63b758f613,0x2cd5f67fd6ab8366,0x601b7c4b03b6cd66,0x74bf10016f79b61b,0x9b3b774b092f7fc,0x8c60bb0030f0016,0xc693f0fc7fc4b93f,0x4b0e03b4b70d5f7f,0xfc4e061b7767c077,0x64e0660079092f0,0x93f0fc5e0fc0093f,0xe6084f0d5f0fc0,0xbeb16c9b00fe5450,0x1ab9b49b29b2b109,0x9b26f19b19bfa1df,0xbc4fc4fdc19b6d9b,0xe7f9b70fdcc4f9b3,0x470f9b1b70fe1f7c,0xc2aca2fe0f2452b2,0xf6b328bbb26b0b34,0x70eb5c3fe0df4764,0xb7c26b3b6b3844c2,0xe6f2024c20203e21,0x1df2208d0e202028,0x2d2720a03281d78,0x8383b0a0a003836f,0xac25252b241b3828,0xc04b03204c2046b0,0x4179b3b32551e29e,0x26beba6b5c3b6b2d,0xfac2388340e21bcb,0xc2429fecbb22332d,0xb70cbb9b32202a04,0xebaa5cb2fabb2d08,0x340e211fbbbb0e2a,0x9f13c422df8b2388,0x8b68bbb04b04c743,0xf060df72d07fc077,0xcbb36f8beba75c30,0xf7160df788742278,0xb3344c17f0e3d02d,0x87fd8abab88bbb3f,0x83bfb7d0df88d7f8,0x32f88701b7c3eb5c,0x7d4c5b1b8c334238,0x28ab911f01b4b034,0xb2d888c1b57f9323,0xfb5cfb882ffb1b79,0x38853f885d1b3eba,0xeb4fe0df72d42442,0xb5c844c447c1df14,0x9feb2d5c88bb8b0e,0xcd7f82d82d741f09,0xc0c45c3beb460df5,0x80c1b884e4f0ceb5,0xe4554eb4554550e4,0x1df200ebeb6c5c80,0xb5c88ab8440c0cf9,0xbeb6b5c88440c10e,0xb887c40ceb5c45c3,0x47bf8b458b0e40c1,0xc448c1df3b6bf4eb,0xb8b00ebeb6c5c844,0xc88ab8440c0c42fb,0x8440cf7fbb8b0eb5,0xc45c3beb850df5c8,0xb887c446f0ceb5c0,0x1e5ab5ab545480c1,0xf303eb36c36e5e0f,0x9b2b3ab343230a1d,0xbf1ff1fdc2e319b1,0x5646331b337c3e33,0xb9b63b1e648f9b56,0x8c606eb66c67d665,0xb68c3e6ab64626ab,0xe67c4e63b3e69b9,0xf34eb4345344661b,0xebeb6c5c844c44a5,0xb40c0c1a1dfbb300,0x40c8b0eb5c88ab8a,0xc45c3bebfb5c0e84,0xc1b887c430ceb5c0,0x51e050504055480,0x60071e02b0e0550e,0x60ab040e0eb06c06,0x42b44005d007c7e0,0xe438f2b42b42b2b4,0xe2f427000b0b02b0,0x227700eb0b6c0773,0x4030f00b077ab344,0x454428c607c400b0,0xc25454455454554,0x6c23374279baa2b2,0x32ab228fbb202eb2,0x37c42233a423b0ea,0x2b2b442b0e4221b3,0xb2b0e45af2b42b4,0xb773422e2f77dd0b,0x344527707eb0b6c0,0xb0b40b3b0e0b77ab,0x4421b281df37c420,0x2201f5254a2fe0f2,0xb5c32e2f72dd354f,0x840e201f0525002e,0xb1d49323b6b6b0b3,0x49cb7ca2fe0f4431,0x8bbb7cdd942b444c,0xbb07ceb5c8b47bf4,0x80e4381df48b448b,0x4940b40b4cb97c8b,0x434f34daf5d7c1d]) (by decide +kernel)
def cx10_1:=decD16 cap_WS 512 10 [[0x10a0602810063801006,0x1400602810063801006,0xc05068103c0301006,0xc05570103c0301006,0xc05448103c0301006,0x6406028103c0301006,0x6298103c0301006,0xa0030103c0301006,0x602811b60301006,0x602811820301006,0x602811b80301006,0x602811100301006,0x640602811100301006,0x602811ba0301006,0x602aa0080301006,0x602888080301006],[0x3088080301006,0x60288c080301006,0xc0544834080301006,0xca902834080301006,0xc5302834080301006,0x640602834080301006,0x10a0602834080301006,0x1400602834080301006,0xc0544890080301006,0x644890080301006,0x602890080301006,0x3090080301006,0x602ab8080301006,0x602a60080301006,0x544914080301006,0xcd202a24080301006],[0xc5302a24080301006,0x1a60602a24080301006,0x10a0602a24080301006,0x1400602a24080301006,0x6029f4080301006,0x31f4080301006,0x60289c080301006,0x64060289c080301006,0x309c080301006,0x320309c080301006,0x602b78080301006,0xb003014080301006,0xdf03014080301006,0x9103014080301006,0xc503014080301006,0x6503014080301006]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl10_1:LevelM16 cap_T cx10_1:=capStepF cl9 (decHints cap_P 2559 [0xf91b8ca2fe0f70f3,0xc1bdd595434f7dd4,0x1b05d4b0748f34f8,0x1b59566934fab839,0xb90b90b360df82f9,0xf0e4253f334f5d1,0x42b4434c440fa2fe,0x3448b0eb5c40e3dd,0x3bf1f0e43433abab,0xf347c431b7c340b4,0x45052b040001f202,0xf9b3b10320a3f020,0x30eb005c3b0e0201,0x388342021b00f40,0xcf020e2f432df01f,0xb0e032022e022402,0x1b1d0e00c30eb5c3,0x10722df9b0384202,0x7003c01f402e1df0,0x5c30f0e0636ffc00,0x81df8c1d0060eb00,0xdfe02df068864206,0xd34363e1df1e3f02,0x663cd882c367373f,0x87730308abeb5c3b,0x4944230e8601b1d8,0x4000f01d404c04eb,0xd000f0e0eb5c8442,0xcebeb5c88446f0c1,0x5c40c5c00feb01d5,0xc0c2d0df81d1e8eb,0x404c04eb4340c40,0xe81e0eb5c424840,0xbeb05cebeb5c430c,0x1b0e8ab845ceb5c3,0x5044eb4541b0c40c,0xeb5c84454050450,0x6c5c8844c0c0070e,0xc45c30feb05cebeb,0x88ab844c40c0ceb5,0x44c40c8c8844c40c,0x403b04505044eb47,0xc70070e0eb5c80e,0x5cebeb6c5c884e4f,0xc0ceb5c45c3beb0,0xc1b88440c88ab844,0xab0ab040e05540,0xf31e072e00e50e05,0x30f0e0eb06c0323,0x7c002b7d0ab044e,0xe07e1f023f037d0,0xe0660e03b0050504,0xe600fc0700ab0ab2,0x44e03b0e0eb06c00,0x70e06007c0060ab0,0xd7e1f63b8e1df613,0xcd662c767ab6ab6f,0x67c6ab834b03b0e6,0xeb4340ecf75b6776,0xb5c80e4004505044,0xc5c0e840c0070e0e,0xc45c3beb05cebeb6,0xc88ab8ab40c0ceb5,0xbf2b440c0c0e8440,0xb2b4495f2b442b41,0x4f0b0b2b0e4595f2,0xe0b134271511c3f7,0xeb0b6c0b6c0bf4f0,0x12f93ec420b0b40b,0xb81df34456f20bf2,0xf462df42d9f1abab,0xe54455454554562d,0x5cf0a0549d054541,0xb0a03376f42270e2,0xc030a420eb26c03,0xb30cb49f420cb2b2,0xe52df2342232ab21,0xdf27cf35f60faae5,0x3b60f60fa8cf3f81,0xb9cf3cb19f2fb3a2,0x2b4f52dfd52df321,0x4e8fcb2b442b4a6f,0xb404c445e8f2b2b4,0x94fbafec9cb00b02,0xcb00e0b02af34279,0xb40eb0b6c0b6c0,0xcb0cb400f2f8f00b,0xacf3445519f2c0f9,0xf4c30df247f9abab,0x14b011a52df952d,0x14b1603c5152b14,0x10f4f91726f1192f,0xb12fec4b0b104bad,0x107cf5cf15752b12,0x119c3143af2113d6,0x40414112df1532df,0x9b3b0af140442b3e,0xc05c3b02c2d4176d,0xf411b43b0cb40eb5,0x8810e4491df41476,0xb440494632df1431,0xcb940442b0e44c47,0xdf0046bf8be7fec,0xb404eb5c05ccb75,0x49f49c0fcb00f404,0x34698890e42b42b4,0x622f0e1732df949c,0x52b149c6144f631c,0x39c2c717113bfd51,0xb01cb7f163b50fcd,0xc88cf3113b01bcb4,0xc57559f119cabab9,0x93c832df14bcf129,0x2b6467d603c034b0,0x1b16970f12f1b565,0xb0b604b4b66082f6,0xf39ef0df30c0f1b4,0x5abab2b6abab689c,0x440f4932df94256,0xb0442b443444c0e4,0xc05c3b04338b70f3,0x3cb401bcb0404eb5,0x31e43433abab3434,0xae1dfa32df40f02f,0x2e7fc07713c7213c,0x8d8d7a704b030f8d,0x8cbb8b681dfbb8b0,0xb8be5f73377078b6,0x8d77212df7b22df8,0x3c772713c7af198d,0xe8d2e7fc84f2e71,0x8d778d7a78d8d30f,0xc9e5fbb8b681df8d,0xdf7779f3778be5f8,0x22312df7c22df922,0xe20225242cbf2020,0x337022720c270a00,0xa020eb26c03b0a0,0x69f020bb42f20c03,0x2302232ab21b30bb,0xdf3af26b272d22df,0x3727d3f7a30e2de1,0x6f2fb3a23b8d8da7,0xa22df321b89f3bbf,0xf104b0e2f72e22df,0x4b4b032025742bb,0x50df077302d27270,0x4b0e0eb4b6c03b04,0x2721b60bb00770c0,0x22df70277ab3408d,0xc6fec9bb06b08b28,0x42f0324c0258b42,0x278b0c8bbb8ba4f,0x6c0b2f042fbb08b3,0x42f00eb42f6c42f,0xb0bb01d2781df0fb,0xf3408d2f6f211f9b,0xdf257f8bababe91d,0x77622df522df0260,0x7373d3d64af161c6,0x1e76fc67677613c7,0x7f71e630f6550df6,0x6bb8b68c661c677b,0x22df3d8779f3773d,0x1540af0df412df73,0x1014cfc0e0bc9d0,0xbb4c00eb5c05c30f,0x8144020142018c00,0xecbb612df1064c18,0x8b93f1e094c8b40,0xc05cb2f0bb8b0f7f,0xfbb1d0e0ad0e0eb5,0x42f08b469f08b11,0x8b03d6068b888b44,0xbc5154197f1712df,0x3ffc611cdf0df63d,0x1c0b10b30f9713d2,0xd4321108c7dbb4b0,0x23f5573313dabab3,0x912df103a1df12bf,0x64b167d93612f8c,0xff0df68c71e6d5f,0x1f8c4bad604b4b66,0xbab6889f3953f601,0x2df906767abab66a,0xdfc1e03c4c8b40a1,0xb5c05c30f008b3d3,0x308bbb008cbb1e0e,0x440308b3dabab3d4,0x4554b12df8b02f60,0xc8454bcab8445545,0x2870e22bf9baa84b,0x8eb26c23b0ea0e84,0x428cb37f2020e842,0x4882b8ab81b887c8,0xfa58bc7e5502df28,0x96f23a1dfb3f560d,0x60df560dfa420df8,0xf8cb68f2fb8a23b5,0x2df402df381b420d,0x2852422f1df3e260,0x2cab80c879baa1e8,0x6c23b0ea882c8828,0xea1df2021e828eb2,0x8ab81b887c8828bb,0xe33f1df3002df23e,0x2c832cab87fd3280,0xfba83fb33bfbcd88,0xb875b1b7c83bb8b3,0x2df31e832f0e8aba,0x4f1dfbcf26b27210,0x2c32f2716f7a3822,0x8a23ba7fa7fa32f8,0x1b32f8bb9a1df2fb,0x3773202dfef1df38,0xfb772338336cf131,0x32f82c32f30e7fd7,0xfb33ba7fa7ffbcd8,0x2f8bb8b377afbfb8,0xdf332f877ecf71b3,0x26202022302dfff1,0x60a07d0e828bc524,0xc03b0a00e82870e2,0x5dab80c8a1e8eb26,0x2e8ab81b0e85d0e8,0xd1df2b2b4df1df2,0xb1e4dcf2b42b4e0f,0x2170f0b0bab2b442,0xb3b0e0bab351e34,0x37c42eb0b6c0e0b4,0x22422d9f3031b7d3,0xb42b42b0e46a1df3,0xb2b447d2b1e461b2,0x37d323f342600b0a,0xb7d04030f00b070e,0x7c40eb0b6c00b0,0x23f21bab3001b7d3,0x41d1df2b0e4227d4,0x44bc4c4475f2b42b,0xf70f0b0bab2b442b,0xb0e0b70e30e84886,0x38eb0b6c0b0e8483,0xb47f3031b7d887c4,0xfab45388402f0e8c,0xdf63b604b01cf70,0x604b056467d660b3,0xb060ab3e6070f68c,0xeb4b6c04b4b0e03,0x61bab6001b6007c0,0xf1df323232402606,0xffba5342884c889,0xaab80c1e82c888b7,0x8eb36c32e83bfbfb,0xbb57f3031b887c83,0xab832f30e802f0e8]) (by decide +kernel)
def cx10_2:=decD16 cap_WS 512 10 [[0xe003014080301006,0x1c28503014080301006,0x1648503014080301006,0xb203014080301006,0x320301408031c006,0x3203015120401806,0x602810062e0121e,0x60283408030121e,0x6028340803011ee,0x602834080301062,0x301408031700a,0x602a48081e0180a,0x602834081e0180a,0x60283444040180a,0x303444040180a,0x301524040180a],[0x283488040180a,0x602a241a040180a,0x6548141a040180a,0x6298141a040180a,0x32030141a040180a,0x85030141a040180a,0xa0030141a040180a,0xc05448100602008ed,0x6028100602008ed,0x60281006020091d,0x60283408030111d,0x301408030111d]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl10_2:LevelM16 cap_T cx10_2:=capStepF cl9 (decHints cap_P 1226 [0x53427d1e86303032,0xb06070e32e8604b0,0x5d88eb36c04b1e83,0x3e81bab80c81b0e8,0x7d6bc61b8c97f9ab,0x61b970f168c1b663,0x1b4b6606dc0e682f,0xc8b9f939353f365d,0x8c1bfd93167d61b8,0x60df0e682f61b0e6,0x53f665d1b4b66066,0x161c6778c9f938b6,0xd7657473d613c8af,0x6660df6760e71b6f,0xb76c76c0e61c630f,0x7273d61b66bb8b6e,0x322f13a2f134727f,0x7e0f74334f0e3e3f,0xfab732c730e7fd0e,0xf1f7abab2b77bf0d,0x38b33bf50dff50df,0x34f37c8b3dd7734f,0x61c6773334f3771b,0x3d61f3f0e7cf1df1,0xd77630f6c40df677,0x6bb8b64b70e61c6f,0x762c1e7fc706d5f6,0xd3d67abab0e7cdab,0xf9b68e0022df1e73,0x6600fc04bf0e010,0xe03b0e0660e03b1e,0x7f0e06ae01b007c3,0x660010f88f61f08,0xe6067f0e07b9e,0x4b10dcc32dfb32df,0x1c5f98f95f1088f,0xf188f1dcd8f16d2f,0xd2f6d1ab1df1e5e9,0x4fdc0e5c4fc4fdc1,0xcb1dfbb1dfc4fdcc,0xd2f3e5db1dfd2f7b,0x4b6b00d32df5a8f,0x5acc5f2c6fdb29f0,0xf39f0cc09f1df362,0x32d07c1df0acab1d,0xccc7f00c7f017f,0x5b07b0e6f0cc0c7f,0x62f2ac3cf3007f2,0x4b055f32dfe32df,0xe505058f601af77f,0xe03b0860df05500,0xcf3e061b607c004b,0x3b4e03302022002,0x20201b001d3e036e,0xbbf2e0b52df20e02,0x30e6f001fbb1df00,0x6f0e031f0e06ee06,0x2df142df0e06630d,0xfc5f26d1df0cc024,0xf007f20e51f1df6a,0xb6b0e060f0b8f3c8,0xcc060f0dc05504,0xf0d6f07be8f4d1df,0xaf1df3625b07b08,0xf0cf090f20e59d05,0xc442df5262df062d,0x5bff9f66f67f60fd,0xf60fdc18f90f0e5,0x6f60fdc0e560fdc6,0xf90ffbf90f7bfafd,0x5362df162df0e53b,0x552e1df04b0542df,0x50df03e1df30d0f2,0x5504b0e0503b09,0x2550551b607bd0f,0x1df61c6c52df5d0f,0xf65b3cf559c9c66e,0xe61c60e50e6340d,0x52df9c0e59c67b5b,0x87f04b4b0642df58,0xf16039f1e9f161f0,0xf5f072f0f5f0cf1d,0xe04b4b0df5f004b,0x5195f14d60db004b,0x16e1df6066f6d1df,0xde1dfcbf7afae1df,0xf068af19c64af600,0xdf122dfd42df742d,0xf016d1000af00222,0x44e02c15b2d07c1d,0xf1e04007b41e0400,0x15b5b044e1df04c8,0xf42df842df046040,0x409cb1dfdb07b0e0,0xdf0e05b6048c1df0,0x40d1e041e07b0a50,0x8f0bd07b031f3e0,0x46095b604e8f04,0x6052df942df049c6,0x22f11cf1df16fd1c,0xdf6cd69c62c117f,0xe61c61c760df6676,0x100e67b5b64b1c00,0x19c9c6118fb8f8af,0xf1df9c9c6517e1df,0x14f1df6cf2f1df3,0xd604b0252dfa42df,0x8af2e605b9db1df4,0xb0e04b609d0df060,0xbd004b4b0d6004b4,0x53e60fbf5b4cf600,0x352dfb42df006606,0x9c9c34040fa8f1e0,0xe042e045e04a5f0,0x9c340cf0041e07b4,0xdf02f60e04abf09c,0x9adadee7452dfc42,0x3c77902df7122df1,0xd7ad70ead6e713d1,0x3d8be02df1ead77a,0x1e7312df212df779,0xdf78b3d77412df3d,0x12dfad7f12df7b02,0x12df512df7012dfe,0x2dfc12df812df7d,0x112df802dfadad77,0xd612dfa02df222df,0xc02dfad7ad912df3,0xd022df73d7d02df7,0xf3d712dff02df4ea,0xb1e5b12df3da12d,0x55f22df2b3e52b55,0x55032df2b50b0d2b,0xb559c2b55132df2b,0x2df532df232df0d0,0xb832df9c632df33,0x32df0d0b0d0b0d0d,0xf9c932df9c732df4,0xb32df0d0dae5a32d,0x2df55d32df5742df,0xda42df9c842dfe3,0xdf1e0d550d50d50e,0x42df9c7b942df142,0x1e5542df442df55b,0xc42df9c55642df9c,0xdf752df0d5042df5,0xf5652dfe42df5342,0x2df0d0d552df152d,0x42dff32dfd42dfc3,0x42df4e0d252df9cf,0xf9c352df9c052df2,0x452d]) (by decide +kernel)
def cx10:List (List EntM):=(cx10_0 ++ (cx10_1 ++ cx10_2))
theorem cl10:LevelM16 cap_T cx10:=(LevelM16_append cl10_0 (LevelM16_append cl10_1 cl10_2))
def cx11:=decD16 cap_WS 512 11 [[0x602810060200a6e,0x602810060200b3e,0x602810060200a3a,0x602810060243806,0x60281006020c006,0x602810063801006,0x6028103c0301006,0x602834080301006,0x602a24080301006,0x669014080301006,0x654814080301006,0x629814080301006,0xd303014080301006,0x3203014080301006,0x8503014080301006,0xa003014080301006],[0x30141a040180a]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem cl11:LevelM16 cap_T cx11:=capStepF cl10 (decHints cap_P 956 [0xf2b2b40b05f2b6c4,0xe6f2bab40c42b486,0x2b42b4e0fd4f2b2b,0xf63f0b0b2b0e4a3f,0xb3b0e0bf3f342f2,0x21b54f37c420b0b4,0xb2b6c449f2b2b44,0xf7d2bab40c4c42b4,0xe464f0e2b42b407,0xe3f34244f00b02b,0x7c400b04030f00b,0x6c49cf2b2b4428c6,0x6fcb2b2b40ba1f2b,0x4a4f2b43cf2bab49,0x49d0c2b484f2b42b,0xf842b3f35f0b0b2b,0xb80b40b3b0e0b16,0xdf81bc3f87c4d3f2,0xdf38f536f2b04420,0x46f04b0e4f63f0d1,0x6c07bf6035f5af3b,0xab00c094f0620df0,0x78f48f6bf4b029f6,0x620df0f7f6026ffc,0x1b607c004b0e03b0,0x6b2381df2522b206,0xc2384c0c2a6ff8f2,0x681df94f2510dfa6,0xdfa39f3ab888fbb,0xc56f0c781df26f51,0xdf510dfaecf82d0,0xdf8510df0c23b51,0x1b0bf87c0c1cf251,0xe0fd4f2b2b0c32f8,0xa4f2b552ba2f0b2b,0xdf7e4fdd70b552b5,0x56c0b77f734f7381,0xb50c58cf0e576f0e,0xbe10dfe10df0b55a,0xfe10df0be10df0b3,0xb2af34f7cacf491d,0x4b0491df259f34f1,0xaf0faf1d1df522b0,0x4b0380cd3f2d6f3,0xcf2f6f057fbcf94f,0x110df06c079f80c1,0x84b80c03b0110df0,0x81d0c69f0c17f3ab,0x55a3f2b89f0c81b6,0x2b64f2b2b50b0d2b,0xf0d0b559c2b5584f,0xf55281df568f3b46,0xd0b27f9c9a1dff8,0xd0b556c56c0b3b0d,0xf9ccbb9f3af0d0b0,0xc56a1df28f551bc9,0xf537f9c55abab550,0x68f44fadad7f2f3b,0x67fb3f572b74f66f,0x48f6bfad7ad98f3d,0x8f73d7781dffc78f,0x6cad6cad30f0ead5,0xf3dbb87ff6f2ead7,0x9ffa1dfea1df8cf9,0xabab4bf3d0c747fd,0x4fbf18fc5f3da5f7,0xc2b4554af0dfeb45,0xc67f0eb5cbc849d0,0x880c4b81df0c44c0,0x5c45c3beb720df5c,0x7c4c40ceb5c0c46c,0xc1b880c4e91df0c,0x4eb4740c4ab0c4c4,0xc42b0e46af9a1df,0x56f0c700afeb5c84,0xb910df5c2c882d0c,0xb5c0c46c5c45c3be,0xc4f91df0c7c40ce,0xf40c4ab0c40c1b88,0x5bfcbb9f7c4eb4ac,0xeb5c840c42b44c44,0x19f0c40cbb87f7c0,0xeb900df7c5c880c4,0x46c0c6c5c0c45ccb,0x81d0c69f0ceb5c0c,0xbab0c0c480c5d87c,0xb97f0b2b552b0c4a,0xf0df0eabbc82b552,0x8398f7bf220df0bd,0xf0b555cf5ab23fab,0xab80b3b220df220d,0xabab7c83556c0bab,0x3fab550a1df51b7d,0x8bb1df5ab1df5ab2,0x10dfb7f77f7f3f0c,0xab816fb8f27fe3ff,0xffd7b7f572bbafab,0xeab2c8ecf58f7f7,0xbf10dff10dfb7fcd,0xf76cb7fabab8b7f3,0x1babab7c879ff10d,0xeaba5f71a1df2bf,0xa8fe9fcb1dfdb1df,0xf8c61c62af54f0c8,0xdabab8c3fc8f1bc9,0x1b61c657c1df2b67,0xcf6abab80bf8cf9f,0x10df1b6a5f8c1df7,0xc10dfabab8682f6c,0xc10df66cc10df6c6,0xbab53f0eab5d81b6,0x4eb459f40c81af6a,0xb4abab4c4408f37f,0xb40cc5f0eb5c0c42,0xf5c0c4f81df0c0ea,0xbab0c45c3beb320d,0x7c489f0c0c46c5ca,0xc43a1df0c1babab,0x5af0d0d02f0eab7c,0xf9c6afa6f51bf66f,0xbfd6f1e0d52e0db8,0x4d1df95fc8f9c7b5,0xcf08f9c56d1df9c5,0x2cf0]) (by decide +kernel)
def cx12:List (List EntM):=[[([0, 1, 2, 3, 4, 5].map xN, 10, 2)]]
set_option maxHeartbeats 0 in
theorem cl12:LevelM16 cap_T cx12:=capStepF cl11 (decHints cap_P 32 [0xe3ff2f6c6ca3f63f,0x6cb3fab74ff3f84f,0xab35fd4f64f54f6c,0x44f1e6c3b0e6c16f,0x4fab1bc3fab7cd3f,0xa]) (by decide +kernel)
theorem cap_root:LevelM cap_T [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]:=by
  intro e he; rcases List.mem_singleton.mp he with rfl
  exact cl12 _ (List.mem_singleton_self _) _ (List.mem_singleton_self _)
def T_raw:Nat:=cap_T
def wit:Circuit:=⟨[⟨.or, [0,3]⟩,⟨.or, [1,6]⟩,⟨.or, [1,5]⟩,⟨.and, [4,5]⟩,⟨.not, [7]⟩,⟨.not, [9]⟩,⟨.and, [4,6]⟩,⟨.and, [8,11]⟩,⟨.or, [3,12]⟩,⟨.and, [13,14]⟩,⟨.or, [10,15]⟩,⟨.and, [2,3]⟩,⟨.or, [16,17]⟩], 18⟩
theorem wit_legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok:∀ x:Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x:=witOK_sound wit_legal (by decide +kernel)
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13:=⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t):13 ≤ t:=by
  by_contra! hlt; exact lowerSplit (T:=T_raw) (Tp:=stop_T) (V:=13) (Lf:=10) (p0:=0) (p1:=1) (p2:=11) (p3:=59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) (by decide) cap_root h hlt
end PEqualNP.Outside.V_meta_128084__k13_aux
theorem PEqualNP.Outside.V_meta_128084__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17298888096424262673 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17298888096424262673 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t):=
  ⟨PEqualNP.Outside.V_meta_128084__k13_aux.upper, PEqualNP.Outside.V_meta_128084__k13_aux.lower⟩
