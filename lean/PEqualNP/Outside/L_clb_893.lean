import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_893_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def stp (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl stp w

def legal (t : Bool) (op : GateOp) : Prop :=
  op = .and ∨ op = .or ∨ (t = true ∧ op = .not)

def ok (t : Bool) (gs : List Gate) : Prop :=
  ∀ g ∈ gs, legal t g.op ∧ g.inputs.length ≤ 2

lemma okAppend {t : Bool} {gs hs : List Gate} (h : ok t gs) (h' : ok t hs) :
    ok t (gs ++ hs) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h g hg
  · exact h' g hg

lemma ok_mono {gs : List Gate} (h : ok false gs) : ok true gs := by
  intro g hg
  obtain ⟨hl, hl2⟩ := h g hg
  rcases hl with hop | hop | ⟨hf, _⟩
  · exact ⟨Or.inl hop, hl2⟩
  · exact ⟨Or.inr (Or.inl hop), hl2⟩
  · cases hf

lemma ok_false_iff_monotone2 {C : Circuit} : ok false C.gates ↔ Monotone2 C := by
  constructor
  · intro h g hg
    obtain ⟨hl, hl2⟩ := h g hg
    rcases hl with hop | hop | ⟨hf, _⟩
    · rw [hop]; exact ⟨by simp, hl2⟩
    · rw [hop]; exact ⟨by simp, hl2⟩
    · cases hf
  · intro h g hg
    obtain ⟨hl, hl2⟩ := h g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with hop | hop
    · exact ⟨Or.inl hop, hl2⟩
    · exact ⟨Or.inr (Or.inl hop), hl2⟩

lemma fanInTwo_imp_ok_true {C : Circuit} (h : FanInTwo C) : ok true C.gates := by
  intro g hg
  obtain ⟨hl, hl2⟩ := h g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with hop | hop | hop
  · exact ⟨Or.inl hop, hl2⟩
  · exact ⟨Or.inr (Or.inl hop), hl2⟩
  · exact ⟨Or.inr (Or.inr ⟨rfl, hop⟩), hl2⟩

lemma ok_true_imp_fanInTwo {C : Circuit} (h : ok true C.gates) : FanInTwo C := by
  intro g hg
  obtain ⟨hl, hl2⟩ := h g hg
  rcases hl with hop | hop | ⟨_, hop⟩
  · rw [hop]; exact ⟨by simp, hl2⟩
  · rw [hop]; exact ⟨by simp, hl2⟩
  · rw [hop]; exact ⟨by simp, hl2⟩

lemma runAppend (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by
  simp [run]

lemma runLength (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (w ++ [_])).length = _
    rw [ih]
    simp
    omega

lemma runOld (gs : List Gate) (w : List Bool) {j : ℕ} (hj : j < w.length) :
    (run gs w).getD j false = w.getD j false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [_])).getD j false = _
    rw [ih (w ++ [_]) (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

lemma appRead {α : Type*} (s : List α) (d b : α) (j : ℕ) :
    (s ++ [b]).getD j d = if j = s.length then b else s.getD j d := by
  by_cases hj : j < s.length
  · rw [List.getD_append _ _ _ _ hj]
    simp [Nat.ne_of_lt hj]
  · have h := Nat.le_of_not_gt hj
    by_cases h' : j = s.length
    · simp [h', List.getD_eq_getElem?_getD]
    · have hl : (s ++ [b]).length ≤ j := by simp; omega
      simp [h', List.getD_eq_getElem?_getD, List.getElem?_eq_none h, List.getElem?_eq_none hl]

def Grows (t : Bool) (c d : List Gate) (k : ℕ) : Prop :=
  ∃ r, d = c ++ r ∧ ok t r ∧ r.length ≤ k

lemma idle {t : Bool} (c : List Gate) (k : ℕ) : Grows t c c k :=
  ⟨[], by simp, fun _ hg => by simp at hg, by simp⟩

lemma compose {t : Bool} {c d e : List Gate} {k l m : ℕ}
    (h : Grows t c d k) (h' : Grows t d e l) (hle : k + l ≤ m) : Grows t c e m := by
  obtain ⟨r, rfl, hr, hk⟩ := h
  obtain ⟨s, rfl, hs, hl⟩ := h'
  exact ⟨r ++ s, by simp, okAppend hr hs, by simp; omega⟩

lemma Grows.weaken {c d : List Gate} {k : ℕ} (h : Grows false c d k) : Grows true c d k := by
  obtain ⟨r, rfl, hr, hk⟩ := h
  exact ⟨r, rfl, ok_mono hr, hk⟩

lemma Grows.mono_bound {t : Bool} {c d : List Gate} {k k' : ℕ}
    (h : Grows t c d k) (hle : k ≤ k') : Grows t c d k' := by
  obtain ⟨r, rfl, hr, hk⟩ := h
  exact ⟨r, rfl, hr, hk.trans hle⟩

lemma ok_of_grows_nil {t : Bool} {d : List Gate} {k : ℕ}
    (h : Grows t [] d k) : ok t d ∧ d.length ≤ k := by
  obtain ⟨r, rfl, hr, hk⟩ := h
  simpa using ⟨hr, hk⟩

def Read {α : Type} {m : ℕ} (I : α → Fin m → Bool) (c : List Gate) (f : α → Bool) : Prop :=
  ∃ j, ∀ x, (run c (List.ofFn (I x))).getD j false = f x

lemma Read.lift {α : Type} {m : ℕ} {t : Bool} {c d : List Gate} {k : ℕ}
    {I : α → Fin m → Bool} {f : α → Bool} (h : Read I c f) (hd : Grows t c d k) :
    Read I d f := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨r, rfl, _, _⟩ := hd
  by_cases hlt : j < m + c.length
  · refine ⟨j, fun x => ?_⟩
    rw [runAppend, runOld _ _ (by simpa [runLength] using hlt), hj]
  · refine ⟨m + (c ++ r).length, fun x => ?_⟩
    rw [← hj x]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [runLength, List.length_ofFn])]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [runLength, List.length_ofFn]; omega)]

lemma zeroRead {α : Type} {m : ℕ} (I : α → Fin m → Bool) (c : List Gate) :
    Read I c (fun _ => false) :=
  ⟨m + c.length, fun x => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [runLength])]
    rfl⟩

lemma inputRead {α : Type} {m : ℕ} (I : α → Fin m → Bool) (j : Fin m) :
    Read I [] (fun x => I x j) :=
  ⟨j, fun x => by simp [run, List.getD_eq_getElem?_getD]⟩

lemma emit {α : Type} {m : ℕ} {t : Bool} (I : α → Fin m → Bool) (c : List Gate) (g : Gate)
    (hg : legal t g.op ∧ g.inputs.length ≤ 2) (f : α → Bool)
    (hf : ∀ x, g.op.eval (g.inputs.map fun j => (run c (List.ofFn (I x))).getD j false) = f x) :
    ∃ d, Grows t c d 1 ∧ Read I d f := by
  refine ⟨c ++ [g], ⟨[g], rfl, fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hg, by simp⟩,
    m + c.length, fun x => ?_⟩
  rw [runAppend]
  change (stp (run c (List.ofFn (I x))) g).getD (m + c.length) false = f x
  unfold stp
  rw [appRead]
  simpa [runLength] using hf x

lemma applyGate {α : Type} {m : ℕ} {t : Bool} {c : List Gate} {I : α → Fin m → Bool}
    (op : GateOp) (ho : legal t op) (fs : List (α → Bool)) (hl : fs.length ≤ 2)
    (hf : ∀ f ∈ fs, Read I c f) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => op.eval (fs.map fun f => f x)) := by
  classical
  let idx (f : α → Bool) := if h : Read I c f then Classical.choose h else 0
  apply emit I c ⟨op, fs.map idx⟩ ⟨ho, by simpa using hl⟩
  intro x
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro f h
  simpa [idx, hf f h] using Classical.choose_spec (hf f h) x

lemma trueGate {α : Type} {m : ℕ} {t : Bool} (I : α → Fin m → Bool) (c : List Gate) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun _ => true) :=
  emit I c ⟨.and, []⟩ ⟨Or.inl rfl, by simp⟩ _ (fun _ => rfl)

lemma falseGate {α : Type} {m : ℕ} {t : Bool} (I : α → Fin m → Bool) (c : List Gate) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun _ => false) :=
  emit I c ⟨.or, []⟩ ⟨Or.inr (Or.inl rfl), by simp⟩ _ (fun _ => rfl)

lemma andGate {α : Type} {m : ℕ} {t : Bool} {c : List Gate} {I : α → Fin m → Bool}
    {f g : α → Bool} (hf : Read I c f) (hg : Read I c g) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => f x && g x) := by
  obtain ⟨j, hj⟩ := hf
  obtain ⟨k, hk⟩ := hg
  exact emit I c ⟨.and, [j, k]⟩ ⟨Or.inl rfl, by simp⟩ _ (fun x => by
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true, hj, hk])

lemma orGate {α : Type} {m : ℕ} {t : Bool} {c : List Gate} {I : α → Fin m → Bool}
    {f g : α → Bool} (hf : Read I c f) (hg : Read I c g) :
    ∃ d, Grows t c d 1 ∧ Read I d (fun x => f x || g x) := by
  obtain ⟨j, hj⟩ := hf
  obtain ⟨k, hk⟩ := hg
  exact emit I c ⟨.or, [j, k]⟩ ⟨Or.inr (Or.inl rfl), by simp⟩ _ (fun x => by
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, hj, hk])

lemma ofFnReads {α : Type} {m n : ℕ} {c : List Gate} {I : α → Fin m → Bool}
    (f : α → Fin n → Bool) (h : ∀ j, Read I c (fun x => f x j)) (k : ℕ) :
    Read I c (fun x => (List.ofFn (f x)).getD k false) := by
  by_cases hk : k < n
  · simpa [List.getD_eq_getElem?_getD, hk] using h ⟨k, hk⟩
  · simpa [List.getD_eq_getElem?_getD, hk] using zeroRead I c

lemma sim {α : Type} {m : ℕ} {t : Bool} (I : α → Fin m → Bool) (gs : List Gate) (hg : ok t gs)
    (c : List Gate) (w : α → List Bool) (l : ℕ) (hl : ∀ x, (w x).length = l)
    (hw : ∀ j, Read I c (fun x => (w x).getD j false)) :
    ∃ d, Grows t c d gs.length ∧ ∀ j, Read I d (fun x => (run gs (w x)).getD j false) := by
  induction gs generalizing c w l with
  | nil => exact ⟨c, idle c _, hw⟩
  | cons g gs ih =>
    let v := fun x => g.op.eval (g.inputs.map fun j => (w x).getD j false)
    have hg' := hg g (by simp)
    obtain ⟨e, he, hv⟩ := applyGate g.op hg'.1 (g.inputs.map fun j x => (w x).getD j false)
      (by simpa using hg'.2) (fun _ h => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
        exact hw j)
    have hr : Read I e v := by simpa [v, List.map_map, Function.comp_def] using hv
    obtain ⟨d, hd, h⟩ := ih (fun q hq => hg q (by simp [hq])) e (fun x => w x ++ [v x])
      (l + 1) (by simp [hl]) (fun j => by
        by_cases hj : j = l
        · simpa only [appRead, hl, hj, ite_true] using hr
        · simpa only [appRead, hl, ite_eq_right_iff.mpr (fun h => (hj h).elim)] using (hw j).lift he)
    exact ⟨d, compose he hd (by simp; omega), h⟩

lemma batch {t : Bool} {γ : Type} [DecidableEq γ] (s : Finset γ) (c : List Gate) (k : ℕ)
    (P : List Gate → γ → Prop)
    (liftP : ∀ {a b : List Gate} {l : ℕ} {i : γ}, P a i → Grows t a b l → P b i)
    (one : ∀ i ∈ s, ∀ (d : List Gate) (l : ℕ), Grows t c d l → ∃ e, Grows t d e k ∧ P e i) :
    ∃ e, Grows t c e (s.card * k) ∧ ∀ i ∈ s, P e i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨c, idle c _, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d, hd, hp⟩ := ih (fun i hi => one i (Finset.mem_insert_of_mem hi))
    obtain ⟨e, he, hq⟩ := one a (Finset.mem_insert_self _ _) d _ hd
    refine ⟨e, compose hd he (by simp [ha, Nat.add_mul]), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hq
    · exact liftP (hp i hi) he

lemma lookup {xs ys : List Bool} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    xs.getD i false ≤ ys.getD i false := by
  induction h generalizing i with
  | nil => exact le_rfl
  | cons hab _ ih =>
    cases i with
    | zero => exact hab
    | succ i => exact ih i

lemma ofFn_mono {n : ℕ} {x y : Fin n → Bool} (h : ∀ i, x i ≤ y i) :
    List.Forall₂ (· ≤ ·) (List.ofFn x) (List.ofFn y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (ih (fun i => h i.succ))

lemma all_mono {xs ys : List Bool} (h : List.Forall₂ (· ≤ ·) xs ys) :
    xs.all id ≤ ys.all id := by
  induction h with
  | nil => exact le_rfl
  | @cons a b xs ys hab _ ih =>
    cases a <;> cases b <;> first | (simp_all; done) | exact absurd hab (by decide)

lemma any_mono {xs ys : List Bool} (h : List.Forall₂ (· ≤ ·) xs ys) :
    xs.any id ≤ ys.any id := by
  induction h with
  | nil => exact le_rfl
  | @cons a b xs ys hab _ ih =>
    cases a <;> cases b <;> first | (simp_all; done) | exact absurd hab (by decide)

lemma forall₂_append {α : Type*} {R : α → α → Prop} {a₁ a₂ b₁ b₂ : List α}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hab _ ih => exact .cons hab ih

lemma gatesMono (gs : List Gate) (hm : ok false gs) {x y : List Bool}
    (h : List.Forall₂ (· ≤ ·) x y) :
    List.Forall₂ (· ≤ ·) (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun q hq => hm q (List.mem_cons_of_mem _ hq))
    change List.Forall₂ (· ≤ ·) (stp x g) (stp y g)
    unfold stp
    refine forall₂_append h (List.Forall₂.cons ?_ .nil)
    have hmap : List.Forall₂ (· ≤ ·)
        (g.inputs.map fun i => x.getD i false)
        (g.inputs.map fun i => y.getD i false) := by
      induction g.inputs with
      | nil => exact .nil
      | cons i is ihis => exact .cons (lookup h i) ihis
    rcases (hm g (by simp)).1 with hop | hop | ⟨hf, _⟩
    · rw [hop]; exact all_mono hmap
    · rw [hop]; exact any_mono hmap
    · cases hf

lemma eval_mono {n : ℕ} {C : Circuit} (hC : Monotone2 C) {x y : Fin n → Bool}
    (hxy : ∀ i, x i ≤ y i) : C.eval (List.ofFn x) ≤ C.eval (List.ofFn y) := by
  unfold Circuit.eval Circuit.wires
  exact lookup (gatesMono C.gates (ok_false_iff_monotone2.mpr hC) (ofFn_mono hxy)) C.output

def weight (n : ℕ) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => x j = true)).card

def prefCount (n : ℕ) (x : Fin n → Bool) (r : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => (j : ℕ) < r ∧ x j = true)).card

lemma prefCount_zero (n : ℕ) (x : Fin n → Bool) : prefCount n x 0 = 0 := by
  simp [prefCount]

lemma prefCount_all (n : ℕ) (x : Fin n → Bool) : prefCount n x n = weight n x := by
  unfold prefCount weight
  congr 1
  ext j
  simp

lemma prefCount_succ {n r : ℕ} (hr : r < n) (x : Fin n → Bool) :
    prefCount n x (r + 1) = prefCount n x r + (if x ⟨r, hr⟩ = true then 1 else 0) := by
  unfold prefCount
  by_cases hxr : x ⟨r, hr⟩ = true
  · have hnot : (⟨r, hr⟩ : Fin n) ∉ (Finset.univ : Finset (Fin n)).filter (fun j : Fin n => (j : ℕ) < r ∧ x j = true) := by
      simp
    have hins : (Finset.univ : Finset (Fin n)).filter (fun j : Fin n => (j : ℕ) < r + 1 ∧ x j = true) =
        insert (⟨r, hr⟩ : Fin n) ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n => (j : ℕ) < r ∧ x j = true)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro ⟨_, hj, hx⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
        · exact Or.inr ⟨Finset.mem_univ j, hlt, hx⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨_, hlt, hx⟩)
        · exact ⟨Finset.mem_univ _, Nat.lt_succ_self r, hxr⟩
        · exact ⟨Finset.mem_univ _, Nat.lt_trans hlt (Nat.lt_succ_self r), hx⟩
    rw [hins, Finset.card_insert_of_notMem hnot]
    simp [hxr]
  · have hsame : (Finset.univ : Finset (Fin n)).filter (fun j : Fin n => (j : ℕ) < r + 1 ∧ x j = true) =
        (Finset.univ : Finset (Fin n)).filter (fun j : Fin n => (j : ℕ) < r ∧ x j = true) := by
      ext j
      simp only [Finset.mem_filter]
      constructor
      · intro ⟨hj_mem, hj, hx⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
        · exact ⟨hj_mem, hlt, hx⟩
        · exfalso
          have hfin : j = (⟨r, hr⟩ : Fin n) := Fin.ext heq
          rw [hfin] at hx
          exact hxr hx
      · intro ⟨hj_mem, hj, hx⟩
        exact ⟨hj_mem, Nat.lt_trans hj (Nat.lt_succ_self r), hx⟩
    rw [hsame]
    simp [hxr]

lemma weight_le (n : ℕ) (x : Fin n → Bool) : weight n x ≤ n := by
  calc weight n x ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

lemma threshold_step {n r : ℕ} (hr : r < n) (k : ℕ) (c : List Gate)
    (hin : Read (fun x : Fin n → Bool => x) c (fun x => x ⟨r, hr⟩))
    (hc : ∀ j ≤ k, Read (fun x : Fin n → Bool => x) c (fun x => decide (j ≤ prefCount n x r))) :
    ∃ d, Grows false c d (2 * k) ∧
      ∀ j ≤ k, Read (fun x : Fin n → Bool => x) d (fun x => decide (j ≤ prefCount n x (r + 1))) := by
  induction k with
  | zero =>
    refine ⟨c, idle c 0, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [Nat.zero_le] using hc 0 le_rfl
  | succ k ih =>
    obtain ⟨d₁, hd₁, hd₁_spec⟩ := ih (fun j hj => hc j (by omega))
    have hc_k : Read (fun x : Fin n → Bool => x) d₁ (fun x => decide (k ≤ prefCount n x r)) :=
      (hc k (by omega)).lift hd₁
    have hc_k1 : Read (fun x : Fin n → Bool => x) d₁ (fun x => decide (k + 1 ≤ prefCount n x r)) :=
      (hc (k + 1) le_rfl).lift hd₁
    have hin₁ : Read (fun x : Fin n → Bool => x) d₁ (fun x => x ⟨r, hr⟩) := hin.lift hd₁
    obtain ⟨d₂, hd₂, h_and⟩ := andGate hc_k hin₁
    have hc_k1' := hc_k1.lift hd₂
    obtain ⟨d₃, hd₃, h_or⟩ := orGate hc_k1' h_and
    refine ⟨d₃, compose (compose hd₁ hd₂ (le_rfl : 2 * k + 1 ≤ 2 * k + 1)) hd₃ (by omega), fun j hj => ?_⟩
    by_cases hjk : j = k + 1
    · subst hjk
      have heq : (fun x : Fin n → Bool =>
          decide (k + 1 ≤ prefCount n x r) || (decide (k ≤ prefCount n x r) && x ⟨r, hr⟩)) =
          (fun x : Fin n → Bool => decide (k + 1 ≤ prefCount n x (r + 1))) := by
        funext x
        rw [prefCount_succ hr x]
        cases hx : x ⟨r, hr⟩
        · by_cases hlt : k + 1 ≤ prefCount n x r <;> simp [hlt]
        · simp only [Bool.and_true, ite_true]
          by_cases hlt1 : k + 1 ≤ prefCount n x r <;> by_cases hlt0 : k ≤ prefCount n x r <;> simp [hlt1, hlt0]; omega
      rw [← heq]
      exact h_or
    · exact (hd₁_spec j (by omega)).lift (compose hd₂ hd₃ (le_rfl : 1 + 1 ≤ 1 + 1))

lemma threshold_prefix {n k : ℕ} (_hk : k ≤ n) (r : ℕ) (hr : r ≤ n) (c : List Gate)
    (hin_all : ∀ i : Fin n, Read (fun x : Fin n → Bool => x) c (fun x => x i))
    (h0 : Read (fun x : Fin n → Bool => x) c (fun _ => true))
    (hf : Read (fun x : Fin n → Bool => x) c (fun _ => false)) :
    ∃ d, Grows false c d (r * (2 * k)) ∧
      ∀ j ≤ k, Read (fun x : Fin n → Bool => x) d (fun x => decide (j ≤ prefCount n x r)) := by
  induction r with
  | zero =>
    refine ⟨c, (idle (t := false) c 0).mono_bound (by simp), fun j _ => ?_⟩
    cases j with
    | zero => simpa [prefCount_zero] using h0
    | succ j => simpa [prefCount_zero] using hf
  | succ r ih =>
    obtain ⟨d₁, hd₁, hd₁_spec⟩ := ih (by omega)
    obtain ⟨d₂, hd₂, hd₂_spec⟩ := threshold_step (by omega : r < n) k d₁ ((hin_all ⟨r, by omega⟩).lift hd₁) hd₁_spec
    exact ⟨d₂, compose hd₁ hd₂ (by simp [Nat.add_mul]), hd₂_spec⟩

lemma threshold_build (n k : ℕ) (c : List Gate) (hc : ok false c) :
    ∃ d, Grows false c d (2 * n * n + 2) ∧
      Read (fun x : Fin n → Bool => x) d (fun x => decide (k ≤ weight n x)) := by
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨d, hd, hr⟩ := trueGate (fun x : Fin n → Bool => x) c
    exact ⟨d, hd.mono_bound (by omega), by simpa using hr⟩
  · by_cases hkn : n < k
    · obtain ⟨d, hd, hr⟩ := falseGate (fun x : Fin n → Bool => x) c
      refine ⟨d, hd.mono_bound (by omega), ?_⟩
      have hfalse : (fun x : Fin n → Bool => decide (k ≤ weight n x)) = (fun _ => false) := by
        funext x
        have hw := weight_le n x
        simp only [decide_eq_false_iff_not]
        omega
      rw [hfalse]
      exact hr
    · have hk_le : k ≤ n := by omega
      obtain ⟨c₁, hc₁, htrue⟩ := trueGate (fun x : Fin n → Bool => x) c
      obtain ⟨c₂, hc₂, hfalse⟩ := falseGate (fun x : Fin n → Bool => x) c₁
      have hc01 : Grows false [] c₂ (c.length + 2) :=
        compose ⟨c, by simp, hc, le_rfl⟩ (compose hc₁ hc₂ le_rfl) le_rfl
      have hin_all : ∀ i : Fin n, Read (fun x : Fin n → Bool => x) c₂ (fun x => x i) :=
        fun i => (inputRead (fun x : Fin n → Bool => x) i).lift hc01
      obtain ⟨d, hd, hspec⟩ := threshold_prefix hk_le n le_rfl c₂ hin_all (htrue.lift hc₂) hfalse
      have hbound : 2 + n * (2 * k) ≤ 2 * n * n + 2 := by nlinarith
      refine ⟨d, compose (compose hc₁ hc₂ le_rfl) hd hbound, ?_⟩
      simpa [prefCount_all] using hspec k le_rfl

def Bfun (n e : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  decide (e ≤ weight n x) && (decide (e + Nat.clog 2 n + 1 ≤ weight n x) || f x)

lemma Bfun_eq_true_iff (n e : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    Bfun n e f x = true ↔
      (if weight n x < e then False else if e + Nat.clog 2 n < weight n x then True else f x = true) := by
  unfold Bfun
  by_cases hlt : weight n x < e
  · have hne : ¬ e ≤ weight n x := by omega
    simp [hlt, hne]
  · have hge : e ≤ weight n x := by omega
    by_cases hgt : e + Nat.clog 2 n < weight n x
    · have hge2 : e + Nat.clog 2 n + 1 ≤ weight n x := by omega
      simp [hlt, hge, hgt, hge2]
    · have hle2 : ¬ e + Nat.clog 2 n + 1 ≤ weight n x := by omega
      simp [hlt, hge, hgt, hle2]

lemma Bfun_on_band {n e : ℕ} {f : (Fin n → Bool) → Bool} {x : Fin n → Bool}
    (h1 : e ≤ weight n x) (h2 : weight n x ≤ e + Nat.clog 2 n) :
    Bfun n e f x = f x := by
  unfold Bfun
  have hlt : ¬ e + Nat.clog 2 n + 1 ≤ weight n x := by omega
  simp [h1, hlt]

lemma band_circuit (n s e : ℕ) (f : (Fin n → Bool) → Bool) (hf : HasCircuitSize n f s) :
    ∃ C_B : Circuit, FanInTwo C_B ∧ C_B.size ≤ s + 4 * n * n + 6 ∧
      ∀ x : Fin n → Bool, C_B.eval (List.ofFn x) = Bfun n e f x := by
  obtain ⟨Cf, hCf_fan, hCf_sz, hCf_eval⟩ := hf
  have hCf_ok : ok true Cf.gates := fanInTwo_imp_ok_true hCf_fan
  obtain ⟨d₁, hd₁, hd₁_w⟩ := sim (fun x : Fin n → Bool => x) Cf.gates hCf_ok []
    (fun x => List.ofFn x) n (fun x => by simp)
    (ofFnReads (fun x : Fin n → Bool => x) (inputRead (fun x : Fin n → Bool => x)))
  have hCf_read : Read (fun x : Fin n → Bool => x) d₁ f := by
    obtain ⟨j, hj⟩ := hd₁_w Cf.output
    refine ⟨j, fun x => ?_⟩
    rw [hj, ← hCf_eval x]
    rfl
  obtain ⟨d₂, hd₂, hT1⟩ := threshold_build n e [] (fun _ hg => by simp at hg)
  obtain ⟨d₃, hd₃, hT2⟩ := threshold_build n (e + Nat.clog 2 n + 1) d₂ (ok_of_grows_nil hd₂).1
  have hd₃_true : Grows true [] d₃ (4 * n * n + 4) :=
    (compose hd₂ hd₃ (le_of_eq (by ring))).weaken
  have hd₁_from_d₃ : ∃ d₄, Grows true d₃ d₄ s ∧ Read (fun x : Fin n → Bool => x) d₄ f := by
    obtain ⟨d₄, hd₄, hd₄_w⟩ := sim (fun x : Fin n → Bool => x) Cf.gates hCf_ok d₃
      (fun x => List.ofFn x) n (fun x => by simp)
      (ofFnReads (fun x : Fin n → Bool => x) (fun i => (inputRead (fun x : Fin n → Bool => x) i).lift hd₃_true))
    obtain ⟨j, hj⟩ := hd₄_w Cf.output
    refine ⟨d₄, hd₄.mono_bound hCf_sz, j, fun x => ?_⟩
    rw [hj, ← hCf_eval x]
    rfl
  obtain ⟨d₄, hd₄, hr_f⟩ := hd₁_from_d₃
  have hT1_d₄ := hT1.lift (compose hd₃.weaken hd₄ le_rfl)
  have hT2_d₄ := hT2.lift hd₄
  obtain ⟨d₅, hd₅, hr_or⟩ := orGate hT2_d₄ hr_f
  obtain ⟨d₆, hd₆, hr_and⟩ := andGate (hT1_d₄.lift hd₅) hr_or
  obtain ⟨out_j, hout⟩ := hr_and
  have h_tot : Grows true [] d₆ (s + 4 * n * n + 6) :=
    compose hd₃_true (compose hd₄ (compose hd₅ hd₆ le_rfl) le_rfl) (le_of_eq (by ring))
  obtain ⟨hok_d₆, hlen_d₆⟩ := ok_of_grows_nil h_tot
  refine ⟨⟨d₆, out_j⟩, ok_true_imp_fanInTwo hok_d₆, hlen_d₆, fun x => ?_⟩
  exact hout x

def pair {n : ℕ} (p q : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun k => if h : k.1 < n then p ⟨k.1, h⟩ else q ⟨k.1 - n, by omega⟩

def DualRead {n : ℕ} (c : List Gate) (g : (Fin n → Bool) → Bool) : Prop :=
  ∃ fpos fneg : (Fin n → Bool) × (Fin n → Bool) → Bool,
    Read (fun pq => pair pq.1 pq.2) c fpos ∧
    Read (fun pq => pair pq.1 pq.2) c fneg ∧
    ∀ x : Fin n → Bool, fpos (x, fun i => !(x i)) = g x ∧ fneg (x, fun i => !(x i)) = !(g x)

lemma DualRead.lift {n : ℕ} {c d : List Gate} {k : ℕ} {g : (Fin n → Bool) → Bool}
    (hg : DualRead c g) (hd : Grows false c d k) : DualRead d g := by
  obtain ⟨fpos, fneg, hp, hn, heq⟩ := hg
  exact ⟨fpos, fneg, hp.lift hd, hn.lift hd, heq⟩

lemma dual_step {n : ℕ} (g : Gate) (hg : legal true g.op ∧ g.inputs.length ≤ 2)
    (c : List Gate) (w : (Fin n → Bool) → List Bool)
    (hw : ∀ j, DualRead c (fun x => (w x).getD j false)) :
    ∃ e, Grows false c e 2 ∧
      DualRead e (fun x => g.op.eval (g.inputs.map fun i => (w x).getD i false)) := by
  cases hinp : g.inputs with
  | nil =>
    obtain ⟨c₁, hc₁, ht⟩ := trueGate (fun pq : (Fin n → Bool) × (Fin n → Bool) => pair pq.1 pq.2) c
    obtain ⟨c₂, hc₂, hf⟩ := falseGate (fun pq : (Fin n → Bool) × (Fin n → Bool) => pair pq.1 pq.2) c₁
    have h12 : Grows false c c₂ 2 := compose hc₁ hc₂ le_rfl
    have ht' := ht.lift hc₂
    rcases hg.1 with hop | hop | ⟨_, hop⟩
    · refine ⟨c₂, h12, (fun _ => true), (fun _ => false), ht', hf, fun x => by simp [hop, GateOp.eval]⟩
    · refine ⟨c₂, h12, (fun _ => false), (fun _ => true), hf, ht', fun x => by simp [hop, GateOp.eval]⟩
    · refine ⟨c₂, h12, (fun _ => true), (fun _ => false), ht', hf, fun x => by simp [hop, GateOp.eval]⟩
  | cons a rest =>
    cases rest with
    | nil =>
      obtain ⟨fpos_a, fneg_a, hpa, hna, heqa⟩ := hw a
      rcases hg.1 with hop | hop | ⟨_, hop⟩
      · exact ⟨c, idle c 2, fpos_a, fneg_a, hpa, hna, fun x => by simp [hop, GateOp.eval, heqa x]⟩
      · exact ⟨c, idle c 2, fpos_a, fneg_a, hpa, hna, fun x => by simp [hop, GateOp.eval, heqa x]⟩
      · exact ⟨c, idle c 2, fneg_a, fpos_a, hna, hpa, fun x => by simp [hop, GateOp.eval, heqa x]⟩
    | cons b rest2 =>
      have hnil : rest2 = [] := by
        rw [hinp] at hg
        have := hg.2
        simp only [List.length_cons] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      obtain ⟨fpos_a, fneg_a, hpa, hna, heqa⟩ := hw a
      obtain ⟨fpos_b, fneg_b, hpb, hnb, heqb⟩ := hw b
      rcases hg.1 with hop | hop | ⟨_, hop⟩
      · obtain ⟨c₁, hc₁, h_and⟩ := andGate hpa hpb
        obtain ⟨c₂, hc₂, h_or⟩ := orGate (hna.lift hc₁) (hnb.lift hc₁)
        refine ⟨c₂, compose hc₁ hc₂ le_rfl, _, _, h_and.lift hc₂, h_or, fun x => ?_⟩
        simp [hop, GateOp.eval, (heqa x).1, (heqa x).2, (heqb x).1, (heqb x).2, Bool.not_and]
      · obtain ⟨c₁, hc₁, h_or⟩ := orGate hpa hpb
        obtain ⟨c₂, hc₂, h_and⟩ := andGate (hna.lift hc₁) (hnb.lift hc₁)
        refine ⟨c₂, compose hc₁ hc₂ le_rfl, _, _, h_or.lift hc₂, h_and, fun x => ?_⟩
        simp [hop, GateOp.eval, (heqa x).1, (heqa x).2, (heqb x).1, (heqb x).2, Bool.not_or]
      · exact ⟨c, idle c 2, fneg_a, fpos_a, hna, hpa, fun x => by simp [hop, GateOp.eval, heqa x]⟩

lemma dual_sim {n : ℕ} (gs : List Gate) (hg : ok true gs) (c : List Gate)
    (w : (Fin n → Bool) → List Bool) (l : ℕ) (hl : ∀ x, (w x).length = l)
    (hw : ∀ j, DualRead c (fun x => (w x).getD j false)) :
    ∃ d, Grows false c d (2 * gs.length) ∧
      ∀ j, DualRead d (fun x => (run gs (w x)).getD j false) := by
  induction gs generalizing c w l with
  | nil => exact ⟨c, idle c _, hw⟩
  | cons g gs ih =>
    have hg' := hg g (by simp)
    obtain ⟨e, he, hvg⟩ := dual_step g hg' c w hw
    obtain ⟨d, hd, hspec⟩ := ih (fun q hq => hg q (by simp [hq])) e
      (fun x => w x ++ [g.op.eval (g.inputs.map fun i => (w x).getD i false)])
      (l + 1) (by simp [hl]) (fun j => by
        by_cases hj : j = l
        · simpa only [appRead, hl, hj, ite_true] using hvg
        · simpa only [appRead, hl, ite_eq_right_iff.mpr (fun h => (hj h).elim)] using (hw j).lift he)
    exact ⟨d, compose he hd (by simp; omega), hspec⟩

lemma dual_circuit_of_band {n : ℕ} (C_B : Circuit) (hC : FanInTwo C_B) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ 2 * C_B.size + 2 ∧
      ∀ x : Fin n → Bool, D.eval (List.ofFn (pair x (fun i => !(x i)))) = C_B.eval (List.ofFn x) := by
  obtain ⟨c₁, hc₁, htrue⟩ := trueGate (fun pq : (Fin n → Bool) × (Fin n → Bool) => pair pq.1 pq.2) []
  obtain ⟨c₂, hc₂, hfalse⟩ := falseGate (fun pq : (Fin n → Bool) × (Fin n → Bool) => pair pq.1 pq.2) c₁
  have hc02 : Grows false [] c₂ 2 := compose hc₁ hc₂ le_rfl
  have htrue' := htrue.lift hc₂
  have hbase : ∀ j, DualRead c₂ (fun x : Fin n → Bool => (List.ofFn x).getD j false) := by
    intro j
    by_cases hj : j < n
    · refine ⟨(fun pq => pq.1 ⟨j, hj⟩), (fun pq => pq.2 ⟨j, hj⟩), ?_, ?_, fun x => by simp [hj]⟩
      · have hin := (inputRead (fun pq : (Fin n → Bool) × (Fin n → Bool) => pair pq.1 pq.2) ⟨j, by omega⟩).lift hc02
        simpa [pair, hj] using hin
      · have hin := (inputRead (fun pq : (Fin n → Bool) × (Fin n → Bool) => pair pq.1 pq.2) ⟨n + j, by omega⟩).lift hc02
        have hn_not : ¬ n + j < n := by omega
        simpa [pair, hn_not, Nat.add_sub_cancel_left] using hin
    · refine ⟨(fun _ => false), (fun _ => true), hfalse, htrue', fun x => ?_⟩
      simp [List.getD_eq_getElem?_getD, hj]
  obtain ⟨d, hd, hspec⟩ := dual_sim C_B.gates (fanInTwo_imp_ok_true hC) c₂
    (fun x => List.ofFn x) n (fun x => by simp) hbase
  obtain ⟨fpos, _, hpos_read, _, heq⟩ := hspec C_B.output
  obtain ⟨out_j, hout⟩ := hpos_read
  obtain ⟨hok_d, hlen_d⟩ := ok_of_grows_nil (compose hc02 hd (le_rfl : 2 + 2 * C_B.gates.length ≤ 2 + 2 * C_B.gates.length))
  refine ⟨⟨d, out_j⟩, ok_false_iff_monotone2.mp hok_d, by simpa [Circuit.size, Nat.add_comm] using hlen_d, fun x => ?_⟩
  change (run d (List.ofFn (pair x fun i => !(x i)))).getD out_j false =
    (run C_B.gates (List.ofFn x)).getD C_B.output false
  rw [hout (x, fun i => !(x i)), (heq x).1]

lemma dual_sandwich {n e : ℕ} {f : (Fin n → Bool) → Bool} {D : Circuit}
    (hD_mono : Monotone2 D)
    (hD_eval : ∀ x : Fin n → Bool, D.eval (List.ofFn (pair x (fun i => !(x i)))) = Bfun n e f x)
    (H : Fin n → Circuit)
    (hH : ∀ (i : Fin n) (x : Fin n → Bool),
      (Bfun n e f (Function.update x i false) = true → (H i).eval (List.ofFn x) = true) ∧
      ((H i).eval (List.ofFn x) = true → Bfun n e f (Function.update x i true) = true))
    (x : Fin n → Bool) :
    D.eval (List.ofFn (pair x (fun i => (H i).eval (List.ofFn x)))) = Bfun n e f x := by
  cases hB : Bfun n e f x
  · have hle : ∀ k : Fin (2 * n),
        pair x (fun i => (H i).eval (List.ofFn x)) k ≤ pair x (fun i => !(x i)) k := by
      intro k
      unfold pair
      split_ifs with hk
      · exact le_rfl
      · set i : Fin n := ⟨k.1 - n, by omega⟩
        cases hxi : x i
        · simp [hxi]
        · have hupd : Function.update x i true = x := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [hxi]
            · simp [Function.update, hj]
          have hHfalse : (H i).eval (List.ofFn x) = false := by
            cases hh : (H i).eval (List.ofFn x)
            · rfl
            · have hb := (hH i x).2 hh
              rw [hupd, hB] at hb
              cases hb
          simp [hHfalse]
    have hm := eval_mono hD_mono hle
    rw [hD_eval x, hB] at hm
    cases hd : D.eval (List.ofFn (pair x (fun i => (H i).eval (List.ofFn x))))
    · rfl
    · rw [hd] at hm; exact absurd (hm rfl) Bool.false_ne_true
  · have hle : ∀ k : Fin (2 * n),
        pair x (fun i => !(x i)) k ≤ pair x (fun i => (H i).eval (List.ofFn x)) k := by
      intro k
      unfold pair
      split_ifs with hk
      · exact le_rfl
      · set i : Fin n := ⟨k.1 - n, by omega⟩
        cases hxi : x i
        · have hupd : Function.update x i false = x := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [hxi]
            · simp [Function.update, hj]
          have hHtrue : (H i).eval (List.ofFn x) = true := (hH i x).1 (by rw [hupd]; exact hB)
          simp [hHtrue]
        · simp [hxi]
    have hm := eval_mono hD_mono hle
    rw [hD_eval x, hB] at hm
    cases hd : D.eval (List.ofFn (pair x (fun i => (H i).eval (List.ofFn x))))
    · rw [hd] at hm; exact absurd (hm rfl) Bool.false_ne_true
    · rfl

lemma size_bound (n s c : ℕ) :
    n * (n + s + 2) ^ c + (2 * s + 8 * n * n + 14) ≤ (n + s + 2) ^ (c + 6) := by
  set m := n + s
  have hm_n : n ≤ m := Nat.le_add_right n s
  have hm_s : s ≤ m := Nat.le_add_left s n
  set u := m + 2
  have hu2 : 2 ≤ u := by omega
  have hu1 : 1 ≤ u := by omega
  have h1 : 2 * s + 8 * n * n + 14 ≤ u ^ 5 := by
    have hpoly : 2 * m + 8 * m * m + 14 ≤ (m + 2) ^ 5 := by
      have hsq : m * m = m ^ 2 := (sq m).symm
      calc 2 * m + 8 * m * m + 14
          ≤ 32 + 80 * m + 80 * m ^ 2 := by nlinarith [Nat.zero_le m]
        _ ≤ (32 + 80 * m + 80 * m ^ 2) + (40 * m ^ 3 + 10 * m ^ 4 + m ^ 5) := Nat.le_add_right _ _
        _ = (m + 2) ^ 5 := by ring
    have hleft : 2 * s + 8 * n * n + 14 ≤ 2 * m + 8 * m * m + 14 := by nlinarith
    exact hleft.trans hpoly
  have h2 : u ^ 5 ≤ u ^ (c + 5) := Nat.pow_le_pow_right hu1 (by omega)
  have h3 : n * u ^ c ≤ u * u ^ c := Nat.mul_le_mul_right _ (by omega)
  have h4 : u * u ^ c = u ^ (c + 1) := by rw [Nat.pow_succ, mul_comm]
  have h5 : u ^ (c + 1) ≤ u ^ (c + 5) := Nat.pow_le_pow_right hu1 (by omega)
  have h6 : 2 * u ^ (c + 5) ≤ u * u ^ (c + 5) := Nat.mul_le_mul_right _ hu2
  have h7 : u * u ^ (c + 5) = u ^ (c + 6) := by ring
  calc n * u ^ c + (2 * s + 8 * n * n + 14) ≤ u ^ (c + 5) + u ^ (c + 5) := by omega
  _ = 2 * u ^ (c + 5) := by ring
  _ ≤ u * u ^ (c + 5) := h6
  _ = u ^ (c + 6) := h7

end PEqualNP.Outside.L_clb_893_aux

theorem PEqualNP.Outside.L_clb_893 : (
  (∃ c : ℕ, ∀ (n s e : ℕ) (f : (Fin n → Bool) → Bool),
    (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) →
    PEqualNP.MetaComplexity.HasCircuitSize n f s →
    ∀ i : Fin n, ∃ H : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 H ∧ H.size ≤ (n + s + 2) ^ c ∧
      ∀ x : Fin n → Bool,
        ((if (Finset.univ.filter (fun j : Fin n => Function.update x i false j = true)).card < e then False
          else if e + Nat.clog 2 n <
            (Finset.univ.filter (fun j : Fin n => Function.update x i false j = true)).card then True
          else f (Function.update x i false) = true) →
          H.eval (List.ofFn x) = true) ∧
        (H.eval (List.ofFn x) = true →
          (if (Finset.univ.filter (fun j : Fin n => Function.update x i true j = true)).card < e then False
          else if e + Nat.clog 2 n <
            (Finset.univ.filter (fun j : Fin n => Function.update x i true j = true)).card then True
          else f (Function.update x i true) = true))) →
  ¬ (∀ c : ℕ, ∃ (n s e : ℕ) (f : (Fin n → Bool) → Bool),
    (∀ x y : Fin n → Bool, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true) ∧
    PEqualNP.MetaComplexity.HasCircuitSize n f s ∧
    ∀ M : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 M →
      (∀ x : Fin n → Bool,
        e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
        (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + Nat.clog 2 n →
        M.eval (List.ofFn x) = f x) →
      (n + s + 2) ^ c < M.size)
  ) := by
  intro ⟨c, hc⟩ h_all
  obtain ⟨n, s, e, f, hf_mono, hf_sz, hM_gt⟩ := h_all (c + 6)
  have hH_ex := hc n s e f hf_mono hf_sz
  let H : Fin n → PEqualNP.CircuitLowerBounds.Circuit := fun i => Classical.choose (hH_ex i)
  have hH_spec : ∀ i : Fin n,
      PEqualNP.MetaComplexity.Monotone2 (H i) ∧ (H i).size ≤ (n + s + 2) ^ c ∧
      ∀ x : Fin n → Bool,
        (PEqualNP.Outside.L_clb_893_aux.Bfun n e f (Function.update x i false) = true →
          (H i).eval (List.ofFn x) = true) ∧
        ((H i).eval (List.ofFn x) = true →
          PEqualNP.Outside.L_clb_893_aux.Bfun n e f (Function.update x i true) = true) := by
    intro i
    obtain ⟨hm, hsz, hcond⟩ := Classical.choose_spec (hH_ex i)
    refine ⟨hm, hsz, fun x => ?_⟩
    obtain ⟨h1, h2⟩ := hcond x
    refine ⟨fun hb => h1 ?_, fun hh => ?_⟩
    · exact (PEqualNP.Outside.L_clb_893_aux.Bfun_eq_true_iff n e f (Function.update x i false)).mp hb
    · exact (PEqualNP.Outside.L_clb_893_aux.Bfun_eq_true_iff n e f (Function.update x i true)).mpr (h2 hh)
  obtain ⟨C_B, hCB_fan, hCB_sz, hCB_eval⟩ :=
    PEqualNP.Outside.L_clb_893_aux.band_circuit n s e f hf_sz
  obtain ⟨D, hD_mono, hD_sz, hD_eval⟩ :=
    PEqualNP.Outside.L_clb_893_aux.dual_circuit_of_band C_B hCB_fan
  have hD_B : ∀ x : Fin n → Bool,
      D.eval (List.ofFn (PEqualNP.Outside.L_clb_893_aux.pair x fun i => !(x i))) =
        PEqualNP.Outside.L_clb_893_aux.Bfun n e f x := fun x => (hD_eval x).trans (hCB_eval x)
  have h_sand : ∀ x : Fin n → Bool,
      D.eval (List.ofFn (PEqualNP.Outside.L_clb_893_aux.pair x fun i => (H i).eval (List.ofFn x))) =
        PEqualNP.Outside.L_clb_893_aux.Bfun n e f x :=
    PEqualNP.Outside.L_clb_893_aux.dual_sandwich hD_mono hD_B H (fun i => (hH_spec i).2.2)
  obtain ⟨c₁, hc₁, hH_read⟩ := PEqualNP.Outside.L_clb_893_aux.batch
    (Finset.univ : Finset (Fin n)) [] ((n + s + 2) ^ c)
    (fun c' i => PEqualNP.Outside.L_clb_893_aux.Read (fun x : Fin n → Bool => x) c'
      (fun x => (H i).eval (List.ofFn x)))
    (fun h hi => h.lift hi)
    (fun i _ d _ hd => by
      obtain ⟨e', he', he'_w⟩ := PEqualNP.Outside.L_clb_893_aux.sim
        (fun x : Fin n → Bool => x) (H i).gates
        (PEqualNP.Outside.L_clb_893_aux.ok_false_iff_monotone2.mpr (hH_spec i).1)
        d (fun x => List.ofFn x) n (fun x => by simp)
        (PEqualNP.Outside.L_clb_893_aux.ofFnReads (fun x : Fin n → Bool => x)
          (fun j => (PEqualNP.Outside.L_clb_893_aux.inputRead (fun x : Fin n → Bool => x) j).lift hd))
      obtain ⟨out_j, hout⟩ := he'_w (H i).output
      exact ⟨e', he'.mono_bound (hH_spec i).2.1, out_j, fun x => hout x⟩)
  have h_pair_read : ∀ k : Fin (2 * n),
      PEqualNP.Outside.L_clb_893_aux.Read (fun x : Fin n → Bool => x) c₁
        (fun x => PEqualNP.Outside.L_clb_893_aux.pair x (fun i => (H i).eval (List.ofFn x)) k) := by
    intro k
    unfold PEqualNP.Outside.L_clb_893_aux.pair
    split_ifs with hk
    · exact (PEqualNP.Outside.L_clb_893_aux.inputRead (fun x : Fin n → Bool => x) ⟨k.1, hk⟩).lift hc₁
    · exact hH_read ⟨k.1 - n, by omega⟩ (Finset.mem_univ _)
  obtain ⟨c₂, hc₂, hD_read⟩ := PEqualNP.Outside.L_clb_893_aux.sim
    (fun x : Fin n → Bool => x) D.gates
    (PEqualNP.Outside.L_clb_893_aux.ok_false_iff_monotone2.mpr hD_mono)
    c₁ (fun x => List.ofFn (PEqualNP.Outside.L_clb_893_aux.pair x fun i => (H i).eval (List.ofFn x)))
    (2 * n) (fun x => by simp)
    (PEqualNP.Outside.L_clb_893_aux.ofFnReads
      (fun x : Fin n → Bool => PEqualNP.Outside.L_clb_893_aux.pair x fun i => (H i).eval (List.ofFn x))
      h_pair_read)
  obtain ⟨m_out, hm_eval⟩ := hD_read D.output
  have hc₂_grow : PEqualNP.Outside.L_clb_893_aux.Grows false [] c₂
      ((Finset.univ : Finset (Fin n)).card * (n + s + 2) ^ c + D.size) :=
    PEqualNP.Outside.L_clb_893_aux.compose hc₁ hc₂ le_rfl
  obtain ⟨hok_c₂, hlen_c₂⟩ := PEqualNP.Outside.L_clb_893_aux.ok_of_grows_nil hc₂_grow
  let M : PEqualNP.CircuitLowerBounds.Circuit := ⟨c₂, m_out⟩
  have hM_mono : PEqualNP.MetaComplexity.Monotone2 M :=
    PEqualNP.Outside.L_clb_893_aux.ok_false_iff_monotone2.mp hok_c₂
  have hM_band : ∀ x : Fin n → Bool,
      e ≤ (Finset.univ.filter (fun i : Fin n => x i = true)).card →
      (Finset.univ.filter (fun i : Fin n => x i = true)).card ≤ e + Nat.clog 2 n →
      M.eval (List.ofFn x) = f x := by
    intro x h1 h2
    have hm1 : M.eval (List.ofFn x) =
        D.eval (List.ofFn (PEqualNP.Outside.L_clb_893_aux.pair x fun i => (H i).eval (List.ofFn x))) :=
      hm_eval x
    rw [hm1, h_sand x]
    exact PEqualNP.Outside.L_clb_893_aux.Bfun_on_band h1 h2
  have hM_lt := hM_gt M hM_mono hM_band
  have hM_le : M.size ≤ (n + s + 2) ^ (c + 6) := by
    have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
    have h1 : M.size ≤ n * (n + s + 2) ^ c + (2 * s + 8 * n * n + 14) := by
      change c₂.length ≤ _
      have hD_le : D.size ≤ 2 * s + 8 * n * n + 14 := by
        calc D.size ≤ 2 * C_B.size + 2 := hD_sz
        _ ≤ 2 * (s + 4 * n * n + 6) + 2 := by omega
        _ = 2 * s + 8 * n * n + 14 := by ring
      rw [hcard] at hlen_c₂
      omega
    exact h1.trans (PEqualNP.Outside.L_clb_893_aux.size_bound n s c)
  omega
