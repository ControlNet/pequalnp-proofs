import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31248_aux

abbrev Wit := List ℕ × List ℕ × List ℕ × List ℕ

def N0 : List (List ℕ) :=
  [[1, 3], [2, 7], [0, 10], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [0, 2], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]

def usedVerts : List ℕ :=
  [0, 3, 4, 5, 9]

def hasEdge (acc : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  (N0.getD u []).contains v || acc.any (fun p => p.1 == u && p.2 == v)

def chainOk (acc : List (ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => hasEdge acc a b && chainOk acc (b :: rest)

def lastNat : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | _ :: t => lastNat t

def lassoOk (acc : List (ℕ × ℕ)) (start : ℕ) (pre cyc : List ℕ) : Bool :=
  match cyc with
  | [] => false
  | c0 :: _ =>
    ((pre ++ cyc).getD 0 0 == start) &&
    chainOk acc (pre ++ cyc) &&
    hasEdge acc (lastNat cyc) c0

def disjointLists (xs ys : List ℕ) : Bool :=
  xs.all (fun x => !(ys.contains x))

def validWit (acc : List (ℕ × ℕ)) (w : Wit) : Bool :=
  lassoOk acc 26 w.1 w.2.1 &&
  lassoOk acc 30 w.2.2.1 w.2.2.2 &&
  disjointLists (w.1 ++ w.2.1) (w.2.2.1 ++ w.2.2.2)

def lassoAt (pre cyc : List ℕ) (i : ℕ) : ℕ :=
  if i < pre.length then pre.getD i 0 else cyc.getD ((i - pre.length) % cyc.length) 0

lemma hasEdge_sound {M : List (List ℕ)} {acc : List (ℕ × ℕ)} {u v : ℕ}
    (hN : ∀ v < 32, ∀ w ∈ N0.getD v [], w ∈ M.getD v [])
    (hacc : ∀ p ∈ acc, p.2 ∈ M.getD p.1 [])
    (he : hasEdge acc u v = true) : v ∈ M.getD u [] := by
  unfold hasEdge at he
  rw [Bool.or_eq_true] at he
  rcases he with h1 | h2
  · have hmem : v ∈ N0.getD u [] := by simpa using h1
    by_cases hu : u < 32
    · exact hN u hu v hmem
    · exfalso
      have hlen : N0.length = 32 := rfl
      have hnone : N0.getD u [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      rw [hnone] at hmem
      simp at hmem
  · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨p, hp, rfl, rfl⟩ := h2
    exact hacc p hp

lemma lastNat_eq_getElem (xs : List ℕ) (h : xs ≠ []) :
    lastNat xs = xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil h) Nat.zero_lt_one) := by
  induction xs with
  | nil => exact absurd rfl h
  | cons a t ih =>
    cases t with
    | nil => simp [lastNat]
    | cons b t' =>
      simp only [lastNat, List.length_cons]
      have ih' := ih (by simp)
      simpa using ih'

lemma chainOk_getElem {acc : List (ℕ × ℕ)} {xs : List ℕ}
    (hc : chainOk acc xs = true) :
    ∀ (i : ℕ) (hi : i + 1 < xs.length), hasEdge acc xs[i] xs[i + 1] = true := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => intro i hi; simp at hi
    | cons b rest' =>
      intro i hi
      simp only [chainOk, Bool.and_eq_true] at hc
      cases i with
      | zero => exact hc.1
      | succ j => exact ih hc.2 j (by simpa using Nat.succ_lt_succ_iff.mp hi)

lemma lassoAt_mem (pre cyc : List ℕ) (hcyc : cyc ≠ []) (i : ℕ) :
    lassoAt pre cyc i ∈ pre ++ cyc := by
  unfold lassoAt
  have hcl : 0 < cyc.length := List.length_pos_of_ne_nil hcyc
  split_ifs with hi
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.mem_append_left cyc (List.getElem_mem hi)
  · set k := (i - pre.length) % cyc.length
    have hk : k < cyc.length := Nat.mod_lt _ hcl
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact List.mem_append_right pre (List.getElem_mem hk)

lemma lassoOk_zero {acc : List (ℕ × ℕ)} {s : ℕ} {pre cyc : List ℕ}
    (hl : lassoOk acc s pre cyc = true) : lassoAt pre cyc 0 = s := by
  cases cyc with
  | nil => simp [lassoOk] at hl
  | cons c0 ct =>
    simp only [lassoOk, Bool.and_eq_true, beq_iff_eq] at hl
    have h0 := hl.1.1
    cases pre with
    | nil =>
      simpa [lassoAt] using h0
    | cons a t =>
      simpa [lassoAt] using h0

lemma getD_lt_eq {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

lemma lassoOk_step {acc : List (ℕ × ℕ)} {s : ℕ} {pre cyc : List ℕ}
    (hl : lassoOk acc s pre cyc = true) (i : ℕ) :
    hasEdge acc (lassoAt pre cyc i) (lassoAt pre cyc (i + 1)) = true := by
  cases cyc with
  | nil => simp [lassoOk] at hl
  | cons c0 ct =>
    have hhl : ((pre ++ (c0 :: ct)).getD 0 0 == s &&
        chainOk acc (pre ++ (c0 :: ct)) &&
        hasEdge acc (lastNat (c0 :: ct)) c0) = true := hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hhl
    set cyc' := c0 :: ct
    have hcyc : cyc' ≠ [] := List.cons_ne_nil _ _
    have hcl : 0 < cyc'.length := List.length_pos_of_ne_nil hcyc
    have hchain := chainOk_getElem hhl.1.2
    have hwrap : hasEdge acc (lastNat cyc') c0 = true := hhl.2
    by_cases hi1 : i + 1 < pre.length
    · have hi0 : i < pre.length := Nat.lt_of_succ_lt hi1
      unfold lassoAt
      simp only [hi0, hi1, ite_true]
      rw [getD_lt_eq hi0, getD_lt_eq hi1]
      have hlen : i + 1 < (pre ++ cyc').length := by simp; omega
      have hc := hchain i hlen
      rwa [List.getElem_append_left hi0, List.getElem_append_left hi1] at hc
    · by_cases hi0 : i < pre.length
      · have heq : i + 1 = pre.length := by omega
        unfold lassoAt
        simp only [hi0, hi1, ite_true, ite_false]
        rw [heq, Nat.sub_self, Nat.zero_mod, getD_lt_eq hi0, getD_lt_eq hcl]
        have hlen : i + 1 < (pre ++ cyc').length := by simp; omega
        have hc := hchain i hlen
        rw [List.getElem_append_left hi0, List.getElem_append_right (by omega)] at hc
        simpa [heq] using hc
      · have hle : pre.length ≤ i := Nat.le_of_not_lt hi0
        have hle1 : ¬ (i + 1 < pre.length) := by omega
        set k := (i - pre.length) % cyc'.length
        have hk : k < cyc'.length := Nat.mod_lt _ hcl
        by_cases hk1 : k + 1 < cyc'.length
        · have hC1 : 1 < cyc'.length := by omega
          have hmod : (i + 1 - pre.length) % cyc'.length = k + 1 := by
            rw [show i + 1 - pre.length = (i - pre.length) + 1 by omega]
            rw [Nat.add_mod, Nat.mod_eq_of_lt hC1]
            exact Nat.mod_eq_of_lt hk1
          unfold lassoAt
          simp only [hi0, hle1, ite_false]
          rw [getD_lt_eq hk, hmod, getD_lt_eq hk1]
          have hlen : (pre.length + k) + 1 < (pre ++ cyc').length := by simp; omega
          have hc := hchain (pre.length + k) hlen
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hc
          simpa [Nat.add_assoc] using hc
        · have hk_last : k = cyc'.length - 1 := by omega
          set q := (i - pre.length) / cyc'.length
          have hdm : cyc'.length * q + k = i - pre.length := Nat.div_add_mod (i - pre.length) cyc'.length
          have hdiv : i + 1 - pre.length = cyc'.length * (q + 1) := by
            calc i + 1 - pre.length = (i - pre.length) + 1 := by omega
            _ = cyc'.length * q + k + 1 := by rw [← hdm]
            _ = cyc'.length * q + cyc'.length := by omega
            _ = cyc'.length * (q + 1) := by ring
          have hmod0 : (i + 1 - pre.length) % cyc'.length = 0 := by
            rw [hdiv, Nat.mul_mod_right]
          unfold lassoAt
          simp only [hi0, hle1, ite_false]
          rw [hmod0, getD_lt_eq hk, getD_lt_eq hcl]
          have hlast : cyc'[k] = lastNat cyc' := by
            rw [lastNat_eq_getElem cyc' hcyc]
            simp [hk_last]
          have hc0 : cyc'[0] = c0 := rfl
          rw [hlast, hc0]
          exact hwrap

lemma lassoOk_ne_nil {acc : List (ℕ × ℕ)} {s : ℕ} {pre cyc : List ℕ}
    (hl : lassoOk acc s pre cyc = true) : cyc ≠ [] := by
  intro h
  subst h
  simp [lassoOk] at hl

lemma disjointLists_sound {xs ys : List ℕ}
    (hd : disjointLists xs ys = true) {x y : ℕ} (hx : x ∈ xs) (hy : y ∈ ys) : x ≠ y := by
  intro hxy
  subst hxy
  unfold disjointLists at hd
  simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hd
  exact hd x hx hy

lemma validWit_sound {M : List (List ℕ)} {acc : List (ℕ × ℕ)} {wit : Wit}
    (hN : ∀ v < 32, ∀ w ∈ N0.getD v [], w ∈ M.getD v [])
    (hacc : ∀ p ∈ acc, p.2 ∈ M.getD p.1 [])
    (hw : validWit acc wit = true) :
    ∃ p q : ℕ → ℕ, p 0 = 26 ∧ q 0 = 30 ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  rcases wit with ⟨pp, pc, qp, qc⟩
  simp only [validWit, Bool.and_eq_true] at hw
  obtain ⟨⟨hp, hq⟩, hdisj⟩ := hw
  refine ⟨lassoAt pp pc, lassoAt qp qc, lassoOk_zero hp, lassoOk_zero hq, ?_, ?_⟩
  · intro i
    exact ⟨hasEdge_sound hN hacc (lassoOk_step hp i), hasEdge_sound hN hacc (lassoOk_step hq i)⟩
  · intro i j
    exact disjointLists_sound hdisj
      (lassoAt_mem pp pc (lassoOk_ne_nil hp) i)
      (lassoAt_mem qp qc (lassoOk_ne_nil hq) j)

def safeOpts : List (List ℕ) :=
[
  [2, 4, 5, 6, 10, 11],
  [],
  [],
  [2, 5, 6, 10, 11],
  [1, 6, 10, 11],
  [2, 10, 11],
  [],
  [],
  [],
  [3, 4],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]

def singleRows : List (List (ℕ × Wit)) :=
[
  [(7, ([26, 27], [1, 2, 10, 11], [30], [0, 7, 8])), (8, ([26, 27], [1, 2, 10, 11], [30], [0, 8])), (9, ([26, 27], [1, 2, 10, 11], [30], [0, 9])), (12, ([26, 27], [1, 2, 10, 11], [30], [0, 12])), (13, ([26, 27], [1, 2, 10, 11], [30], [0, 13, 14])), (14, ([26, 27], [1, 2, 10, 11], [30], [0, 14])), (15, ([26, 27], [1, 2, 10, 11], [30], [0, 15, 16])), (16, ([26, 27], [1, 2, 10, 11], [30], [0, 16])), (17, ([26, 27], [1, 2, 10, 11], [30], [0, 17, 18])), (18, ([26, 27], [1, 2, 10, 11], [30], [0, 18])), (19, ([26, 27], [1, 2, 10, 11], [30], [0, 19, 20])), (20, ([26, 27], [1, 2, 10, 11], [30], [0, 20])), (21, ([26, 27], [1, 2, 10, 11], [30], [0, 21, 22])), (22, ([26, 27], [1, 2, 10, 11], [30], [0, 22])), (23, ([26, 27], [1, 2, 10, 11], [30], [0, 23, 24])), (24, ([26, 27], [1, 2, 10, 11], [30], [0, 24])), (25, ([], [26, 0, 25], [30, 31], [1, 2, 10, 11])), (26, ([], [26, 0], [30, 31], [1, 2, 10, 11])), (27, ([26], [0, 27, 28], [30, 31], [1, 2, 10, 11])), (28, ([26, 27], [1, 2, 10, 11], [30], [0, 28])), (29, ([26, 27], [1, 2, 10, 11], [], [30, 0, 29])), (30, ([26, 27], [1, 2, 10, 11], [], [30, 0])), (31, ([26, 27], [1, 2, 10, 11], [30], [0, 31]))],
  [],
  [],
  [(0, ([26, 27], [1, 2, 10, 11], [30], [0, 3])), (7, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 7, 8])), (8, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 8])), (9, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 9])), (12, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 12])), (13, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 13, 14])), (14, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 14])), (15, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 15, 16])), (16, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 16])), (17, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 17, 18])), (18, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 18])), (19, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 19, 20])), (20, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 20])), (21, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 21, 22])), (22, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 22])), (23, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 23, 24])), (24, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 24])), (25, ([], [26, 0, 3, 25], [30, 31], [1, 2, 10, 11])), (26, ([], [26, 0, 3], [30, 31], [1, 2, 10, 11])), (27, ([26], [0, 3, 27, 28], [30, 31], [1, 2, 10, 11])), (28, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 28])), (29, ([26, 27], [1, 2, 10, 11], [], [30, 0, 3, 29])), (30, ([26, 27], [1, 2, 10, 11], [], [30, 0, 3])), (31, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 31]))],
  [(0, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4])), (3, ([26, 27], [1, 2, 10, 11], [30, 0], [3, 4])), (7, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 7, 8])), (8, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 8])), (9, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 9])), (12, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 12])), (13, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 13, 14])), (14, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 14])), (15, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 15, 16])), (16, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 16])), (17, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 17, 18])), (18, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 18])), (19, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 19, 20])), (20, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 20])), (21, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 21, 22])), (22, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 22])), (23, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 23, 24])), (24, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 24])), (25, ([], [26, 0, 3, 4, 25], [30, 31], [1, 2, 10, 11])), (26, ([], [26, 0, 3, 4], [30, 31], [1, 2, 10, 11])), (27, ([26], [0, 3, 4, 27, 28], [30, 31], [1, 2, 10, 11])), (28, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 28])), (29, ([26, 27], [1, 2, 10, 11], [], [30, 0, 3, 4, 29])), (30, ([26, 27], [1, 2, 10, 11], [], [30, 0, 3, 4])), (31, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 31]))],
  [(0, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5])), (3, ([26, 27], [1, 2, 10, 11], [30, 0], [3, 4, 5])), (4, ([26, 27], [1, 2, 10, 11], [30, 0, 3], [4, 5])), (7, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 7, 8])), (8, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 8])), (9, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 9])), (12, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 12])), (13, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 13, 14])), (14, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 14])), (15, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 15, 16])), (16, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 16])), (17, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 17, 18])), (18, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 18])), (19, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 19, 20])), (20, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 20])), (21, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 21, 22])), (22, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 22])), (23, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 23, 24])), (24, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 24])), (25, ([], [26, 0, 3, 4, 5, 25], [30, 31], [1, 2, 10, 11])), (26, ([], [26, 0, 3, 4, 5], [30, 31], [1, 2, 10, 11])), (27, ([26], [0, 3, 4, 5, 27, 28], [30, 31], [1, 2, 10, 11])), (28, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 28])), (29, ([26, 27], [1, 2, 10, 11], [], [30, 0, 3, 4, 5, 29])), (30, ([26, 27], [1, 2, 10, 11], [], [30, 0, 3, 4, 5])), (31, ([26, 27], [1, 2, 10, 11], [30], [0, 3, 4, 5, 31]))],
  [],
  [],
  [],
  [(1, ([26, 27], [1, 7, 8, 9], [30], [0, 3, 4, 2])), (5, ([26, 27], [1, 7, 8, 9, 5], [30], [0, 3, 4, 2])), (6, ([26, 27], [1, 7, 8, 9, 6], [30], [0, 3, 4, 2])), (7, ([26, 27, 1], [7, 8, 9], [30], [0, 3, 4, 2])), (8, ([26, 27, 1, 7], [8, 9], [30], [0, 3, 4, 2])), (10, ([26, 27], [1, 7, 8, 9, 10, 11], [30], [0, 3, 4, 2])), (11, ([26, 27], [1, 7, 8, 9, 11], [30], [0, 3, 4, 2])), (12, ([26, 27], [1, 7, 8, 9, 12, 13], [30], [0, 3, 4, 2])), (13, ([26, 27], [1, 7, 8, 9, 13], [30], [0, 3, 4, 2])), (14, ([26, 27], [1, 7, 8, 9, 14, 15], [30], [0, 3, 4, 2])), (15, ([26, 27], [1, 7, 8, 9, 15], [30], [0, 3, 4, 2])), (16, ([26, 27], [1, 7, 8, 9, 16, 17], [30], [0, 3, 4, 2])), (17, ([26, 27], [1, 7, 8, 9, 17], [30], [0, 3, 4, 2])), (18, ([26, 27], [1, 7, 8, 9, 18, 19], [30], [0, 3, 4, 2])), (19, ([26, 27], [1, 7, 8, 9, 19], [30], [0, 3, 4, 2])), (20, ([26, 27], [1, 7, 8, 9, 20, 21], [30], [0, 3, 4, 2])), (21, ([26, 27], [1, 7, 8, 9, 21], [30], [0, 3, 4, 2])), (22, ([26, 27], [1, 7, 8, 9, 22, 23], [30], [0, 3, 4, 2])), (23, ([26, 27], [1, 7, 8, 9, 23], [30], [0, 3, 4, 2])), (24, ([26, 27], [1, 7, 8, 9, 24, 25], [30], [0, 3, 4, 2])), (25, ([26, 27], [1, 7, 8, 9, 25], [30], [0, 3, 4, 2])), (26, ([], [26, 27, 1, 7, 8, 9], [30], [0, 3, 4, 2])), (27, ([26], [27, 1, 7, 8, 9], [30], [0, 3, 4, 2])), (28, ([26, 27], [1, 7, 8, 9, 28, 29], [30], [0, 3, 4, 2])), (29, ([26, 27], [1, 7, 8, 9, 29], [30], [0, 3, 4, 2])), (30, ([26], [0, 3, 4, 2], [], [30, 31, 1, 7, 8, 9])), (31, ([26, 27], [1, 7, 8, 9, 31], [30], [0, 3, 4, 2]))],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []
]

def checkSingleVertex (v : ℕ) : Bool :=
  (List.range 32).all (fun w =>
    (w == v) ||
    (N0.getD v []).contains w ||
    (safeOpts.getD v []).contains w ||
    match (singleRows.getD v []).find? (fun p => p.1 == w) with
    | some (_, wit) => validWit [(v, w)] wit
    | none => false)

def checkSingles : Bool :=
  usedVerts.all checkSingleVertex

inductive Tree where
  | leaf (w : Wit)
  | split (v : ℕ) (cs : Tree)
  | bnil
  | bcons (w : ℕ) (t : Tree) (rest : Tree)

def isNode : Tree → Bool
  | .leaf _ => true
  | .split _ _ => true
  | _ => false

def checkTree (acc : List (ℕ × ℕ)) (v : ℕ) (ws : List ℕ) : Tree → Bool
  | .leaf w => validWit acc w
  | .split v' cs =>
    usedVerts.contains v' && decide (v' < 32) && !(isNode cs) && checkTree acc v' (safeOpts.getD v' []) cs
  | .bnil => ws.isEmpty
  | .bcons w' sub rest =>
    match ws with
    | [] => false
    | w :: ws' =>
      (w == w') && isNode sub && checkTree ((v, w) :: acc) 0 [] sub && checkTree acc v ws' rest

def proofTree : Tree :=
.split 9 (
    .bcons 3
      (.split 0 (
        .bcons 2 (.leaf ([26, 27], [1, 7, 8, 9, 3], [30], [0, 2])) (.bcons 4 (.leaf ([26, 27], [1, 7, 8, 9, 3], [30], [0, 4, 2])) (.bcons 5 (.leaf ([26, 27], [1, 7, 8, 9, 3], [30], [0, 5, 6, 2])) (.bcons 6 (.leaf ([26, 27], [1, 7, 8, 9, 3], [30], [0, 6, 2])) (.bcons 10 (.leaf ([26, 27], [1, 7, 8, 9, 3], [30], [0, 10])) (.bcons 11 (.leaf ([26, 27], [1, 7, 8, 9, 3], [30], [0, 11, 12])) (.bnil))))))
      ))
      (.bcons 4
        (.split 3 (
          .bcons 2
            (.leaf ([26, 27], [1, 7, 8, 9, 4, 5], [30], [0, 3, 2]))
            (.bcons 5
              (.split 4 (
                .bcons 1
                  (.leaf ([26, 27], [1, 7, 8, 9, 4], [30], [0, 3, 5, 6, 2]))
                  (.bcons 6
                    (.split 5 (
                      .bcons 2 (.leaf ([26, 27], [1, 7, 8, 9, 4, 6], [30], [0, 3, 5, 2])) (.bcons 10 (.leaf ([26, 27], [1, 7, 8, 9, 4, 6], [30], [0, 3, 5, 10])) (.bcons 11 (.leaf ([26, 27], [1, 7, 8, 9, 4, 6], [30], [0, 3, 5, 11, 12])) (.bnil)))
                    ))
                    (.bcons 10 (.leaf ([26, 27], [1, 7, 8, 9, 4, 10, 11], [30], [0, 3, 5, 6, 2])) (.bcons 11 (.leaf ([26, 27], [1, 7, 8, 9, 4, 11], [30], [0, 3, 5, 6, 2])) (.bnil))))
              ))
              (.bcons 6 (.leaf ([26, 27], [1, 7, 8, 9, 4, 5], [30], [0, 3, 6, 2])) (.bcons 10 (.leaf ([26, 27], [1, 7, 8, 9, 4, 5], [30], [0, 3, 10])) (.bcons 11 (.leaf ([26, 27], [1, 7, 8, 9, 4, 5], [30], [0, 3, 11, 12])) (.bnil)))))
        ))
        (.bnil))
  )

lemma N0_len_le : (List.range 32).all (fun v => decide ((N0.getD v []).length ≤ 2)) = true := by
  decide

lemma usedVerts_lt_bool : usedVerts.all (fun v => decide (v < 32)) = true := by
  decide

lemma usedVerts_lt (v : ℕ) (hv : v ∈ usedVerts) : v < 32 := by
  have h := usedVerts_lt_bool
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h v hv

lemma singles_ok : checkSingles = true := by
  decide

lemma tree_ok : checkTree [] 0 [] proofTree = true := by
  decide

lemma checkSingles_sound {v w : ℕ} (hv : v ∈ usedVerts) (hw : w < 32)
    (hne : w ≠ v) (hnN : w ∉ N0.getD v []) (hns : w ∉ safeOpts.getD v [])
    (hc : checkSingles = true) :
    ∃ wit : Wit, validWit [(v, w)] wit = true := by
  unfold checkSingles checkSingleVertex at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have hvw := hc v hv w hw
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hvw
  rcases hvw with ((h1 | h2) | h3) | h4
  · exact absurd h1 hne
  · exact absurd h2 hnN
  · exact absurd h3 hns
  · cases hfind : List.find? (fun p => p.1 == w) (singleRows.getD v []) with
    | none =>
      simp only [List.getD_eq_getElem?_getD] at hfind h4
      rw [hfind] at h4
      simp at h4
    | some p =>
      simp only [List.getD_eq_getElem?_getD] at hfind h4
      rw [hfind] at h4
      exact ⟨p.2, h4⟩

def BranchHyp (e : ℕ → ℕ) (v : ℕ) (ws : List ℕ) : Tree → Prop
  | .bnil => v ∈ usedVerts ∧ e v ∈ ws
  | .bcons _ _ _ => v ∈ usedVerts ∧ e v ∈ ws
  | _ => True

lemma BranchHyp_of_isNode_false {e : ℕ → ℕ} {v : ℕ} {ws : List ℕ} {t : Tree}
    (h : isNode t = false) (hp : v ∈ usedVerts ∧ e v ∈ ws) : BranchHyp e v ws t := by
  cases t <;> simp_all [isNode, BranchHyp]

lemma BranchHyp_of_isNode_true {e : ℕ → ℕ} {v : ℕ} {ws : List ℕ} {t : Tree}
    (h : isNode t = true) : BranchHyp e v ws t := by
  cases t <;> simp_all [isNode, BranchHyp]

lemma checkTree_sound_gen {M : List (List ℕ)}
    (hN : ∀ v < 32, ∀ w ∈ N0.getD v [], w ∈ M.getD v [])
    (e : ℕ → ℕ) (he : ∀ v ∈ usedVerts, e v ∈ safeOpts.getD v [] ∧ e v ∈ M.getD v [])
    (t : Tree) :
    ∀ (acc : List (ℕ × ℕ)) (v : ℕ) (ws : List ℕ),
      (∀ p ∈ acc, p.2 ∈ M.getD p.1 []) →
      BranchHyp e v ws t →
      checkTree acc v ws t = true →
      ∃ p q : ℕ → ℕ, p 0 = 26 ∧ q 0 = 30 ∧
        (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  induction t with
  | leaf w =>
    intro acc _ _ hacc _ ht
    exact validWit_sound hN hacc ht
  | split v' cs ih =>
    intro acc _ _ hacc _ ht
    simp only [checkTree, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_true_eq] at ht
    exact ih acc v' (safeOpts.getD v' []) hacc
      (BranchHyp_of_isNode_false ht.1.2 ⟨ht.1.1.1, (he v' ht.1.1.1).1⟩) ht.2
  | bnil =>
    intro _ _ ws _ hb ht
    simp only [checkTree, List.isEmpty_iff] at ht
    rcases hb with ⟨_, hmem⟩
    rw [ht] at hmem
    simp at hmem
  | bcons w' sub rest ih_sub ih_rest =>
    intro acc v ws hacc hb ht
    rcases hb with ⟨hv, hew⟩
    cases ws with
    | nil => simp at hew
    | cons w ws' =>
      simp only [checkTree, Bool.and_eq_true, beq_iff_eq] at ht
      rw [List.mem_cons] at hew
      rcases hew with h_eq | h_mem
      · rw [← h_eq] at ht
        have hacc' : ∀ q ∈ (v, e v) :: acc, q.2 ∈ M.getD q.1 [] := by
          intro q hq
          rw [List.mem_cons] at hq
          rcases hq with hq_eq | hq'
          · rw [hq_eq]
            exact (he v hv).2
          · exact hacc q hq'
        exact ih_sub ((v, e v) :: acc) 0 [] hacc' (BranchHyp_of_isNode_true ht.1.1.2) ht.1.2
      · have hb_rest : BranchHyp e v ws' rest := by
          cases rest <;> simp only [BranchHyp] <;> exact ⟨hv, h_mem⟩
        exact ih_rest acc v ws' hacc hb_rest ht.2

lemma checkTree_sound {M : List (List ℕ)}
    (hN : ∀ v < 32, ∀ w ∈ N0.getD v [], w ∈ M.getD v [])
    (e : ℕ → ℕ) (he : ∀ v ∈ usedVerts, e v ∈ safeOpts.getD v [] ∧ e v ∈ M.getD v [])
    (t : Tree) (hnode : isNode t = true) (ht : checkTree [] 0 [] t = true) :
    ∃ p q : ℕ → ℕ, p 0 = 26 ∧ q 0 = 30 ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  checkTree_sound_gen hN e he t [] 0 [] (fun _ hp => by simp at hp) (BranchHyp_of_isNode_true hnode) ht

end PEqualNP.Outside.L_lib_31248_aux

theorem PEqualNP.Outside.L_lib_31248 : (
  let N : List (List ℕ) := [[1, 3], [2, 7], [0, 10], [1, 4], [2, 5], [1, 6], [1, 2], [2, 8], [0, 9], [0, 2], [0, 11], [1, 12], [0, 13], [1, 14], [0, 15], [1, 16], [0, 17], [1, 18], [0, 19], [1, 20], [0, 21], [1, 22], [0, 23], [1, 24], [0, 25], [1, 26], [0, 27], [1, 28], [0, 29], [1, 30], [0, 31], [0, 1]]
  ∀ M : List (List ℕ), M.length = 32 →
    (∀ v : ℕ, v < 32 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 32 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 26 ∧ q 0 = 30 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)
  ) := by
  intro N M _ hM
  have hN : ∀ v < 32, ∀ w ∈ PEqualNP.Outside.L_lib_31248_aux.N0.getD v [], w ∈ M.getD v [] :=
    fun v hv => (hM v hv).1
  have hex : ∀ v : ℕ, v < 32 → ∃ w : ℕ, w ∈ M.getD v [] ∧ w ∉ PEqualNP.Outside.L_lib_31248_aux.N0.getD v [] := by
    intro v hv
    by_contra hnone
    push Not at hnone
    have hsub : (M.getD v []).toFinset ⊆ (PEqualNP.Outside.L_lib_31248_aux.N0.getD v []).toFinset := by
      intro w hw
      rw [List.mem_toFinset] at hw ⊢
      exact hnone w hw
    have hcard1 : 3 ≤ (M.getD v []).toFinset.card := (hM v hv).2.2
    have hcard2 : (M.getD v []).toFinset.card ≤ (PEqualNP.Outside.L_lib_31248_aux.N0.getD v []).toFinset.card :=
      Finset.card_le_card hsub
    have hcard3 : (PEqualNP.Outside.L_lib_31248_aux.N0.getD v []).toFinset.card ≤ (PEqualNP.Outside.L_lib_31248_aux.N0.getD v []).length :=
      List.toFinset_card_le _
    have hlen : (PEqualNP.Outside.L_lib_31248_aux.N0.getD v []).length ≤ 2 := by
      have h0 := PEqualNP.Outside.L_lib_31248_aux.N0_len_le
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h0
      exact h0 v hv
    omega
  let e : ℕ → ℕ := fun v => if hv : v < 32 then Classical.choose (hex v hv) else 0
  have he_spec : ∀ v < 32, e v ∈ M.getD v [] ∧ e v ∉ PEqualNP.Outside.L_lib_31248_aux.N0.getD v [] ∧ e v < 32 ∧ e v ≠ v := by
    intro v hv
    have hspec := Classical.choose_spec (hex v hv)
    have hev : e v = Classical.choose (hex v hv) := by simp [e, hv]
    rw [hev]
    have hbounds := (hM v hv).2.1 _ hspec.1
    exact ⟨hspec.1, hspec.2, hbounds.1, hbounds.2⟩
  by_cases hsafe : ∀ v ∈ PEqualNP.Outside.L_lib_31248_aux.usedVerts, e v ∈ PEqualNP.Outside.L_lib_31248_aux.safeOpts.getD v []
  · exact PEqualNP.Outside.L_lib_31248_aux.checkTree_sound hN e
      (fun v hv => ⟨hsafe v hv, (he_spec v (PEqualNP.Outside.L_lib_31248_aux.usedVerts_lt v hv)).1⟩)
      _ rfl PEqualNP.Outside.L_lib_31248_aux.tree_ok
  · push Not at hsafe
    obtain ⟨v, hv_used, hns⟩ := hsafe
    have hv := PEqualNP.Outside.L_lib_31248_aux.usedVerts_lt v hv_used
    obtain ⟨hmv, hnN, hwl, hne⟩ := he_spec v hv
    obtain ⟨wit, hwit⟩ := PEqualNP.Outside.L_lib_31248_aux.checkSingles_sound
      hv_used hwl hne hnN hns PEqualNP.Outside.L_lib_31248_aux.singles_ok
    exact PEqualNP.Outside.L_lib_31248_aux.validWit_sound hN
      (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hmv) hwit
