import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2347

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def dot (d : ℕ) (i j : Fin (2 ^ d)) : Bool :=
  decide (((List.range d).countP (fun t => i.val.testBit t && j.val.testBit t)) % 2 = 1)

def xorFin {d : ℕ} (i j : Fin (2 ^ d)) : Fin (2 ^ d) :=
  ⟨i.val ^^^ j.val, Nat.xor_lt_two_pow i.isLt j.isLt⟩

def toVec (d : ℕ) (x : Fin (2 ^ d)) : Fin d → ZMod 2 :=
  fun t => if x.val.testBit t.val then 1 else 0

theorem testBit_eq_false_of_lt {x d t : ℕ} (hx : x < 2 ^ d) (ht : d ≤ t) :
    x.testBit t = false := by
  have hpow : 2 ^ d ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  have hlt : x < 2 ^ t := lt_of_lt_of_le hx hpow
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

theorem toVec_inj (d : ℕ) : Function.Injective (toVec d) := by
  intro x y h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < d
  · have ht' := congrFun h ⟨t, ht⟩
    simp only [toVec] at ht'
    cases hx : x.val.testBit t <;> cases hy : y.val.testBit t <;> simp_all [show (1 : ZMod 2) ≠ 0 by decide]
  · have hdt : d ≤ t := by omega
    rw [testBit_eq_false_of_lt x.isLt hdt, testBit_eq_false_of_lt y.isLt hdt]

noncomputable def toVecEquiv (d : ℕ) : Fin (2 ^ d) ≃ (Fin d → ZMod 2) :=
  Equiv.ofBijective (toVec d) ((Fintype.bijective_iff_injective_and_card (toVec d)).2 ⟨toVec_inj d, by simp⟩)

noncomputable def ofVec (d : ℕ) : (Fin d → ZMod 2) ≃ Fin (2 ^ d) :=
  (toVecEquiv d).symm

theorem toVec_ofVec (d : ℕ) (v : Fin d → ZMod 2) : toVec d (ofVec d v) = v :=
  (toVecEquiv d).apply_symm_apply v

theorem ofVec_toVec (d : ℕ) (x : Fin (2 ^ d)) : ofVec d (toVec d x) = x :=
  (toVecEquiv d).symm_apply_apply x

theorem toVec_xor (d : ℕ) (i j : Fin (2 ^ d)) :
    toVec d (xorFin i j) = toVec d i + toVec d j := by
  ext t
  simp only [Pi.add_apply, toVec, xorFin, Nat.testBit_xor]
  cases i.val.testBit t.val <;> cases j.val.testBit t.val <;> decide

theorem xorFin_symm {d : ℕ} (i j : Fin (2 ^ d)) : xorFin i j = xorFin j i := by
  apply toVec_inj d
  rw [toVec_xor, toVec_xor, add_comm]

theorem xorFin_assoc {d : ℕ} (i j k : Fin (2 ^ d)) :
    xorFin (xorFin i j) k = xorFin i (xorFin j k) := by
  apply toVec_inj d
  simp only [toVec_xor, add_assoc]

theorem xorFin_self {d : ℕ} (i : Fin (2 ^ d)) : xorFin i i = 0 := by
  apply toVec_inj d
  ext t
  simp only [toVec_xor, Pi.add_apply]
  have hz : toVec d 0 = 0 := by
    ext s
    simp [toVec]
  rw [hz]
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this (toVec d i t)

theorem xorFin_zero_left {d : ℕ} (i : Fin (2 ^ d)) : xorFin 0 i = i := by
  apply toVec_inj d
  have hz : toVec d 0 = 0 := by
    ext s
    simp [toVec]
  rw [toVec_xor, hz, zero_add]

theorem xorFin_zero_right {d : ℕ} (i : Fin (2 ^ d)) : xorFin i 0 = i := by
  rw [xorFin_symm, xorFin_zero_left]

theorem xorFin_cancel_right {d : ℕ} (i j : Fin (2 ^ d)) : xorFin (xorFin i j) j = i := by
  rw [xorFin_assoc, xorFin_self, xorFin_zero_right]

theorem countP_mod_two (d : ℕ) (p : ℕ → Bool) :
    decide (((List.range d).countP p) % 2 = 1) =
      decide ((∑ t : Fin d, if p t.val then (1 : ZMod 2) else 0) = 1) := by
  induction d with
  | zero =>
    simp only [List.range_zero, List.countP_nil, Nat.zero_mod, Fin.sum_univ_zero]
    rfl
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, Fin.sum_univ_castSucc]
    have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    cases hp : p k
    · simpa [Fin.val_castSucc, Fin.val_last, hp] using ih
    · simp only [Fin.val_castSucc, Fin.val_last, hp, ↓reduceIte, Nat.zero_add]
      have ih' := ih
      rcases hz (∑ t : Fin k, if p t.val then (1 : ZMod 2) else 0) with h0 | h1
      · have hzero : (List.range k).countP p % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one ((List.range k).countP p) with hm | hm
          · exact hm
          · exfalso
            rw [h0] at ih'
            simp [hm] at ih'
        rw [show ((List.range k).countP p + 1) % 2 = 1 by omega, h0]
        decide
      · have hone : (List.range k).countP p % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one ((List.range k).countP p) with hm | hm
          · exfalso
            rw [h1] at ih'
            simp [hm] at ih'
          · exact hm
        rw [show ((List.range k).countP p + 1) % 2 = 0 by omega, h1]
        decide

theorem dot_eq_inner (d : ℕ) (i j : Fin (2 ^ d)) :
    dot d i j = decide (∑ t : Fin d, toVec d i t * toVec d j t = 1) := by
  unfold dot
  rw [countP_mod_two]
  refine congrArg (fun z : ZMod 2 => decide (z = 1)) (Finset.sum_congr rfl fun t _ => ?_)
  simp only [toVec]
  cases i.val.testBit t.val <;> cases j.val.testBit t.val <;> decide

theorem dot_symm (d : ℕ) (i j : Fin (2 ^ d)) : dot d i j = dot d j i := by
  rw [dot_eq_inner, dot_eq_inner]
  exact congrArg (fun z : ZMod 2 => decide (z = 1))
    (Finset.sum_congr rfl fun t _ => mul_comm (toVec d i t) (toVec d j t))

theorem dot_zero_left (d : ℕ) (j : Fin (2 ^ d)) : dot d 0 j = false := by
  rw [dot_eq_inner]
  have hz : ∀ t : Fin d, toVec d 0 t = 0 := fun t => by simp [toVec]
  simp [hz]

theorem dot_zero_right (d : ℕ) (i : Fin (2 ^ d)) : dot d i 0 = false := by
  rw [dot_symm, dot_zero_left]

theorem dot_xor_left (d : ℕ) (i₁ i₂ j : Fin (2 ^ d)) :
    dot d (xorFin i₁ i₂) j = xor (dot d i₁ j) (dot d i₂ j) := by
  rw [dot_eq_inner, dot_eq_inner, dot_eq_inner]
  have hsum : (∑ t : Fin d, toVec d (xorFin i₁ i₂) t * toVec d j t) =
      (∑ t : Fin d, toVec d i₁ t * toVec d j t) + (∑ t : Fin d, toVec d i₂ t * toVec d j t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [toVec_xor, Pi.add_apply, add_mul]
  rw [hsum]
  generalize (∑ t : Fin d, toVec d i₁ t * toVec d j t) = a
  generalize (∑ t : Fin d, toVec d i₂ t * toVec d j t) = b
  revert a b
  decide

theorem dot_xor_right (d : ℕ) (i j₁ j₂ : Fin (2 ^ d)) :
    dot d i (xorFin j₁ j₂) = xor (dot d i j₁) (dot d i j₂) := by
  rw [dot_symm, dot_xor_left, dot_symm d j₁ i, dot_symm d j₂ i]

theorem exists_unit_dot_true {d : ℕ} {a : Fin (2 ^ d)} (ha : a ≠ 0) :
    ∃ e : Fin (2 ^ d), dot d a e = true := by
  have hne : toVec d a ≠ toVec d 0 := fun he => ha (toVec_inj d he)
  have hex : ∃ t : Fin d, toVec d a t ≠ toVec d 0 t := by
    by_contra hno
    apply hne
    ext t
    by_contra ht
    exact hno ⟨t, ht⟩
  rcases hex with ⟨t, ht⟩
  have ha1 : toVec d a t = 1 := by
    simp only [toVec] at ht ⊢
    cases hb : a.val.testBit t.val with
    | false => exfalso; apply ht; simp [hb]
    | true => simp
  refine ⟨ofVec d (Pi.single t 1), ?_⟩
  rw [dot_eq_inner]
  have hsum : (∑ s : Fin d, toVec d a s * toVec d (ofVec d (Pi.single t 1)) s) = toVec d a t := by
    rw [toVec_ofVec]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs
      simp [Pi.single_eq_of_ne hs]
    · intro hmem
      exact absurd (Finset.mem_univ t) hmem
  rw [hsum, ha1]
  decide

def bsign (b : Bool) : ℤ := if b then -1 else 1

theorem bsign_sq (b : Bool) : (bsign b) ^ 2 = 1 := by
  cases b <;> decide

theorem bsign_mul (a b : Bool) : bsign a * bsign b = bsign (xor a b) := by
  cases a <;> cases b <;> decide

theorem sum_bsign_dot {d : ℕ} {a : Fin (2 ^ d)} (ha : a ≠ 0) :
    (∑ j : Fin (2 ^ d), bsign (dot d a j)) = 0 := by
  rcases exists_unit_dot_true ha with ⟨e, hae⟩
  have hbij : (∑ j : Fin (2 ^ d), bsign (dot d a j)) =
      ∑ j : Fin (2 ^ d), bsign (dot d a (xorFin j e)) := by
    refine Fintype.sum_equiv ⟨fun j => xorFin j e, fun j => xorFin j e,
      fun j => xorFin_cancel_right j e, fun j => xorFin_cancel_right j e⟩ _ _
      (fun j => by dsimp; rw [xorFin_cancel_right])
  have hflip : ∀ j : Fin (2 ^ d), bsign (dot d a (xorFin j e)) = -bsign (dot d a j) := by
    intro j
    rw [dot_xor_right, hae]
    cases dot d a j <;> decide
  have hneg : (∑ j : Fin (2 ^ d), bsign (dot d a j)) =
      -(∑ j : Fin (2 ^ d), bsign (dot d a j)) := by
    conv_lhs => rw [hbij]
    simp_rw [hflip, Finset.sum_neg_distrib]
  omega

theorem lindsey_bound (d : ℕ) (A B : Finset (Fin (2 ^ d))) (w₁ w₂ : Fin (2 ^ d) → ℤ)
    (hw₁ : ∀ i, (w₁ i) ^ 2 = 1) (hw₂ : ∀ j, (w₂ j) ^ 2 = 1) :
    (∑ i ∈ A, ∑ j ∈ B, w₁ i * w₂ j * bsign (dot d i j)) ^ 2 ≤
      (2 ^ d : ℤ) * (A.card : ℤ) * (B.card : ℤ) := by
  let F : Fin (2 ^ d) → ℤ := fun j => ∑ i ∈ A, w₁ i * bsign (dot d i j)
  have hswap : (∑ i ∈ A, ∑ j ∈ B, w₁ i * w₂ j * bsign (dot d i j)) = ∑ j ∈ B, w₂ j * F j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hswap]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq B w₂ F
  have hw2sum : (∑ j ∈ B, (w₂ j) ^ 2) = (B.card : ℤ) := by
    calc (∑ j ∈ B, (w₂ j) ^ 2) = ∑ _ ∈ B, (1 : ℤ) := Finset.sum_congr rfl fun j _ => hw₂ j
      _ = (B.card : ℤ) := by simp
  have hF_le : (∑ j ∈ B, (F j) ^ 2) ≤ ∑ j : Fin (2 ^ d), (F j) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg (F j))
  have hF_eq : (∑ j : Fin (2 ^ d), (F j) ^ 2) = (2 ^ d : ℤ) * (A.card : ℤ) := by
    have hexp : ∀ j : Fin (2 ^ d), (F j) ^ 2 =
        ∑ i₁ ∈ A, ∑ i₂ ∈ A, w₁ i₁ * w₁ i₂ * bsign (dot d (xorFin i₁ i₂) j) := by
      intro j
      simp only [F, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      rw [dot_xor_left, ← bsign_mul]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hcomm : (∑ i₁ ∈ A, ∑ j : Fin (2 ^ d), ∑ i₂ ∈ A, w₁ i₁ * w₁ i₂ * bsign (dot d (xorFin i₁ i₂) j)) =
        ∑ i₁ ∈ A, ∑ i₂ ∈ A, w₁ i₁ * w₁ i₂ * ∑ j : Fin (2 ^ d), bsign (dot d (xorFin i₁ i₂) j) := by
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [← Finset.mul_sum]
    rw [hcomm]
    have hdiag : ∀ i₁ ∈ A, (∑ i₂ ∈ A, w₁ i₁ * w₁ i₂ * ∑ j : Fin (2 ^ d), bsign (dot d (xorFin i₁ i₂) j)) =
        (2 ^ d : ℤ) := by
      intro i₁ hi₁
      rw [Finset.sum_eq_single i₁]
      · rw [xorFin_self]
        have h0 : ∀ j : Fin (2 ^ d), bsign (dot d 0 j) = 1 := fun j => by
          rw [dot_zero_left]; decide
        simp_rw [h0]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hwsq : w₁ i₁ * w₁ i₁ = 1 := by simpa [sq] using hw₁ i₁
        calc w₁ i₁ * w₁ i₁ * ((2 ^ d : ℕ) : ℤ) = 1 * ((2 ^ d : ℕ) : ℤ) := by rw [hwsq]
          _ = (2 ^ d : ℤ) := by push_cast; ring
      · intro i₂ _ hi₂
        have hne : xorFin i₁ i₂ ≠ 0 := by
          intro he
          apply hi₂
          have hvec := congrArg (toVec d) he
          rw [toVec_xor] at hvec
          have hz : toVec d 0 = 0 := by ext s; simp [toVec]
          rw [hz] at hvec
          apply toVec_inj d
          ext t
          have ht := congrFun hvec t
          simp only [Pi.add_apply, Pi.zero_apply] at ht
          generalize toVec d i₁ t = a at ht
          generalize toVec d i₂ t = b at ht
          revert a b ht
          decide
        rw [sum_bsign_dot hne, mul_zero]
      · intro hnot
        exact absurd hi₁ hnot
    calc (∑ i₁ ∈ A, ∑ i₂ ∈ A, w₁ i₁ * w₁ i₂ * ∑ j : Fin (2 ^ d), bsign (dot d (xorFin i₁ i₂) j))
        = ∑ _ ∈ A, (2 ^ d : ℤ) := Finset.sum_congr rfl hdiag
      _ = (A.card : ℤ) * (2 ^ d : ℤ) := by simp
      _ = (2 ^ d : ℤ) * (A.card : ℤ) := mul_comm _ _
  have hmul : (∑ j ∈ B, (w₂ j) ^ 2) * (∑ j ∈ B, (F j) ^ 2) ≤ (B.card : ℤ) * ((2 ^ d : ℤ) * (A.card : ℤ)) := by
    rw [hw2sum]
    exact mul_le_mul_of_nonneg_left (hF_le.trans_eq hF_eq) (by omega)
  linarith [hcs, hmul]

def matM (d : ℕ) (B : (Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool)) (i j : Fin (2 ^ d)) : Bool :=
  xor (dot d i j) (xor (B.1 i) (B.2 j))

theorem mono_rect_bound (d : ℕ) (B : (Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool))
    (A C : Finset (Fin (2 ^ d))) (c : Bool)
    (hconst : ∀ i ∈ A, ∀ j ∈ C, matM d B i j = c) :
    A.card * C.card ≤ 2 ^ d := by
  by_cases h0 : A.card * C.card = 0
  · rw [h0]; exact Nat.zero_le _
  · let w₁ : Fin (2 ^ d) → ℤ := fun i => bsign (B.1 i)
    let w₂ : Fin (2 ^ d) → ℤ := fun j => bsign (xor (B.2 j) c)
    have hL := lindsey_bound d A C w₁ w₂ (fun i => bsign_sq _) (fun j => bsign_sq _)
    have hsum : (∑ i ∈ A, ∑ j ∈ C, w₁ i * w₂ j * bsign (dot d i j)) = (A.card : ℤ) * (C.card : ℤ) := by
      have hterm : ∀ i ∈ A, ∀ j ∈ C, w₁ i * w₂ j * bsign (dot d i j) = 1 := by
        intro i hi j hj
        have hmc := hconst i hi j hj
        simp only [w₁, w₂, bsign_mul]
        have hxor : xor (xor (B.1 i) (xor (B.2 j) c)) (dot d i j) = false := by
          have h1 : xor (xor (B.1 i) (xor (B.2 j) (matM d B i j))) (dot d i j) = false := by
            unfold matM
            generalize dot d i j = x
            generalize B.1 i = y
            generalize B.2 j = z
            cases x <;> cases y <;> cases z <;> decide
          rwa [hmc] at h1
        rw [hxor]
        decide
      calc (∑ i ∈ A, ∑ j ∈ C, w₁ i * w₂ j * bsign (dot d i j))
          = ∑ _ ∈ A, ∑ _ ∈ C, (1 : ℤ) :=
              Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
        _ = (A.card : ℤ) * (C.card : ℤ) := by simp
    rw [hsum] at hL
    have hA : 0 < A.card := Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)
    have hC : 0 < C.card := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
    have hpos : (0 : ℤ) < (A.card : ℤ) * (C.card : ℤ) := by
      positivity
    have hle_z : (A.card : ℤ) * (C.card : ℤ) ≤ (2 ^ d : ℤ) := by
      nlinarith
    exact_mod_cast hle_z

theorem matM_xor_row (d : ℕ) (B : (Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool))
    (i₁ i₂ j : Fin (2 ^ d)) :
    xor (matM d B i₁ j) (matM d B i₂ j) = xor (dot d (xorFin i₁ i₂) j) (xor (B.1 i₁) (B.1 i₂)) := by
  unfold matM
  rw [dot_xor_left]
  generalize dot d i₁ j = a
  generalize dot d i₂ j = b
  generalize B.1 i₁ = c
  generalize B.1 i₂ = e
  generalize B.2 j = f
  cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> decide

theorem row_disagree_card (d : ℕ) (_hd : 1 ≤ d) (B : (Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool))
    (i₁ i₂ : Fin (2 ^ d)) (hi : i₁ ≠ i₂) :
    (Finset.univ.filter (fun j => matM d B i₁ j ≠ matM d B i₂ j)).card = 2 ^ d / 2 := by
  have hne : xorFin i₁ i₂ ≠ 0 := by
    intro he
    apply hi
    have h1 := xorFin_cancel_right i₁ i₂
    rw [he, xorFin_zero_left] at h1
    exact h1.symm
  rcases exists_unit_dot_true hne with ⟨e, hae⟩
  let D := Finset.univ.filter (fun j => matM d B i₁ j ≠ matM d B i₂ j)
  let D' := Finset.univ.filter (fun j => matM d B i₁ j = matM d B i₂ j)
  have hflip : ∀ j : Fin (2 ^ d), matM d B i₁ (xorFin j e) ≠ matM d B i₂ (xorFin j e) ↔
      matM d B i₁ j = matM d B i₂ j := by
    intro j
    have hdiff : ∀ p q : Bool, (p ≠ q) ↔ (xor p q = true) := by decide
    have heq : ∀ p q : Bool, (p = q) ↔ (xor p q = false) := by decide
    rw [hdiff (matM d B i₁ (xorFin j e)) (matM d B i₂ (xorFin j e)),
      heq (matM d B i₁ j) (matM d B i₂ j), matM_xor_row, matM_xor_row, dot_xor_right, hae]
    generalize dot d (xorFin i₁ i₂) j = x
    generalize xor (B.1 i₁) (B.1 i₂) = y
    cases x <;> cases y <;> decide
  have hbij : D.card = D'.card := by
    refine Finset.card_bij (fun j _ => xorFin j e) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hflip (xorFin j e)).1 (by
        rw [xorFin_cancel_right]
        exact (Finset.mem_filter.1 hj).2)⟩
    · intro j₁ _ j₂ _ heq
      have := congrArg (fun z => xorFin z e) heq
      simpa [xorFin_cancel_right] using this
    · intro j hj
      refine ⟨xorFin j e, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, xorFin_cancel_right j e⟩
      exact (hflip j).2 (Finset.mem_filter.1 hj).2
  have hsum : D.card + D'.card = 2 ^ d := by
    have hunion : D ∪ D' = Finset.univ := by
      ext j
      simp [D, D', ne_or_eq]
    have hdisj : Disjoint D D' := Finset.disjoint_left.2 fun j hj hj' =>
      (Finset.mem_filter.1 hj).2 (Finset.mem_filter.1 hj').2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  change D.card = 2 ^ d / 2
  omega

theorem col_disagree_card (d : ℕ) (hd : 1 ≤ d) (B : (Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool))
    (j₁ j₂ : Fin (2 ^ d)) (hj : j₁ ≠ j₂) :
    (Finset.univ.filter (fun i => matM d B i j₁ ≠ matM d B i j₂)).card = 2 ^ d / 2 := by
  rw [← row_disagree_card d hd (B.2, B.1) j₁ j₂ hj]
  congr 1
  apply Finset.filter_congr
  intro i _
  simp only [matM]
  rw [dot_symm d i j₁, dot_symm d i j₂]
  generalize dot d j₁ i = a
  generalize dot d j₂ i = b
  generalize B.1 i = c
  generalize B.2 j₁ = e
  generalize B.2 j₂ = f
  cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> decide

theorem exp_le_quad_pos {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h1 := Real.add_one_le_exp (-x)
  have hpos : 0 < 1 - x := by linarith
  have hexp : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul : Real.exp x * (1 - x) ≤ 1 := by
    calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
      _ = 1 := hexp
  have hpoly : 1 ≤ (1 + x + 2 * x ^ 2) * (1 - x) := by nlinarith
  nlinarith

theorem exp_neg_le_quad {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1 / 2) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  have h1 := Real.add_one_le_exp x
  have hpos : 0 < 1 + x := by linarith
  have hexp : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hmul : Real.exp (-x) * (1 + x) ≤ 1 := by
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos (-x)).le
      _ = 1 := hexp
  have hpoly : 1 ≤ (1 - x + x ^ 2) * (1 + x) := by nlinarith
  nlinarith

theorem two_pow_le_exp (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [pow_succ, Nat.cast_succ, Real.exp_add]
    exact mul_le_mul ih he1 (by norm_num) (Real.exp_pos k).le

theorem prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a t)) ?_ ?_ ?_
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    · exact Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    · exact (hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t))

theorem sum_prod_le_bool_pair {N : ℕ} (S : Finset (Fin N)) (σ : Fin N ≃ Fin N)
    (f : Fin N → Bool → Bool → ℝ) (M : Fin N → ℝ)
    (hf : ∀ i b₁ b₂, 0 ≤ f i b₁ b₂) (_hM : ∀ i, 0 ≤ M i)
    (hsum : ∀ i ∈ S, f i false false + f i false true + f i true false + f i true true ≤ 4 * M i) :
    (∑ B : (Fin N → Bool) × (Fin N → Bool), ∏ i ∈ S, f i (B.1 i) (B.2 (σ i))) ≤
      (2 ^ (2 * N) : ℝ) * ∏ i ∈ S, M i := by
  let g : Fin N → Bool × Bool → ℝ := fun i p => if i ∈ S then f i p.1 p.2 else 1
  let e1 : (Fin N → Bool) × (Fin N → Bool) ≃ (Fin N → Bool × Bool) :=
    { toFun := fun p i => (p.1 i, p.2 (σ i))
      invFun := fun q => (fun i => (q i).1, fun j => (q (σ.symm j)).2)
      left_inv := fun p => Prod.ext rfl (funext fun j => by simp)
      right_inv := fun q => funext fun i => by simp }
  have hrewrite : (∑ B : (Fin N → Bool) × (Fin N → Bool), ∏ i ∈ S, f i (B.1 i) (B.2 (σ i))) =
      ∑ q : Fin N → Bool × Bool, ∏ i : Fin N, g i (q i) := by
    refine Fintype.sum_equiv e1 _ _ fun B => ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hnot : (∏ i ∈ Finset.univ.filter (fun i => i ∉ S), g i (e1 B i)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hiS : i ∉ S := (Finset.mem_filter.1 hi).2
      simp [g, hiS]
    have hin : (∏ i ∈ S, g i (e1 B i)) = ∏ i ∈ S, f i (B.1 i) (B.2 (σ i)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [g, hi, e1]
    rw [hin, hnot, mul_one]
  rw [hrewrite, ← Fintype.prod_sum g]
  have hfac : ∀ i : Fin N, (∑ p : Bool × Bool, g i p) ≤ 4 * (if i ∈ S then M i else 1) := by
    intro i
    have hsum4 : (∑ p : Bool × Bool, g i p) = g i (false, false) + g i (false, true) +
        g i (true, false) + g i (true, true) := by
      rw [Fintype.sum_prod_type]
      simp
      ring
    rw [hsum4]
    by_cases hi : i ∈ S
    · simpa [g, hi] using hsum i hi
    · simp [g, hi]; norm_num
  have hnonneg : ∀ i : Fin N, 0 ≤ ∑ p : Bool × Bool, g i p := fun i =>
    Finset.sum_nonneg fun p _ => by by_cases hi : i ∈ S <;> simp [g, hi, hf]
  calc (∏ i : Fin N, ∑ p : Bool × Bool, g i p)
      ≤ ∏ i : Fin N, (4 * (if i ∈ S then M i else 1)) :=
          prod_le_prod_real Finset.univ _ _ (fun i _ => hnonneg i) (fun i _ => hfac i)
    _ = (∏ _ : Fin N, (4 : ℝ)) * (∏ i : Fin N, (if i ∈ S then M i else 1)) := by
          rw [Finset.prod_mul_distrib]
    _ = (2 ^ (2 * N) : ℝ) * (∏ i ∈ S, M i) := by
          have h4 : (∏ _ : Fin N, (4 : ℝ)) = (2 ^ (2 * N) : ℝ) := by
            simp [pow_mul]
            norm_num
          have hS : (∏ i : Fin N, (if i ∈ S then M i else 1)) = ∏ i ∈ S, M i := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
            have h1 : (∏ i ∈ Finset.univ.filter (fun i => i ∈ S), if i ∈ S then M i else 1) =
                ∏ i ∈ S, M i := by
              rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
              exact Finset.prod_congr rfl fun i hi => by simp [hi]
            have h2 : (∏ i ∈ Finset.univ.filter (fun i => i ∉ S), if i ∈ S then M i else 1) = 1 :=
              Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.1 hi).2]
            rw [h1, h2, mul_one]
          rw [h4, hS]

theorem chernoff_quarter_upper {N : ℕ} (S : Finset (Fin N)) (σ : Fin N ≃ Fin N)
    (t₁ t₂ : Fin N → Bool) (W : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 6)
    (C : Finset ((Fin N → Bool) × (Fin N → Bool)))
    (hC : ∀ B ∈ C, S.card + 4 * W ≤ 4 * (S.filter (fun i => B.1 i = t₁ i ∧ B.2 (σ i) = t₂ i)).card) :
    (C.card : ℝ) * Real.exp (4 * t * W) ≤ (2 ^ (2 * N) : ℝ) * Real.exp (6 * t ^ 2 * S.card) := by
  let f : Fin N → Bool → Bool → ℝ := fun i b₁ b₂ =>
    Real.exp (if b₁ = t₁ i ∧ b₂ = t₂ i then 3 * t else -t)
  let M : Fin N → ℝ := fun _ => Real.exp (6 * t ^ 2)
  have hsum : ∀ i ∈ S, f i false false + f i false true + f i true false + f i true true ≤ 4 * M i := by
    intro i _
    have hpos : Real.exp (3 * t) ≤ 1 + 3 * t + 18 * t ^ 2 := by
      have := exp_le_quad_pos (x := 3 * t) (by linarith) (by linarith)
      nlinarith
    have hneg : Real.exp (-t) ≤ 1 - t + t ^ 2 := exp_neg_le_quad ht0 (by linarith)
    have hexp_m : 1 + 6 * t ^ 2 ≤ Real.exp (6 * t ^ 2) := by
      linarith [Real.add_one_le_exp (6 * t ^ 2)]
    cases h1 : t₁ i <;> cases h2 : t₂ i <;>
      simp only [f, M, h1, h2, ↓reduceIte, and_self, Bool.false_eq_true, Bool.true_eq_false,
        and_false, and_true] <;>
      nlinarith
  have hE := sum_prod_le_bool_pair S σ f M (fun _ _ _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le) hsum
  have hprod_M : (∏ i ∈ S, M i) = Real.exp (6 * t ^ 2 * S.card) := by
    simp only [M, Finset.prod_const, ← Real.exp_nsmul, nsmul_eq_mul]
    ring_nf
  have hlower : (C.card : ℝ) * Real.exp (4 * t * W) ≤
      ∑ B ∈ C, ∏ i ∈ S, f i (B.1 i) (B.2 (σ i)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun B hB => ?_
    let A := S.filter (fun i => B.1 i = t₁ i ∧ B.2 (σ i) = t₂ i)
    have hAS : A ⊆ S := Finset.filter_subset _ S
    have hsplit : (∏ i ∈ S, f i (B.1 i) (B.2 (σ i))) =
        (∏ _ ∈ A, Real.exp (3 * t)) * ∏ _ ∈ S \ A, Real.exp (-t) := by
      rw [← Finset.prod_sdiff hAS, mul_comm]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_filter.1 hi).2
        simp [f, hi']
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hiS := (Finset.mem_sdiff.1 hi).1
        have hiA : ¬ (B.1 i = t₁ i ∧ B.2 (σ i) = t₂ i) := fun hc =>
          (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨hiS, hc⟩)
        simp [f, hiA]
    have hAc : A.card ≤ S.card := Finset.card_le_card hAS
    have hSA : (S \ A).card = S.card - A.card := Finset.card_sdiff_of_subset hAS
    rw [hsplit, Finset.prod_const, Finset.prod_const, ← Real.exp_nsmul, ← Real.exp_nsmul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hWc : (S.card : ℝ) + 4 * (W : ℝ) ≤ 4 * (A.card : ℝ) := by exact_mod_cast hC B hB
    have hSA_r : ((S \ A).card : ℝ) = (S.card : ℝ) - (A.card : ℝ) := by
      rw [hSA, Nat.cast_sub hAc]
    simp only [nsmul_eq_mul, hSA_r]
    nlinarith
  have hsub : (∑ B ∈ C, ∏ i ∈ S, f i (B.1 i) (B.2 (σ i))) ≤
      ∑ B : (Fin N → Bool) × (Fin N → Bool), ∏ i ∈ S, f i (B.1 i) (B.2 (σ i)) :=
    Finset.sum_le_univ_sum_of_nonneg fun B => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  rw [hprod_M] at hE
  exact hlower.trans (hsub.trans hE)

theorem chernoff_quarter_lower {N : ℕ} (S : Finset (Fin N)) (σ : Fin N ≃ Fin N)
    (t₁ t₂ : Fin N → Bool) (W : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 6)
    (C : Finset ((Fin N → Bool) × (Fin N → Bool)))
    (hC : ∀ B ∈ C, 4 * (S.filter (fun i => B.1 i = t₁ i ∧ B.2 (σ i) = t₂ i)).card + 4 * W ≤ S.card) :
    (C.card : ℝ) * Real.exp (4 * t * W) ≤ (2 ^ (2 * N) : ℝ) * Real.exp (4 * t ^ 2 * S.card) := by
  let f : Fin N → Bool → Bool → ℝ := fun i b₁ b₂ =>
    Real.exp (if b₁ = t₁ i ∧ b₂ = t₂ i then -(3 * t) else t)
  let M : Fin N → ℝ := fun _ => Real.exp (4 * t ^ 2)
  have hsum : ∀ i ∈ S, f i false false + f i false true + f i true false + f i true true ≤ 4 * M i := by
    intro i _
    have hpos : Real.exp t ≤ 1 + t + 2 * t ^ 2 := exp_le_quad_pos ht0 (by linarith)
    have hneg : Real.exp (-(3 * t)) ≤ 1 - 3 * t + 9 * t ^ 2 := by
      have := exp_neg_le_quad (by linarith : 0 ≤ 3 * t) (by linarith)
      nlinarith
    have hexp_m : 1 + 4 * t ^ 2 ≤ Real.exp (4 * t ^ 2) := by
      linarith [Real.add_one_le_exp (4 * t ^ 2)]
    cases h1 : t₁ i <;> cases h2 : t₂ i <;>
      simp only [f, M, h1, h2, ↓reduceIte, and_self, Bool.false_eq_true, Bool.true_eq_false,
        and_false, and_true] <;>
      nlinarith
  have hE := sum_prod_le_bool_pair S σ f M (fun _ _ _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le) hsum
  have hprod_M : (∏ i ∈ S, M i) = Real.exp (4 * t ^ 2 * S.card) := by
    simp only [M, Finset.prod_const, ← Real.exp_nsmul, nsmul_eq_mul]
    ring_nf
  have hlower : (C.card : ℝ) * Real.exp (4 * t * W) ≤
      ∑ B ∈ C, ∏ i ∈ S, f i (B.1 i) (B.2 (σ i)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun B hB => ?_
    let A := S.filter (fun i => B.1 i = t₁ i ∧ B.2 (σ i) = t₂ i)
    have hAS : A ⊆ S := Finset.filter_subset _ S
    have hsplit : (∏ i ∈ S, f i (B.1 i) (B.2 (σ i))) =
        (∏ _ ∈ A, Real.exp (-(3 * t))) * ∏ _ ∈ S \ A, Real.exp t := by
      rw [← Finset.prod_sdiff hAS, mul_comm]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_filter.1 hi).2
        simp [f, hi']
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hiS := (Finset.mem_sdiff.1 hi).1
        have hiA : ¬ (B.1 i = t₁ i ∧ B.2 (σ i) = t₂ i) := fun hc =>
          (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨hiS, hc⟩)
        simp [f, hiA]
    have hAc : A.card ≤ S.card := Finset.card_le_card hAS
    have hSA : (S \ A).card = S.card - A.card := Finset.card_sdiff_of_subset hAS
    rw [hsplit, Finset.prod_const, Finset.prod_const, ← Real.exp_nsmul, ← Real.exp_nsmul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hWc : 4 * (A.card : ℝ) + 4 * (W : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hC B hB
    have hSA_r : ((S \ A).card : ℝ) = (S.card : ℝ) - (A.card : ℝ) := by
      rw [hSA, Nat.cast_sub hAc]
    simp only [nsmul_eq_mul, hSA_r]
    nlinarith
  have hsub : (∑ B ∈ C, ∏ i ∈ S, f i (B.1 i) (B.2 (σ i))) ≤
      ∑ B : (Fin N → Bool) × (Fin N → Bool), ∏ i ∈ S, f i (B.1 i) (B.2 (σ i)) :=
    Finset.sum_le_univ_sum_of_nonneg fun B => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  rw [hprod_M] at hE
  exact hlower.trans (hsub.trans hE)

theorem chernoff_half_upper {N : ℕ} (S : Finset (Fin N)) (t₁ : Fin N → Bool) (W : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 6) (onLeft : Bool)
    (C : Finset ((Fin N → Bool) × (Fin N → Bool)))
    (hC : ∀ B ∈ C, S.card + 2 * W ≤ 2 * (S.filter (fun i => (if onLeft then B.1 i else B.2 i) = t₁ i)).card) :
    (C.card : ℝ) * Real.exp (2 * t * W) ≤ (2 ^ (2 * N) : ℝ) * Real.exp (2 * t ^ 2 * S.card) := by
  let f : Fin N → Bool → Bool → ℝ := fun i b₁ b₂ =>
    Real.exp (if (if onLeft then b₁ else b₂) = t₁ i then t else -t)
  let M : Fin N → ℝ := fun _ => Real.exp (2 * t ^ 2)
  have hsum : ∀ i ∈ S, f i false false + f i false true + f i true false + f i true true ≤ 4 * M i := by
    intro i _
    have hpos : Real.exp t ≤ 1 + t + 2 * t ^ 2 := exp_le_quad_pos ht0 (by linarith)
    have hneg : Real.exp (-t) ≤ 1 - t + t ^ 2 := exp_neg_le_quad ht0 (by linarith)
    have hexp_m : 1 + 2 * t ^ 2 ≤ Real.exp (2 * t ^ 2) := by
      linarith [Real.add_one_le_exp (2 * t ^ 2)]
    cases onLeft <;> cases h1 : t₁ i <;>
      simp only [f, M, h1, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
      nlinarith
  have hE := sum_prod_le_bool_pair S (Equiv.refl _) f M (fun _ _ _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le) hsum
  have hprod_M : (∏ i ∈ S, M i) = Real.exp (2 * t ^ 2 * S.card) := by
    simp only [M, Finset.prod_const, ← Real.exp_nsmul, nsmul_eq_mul]
    ring_nf
  have hlower : (C.card : ℝ) * Real.exp (2 * t * W) ≤
      ∑ B ∈ C, ∏ i ∈ S, f i (B.1 i) (B.2 i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun B hB => ?_
    let A := S.filter (fun i => (if onLeft then B.1 i else B.2 i) = t₁ i)
    have hAS : A ⊆ S := Finset.filter_subset _ S
    have hsplit : (∏ i ∈ S, f i (B.1 i) (B.2 i)) =
        (∏ _ ∈ A, Real.exp t) * ∏ _ ∈ S \ A, Real.exp (-t) := by
      rw [← Finset.prod_sdiff hAS, mul_comm]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_filter.1 hi).2
        simp [f, hi']
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hiS := (Finset.mem_sdiff.1 hi).1
        have hiA : (if onLeft then B.1 i else B.2 i) ≠ t₁ i := fun hc =>
          (Finset.mem_sdiff.1 hi).2 (Finset.mem_filter.2 ⟨hiS, hc⟩)
        simp [f, hiA]
    have hAc : A.card ≤ S.card := Finset.card_le_card hAS
    have hSA : (S \ A).card = S.card - A.card := Finset.card_sdiff_of_subset hAS
    rw [hsplit, Finset.prod_const, Finset.prod_const, ← Real.exp_nsmul, ← Real.exp_nsmul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have hWc : (S.card : ℝ) + 2 * (W : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hC B hB
    have hSA_r : ((S \ A).card : ℝ) = (S.card : ℝ) - (A.card : ℝ) := by
      rw [hSA, Nat.cast_sub hAc]
    simp only [nsmul_eq_mul, hSA_r]
    nlinarith
  have hsub : (∑ B ∈ C, ∏ i ∈ S, f i (B.1 i) (B.2 i)) ≤
      ∑ B : (Fin N → Bool) × (Fin N → Bool), ∏ i ∈ S, f i (B.1 i) (B.2 i) :=
    Finset.sum_le_univ_sum_of_nonneg fun B => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  rw [hprod_M] at hE
  simpa using hlower.trans (hsub.trans hE)

def goodU {d : ℕ} (B : (Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool)) : Finset (Fin (2 ^ d)) :=
  (Finset.univ.erase 0).filter (fun u =>
    B.1 u = xor (B.1 0) (dot d u u) ∧ B.2 u = xor (B.2 0) (dot d u u))

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def wiresOf (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl stepWire x

theorem wiresOf_length (gs : List Gate) (x : List Bool) :
    (wiresOf gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [wiresOf]
  | cons g gs ih =>
    simp only [wiresOf, List.foldl_cons] at ih ⊢
    rw [ih]
    simp [stepWire]
    omega

theorem wiresOf_append (gs1 gs2 : List Gate) (x : List Bool) :
    wiresOf (gs1 ++ gs2) x = wiresOf gs2 (wiresOf gs1 x) := by
  simp [wiresOf, List.foldl_append]

theorem wiresOf_prefix (gs : List Gate) (x : List Bool) :
    ∃ t : List Bool, wiresOf gs x = x ++ t := by
  induction gs generalizing x with
  | nil => exact ⟨[], by simp [wiresOf]⟩
  | cons g gs ih =>
    obtain ⟨t, ht⟩ := ih (stepWire x g)
    refine ⟨[g.op.eval (g.inputs.map fun i => x.getD i false)] ++ t, ?_⟩
    simp only [wiresOf, List.foldl_cons] at ht ⊢
    rw [ht]
    simp [stepWire, List.append_assoc]

theorem wiresOf_getD_lt (gs : List Gate) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (wiresOf gs x).getD w false = x.getD w false := by
  obtain ⟨t, ht⟩ := wiresOf_prefix gs x
  rw [ht, List.getD_append _ _ _ _ hw]

theorem wiresOf_getD_gate (gs : List Gate) (x : List Bool) (j : ℕ) (hj : j < gs.length) :
    (wiresOf gs x).getD (x.length + j) false =
      (gs[j]'hj).op.eval ((gs[j]'hj).inputs.map fun i => (wiresOf (gs.take j) x).getD i false) := by
  have hsplit : gs = gs.take j ++ (gs[j]'hj) :: gs.drop (j + 1) := by
    have := (List.take_append_drop j gs).symm
    rw [List.drop_eq_getElem_cons hj] at this
    exact this
  conv_lhs => rw [hsplit, wiresOf_append]
  change (wiresOf (gs.drop (j + 1)) (stepWire (wiresOf (gs.take j) x) (gs[j]'hj))).getD (x.length + j) false = _
  have hlen : (wiresOf (gs.take j) x).length = x.length + j := by
    rw [wiresOf_length, List.length_take]
    omega
  rw [wiresOf_getD_lt (gs.drop (j + 1)) (stepWire (wiresOf (gs.take j) x) (gs[j]'hj)) (x.length + j)
    (by simp [stepWire, hlen])]
  simp [stepWire, hlen]

theorem wires_getD_lt (C : Circuit) (x : List Bool) {k : ℕ} (hk : k < x.length) :
    (C.wires x).getD k false = x.getD k false := by
  unfold Circuit.wires
  exact wiresOf_getD_lt C.gates x k hk

theorem wires_getD_gate (C : Circuit) (x : List Bool)
    (hrb : ReadsBack x.length C) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires x).getD i false) := by
  have hgate : gateAt C j = C.gates[j]'hj := by
    unfold gateAt
    simp [List.getD_eq_getElem?_getD, hj]
  rw [hgate]
  unfold Circuit.wires
  change (wiresOf C.gates x).getD (x.length + j) false =
    (C.gates[j]'hj).op.eval ((C.gates[j]'hj).inputs.map fun i => (wiresOf C.gates x).getD i false)
  rw [wiresOf_getD_gate C.gates x j hj]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < x.length + j := by
    have := hrb j hj i
    rw [hgate] at this
    exact this hi
  have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  have hlen : (wiresOf (C.gates.take j) x).length = x.length + j := by
    rw [wiresOf_length, List.length_take]
    omega
  conv_rhs => rw [hsplit, wiresOf_append]
  rw [wiresOf_getD_lt (C.gates.drop j) (wiresOf (C.gates.take j) x) i (by omega)]

theorem oneEach_length {n m : ℕ} (u : Fin n) (v : Fin m) :
    (oneEach u v).length = n + m := by
  simp [oneEach]

theorem oneEach_getD_left {n m : ℕ} (u : Fin n) (v : Fin m) {i : ℕ} (hi : i < n) :
    (oneEach u v).getD i false = decide (i = u.val) := by
  simp only [oneEach, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hi] : i < (List.ofFn (fun k : Fin n => decide (k = u))).length)]
  simp [hi, Fin.ext_iff]

theorem oneEach_getD_right {n m : ℕ} (u : Fin n) (v : Fin m) {j : ℕ} (hj : j < m) :
    (oneEach u v).getD (n + j) false = decide (j = v.val) := by
  simp only [oneEach, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp [hj, Fin.ext_iff]

theorem upper_bound_of_emb {d g k : ℕ}
    (B : (Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool))
    (hgk : g + k + 2 = 2 * 2 ^ d)
    (u : Fin g ↪ Fin (2 ^ d)) (hu_mem : ∀ t : Fin g, u t ∈ goodU B) :
    ∃ (C : Circuit) (tap : Fin k → ℕ) (L : (Fin k → Bool) → Bool),
      C.size ≤ g ∧ Monotone2 C ∧ ReadsBack (2 ^ d + 2 ^ d) C ∧
      (∀ i, tap i < 2 ^ d + 2 ^ d + C.size) ∧
      ∀ i j, L (fun z => (C.wires (oneEach i j)).getD (tap z) false) = matM d B i j := by
  let N := 2 ^ d
  let gates : List Gate := List.ofFn fun t : Fin g => ⟨GateOp.or, [(u t).val, N + (u t).val]⟩
  let C : Circuit := ⟨gates, 0⟩
  have hC_size : C.size = g := by simp [C, gates, Circuit.size]
  have hC_mono : Monotone2 C := by
    intro gate hg
    simp only [C, gates, List.mem_ofFn] at hg
    rcases hg with ⟨t, rfl⟩
    exact ⟨Or.inr rfl, by simp⟩
  have hC_rb : ReadsBack (N + N) C := by
    intro j hj a ha
    simp only [C, gates, List.length_ofFn] at hj
    have hgate : gateAt C j = ⟨GateOp.or, [(u ⟨j, hj⟩).val, N + (u ⟨j, hj⟩).val]⟩ := by
      simp [gateAt, C, gates, List.getD_eq_getElem?_getD, hj]
    rw [hgate] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> omega
  let Aset : Finset (Fin N) := insert 0 (Finset.univ.image u)
  have hAset_card : Aset.card = g + 1 := by
    have h0_not : (0 : Fin N) ∉ Finset.univ.image u := by
      intro h
      rcases Finset.mem_image.1 h with ⟨t, _, ht⟩
      have hut := (Finset.mem_filter.1 (hu_mem t)).1
      rw [ht] at hut
      exact (Finset.mem_erase.1 hut).1 rfl
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ u.injective, Finset.card_univ, Fintype.card_fin]
  let R₀ : Finset (Fin N) := Finset.univ \ Aset
  have hR₀_card : R₀.card = N - 1 - g := by
    have hs := Finset.card_sdiff_of_subset (Finset.subset_univ Aset)
    rw [Finset.card_univ, Fintype.card_fin, hAset_card] at hs
    change R₀.card = N - (g + 1) at hs
    omega
  let tapWires : Finset ℕ :=
    R₀.image Fin.val ∪ (R₀.image (fun j => N + j.val) ∪ (Finset.univ : Finset (Fin g)).image (fun t => N + N + t.val))
  have hdisj1 : Disjoint (R₀.image Fin.val)
      (R₀.image (fun j => N + j.val) ∪ (Finset.univ : Finset (Fin g)).image (fun t => N + N + t.val)) := by
    refine Finset.disjoint_left.2 fun w hw h2 => ?_
    rcases Finset.mem_image.1 hw with ⟨a, _, rfl⟩
    rcases Finset.mem_union.1 h2 with h2a | h2b
    · rcases Finset.mem_image.1 h2a with ⟨b, _, hb⟩; omega
    · rcases Finset.mem_image.1 h2b with ⟨t, _, ht⟩; omega
  have hdisj2 : Disjoint (R₀.image (fun j => N + j.val)) ((Finset.univ : Finset (Fin g)).image (fun t => N + N + t.val)) := by
    refine Finset.disjoint_left.2 fun w hw h2 => ?_
    rcases Finset.mem_image.1 hw with ⟨b, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨t, _, ht⟩
    omega
  have htap_card : tapWires.card = k := by
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
    rw [Finset.card_image_of_injective _ Fin.val_injective]
    rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by omega))]
    rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by omega))]
    rw [Finset.card_univ, Fintype.card_fin, hR₀_card]
    have hgn : g + 1 ≤ N := by
      have : Aset.card ≤ N := by simpa using Finset.card_le_univ Aset
      omega
    omega
  let eTap : tapWires ≃ Fin k := tapWires.equivFinOfCardEq htap_card
  let tap : Fin k → ℕ := fun z => (eTap.symm z).1
  have htap_lt : ∀ z, tap z < N + N + C.size := by
    intro z
    have hz : tap z ∈ tapWires := (eTap.symm z).2
    rw [hC_size]
    rcases Finset.mem_union.1 hz with hz1 | hz2
    · rcases Finset.mem_image.1 hz1 with ⟨a, _, ha⟩; omega
    · rcases Finset.mem_union.1 hz2 with hz2a | hz2b
      · rcases Finset.mem_image.1 hz2a with ⟨b, _, hb⟩; omega
      · rcases Finset.mem_image.1 hz2b with ⟨t, _, ht⟩; omega
  let sig : Fin N → Fin N → (Fin k → Bool) :=
    fun i j z => (C.wires (oneEach i j)).getD (tap z) false
  have hgate_eval : ∀ (i j : Fin N) (t : Fin g),
      (C.wires (oneEach i j)).getD (N + N + t.val) false = decide (i = u t ∨ j = u t) := by
    intro i j t
    have hrb' : ReadsBack (oneEach i j).length C := by
      rw [oneEach_length]
      exact hC_rb
    have hj : t.val < C.gates.length := by simp [C, gates]
    have hw := wires_getD_gate C (oneEach i j) hrb' t.val hj
    rw [oneEach_length] at hw
    have hgate : gateAt C t.val = ⟨GateOp.or, [(u t).val, N + (u t).val]⟩ := by
      simp [gateAt, C, gates, List.getD_eq_getElem?_getD]
    rw [hw, hgate]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
    rw [wires_getD_lt C (oneEach i j) (by rw [oneEach_length]; omega)]
    rw [wires_getD_lt C (oneEach i j) (by rw [oneEach_length]; omega)]
    rw [oneEach_getD_left i j (u t).isLt, oneEach_getD_right i j (u t).isLt]
    by_cases h1 : i = u t <;> by_cases h2 : j = u t
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · have h1' : (u t).val ≠ i.val := fun h => h1 (Fin.ext h.symm)
      have h2' : (u t).val ≠ j.val := fun h => h2 (Fin.ext h.symm)
      simp [h1, h2, h1', h2']
  have hsig_eq : ∀ i₁ j₁ i₂ j₂ : Fin N, sig i₁ j₁ = sig i₂ j₂ → matM d B i₁ j₁ = matM d B i₂ j₂ := by
    intro i₁ j₁ i₂ j₂ hsig
    have htap_val : ∀ w (hw : w ∈ tapWires),
        (C.wires (oneEach i₁ j₁)).getD w false = (C.wires (oneEach i₂ j₂)).getD w false := by
      intro w hw
      have h := congrFun hsig (eTap ⟨w, hw⟩)
      simpa [sig, tap] using h
    have hR_row : ∀ r ∈ R₀, (i₁ = r ↔ i₂ = r) := fun r hr => by
      have hw : r.val ∈ tapWires := Finset.mem_union_left _ (Finset.mem_image.2 ⟨r, hr, rfl⟩)
      have hev := htap_val r.val hw
      rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega),
          wires_getD_lt _ _ (by rw [oneEach_length]; omega),
          oneEach_getD_left i₁ j₁ r.isLt, oneEach_getD_left i₂ j₂ r.isLt] at hev
      have heqv := decide_eq_decide.1 hev
      exact ⟨fun h => Fin.ext (heqv.1 (congrArg Fin.val h).symm).symm,
        fun h => Fin.ext (heqv.2 (congrArg Fin.val h).symm).symm⟩
    have hR_col : ∀ r ∈ R₀, (j₁ = r ↔ j₂ = r) := fun r hr => by
      have hw : N + r.val ∈ tapWires :=
        Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨r, hr, rfl⟩))
      have hev := htap_val (N + r.val) hw
      rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega),
          wires_getD_lt _ _ (by rw [oneEach_length]; omega),
          oneEach_getD_right i₁ j₁ r.isLt, oneEach_getD_right i₂ j₂ r.isLt] at hev
      have heqv := decide_eq_decide.1 hev
      exact ⟨fun h => Fin.ext (heqv.1 (congrArg Fin.val h).symm).symm,
        fun h => Fin.ext (heqv.2 (congrArg Fin.val h).symm).symm⟩
    have hi_eq_if_R : i₁ ∈ R₀ ∨ i₂ ∈ R₀ → i₁ = i₂ := by
      rintro (hi1 | hi2)
      · exact ((hR_row i₁ hi1).1 rfl).symm
      · exact (hR_row i₂ hi2).2 rfl
    have hj_eq_if_R : j₁ ∈ R₀ ∨ j₂ ∈ R₀ → j₁ = j₂ := by
      rintro (hj1 | hj2)
      · exact ((hR_col j₁ hj1).1 rfl).symm
      · exact (hR_col j₂ hj2).2 rfl
    have hgate_same : ∀ t : Fin g, (i₁ = u t ∨ j₁ = u t) ↔ (i₂ = u t ∨ j₂ = u t) := fun t => by
      have hwt : N + N + t.val ∈ tapWires :=
        Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩))
      have hevt := htap_val (N + N + t.val) hwt
      rw [hgate_eval i₁ j₁ t, hgate_eval i₂ j₂ t] at hevt
      exact decide_eq_decide.1 hevt
    have hu_nz : ∀ t : Fin g, u t ≠ 0 := fun t =>
      (Finset.mem_erase.1 (Finset.mem_filter.1 (hu_mem t)).1).1
    let nzSet : Fin N → Fin N → Finset (Fin N) := fun a b => ({a, b} : Finset (Fin N)).erase 0
    have hnz_u : ∀ a b t, u t ∈ nzSet a b ↔ (a = u t ∨ b = u t) := fun a b t => by
      simp [nzSet, Finset.mem_erase, hu_nz t, eq_comm]
    have mem_A_iff : ∀ a : Fin N, a ∉ R₀ → a = 0 ∨ ∃ t, a = u t := fun a haR => by
      have haA : a ∈ Aset := by by_contra hnot; exact haR (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot⟩)
      rcases Finset.mem_insert.1 haA with rfl | himg
      · exact Or.inl rfl
      · rcases Finset.mem_image.1 himg with ⟨t, _, rfl⟩
        exact Or.inr ⟨t, rfl⟩
    have hnz_eq : i₁ ∉ R₀ → i₂ ∉ R₀ → j₁ ∉ R₀ → j₂ ∉ R₀ → nzSet i₁ j₁ = nzSet i₂ j₂ := by
      intro hi1 hi2 hj1 hj2
      ext x
      by_cases hx0 : x = 0
      · simp [nzSet, hx0]
      · constructor
        · intro hx
          have hx12 : x = i₁ ∨ x = j₁ := by
            have := (Finset.mem_erase.1 hx).2
            simpa using this
          have hxt : ∃ t, x = u t := by
            rcases hx12 with rfl | rfl
            · exact (mem_A_iff x hi1).resolve_left hx0
            · exact (mem_A_iff x hj1).resolve_left hx0
          rcases hxt with ⟨t, rfl⟩
          exact (hnz_u i₂ j₂ t).2 ((hgate_same t).1 ((hnz_u i₁ j₁ t).1 hx))
        · intro hx
          have hx12 : x = i₂ ∨ x = j₂ := by
            have := (Finset.mem_erase.1 hx).2
            simpa using this
          have hxt : ∃ t, x = u t := by
            rcases hx12 with rfl | rfl
            · exact (mem_A_iff x hi2).resolve_left hx0
            · exact (mem_A_iff x hj2).resolve_left hx0
          rcases hxt with ⟨t, rfl⟩
          exact (hnz_u i₁ j₁ t).2 ((hgate_same t).2 ((hnz_u i₂ j₂ t).1 hx))
    have hM_u : ∀ a b : Fin N, a ∉ R₀ → b ∉ R₀ →
        matM d B a b = xor (dot d a b) (xor (B.1 0) (xor (B.2 0)
          (xor (if a = 0 then false else dot d a a) (if b = 0 then false else dot d b b)))) := by
      intro a b haR hbR
      unfold matM
      rcases mem_A_iff a haR with rfl | ⟨ta, rfl⟩
      · rcases mem_A_iff b hbR with rfl | ⟨tb, rfl⟩
        · simp
        · have hb_nz := hu_nz tb
          have hbm := (Finset.mem_filter.1 (hu_mem tb)).2
          simp only [hb_nz, ↓reduceIte, hbm.2, dot_zero_left]
          cases dot d (u tb) (u tb) <;> cases B.1 0 <;> cases B.2 0 <;> decide
      · have ha_nz := hu_nz ta
        have ham := (Finset.mem_filter.1 (hu_mem ta)).2
        rcases mem_A_iff b hbR with rfl | ⟨tb, rfl⟩
        · simp only [ha_nz, ↓reduceIte, ham.1, dot_zero_right]
          cases dot d (u ta) (u ta) <;> cases B.1 0 <;> cases B.2 0 <;> decide
        · have hb_nz := hu_nz tb
          have hbm := (Finset.mem_filter.1 (hu_mem tb)).2
          simp only [ha_nz, hb_nz, ↓reduceIte, ham.1, hbm.2]
          cases dot d (u ta) (u tb) <;> cases B.1 0 <;> cases B.2 0 <;>
            cases dot d (u ta) (u ta) <;> cases dot d (u tb) (u tb) <;> decide
    have hM_of_nz : ∀ a₁ b₁ a₂ b₂ : Fin N, a₁ ∉ R₀ → b₁ ∉ R₀ → a₂ ∉ R₀ → b₂ ∉ R₀ →
        nzSet a₁ b₁ = nzSet a₂ b₂ → matM d B a₁ b₁ = matM d B a₂ b₂ := by
      intro a₁ b₁ a₂ b₂ ha1 hb1 ha2 hb2 hnz
      rw [hM_u a₁ b₁ ha1 hb1, hM_u a₂ b₂ ha2 hb2]
      have hpair : (if a₁ = 0 then false else dot d a₁ a₁) = false ∧ a₁ = 0 ∨ True := Or.inr trivial
      clear hpair
      have hnz_zero_left : ∀ x : Fin N, x ≠ 0 → nzSet 0 x = {x} := fun x hx => by
        ext y
        simp only [nzSet, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hy0, rfl | rfl⟩
          · exact absurd rfl hy0
          · rfl
        · rintro rfl; exact ⟨hx, Or.inr rfl⟩
      have hnz_zero_right : ∀ x : Fin N, x ≠ 0 → nzSet x 0 = {x} := fun x hx => by
        ext y
        simp only [nzSet, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hy0, rfl | rfl⟩
          · rfl
          · exact absurd rfl hy0
        · rintro rfl; exact ⟨hx, Or.inl rfl⟩
      have hnz_both_nz : ∀ x y : Fin N, x ≠ 0 → y ≠ 0 → nzSet x y = {x, y} := fun x y hx hy => by
        ext z
        simp only [nzSet, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hz⟩; exact hz
        · rintro (rfl | rfl)
          · exact ⟨hx, Or.inl rfl⟩
          · exact ⟨hy, Or.inr rfl⟩
      have hxor_diag_zero : ∀ x y z : Bool,
          (false ^^ (y ^^ (z ^^ (false ^^ x)))) = (x ^^ (y ^^ (z ^^ (x ^^ x)))) := by decide
      have hxor_diag_zero_r : ∀ x y z : Bool,
          (false ^^ (y ^^ (z ^^ (x ^^ false)))) = (x ^^ (y ^^ (z ^^ (x ^^ x)))) := by decide
      have hxor_swap_pair : ∀ p q r y z : Bool,
          (p ^^ (y ^^ (z ^^ (q ^^ r)))) = (p ^^ (y ^^ (z ^^ (r ^^ q)))) := by decide
      by_cases ha10 : a₁ = 0 <;> by_cases hb10 : b₁ = 0 <;> by_cases ha20 : a₂ = 0 <;> by_cases hb20 : b₂ = 0
      · subst ha10 hb10 ha20 hb20; rfl
      · exfalso
        have : b₂ ∈ nzSet a₂ b₂ := Finset.mem_erase.2 ⟨hb20, by simp⟩
        rw [← hnz] at this
        simp [nzSet, ha10, hb10] at this
      · exfalso
        have : a₂ ∈ nzSet a₂ b₂ := Finset.mem_erase.2 ⟨ha20, by simp⟩
        rw [← hnz] at this
        simp [nzSet, ha10, hb10] at this
      · exfalso
        have : a₂ ∈ nzSet a₂ b₂ := Finset.mem_erase.2 ⟨ha20, by simp⟩
        rw [← hnz] at this
        simp [nzSet, ha10, hb10] at this
      · exfalso
        have : b₁ ∈ nzSet a₁ b₁ := Finset.mem_erase.2 ⟨hb10, by simp⟩
        rw [hnz] at this
        simp [nzSet, ha20, hb20] at this
      · have hb_eq : b₁ = b₂ := by
          rw [ha10, hnz_zero_left b₁ hb10, ha20, hnz_zero_left b₂ hb20, Finset.singleton_inj] at hnz
          exact hnz
        subst ha10 ha20 hb_eq; rfl
      · have hb_eq : b₁ = a₂ := by
          rw [ha10, hnz_zero_left b₁ hb10, hb20, hnz_zero_right a₂ ha20, Finset.singleton_inj] at hnz
          exact hnz
        subst ha10 hb20 hb_eq
        simp [dot_zero_left, dot_zero_right]
      · have hb_nz1 : nzSet a₁ b₁ = {b₁} := ha10 ▸ hnz_zero_left b₁ hb10
        have hb_nz2 : nzSet a₂ b₂ = {a₂, b₂} := hnz_both_nz a₂ b₂ ha20 hb20
        rw [hb_nz1, hb_nz2] at hnz
        have ha2_eq : a₂ = b₁ := Finset.mem_singleton.1 (hnz ▸ Finset.mem_insert_self a₂ {b₂})
        have hb2_eq : b₂ = b₁ := Finset.mem_singleton.1 (hnz ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))
        rw [ha10, ha2_eq, hb2_eq]
        simp only [dot_zero_left, hb10, ↓reduceIte]
        exact hxor_diag_zero _ _ _
      · exfalso
        have : a₁ ∈ nzSet a₁ b₁ := Finset.mem_erase.2 ⟨ha10, by simp⟩
        rw [hnz] at this
        simp [nzSet, ha20, hb20] at this
      · have ha_eq : a₁ = b₂ := by
          rw [hb10, hnz_zero_right a₁ ha10, ha20, hnz_zero_left b₂ hb20, Finset.singleton_inj] at hnz
          exact hnz
        subst hb10 ha20 ha_eq
        simp [dot_zero_left, dot_zero_right]
      · have ha_eq : a₁ = a₂ := by
          rw [hb10, hnz_zero_right a₁ ha10, hb20, hnz_zero_right a₂ ha20, Finset.singleton_inj] at hnz
          exact hnz
        subst hb10 hb20 ha_eq; rfl
      · have hb_nz1 : nzSet a₁ b₁ = {a₁} := hb10 ▸ hnz_zero_right a₁ ha10
        have hb_nz2 : nzSet a₂ b₂ = {a₂, b₂} := hnz_both_nz a₂ b₂ ha20 hb20
        rw [hb_nz1, hb_nz2] at hnz
        have ha2_eq : a₂ = a₁ := Finset.mem_singleton.1 (hnz ▸ Finset.mem_insert_self a₂ {b₂})
        have hb2_eq : b₂ = a₁ := Finset.mem_singleton.1 (hnz ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))
        rw [hb10, ha2_eq, hb2_eq]
        simp only [dot_zero_right, ha10, ↓reduceIte]
        exact hxor_diag_zero_r _ _ _
      · exfalso
        have : a₁ ∈ nzSet a₁ b₁ := Finset.mem_erase.2 ⟨ha10, by simp⟩
        rw [hnz] at this
        simp [nzSet, ha20, hb20] at this
      · have hb_nz1 : nzSet a₁ b₁ = {a₁, b₁} := hnz_both_nz a₁ b₁ ha10 hb10
        have hb_nz2 : nzSet a₂ b₂ = {b₂} := ha20 ▸ hnz_zero_left b₂ hb20
        rw [hb_nz1, hb_nz2] at hnz
        have ha1_eq : a₁ = b₂ := Finset.mem_singleton.1 (hnz ▸ Finset.mem_insert_self a₁ {b₁})
        have hb1_eq : b₁ = b₂ := Finset.mem_singleton.1 (hnz ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁))
        rw [ha20, ha1_eq, hb1_eq]
        simp only [dot_zero_left, hb20, ↓reduceIte]
        exact (hxor_diag_zero _ _ _).symm
      · have hb_nz1 : nzSet a₁ b₁ = {a₁, b₁} := hnz_both_nz a₁ b₁ ha10 hb10
        have hb_nz2 : nzSet a₂ b₂ = {a₂} := hb20 ▸ hnz_zero_right a₂ ha20
        rw [hb_nz1, hb_nz2] at hnz
        have ha1_eq : a₁ = a₂ := Finset.mem_singleton.1 (hnz ▸ Finset.mem_insert_self a₁ {b₁})
        have hb1_eq : b₁ = a₂ := Finset.mem_singleton.1 (hnz ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁))
        rw [hb20, ha1_eq, hb1_eq]
        simp only [dot_zero_right, ha20, ↓reduceIte]
        exact (hxor_diag_zero_r _ _ _).symm
      · rw [hnz_both_nz a₁ b₁ ha10 hb10, hnz_both_nz a₂ b₂ ha20 hb20] at hnz
        by_cases heq1 : a₁ = b₁
        · subst heq1
          have ha2_eq : a₂ = a₁ := by
            have hmem : a₂ ∈ ({a₁, a₁} : Finset (Fin N)) := by rw [hnz]; simp
            simpa using hmem
          have hb2_eq : b₂ = a₁ := by
            have hmem : b₂ ∈ ({a₁, a₁} : Finset (Fin N)) := by rw [hnz]; simp
            simpa using hmem
          subst ha2_eq hb2_eq; rfl
        · have ha2_in : a₂ = a₁ ∨ a₂ = b₁ := by
            have : a₂ ∈ ({a₁, b₁} : Finset (Fin N)) := by rw [hnz]; simp
            simpa using this
          have hb2_in : b₂ = a₁ ∨ b₂ = b₁ := by
            have : b₂ ∈ ({a₁, b₁} : Finset (Fin N)) := by rw [hnz]; simp
            simpa using this
          have ha1_in : a₁ = a₂ ∨ a₁ = b₂ := by
            have : a₁ ∈ ({a₂, b₂} : Finset (Fin N)) := by rw [← hnz]; simp
            simpa using this
          have hb1_in : b₁ = a₂ ∨ b₁ = b₂ := by
            have : b₁ ∈ ({a₂, b₂} : Finset (Fin N)) := by rw [← hnz]; simp
            simpa using this
          rcases ha2_in with rfl | rfl
          · rcases hb2_in with rfl | rfl
            · exfalso; apply heq1; rcases hb1_in with h | h <;> exact h.symm
            · rfl
          · rcases hb2_in with rfl | rfl
            · simp only [ha10, hb10, ↓reduceIte]
              rw [dot_symm]
              exact hxor_swap_pair _ _ _ _ _
            · exfalso; apply heq1; rcases ha1_in with h | h <;> exact h
    by_cases hiR : i₁ ∈ R₀ ∨ i₂ ∈ R₀
    · have hi_eq := hi_eq_if_R hiR
      subst hi_eq
      by_cases hjR : j₁ ∈ R₀ ∨ j₂ ∈ R₀
      · have hj_eq := hj_eq_if_R hjR
        subst hj_eq
        rfl
      · push Not at hjR
        have hiR' : i₁ ∈ R₀ := hiR.elim id id
        have hi_single : ∀ (t : Fin g), i₁ ≠ u t := fun t h => by
          have := (Finset.mem_sdiff.1 hiR').2
          exact this (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t, Finset.mem_univ _, h.symm⟩))
        have hcol_same : ∀ a b : Fin N, a ∉ R₀ → b ∉ R₀ →
            (∀ t, (i₁ = u t ∨ a = u t) ↔ (i₁ = u t ∨ b = u t)) → matM d B i₁ a = matM d B i₁ b := by
          intro a b haR hbR hgt
          have hgt' : ∀ t, a = u t ↔ b = u t := fun t => by
            simpa [hi_single t] using hgt t
          have hab : a = b := by
            rcases mem_A_iff a haR with rfl | ⟨ta, rfl⟩
            · rcases mem_A_iff b hbR with rfl | ⟨tb, rfl⟩
              · rfl
              · exact absurd ((hgt' tb).2 rfl).symm (hu_nz tb)
            · rcases mem_A_iff b hbR with rfl | ⟨tb, rfl⟩
              · exact absurd ((hgt' ta).1 rfl).symm (hu_nz ta)
              · rw [((hgt' ta).1 rfl)]
          subst hab; rfl
        exact hcol_same j₁ j₂ hjR.1 hjR.2 hgate_same
    · by_cases hjR : j₁ ∈ R₀ ∨ j₂ ∈ R₀
      · have hj_eq := hj_eq_if_R hjR
        subst hj_eq
        push Not at hiR
        have hjR' : j₁ ∈ R₀ := hjR.elim id id
        have hj_single : ∀ (t : Fin g), j₁ ≠ u t := fun t h => by
          have := (Finset.mem_sdiff.1 hjR').2
          exact this (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t, Finset.mem_univ _, h.symm⟩))
        have hrow_same : ∀ a b : Fin N, a ∉ R₀ → b ∉ R₀ →
            (∀ t, (a = u t ∨ j₁ = u t) ↔ (b = u t ∨ j₁ = u t)) → matM d B a j₁ = matM d B b j₁ := by
          intro a b haR hbR hgt
          have hgt' : ∀ t, a = u t ↔ b = u t := fun t => by
            simpa [hj_single t] using hgt t
          have hab : a = b := by
            rcases mem_A_iff a haR with rfl | ⟨ta, rfl⟩
            · rcases mem_A_iff b hbR with rfl | ⟨tb, rfl⟩
              · rfl
              · exact absurd ((hgt' tb).2 rfl).symm (hu_nz tb)
            · rcases mem_A_iff b hbR with rfl | ⟨tb, rfl⟩
              · exact absurd ((hgt' ta).1 rfl).symm (hu_nz ta)
              · rw [((hgt' ta).1 rfl)]
          subst hab; rfl
        exact hrow_same i₁ i₂ hiR.1 hiR.2 hgate_same
      · push Not at hiR hjR
        exact hM_of_nz i₁ j₁ i₂ j₂ hiR.1 hjR.1 hiR.2 hjR.2 (hnz_eq hiR.1 hiR.2 hjR.1 hjR.2)
  classical
  refine ⟨C, tap, fun v => if h : ∃ p : Fin N × Fin N, sig p.1 p.2 = v then
      matM d B h.choose.1 h.choose.2 else false, hC_size.le, hC_mono, hC_rb, htap_lt, fun i j => ?_⟩
  change (if h : ∃ p : Fin N × Fin N, sig p.1 p.2 = sig i j then
      matM d B h.choose.1 h.choose.2 else false) = matM d B i j
  have hex : ∃ p : Fin N × Fin N, sig p.1 p.2 = sig i j := ⟨(i, j), rfl⟩
  simp only [hex, ↓reduceDIte]
  exact hsig_eq hex.choose.1 hex.choose.2 i j hex.choose_spec

theorem upper_bound_construction {d : ℕ} (_hd : 1 ≤ d)
    (B : (Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool))
    {g k : ℕ} (_hk : 0 < k) (hgk : g + k + 2 = 2 * 2 ^ d) (hgU : g ≤ (goodU B).card) :
    ∃ (C : Circuit) (tap : Fin k → ℕ) (L : (Fin k → Bool) → Bool),
      C.size ≤ g ∧ Monotone2 C ∧ ReadsBack (2 ^ d + 2 ^ d) C ∧
      (∀ i, tap i < 2 ^ d + 2 ^ d + C.size) ∧
      ∀ i j, L (fun z => (C.wires (oneEach i j)).getD (tap z) false) = matM d B i j := by
  rcases Finset.exists_subset_card_eq hgU with ⟨U₀, hU₀_sub, hU₀_card⟩
  let eU : U₀ ≃ Fin g := U₀.equivFinOfCardEq hU₀_card
  let u : Fin g ↪ Fin (2 ^ d) := ⟨fun t => (eU.symm t).1, fun t₁ t₂ h =>
    eU.symm.injective (Subtype.ext h)⟩
  have hu_mem : ∀ t : Fin g, u t ∈ goodU B := fun t => hU₀_sub (eU.symm t).2
  exact upper_bound_of_emb B hgk u hu_mem

theorem list_map_sum_le_mul {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ)
    (hle : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hle a (by simp)
    have iht := ih (fun x hx => hle x (by simp [hx]))
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem list_map_sum_lt_mul {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ)
    (hle : ∀ x ∈ l, f x ≤ c) {a₀ : α} (ha₀ : a₀ ∈ l) (hlt : f a₀ < c) :
    (l.map f).sum < l.length * c := by
  induction l with
  | nil => simp at ha₀
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases List.mem_cons.1 ha₀ with rfl | ht
    · have iht := list_map_sum_le_mul t f c (fun x hx => hle x (by simp [hx]))
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · have ha := hle a (by simp)
      have iht := ih (fun x hx => hle x (by simp [hx])) ht
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem list_sublist_flatMap {α β : Type*} {a : α} {l : List α} (ha : a ∈ l) (f : α → List β) :
    List.Sublist (f a) (l.flatMap f) := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | hxs
    · exact List.sublist_append_left _ _
    · exact (ih hxs).trans (List.sublist_append_right _ _)

theorem list_attach_map {α β : Type*} (l : List α) (f : α → β) :
    l.attach.map (fun x => f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.attach_cons]

theorem count_flatMap_ge_two {α β : Type*} [DecidableEq β] (l : List α) (f : α → List β)
    (hnd : l.Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b)
    {w : β} (hwa : w ∈ f a) (hwb : w ∈ f b) :
    2 ≤ (l.flatMap f).count w := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    simp only [List.flatMap_cons, List.count_append]
    have hnd' := List.nodup_cons.1 hnd
    have hmem_pos : ∀ {u : α} {xs : List α}, u ∈ xs → w ∈ f u → 1 ≤ (xs.flatMap f).count w := by
      intro u xs hu hwu
      exact List.count_pos_iff.2 (List.mem_flatMap.2 ⟨u, hu, hwu⟩)
    rcases List.mem_cons.1 ha with rfl | hat
    · have hbt : b ∈ t := (List.mem_cons.1 hb).resolve_left hab.symm
      have hc1 : 1 ≤ (f a).count w := List.count_pos_iff.2 hwa
      have hc2 : 1 ≤ (t.flatMap f).count w := hmem_pos hbt hwb
      omega
    · rcases List.mem_cons.1 hb with rfl | hbt
      · have hc1 : 1 ≤ (f b).count w := List.count_pos_iff.2 hwb
        have hc2 : 1 ≤ (t.flatMap f).count w := hmem_pos hat hwa
        omega
      · have := ih hnd'.2 hat hbt
        omega


def gateDeps (C : Circuit) (M : ℕ) (j : ℕ) : Finset ℕ :=
  {j} ∪ if _hj : j < C.size then
    ((gateAt C j).inputs.toFinset.filter (fun w => M ≤ w ∧ w - M < j)).attach.biUnion
      (fun ⟨w, _⟩ => gateDeps C M (w - M))
  else ∅
termination_by j
decreasing_by
  have hw := (Finset.mem_filter.1 ‹_›).2
  omega

theorem mem_gateDeps_self (C : Circuit) (M j : ℕ) : j ∈ gateDeps C M j := by
  unfold gateDeps
  simp

theorem gateDeps_le (C : Circuit) (M : ℕ) : ∀ j u, u ∈ gateDeps C M j → u ≤ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro u hu
    unfold gateDeps at hu
    rcases Finset.mem_union.1 hu with hu1 | hu2
    · exact le_of_eq (Finset.mem_singleton.1 hu1)
    · split_ifs at hu2 with hj
      · rcases Finset.mem_biUnion.1 hu2 with ⟨⟨w, hw⟩, _, hwu⟩
        have hwm := (Finset.mem_filter.1 hw).2
        have hle := ih (w - M) hwm.2 u hwu
        omega
      · simp at hu2

theorem gateDeps_sub (C : Circuit) (M : ℕ) (_hrb : ReadsBack M C) :
    ∀ j, j < C.size → ∀ u ∈ gateDeps C M j,
      gateDeps C M u ⊆ gateDeps C M j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj u hu
    unfold gateDeps at hu
    rcases Finset.mem_union.1 hu with hu1 | hu2
    · rw [Finset.mem_singleton.1 hu1]
    · split_ifs at hu2
      rcases Finset.mem_biUnion.1 hu2 with ⟨⟨w, hw⟩, _, hwu⟩
      have hwm := (Finset.mem_filter.1 hw).2
      have hsub := ih (w - M) hwm.2 (by omega) u hwu
      intro z hz
      have hzw : z ∈ gateDeps C M (w - M) := hsub hz
      unfold gateDeps
      refine Finset.mem_union_right _ ?_
      simp only [hj, ↓reduceDIte]
      exact Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_attach _ _, hzw⟩

theorem gateDeps_pred_input (C : Circuit) (M : ℕ) (hrb : ReadsBack M C) :
    ∀ j, j < C.size → ∀ u ∈ gateDeps C M j, u ≠ j →
      ∃ p ∈ gateDeps C M j, M + u ∈ (gateAt C p).inputs := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj u hu huj
    unfold gateDeps at hu
    rcases Finset.mem_union.1 hu with hu1 | hu2
    · exact absurd (Finset.mem_singleton.1 hu1) huj
    · split_ifs at hu2
      rcases Finset.mem_biUnion.1 hu2 with ⟨⟨w, hw⟩, _, hwu⟩
      have hwf := Finset.mem_filter.1 hw
      have hwm := hwf.2
      have hwin : w ∈ (gateAt C j).inputs := List.mem_toFinset.1 hwf.1
      by_cases huw : u = w - M
      · refine ⟨j, mem_gateDeps_self C M j, ?_⟩
        have : M + u = w := by omega
        rwa [this]
      · rcases ih (w - M) hwm.2 (by omega) u hwu huw with ⟨p, hp, hpin⟩
        have hsub := gateDeps_sub C M hrb j hj (w - M) (by
          unfold gateDeps
          refine Finset.mem_union_right _ ?_
          simp only [hj, ↓reduceDIte]
          exact Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_attach _ _, mem_gateDeps_self _ _ _⟩)
        exact ⟨p, hsub hp, hpin⟩

def gateInDeps (C : Circuit) (M j : ℕ) : Finset ℕ :=
  (gateDeps C M j).biUnion fun u => (gateAt C u).inputs.toFinset.filter (fun w => w < M)

def wireLeaves (C : Circuit) (M w : ℕ) : Finset ℕ :=
  if w < M then {w}
  else if w - M < C.size then
    ((gateAt C (w - M)).inputs.toFinset.filter (fun v => v < w)).attach.biUnion
      (fun v => wireLeaves C M v.1)
  else ∅
termination_by w
decreasing_by
  exact (Finset.mem_filter.1 v.2).2

theorem wireLeaves_lt (C : Circuit) (M w : ℕ) : ∀ v ∈ wireLeaves C M w, v < M := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro v hv
    unfold wireLeaves at hv
    split_ifs at hv with hwM hws
    · rw [Finset.mem_singleton.1 hv]; exact hwM
    · rcases Finset.mem_biUnion.1 hv with ⟨⟨a, ha⟩, _, hva⟩
      exact ih a (Finset.mem_filter.1 ha).2 v hva
    · simp at hv

theorem wireLeaves_lt_eq (C : Circuit) (M : ℕ) {w : ℕ} (hw : w < M) :
    wireLeaves C M w = {w} := by
  unfold wireLeaves
  simp only [hw, ↓reduceIte]

theorem wireLeaves_gate_eq (C : Circuit) (M : ℕ) (hrb : ReadsBack M C) {j : ℕ} (hj : j < C.size) :
    wireLeaves C M (M + j) = (gateAt C j).inputs.toFinset.biUnion (wireLeaves C M) := by
  unfold wireLeaves
  have h1 : ¬ M + j < M := by omega
  have h2 : M + j - M < C.size := by omega
  simp only [h1, h2, ↓reduceIte]
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
    List.mem_toFinset, Nat.add_sub_cancel_left]
  constructor
  · rintro ⟨a, ⟨ha, _⟩, hva⟩
    exact ⟨a, ha, hva⟩
  · rintro ⟨a, ha, hva⟩
    have halt : a < M + j := hrb j hj a ha
    exact ⟨a, ⟨ha, halt⟩, hva⟩

theorem gateInDeps_eq_wireLeaves (C : Circuit) (M : ℕ) (hrb : ReadsBack M C) :
    ∀ j, j < C.size → gateInDeps C M j = wireLeaves C M (M + j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rw [wireLeaves_gate_eq C M hrb hj]
    ext w
    constructor
    · intro hw
      rcases Finset.mem_biUnion.1 hw with ⟨u, hu, hwu⟩
      have hw_f := Finset.mem_filter.1 hwu
      have hw_in : w ∈ (gateAt C u).inputs := List.mem_toFinset.1 hw_f.1
      have hw_lt : w < M := hw_f.2
      clear hw hw_f hwu
      revert hw_in
      induction j using Nat.strong_induction_on with
      | ind j ihj =>
        intro hw_in
        unfold gateDeps at hu
        rcases Finset.mem_union.1 hu with hu1 | hu2
        · rw [Finset.mem_singleton.1 hu1] at hw_in
          refine Finset.mem_biUnion.2 ⟨w, List.mem_toFinset.2 hw_in, ?_⟩
          rw [wireLeaves_lt_eq C M hw_lt, Finset.mem_singleton]
        · split_ifs at hu2
          rcases Finset.mem_biUnion.1 hu2 with ⟨⟨a, ha⟩, _, hua⟩
          have haf := Finset.mem_filter.1 ha
          have hain : a ∈ (gateAt C j).inputs := List.mem_toFinset.1 haf.1
          have ham : M ≤ a ∧ a - M < j := haf.2
          have ha_eq : M + (a - M) = a := by omega
          refine Finset.mem_biUnion.2 ⟨a, List.mem_toFinset.2 hain, ?_⟩
          rw [← ha_eq, ← ih (a - M) ham.2 (by omega)]
          exact Finset.mem_biUnion.2 ⟨u, hua, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hw_in, hw_lt⟩⟩
    · intro hw
      rcases Finset.mem_biUnion.1 hw with ⟨a, ha, hwa⟩
      have hain : a ∈ (gateAt C j).inputs := List.mem_toFinset.1 ha
      by_cases haM : a < M
      · rw [wireLeaves_lt_eq C M haM, Finset.mem_singleton] at hwa
        subst hwa
        exact Finset.mem_biUnion.2 ⟨j, mem_gateDeps_self C M j, Finset.mem_filter.2 ⟨ha, haM⟩⟩
      · have halt : a < M + j := hrb j hj a hain
        have ham : a - M < j := by omega
        have ha_eq : M + (a - M) = a := by omega
        rw [← ha_eq, ← ih (a - M) ham (by omega)] at hwa
        rcases Finset.mem_biUnion.1 hwa with ⟨u, hu, hwu⟩
        have hsub : gateDeps C M (a - M) ⊆ gateDeps C M j := by
          intro z hz
          have hgd : gateDeps C M j = {j} ∪ if _hj : j < C.size then
              ((gateAt C j).inputs.toFinset.filter (fun w => M ≤ w ∧ w - M < j)).attach.biUnion
                (fun ⟨w, _⟩ => gateDeps C M (w - M))
              else ∅ := by conv_lhs => unfold gateDeps
          rw [hgd]
          refine Finset.mem_union_right _ ?_
          simp only [hj, ↓reduceDIte]
          exact Finset.mem_biUnion.2 ⟨⟨a, Finset.mem_filter.2 ⟨ha, by omega, ham⟩⟩, Finset.mem_attach _ _, hz⟩
        exact Finset.mem_biUnion.2 ⟨u, hsub hu, hwu⟩

theorem wire_eq_of_agree_wireLeaves (C : Circuit) (M : ℕ) (hrb : ReadsBack M C)
    (x y : List Bool) (hx : x.length = M) (hy : y.length = M) :
    ∀ w, w < M + C.size → (∀ v ∈ wireLeaves C M w, x.getD v false = y.getD v false) →
      (C.wires x).getD w false = (C.wires y).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hagree
    by_cases hwM : w < M
    · rw [wires_getD_lt C x (by omega), wires_getD_lt C y (by omega)]
      exact hagree w (by rw [wireLeaves_lt_eq C M hwM]; exact Finset.mem_singleton_self w)
    · have hj : w - M < C.gates.length := by unfold Circuit.size at hw; omega
      have hw_eq : M + (w - M) = w := by omega
      have hrb_x : ReadsBack x.length C := by rwa [hx]
      have hrb_y : ReadsBack y.length C := by rwa [hy]
      have hwx := wires_getD_gate C x hrb_x (w - M) hj
      have hwy := wires_getD_gate C y hrb_y (w - M) hj
      rw [hx, hw_eq] at hwx
      rw [hy, hw_eq] at hwy
      rw [hwx, hwy]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      have halt : a < w := by
        have := hrb (w - M) hj a ha
        omega
      refine ih a halt (by omega) fun v hv => hagree v ?_
      rw [← hw_eq, wireLeaves_gate_eq C M hrb hj]
      exact Finset.mem_biUnion.2 ⟨a, List.mem_toFinset.2 ha, hv⟩

theorem wire_false_of_no_leaf (C : Circuit) (M : ℕ) (hmono : Monotone2 C) (hrb : ReadsBack M C)
    (hnonempty : ∀ j < C.size, 0 < (gateAt C j).inputs.length)
    (x : List Bool) (hx : x.length = M) :
    ∀ w, w < M + C.size → (∀ v ∈ wireLeaves C M w, x.getD v false = false) →
      (C.wires x).getD w false = false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hzero
    by_cases hwM : w < M
    · rw [wires_getD_lt C x (by omega)]
      exact hzero w (by rw [wireLeaves_lt_eq C M hwM]; exact Finset.mem_singleton_self w)
    · have hj : w - M < C.gates.length := by unfold Circuit.size at hw; omega
      have hw_eq : M + (w - M) = w := by omega
      have hrb_x : ReadsBack x.length C := by rwa [hx]
      have hwx := wires_getD_gate C x hrb_x (w - M) hj
      rw [hx, hw_eq] at hwx
      rw [hwx]
      have hgate_mem : gateAt C (w - M) ∈ C.gates := by
        simp [gateAt, List.getD_eq_getElem?_getD, hj]
      have hgm := hmono (gateAt C (w - M)) hgate_mem
      have hne := hnonempty (w - M) hj
      have hall_f : ∀ a ∈ (gateAt C (w - M)).inputs, (C.wires x).getD a false = false := by
        intro a ha
        have halt : a < w := by
          have := hrb (w - M) hj a ha
          omega
        refine ih a halt (by omega) fun v hv => hzero v ?_
        rw [← hw_eq, wireLeaves_gate_eq C M hrb hj]
        exact Finset.mem_biUnion.2 ⟨a, List.mem_toFinset.2 ha, hv⟩
      have hmap_f : ((gateAt C (w - M)).inputs.map fun i => (C.wires x).getD i false) =
          List.replicate (gateAt C (w - M)).inputs.length false := by
        refine List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩
        rcases List.mem_map.1 hb with ⟨a, ha, rfl⟩
        exact hall_f a ha
      rw [hmap_f]
      rcases hgm.1 with hand | hor
      · rw [hand]
        simp only [GateOp.eval]
        cases hlen : (gateAt C (w - M)).inputs.length with
        | zero => omega
        | succ m => simp
      · rw [hor]
        simp [GateOp.eval]

theorem nodup_iff_toFinset_card {α : Type*} [DecidableEq α] (l : List α) :
    l.toFinset.card = l.length ↔ l.Nodup := by
  constructor
  · intro h
    by_contra hnot
    have := List.toFinset_card_le l
    have hlt : l.toFinset.card < l.length := by
      have hsub : l.dedup.length = l.toFinset.card := rfl
      have hne : l.dedup ≠ l := fun he => hnot (List.dedup_eq_self.1 he)
      have hle := List.Sublist.length_le (List.dedup_sublist l)
      have hlt' : l.dedup.length < l.length := by
        by_contra hge
        have heq : l.dedup.length = l.length := by omega
        exact hne ((List.dedup_sublist l).eq_of_length heq)
      omega
    omega
  · exact List.toFinset_card_of_nodup

def evalSub (C : Circuit) (M s : ℕ) (bval : Bool) (x : List Bool) (w : ℕ) : Bool :=
  if w = s then bval
  else if w < M then x.getD w false
  else if w - M < C.size then
    (gateAt C (w - M)).op.eval
      (((gateAt C (w - M)).inputs.filter (fun v => decide (v < w))).attach.map
        (fun v => evalSub C M s bval x v.1))
  else false
termination_by w
decreasing_by
  exact of_decide_eq_true (List.mem_filter.1 v.2).2

theorem evalSub_eq_wires (C : Circuit) (M s : ℕ) (hrb : ReadsBack M C) (x : List Bool)
    (hx : x.length = M) :
    ∀ w, w < M + C.size →
      evalSub C M s ((C.wires x).getD s false) x w = (C.wires x).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    unfold evalSub
    by_cases hws : w = s
    · subst hws; simp
    · simp only [hws, ↓reduceIte]
      by_cases hwM : w < M
      · simp only [hwM, ↓reduceIte]
        exact (wires_getD_lt C x (by omega)).symm
      · simp only [hwM, ↓reduceIte]
        have hj : w - M < C.size := by omega
        simp only [hj, ↓reduceIte]
        have hw_eq : M + (w - M) = w := by omega
        have hrb_x : ReadsBack x.length C := by rwa [hx]
        have hwg := wires_getD_gate C x hrb_x (w - M) hj
        rw [hx, hw_eq] at hwg
        rw [hwg]
        congr 1
        have hfilt : (gateAt C (w - M)).inputs.filter (fun v => decide (v < w)) =
            (gateAt C (w - M)).inputs := by
          refine List.filter_eq_self.2 fun v hv => ?_
          have := hrb (w - M) hj v hv
          exact decide_eq_true (by omega)
        have hmap1 : (((gateAt C (w - M)).inputs.filter (fun v => decide (v < w))).attach.map
            (fun v => evalSub C M s ((C.wires x).getD s false) x v.1)) =
            ((gateAt C (w - M)).inputs.filter (fun v => decide (v < w))).map
              (evalSub C M s ((C.wires x).getD s false) x) :=
          list_attach_map _ _
        rw [hmap1, hfilt]
        refine List.map_congr_left fun v hv => ?_
        have hv_lt : v < w := by
          have := hrb (w - M) hj v hv
          omega
        exact ih v hv_lt (by omega)

private lemma finset_majority_bool {α : Type*} (S : Finset α) (p : α → Bool) :
    ∃ (b : Bool) (S' : Finset α), S' ⊆ S ∧ 2 * S'.card ≥ S.card ∧ ∀ x ∈ S', p x = b := by
  let S0 := S.filter (fun x => p x = false)
  let S1 := S.filter (fun x => p x = true)
  have hsum : S0.card + S1.card = S.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun x => p x = false)
    have hS1 : S.filter (fun x => ¬ p x = false) = S1 := by
      ext x; simp [S1]
    simpa [S0, hS1] using hsplit
  by_cases hcmp : S0.card ≥ S1.card
  · exact ⟨false, S0, Finset.filter_subset _ _, by omega, fun x hx => (Finset.mem_filter.1 hx).2⟩
  · exact ⟨true, S1, Finset.filter_subset _ _, by omega, fun x hx => (Finset.mem_filter.1 hx).2⟩

private lemma mono_rect_contra (d : ℕ) (hd : 8 ≤ d)
    (B : (Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool))
    (A Cset : Finset (Fin (2 ^ d))) (hA : 12 * A.card ≥ 2 ^ d) (hC : 8 * Cset.card ≥ 2 ^ d)
    (hmono : ∃ c, ∀ i ∈ A, ∀ j ∈ Cset, matM d B i j = c) : False := by
  rcases hmono with ⟨c, hc⟩
  have hN256 : 256 ≤ 2 ^ d := (show 256 = 2 ^ 8 by decide) ▸ Nat.pow_le_pow_right (by decide) hd
  have hb := mono_rect_bound d B A Cset c hc
  have h96 : 96 * (A.card * Cset.card) ≥ 2 ^ d * 2 ^ d := by nlinarith
  have h96_lt : 96 * (A.card * Cset.card) ≤ 96 * 2 ^ d := by omega
  nlinarith

private lemma no_large_tree_aux (d : ℕ) (hd : 8 ≤ d)
    (B : (Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool))
    {g k : ℕ} (C : Circuit) (tap : Fin k → ℕ) (L : (Fin k → Bool) → Bool)
    (hmono : Monotone2 C) (hrb : ReadsBack (2 ^ d + 2 ^ d) C)
    (htap : ∀ z, tap z < 2 ^ d + 2 ^ d + C.size)
    (hsat : ∀ i j : Fin (2 ^ d), L (fun z => (C.wires (oneEach i j)).getD (tap z) false) = matM d B i j)
    (hC_size_eq : C.size = g)
    (hgate_len2 : ∀ j < g, (gateAt C j).inputs.length = 2)
    (T T_R T_C T_G Act E_in E_R E_C : Finset ℕ)
    (rowLeavesW colLeavesW : ℕ → Finset (Fin (2 ^ d)))
    (r₀ c₀ : Fin (2 ^ d))
    (hT_mem : ∀ z, tap z ∈ T)
    (hTR_mem : ∀ w, w < 2 ^ d → w ∈ T → w ∈ T_R)
    (hTC_mem : ∀ w, w < 2 ^ d → 2 ^ d + w ∈ T → w ∈ T_C)
    (hTG_lt : ∀ j ∈ T_G, j < C.size)
    (hTG_mem : ∀ j < C.size, (2 ^ d + 2 ^ d) + j ∈ T → j ∈ T_G)
    (hEin_mem : ∀ j ∈ T_G, ∀ w ∈ gateInDeps C (2 ^ d + 2 ^ d) j, w ∈ E_in)
    (hER_mem : ∀ i : Fin (2 ^ d), i.val ∈ E_in → i.val ∈ E_R)
    (hEC_mem : ∀ j : Fin (2 ^ d), 2 ^ d + j.val ∈ E_in → j.val ∈ E_C)
    (hAct_mem : ∀ j ∈ T_G, ∀ u ∈ gateDeps C (2 ^ d + 2 ^ d) j, u ∈ Act)
    (hr₀_not : r₀.val ∉ T_R ∧ r₀.val ∉ E_in)
    (hc₀_not : c₀.val ∉ T_C ∧ 2 ^ d + c₀.val ∉ E_in)
    (hER_disj_TR : Disjoint E_R T_R)
    (hEC_disj_TC : Disjoint E_C T_C)
    (hunique_parent : ∀ {u₁ u₂ : ℕ}, u₁ ∈ Act → u₂ ∈ Act →
      ∀ {w : ℕ}, w ∈ (gateAt C u₁).inputs → w ∈ (gateAt C u₂).inputs → u₁ = u₂)
    (hdisj_inDeps : ∀ j₁ ∈ T_G, ∀ j₂ ∈ T_G, j₁ ≠ j₂ →
      Disjoint (gateInDeps C (2 ^ d + 2 ^ d) j₁) (gateInDeps C (2 ^ d + 2 ^ d) j₂))
    (hrow_mem : ∀ w i, i ∈ rowLeavesW w ↔ i.val ∈ wireLeaves C (2 ^ d + 2 ^ d) w)
    (hcol_mem : ∀ w j, j ∈ colLeavesW w ↔ 2 ^ d + j.val ∈ wireLeaves C (2 ^ d + 2 ^ d) w)
    (hleaves_gate_split : ∀ w < (2 ^ d + 2 ^ d) + g, w ≥ 2 ^ d + 2 ^ d →
      ∀ a b, (gateAt C (w - (2 ^ d + 2 ^ d))).inputs = [a, b] →
        (rowLeavesW w).card = (rowLeavesW a).card + (rowLeavesW b).card ∧
        (colLeavesW w).card = (colLeavesW a).card + (colLeavesW b).card) :
    ∀ t ∈ T_G, ¬ (2 ^ d / 2 ≤ (rowLeavesW ((2 ^ d + 2 ^ d) + t)).card ∧
        2 ^ d / 2 ≤ (colLeavesW ((2 ^ d + 2 ^ d) + t)).card) := by
  let N := 2 ^ d
  let M := N + N
  have hC_len_eq : C.gates.length = g := hC_size_eq
  have hN256 : 256 ≤ N := by
    change 2 ^ 8 ≤ 2 ^ d
    exact Nat.pow_le_pow_right (by decide) hd
  have hN2 : 2 * (N / 2) = N := by
    change 2 * (2 ^ d / 2) = 2 ^ d
    have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by
      rw [← pow_succ']
      congr 1; omega
    omega
  have hN4 : 4 * (N / 4) = N := by
    change 4 * (2 ^ d / 4) = 2 ^ d
    have h4 : 2 ^ d = 4 * 2 ^ (d - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
      congr 1; omega
    omega
  intro t ht ⟨hR_big, hC_big⟩
  change N / 2 ≤ (rowLeavesW (M + t)).card at hR_big
  change N / 2 ≤ (colLeavesW (M + t)).card at hC_big
  have ht_lt : t < C.size := hTG_lt t ht
  let Lsz := (rowLeavesW (M + t)).card
  have hL128 : 128 ≤ Lsz := by omega
  have hfindCut : ∃ s : ℕ, s < M + g ∧ M ≤ s ∧ s ∈ ((gateDeps C M t).image (fun u => M + u)) ∧
      Lsz ≤ 3 * (rowLeavesW s).card ∧ 3 * (rowLeavesW s).card ≤ 2 * Lsz := by
    have recCut : ∀ w, w < M + g → M ≤ w → w ∈ (gateDeps C M t).image (fun u => M + u) →
        2 * Lsz < 3 * (rowLeavesW w).card →
        ∃ s : ℕ, s < M + g ∧ M ≤ s ∧ s ∈ (gateDeps C M t).image (fun u => M + u) ∧
            Lsz ≤ 3 * (rowLeavesW s).card ∧ 3 * (rowLeavesW s).card ≤ 2 * Lsz := by
      intro w
      induction w using Nat.strong_induction_on with
      | ind w ih =>
        intro hwg hwm hwin hwgt
        have hlen2 := hgate_len2 (w - M) (by omega)
        rcases List.length_eq_two.1 hlen2 with ⟨a, b, hab⟩
        have hsp := (hleaves_gate_split w hwg hwm a b hab).1
        let c := if (rowLeavesW a).card ≥ (rowLeavesW b).card then a else b
        have hc_lt : c < w := by
          have ha_lt : a < w := by have := hrb (w - M) (by omega) a (by rw [hab]; simp); omega
          have hb_lt : b < w := by have := hrb (w - M) (by omega) b (by rw [hab]; simp); omega
          by_cases hcmp : (rowLeavesW a).card ≥ (rowLeavesW b).card <;> simp [c, hcmp, ha_lt, hb_lt]
        have hc_ge : Lsz ≤ 3 * (rowLeavesW c).card := by
          by_cases hcmp : (rowLeavesW a).card ≥ (rowLeavesW b).card
          · simp only [c, hcmp, ↓reduceIte]; omega
          · simp only [c, hcmp, ↓reduceIte]; omega
        have hc_M : M ≤ c := by
          by_contra hc_ltM
          have hc_card1 : (rowLeavesW c).card ≤ 1 := by
            by_cases hcN : c < N
            · have hsub1 : rowLeavesW c ⊆ {⟨c, hcN⟩} := by
                intro i hi
                have himem := (hrow_mem c i).1 hi
                rw [wireLeaves_lt_eq C M (by omega), Finset.mem_singleton] at himem
                exact Finset.mem_singleton.2 (Fin.ext himem)
              exact (Finset.card_le_card hsub1).trans (by simp)
            · have hempty : rowLeavesW c = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro i hi
                have himem := (hrow_mem c i).1 hi
                rw [wireLeaves_lt_eq C M (by omega), Finset.mem_singleton] at himem
                omega
              rw [hempty]; simp
          omega
        have hc_mem : c ∈ (gateDeps C M t).image (fun u => M + u) := by
          rcases Finset.mem_image.1 hwin with ⟨u, hu, rfl⟩
          have hc_in : c ∈ (gateAt C u).inputs := by
            have : M + u - M = u := by omega
            rw [this] at hab
            by_cases hcmp : (rowLeavesW a).card ≥ (rowLeavesW b).card <;> simp [c, hcmp, hab]
          have hu_lt : u < C.size := by have := gateDeps_le C M t u hu; omega
          have hle : c - M < u := by have := hrb u hu_lt c hc_in; omega
          have hsub := gateDeps_sub C M hrb t ht_lt u hu
          have hc_dep : c - M ∈ gateDeps C M u := by
            unfold gateDeps
            refine Finset.mem_union_right _ ?_
            simp only [hu_lt, ↓reduceDIte]
            exact Finset.mem_biUnion.2 ⟨⟨c, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hc_in, hc_M, hle⟩⟩,
              Finset.mem_attach _ _, mem_gateDeps_self _ _ _⟩
          exact Finset.mem_image.2 ⟨c - M, hsub hc_dep, by omega⟩
        by_cases hbig : 2 * Lsz < 3 * (rowLeavesW c).card
        · exact ih c hc_lt (by omega) hc_M hc_mem hbig
        · exact ⟨c, by omega, hc_M, hc_mem, hc_ge, by omega⟩
    have htg_sum : M + t < M + g := by omega
    exact recCut (M + t) htg_sum (by omega) (Finset.mem_image.2 ⟨t, mem_gateDeps_self C M t, rfl⟩) (by omega)
  rcases hfindCut with ⟨s, hsg, hsM, hsin, hsR_lo, hsR_hi⟩
  have hs_deps : s - M ∈ gateDeps C M t := by
    rcases Finset.mem_image.1 hsin with ⟨u, hu, rfl⟩
    simpa using hu
  have hR2_lo : Lsz ≤ 3 * (rowLeavesW (M + t) \ rowLeavesW s).card := by
    have hsub : rowLeavesW s ⊆ rowLeavesW (M + t) := by
      intro i hi
      refine (hrow_mem (M + t) i).2 ?_
      have his := (hrow_mem s i).1 hi
      have hs_eq : M + (s - M) = s := by omega
      rw [← hs_eq, ← gateInDeps_eq_wireLeaves C M hrb (s - M) (by omega)] at his
      rw [← gateInDeps_eq_wireLeaves C M hrb t ht_lt]
      rcases Finset.mem_biUnion.1 his with ⟨u, hu, hiu⟩
      exact Finset.mem_biUnion.2 ⟨u, (gateDeps_sub C M hrb t ht_lt (s - M) hs_deps) hu, hiu⟩
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  have hC_sub_eq : colLeavesW s ⊆ colLeavesW (M + t) := by
    intro j hj
    refine (hcol_mem (M + t) j).2 ?_
    have hjs := (hcol_mem s j).1 hj
    have hs_eq : M + (s - M) = s := by omega
    rw [← hs_eq, ← gateInDeps_eq_wireLeaves C M hrb (s - M) (by omega)] at hjs
    rw [← gateInDeps_eq_wireLeaves C M hrb t ht_lt]
    rcases Finset.mem_biUnion.1 hjs with ⟨u, hu, hju⟩
    exact Finset.mem_biUnion.2 ⟨u, (gateDeps_sub C M hrb t ht_lt (s - M) hs_deps) hu, hju⟩
  have hC_split : (colLeavesW s).card + (colLeavesW (M + t) \ colLeavesW s).card = (colLeavesW (M + t)).card := by
    rw [Finset.card_sdiff_of_subset hC_sub_eq]
    have := Finset.card_le_card hC_sub_eq
    omega
  have houtside_in_wireLeaves : ∀ u ∈ gateDeps C M t, u ≠ s - M → u ∉ gateDeps C M (s - M) →
      ∀ a ∈ (gateAt C u).inputs,
        (a < M → a ∉ wireLeaves C M s) ∧
        (M ≤ a → a - M ∈ gateDeps C M t ∧ (a - M = s - M ∨ a - M ∉ gateDeps C M (s - M))) := by
    intro u hu hu_ne hu_not a ha
    have hu_lt : u < C.size := by have := gateDeps_le C M t u hu; omega
    have ha_lt : a < M + u := hrb u hu_lt a ha
    have huAct : u ∈ Act := hAct_mem t ht u hu
    constructor
    · intro haM ha_mem
      have hs_eq : M + (s - M) = s := by omega
      rw [← hs_eq, ← gateInDeps_eq_wireLeaves C M hrb (s - M) (by omega)] at ha_mem
      rcases Finset.mem_biUnion.1 ha_mem with ⟨p, hp, hap⟩
      have hp_act : p ∈ Act := hAct_mem t ht p (gateDeps_sub C M hrb t ht_lt (s - M) hs_deps hp)
      have hup := hunique_parent huAct hp_act ha (List.mem_toFinset.1 (Finset.mem_filter.1 hap).1)
      subst hup
      exact hu_not hp
    · intro haM
      have ham : a - M ∈ gateDeps C M t := by
        have hsub := gateDeps_sub C M hrb t ht_lt u hu
        apply hsub
        unfold gateDeps
        refine Finset.mem_union_right _ ?_
        simp only [hu_lt, ↓reduceDIte]
        exact Finset.mem_biUnion.2 ⟨⟨a, Finset.mem_filter.2 ⟨List.mem_toFinset.2 ha, haM, by omega⟩⟩,
          Finset.mem_attach _ _, mem_gateDeps_self _ _ _⟩
      refine ⟨ham, ?_⟩
      by_cases ha_eq : a - M = s - M
      · exact Or.inl ha_eq
      · right
        intro ha_dep
        rcases gateDeps_pred_input C M hrb (s - M) (by omega) (a - M) ha_dep ha_eq with ⟨p, hp, hpin⟩
        have hp_act : p ∈ Act := hAct_mem t ht p (gateDeps_sub C M hrb t ht_lt (s - M) hs_deps hp)
        have ha_eq2 : M + (a - M) = a := by omega
        rw [ha_eq2] at hpin
        have hup := hunique_parent huAct hp_act ha hpin
        subst hup
        exact hu_not hp
  have hevalSub_agree : ∀ bval x y, x.length = M → y.length = M →
      (∀ v ∈ wireLeaves C M (M + t) \ wireLeaves C M s, x.getD v false = y.getD v false) →
      ∀ u, u ∈ gateDeps C M t → (u = s - M ∨ u ∉ gateDeps C M (s - M)) →
        evalSub C M s bval x (M + u) = evalSub C M s bval y (M + u) := by
    intro bval x y hx hy hxy u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu hu_cond
      rcases hu_cond with rfl | hu_not
      · have hs_eq : M + (s - M) = s := by omega
        rw [hs_eq]
        unfold evalSub
        simp
      · by_cases hu_eq : M + u = s
        · exfalso; apply hu_not; rw [show u = s - M by omega]; exact mem_gateDeps_self _ _ _
        have hu_lt : u < C.size := by have := gateDeps_le C M t u hu; omega
        unfold evalSub
        have hnot_lt : ¬ M + u < M := by omega
        have hm_sub : M + u - M = u := by omega
        have hm_lt : M + u - M < C.size := by omega
        simp only [hu_eq, hnot_lt, hm_lt, ↓reduceIte]
        have hfilt : (gateAt C u).inputs.filter (fun v => decide (v < M + u)) = (gateAt C u).inputs :=
          List.filter_eq_self.2 fun v hv => decide_eq_true (hrb u hu_lt v hv)
        have hev_step : ∀ (z : List Bool) (u' : ℕ), u' = u →
            (gateAt C u').op.eval
              (((gateAt C u').inputs.filter (fun v => decide (v < M + u))).attach.map
                (fun v => evalSub C M s bval z v.1)) =
            (gateAt C u).op.eval ((gateAt C u).inputs.map (evalSub C M s bval z)) := by
          rintro z _ rfl
          rw [list_attach_map, hfilt]
        rw [hev_step x (M + u - M) hm_sub, hev_step y (M + u - M) hm_sub]
        refine congrArg (gateAt C u).op.eval (List.map_congr_left fun a ha => ?_)
        have hout := houtside_in_wireLeaves u hu (by omega) hu_not a ha
        by_cases haM : a < M
        · have ha_not : a ∉ wireLeaves C M s := hout.1 haM
          have ha_in : a ∈ wireLeaves C M (M + t) := by
            rw [← gateInDeps_eq_wireLeaves C M hrb t ht_lt]
            exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨List.mem_toFinset.2 ha, haM⟩⟩
          have ha_eq_xy := hxy a (Finset.mem_sdiff.2 ⟨ha_in, ha_not⟩)
          by_cases has : a = s
          · subst has; omega
          · unfold evalSub
            simp only [has, haM, ↓reduceIte]
            exact ha_eq_xy
        · have ha_dep := hout.2 (by omega)
          have ha_lt_u : a - M < u := by have := hrb u hu_lt a ha; omega
          have ha_eq_m : M + (a - M) = a := by omega
          rw [← ha_eq_m]
          exact ih (a - M) ha_lt_u ha_dep.1 ha_dep.2
  have hother_tap_false : ∀ i j : Fin N, i ∈ rowLeavesW (M + t) → j ∈ colLeavesW (M + t) →
      ∀ z, tap z ≠ M + t → (C.wires (oneEach i j)).getD (tap z) false = false := by
    intro i j hi hj z hz
    have htz := htap z
    let w := tap z
    have hwt : tap z ∈ T := hT_mem z
    have hi_mem : i.val ∈ gateInDeps C M t := by
      rw [gateInDeps_eq_wireLeaves C M hrb t ht_lt]
      exact (hrow_mem (M + t) i).1 hi
    have hj_mem : N + j.val ∈ gateInDeps C M t := by
      rw [gateInDeps_eq_wireLeaves C M hrb t ht_lt]
      exact (hcol_mem (M + t) j).1 hj
    by_cases hwM : w < M
    · rw [wires_getD_lt C _ (by rw [oneEach_length]; omega)]
      by_cases hwN : w < N
      · rw [oneEach_getD_left i j hwN]
        have hwTR : w ∈ T_R := hTR_mem w hwN hwt
        have hi_in : i.val ∈ E_in := hEin_mem t ht i.val hi_mem
        have hne : w ≠ i.val := fun he => by
          have hi_ER : i.val ∈ E_R := hER_mem i hi_in
          exact (Finset.disjoint_left.1 hER_disj_TR) hi_ER (he ▸ hwTR)
        simp [hne]
      · have hwN' : w - N < N := by omega
        have hw_eq : N + (w - N) = tap z := by omega
        rw [← hw_eq, oneEach_getD_right i j hwN']
        have hwTC : w - N ∈ T_C := hTC_mem (w - N) hwN' (by rw [hw_eq]; exact hwt)
        have hj_in : N + j.val ∈ E_in := hEin_mem t ht (N + j.val) hj_mem
        have hne : w - N ≠ j.val := fun he => by
          have hj_EC : j.val ∈ E_C := hEC_mem j hj_in
          exact (Finset.disjoint_left.1 hEC_disj_TC) hj_EC (he ▸ hwTC)
        simp [hne]
    · have hj_lt' : w - M < C.size := by omega
      have hw_eq : M + (w - M) = tap z := by omega
      have hwTG : w - M ∈ T_G := hTG_mem (w - M) hj_lt' (by rw [hw_eq]; exact hwt)
      have hw_ne_t : w - M ≠ t := fun h => hz (by omega)
      rw [← hw_eq]
      refine wire_false_of_no_leaf C M hmono hrb (fun a ha => by rw [hgate_len2 a (by omega)]; decide)
        (oneEach i j) (oneEach_length i j) (M + (w - M)) (by omega) ?_
      intro v hv
      rw [← gateInDeps_eq_wireLeaves C M hrb (w - M) hj_lt'] at hv
      have hdisj := hdisj_inDeps (w - M) hwTG t ht hw_ne_t
      have hv_lt : v < M := by
        rcases Finset.mem_biUnion.1 hv with ⟨_, _, hvf⟩
        exact (Finset.mem_filter.1 hvf).2
      by_cases hvN : v < N
      · rw [oneEach_getD_left i j hvN]
        have hne : v ≠ i.val := fun he => (Finset.disjoint_left.1 hdisj) hv (he ▸ hi_mem)
        simp [hne]
      · have hvN' : v - N < N := by omega
        have hv_eq : N + (v - N) = v := by omega
        rw [← hv_eq, oneEach_getD_right i j hvN']
        have hne : v - N ≠ j.val := fun he =>
          (Finset.disjoint_left.1 hdisj) hv ((show v = N + j.val by omega) ▸ hj_mem)
        simp [hne]
  have hcontra_of_maj : ∀ (R_side C_side : Finset (Fin N)),
      R_side ⊆ rowLeavesW (M + t) → C_side ⊆ colLeavesW (M + t) →
      6 * R_side.card ≥ N → 4 * C_side.card ≥ N →
      (∃ fix : Bool → Fin N → Bool, (∀ i ∈ R_side, ∀ j ∈ C_side,
        (C.wires (oneEach i j)).getD (M + t) false = fix ((C.wires (oneEach i j)).getD s false) i) ∧
        (∀ j ∈ C_side, ∃ g_j : Bool, ∀ i ∈ R_side, (C.wires (oneEach i j)).getD s false = g_j)) ∨
      (∃ fix : Bool → Fin N → Bool, (∀ i ∈ R_side, ∀ j ∈ C_side,
        (C.wires (oneEach i j)).getD (M + t) false = fix ((C.wires (oneEach i j)).getD s false) j) ∧
        (∀ i ∈ R_side, ∃ g_i : Bool, ∀ j ∈ C_side, (C.wires (oneEach i j)).getD s false = g_i)) →
      False := by
    intro R_side C_side _ _ hR_m hC_m hfact
    rcases hfact with ⟨fix, hfix, hg_j⟩ | ⟨fix, hfix, hg_i⟩
    · have hC_choice : ∀ j ∈ C_side, ∃ b, ∀ i ∈ R_side, (C.wires (oneEach i j)).getD s false = b := hg_j
      choose colBit hcolBit using hC_choice
      let C0 := C_side.filter (fun j => ∃ h : j ∈ C_side, colBit j h = false)
      let C1 := C_side.filter (fun j => ∃ h : j ∈ C_side, colBit j h = true)
      have hC_sum : C0.card + C1.card = C_side.card := by
        have hunion : C0 ∪ C1 = C_side := by
          ext j; simp only [C0, C1, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; cases hb : colBit j h <;> [exact Or.inl ⟨h, h, hb⟩; exact Or.inr ⟨h, h, hb⟩]
        have hdisj : Disjoint C0 C1 := Finset.disjoint_left.2 fun j h1 h2 => by
          rcases (Finset.mem_filter.1 h1).2 with ⟨h, hb0⟩
          rcases (Finset.mem_filter.1 h2).2 with ⟨_, hb1⟩
          rw [hb0] at hb1; exact absurd hb1 (by decide)
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rcases (show (∃ (b : Bool) (Cset : Finset (Fin N)), Cset ⊆ C_side ∧ 2 * Cset.card ≥ C_side.card ∧
          ∀ j ∈ Cset, ∀ i ∈ R_side, (C.wires (oneEach i j)).getD s false = b) by
        by_cases hcmp : C0.card ≥ C1.card
        · refine ⟨false, C0, Finset.filter_subset _ _, by omega, fun j hj i hi => ?_⟩
          rcases (Finset.mem_filter.1 hj).2 with ⟨h, hb⟩
          rw [hcolBit j h i hi, hb]
        · refine ⟨true, C1, Finset.filter_subset _ _, by omega, fun j hj i hi => ?_⟩
          rcases (Finset.mem_filter.1 hj).2 with ⟨h, hb⟩
          rw [hcolBit j h i hi, hb]) with ⟨b₀, Cset, hCsub, hC_half, hCb0⟩
      rcases finset_majority_bool R_side (fun i =>
          L (fun z => if tap z = M + t then fix b₀ i else false)) with ⟨c₀', A, hAsub, hA_half, hAc0⟩
      refine mono_rect_contra d hd B A Cset (by omega) (by omega) ⟨c₀', fun i hi j hj => ?_⟩
      rw [← hsat i j]
      have hsig_eq : (fun z => (C.wires (oneEach i j)).getD (tap z) false) =
          (fun z => if tap z = M + t then fix b₀ i else false) := by
        ext z
        by_cases hz : tap z = M + t
        · simp only [hz, ↓reduceIte, hfix i (hAsub hi) j (hCsub hj), hCb0 j hj i (hAsub hi)]
        · simp only [hz, ↓reduceIte]
          exact hother_tap_false i j (‹R_side ⊆ rowLeavesW (M + t)› (hAsub hi))
            (‹C_side ⊆ colLeavesW (M + t)› (hCsub hj)) z hz
      rw [hsig_eq]
      exact hAc0 i hi
    · choose rowBit hrowBit using hg_i
      let R0 := R_side.filter (fun i => ∃ h : i ∈ R_side, rowBit i h = false)
      let R1 := R_side.filter (fun i => ∃ h : i ∈ R_side, rowBit i h = true)
      have hR_sum : R0.card + R1.card = R_side.card := by
        have hunion : R0 ∪ R1 = R_side := by
          ext i; simp only [R0, R1, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; cases hb : rowBit i h <;> [exact Or.inl ⟨h, h, hb⟩; exact Or.inr ⟨h, h, hb⟩]
        have hdisj : Disjoint R0 R1 := Finset.disjoint_left.2 fun i h1 h2 => by
          rcases (Finset.mem_filter.1 h1).2 with ⟨h, hb0⟩
          rcases (Finset.mem_filter.1 h2).2 with ⟨_, hb1⟩
          rw [hb0] at hb1; exact absurd hb1 (by decide)
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rcases (show (∃ (b : Bool) (A : Finset (Fin N)), A ⊆ R_side ∧ 2 * A.card ≥ R_side.card ∧
          ∀ i ∈ A, ∀ j ∈ C_side, (C.wires (oneEach i j)).getD s false = b) by
        by_cases hcmp : R0.card ≥ R1.card
        · refine ⟨false, R0, Finset.filter_subset _ _, by omega, fun i hi j hj => ?_⟩
          rcases (Finset.mem_filter.1 hi).2 with ⟨h, hb⟩
          rw [hrowBit i h j hj, hb]
        · refine ⟨true, R1, Finset.filter_subset _ _, by omega, fun i hi j hj => ?_⟩
          rcases (Finset.mem_filter.1 hi).2 with ⟨h, hb⟩
          rw [hrowBit i h j hj, hb]) with ⟨b₀, A, hAsub, hA_half, hAb0⟩
      rcases finset_majority_bool C_side (fun j =>
          L (fun z => if tap z = M + t then fix b₀ j else false)) with ⟨c₀', Cset, hCsub, hC_half, hCc0⟩
      refine mono_rect_contra d hd B A Cset (by omega) (by omega) ⟨c₀', fun i hi j hj => ?_⟩
      rw [← hsat i j]
      have hsig_eq : (fun z => (C.wires (oneEach i j)).getD (tap z) false) =
          (fun z => if tap z = M + t then fix b₀ j else false) := by
        ext z
        by_cases hz : tap z = M + t
        · simp only [hz, ↓reduceIte, hfix i (hAsub hi) j (hCsub hj), hAb0 i hi j (hCsub hj)]
        · simp only [hz, ↓reduceIte]
          exact hother_tap_false i j (‹R_side ⊆ rowLeavesW (M + t)› (hAsub hi))
            (‹C_side ⊆ colLeavesW (M + t)› (hCsub hj)) z hz
      rw [hsig_eq]
      exact hCc0 j hj
  by_cases hC_half : N / 4 ≤ (colLeavesW s).card
  · refine hcontra_of_maj (rowLeavesW (M + t) \ rowLeavesW s) (colLeavesW s)
      Finset.sdiff_subset hC_sub_eq (by omega) (by omega) (Or.inl ?_)
    refine ⟨fun b i => evalSub C M s b (oneEach i c₀) (M + t), ?_, ?_⟩
    · intro i hi j hj
      have hi_not : i.val ∉ wireLeaves C M s := fun h =>
        (Finset.mem_sdiff.1 hi).2 ((hrow_mem s i).2 h)
      have h_c0_not : N + c₀.val ∉ wireLeaves C M (M + t) := by
        rw [← gateInDeps_eq_wireLeaves C M hrb t ht_lt]
        intro h
        exact hc₀_not.2 (hEin_mem t ht (N + c₀.val) h)
      have hj_in_s : N + j.val ∈ wireLeaves C M s := (hcol_mem s j).1 hj
      have h1 := evalSub_eq_wires C M s hrb (oneEach i j) (oneEach_length i j) (M + t) (by omega)
      have h2 := hevalSub_agree ((C.wires (oneEach i j)).getD s false)
        (oneEach i j) (oneEach i c₀) (oneEach_length i j) (oneEach_length i c₀) ?_ t (mem_gateDeps_self C M t)
        (by by_cases hts : t = s - M
            · exact Or.inl hts
            · right; intro h; exact hts (Nat.le_antisymm (gateDeps_le C M (s - M) t h) (gateDeps_le C M t (s - M) hs_deps)))
      · rw [← h1, h2]
      · intro v hv
        have hv_lt : v < M := wireLeaves_lt C M (M + t) v (Finset.mem_sdiff.1 hv).1
        have hv_not_s : v ∉ wireLeaves C M s := (Finset.mem_sdiff.1 hv).2
        by_cases hvN : v < N
        · rw [oneEach_getD_left i j hvN, oneEach_getD_left i c₀ hvN]
        · have hvN' : v - N < N := by omega
          have hv_eq : N + (v - N) = v := by omega
          rw [← hv_eq, oneEach_getD_right i j hvN', oneEach_getD_right i c₀ hvN']
          have hnvj : v - N ≠ j.val := fun he => by
            have hv' : N + j.val = v := by omega
            exact hv_not_s (hv' ▸ hj_in_s)
          have hnvc : v - N ≠ c₀.val := fun he => by
            have hv' : N + c₀.val = v := by omega
            exact h_c0_not (hv' ▸ (Finset.mem_sdiff.1 hv).1)
          simp [hnvj, hnvc]
    · intro j hj
      refine ⟨(C.wires (oneEach r₀ j)).getD s false, fun i hi => ?_⟩
      have hi_not : i.val ∉ wireLeaves C M s := fun h =>
        (Finset.mem_sdiff.1 hi).2 ((hrow_mem s i).2 h)
      have hr0_not : r₀.val ∉ wireLeaves C M s := fun h => by
        have hs_eq : M + (s - M) = s := by omega
        rw [← hs_eq, ← gateInDeps_eq_wireLeaves C M hrb (s - M) (by omega)] at h
        exact hr₀_not.2 (by
          rcases Finset.mem_biUnion.1 h with ⟨u, hu, hvu⟩
          exact hEin_mem t ht r₀.val (Finset.mem_biUnion.2 ⟨u, (gateDeps_sub C M hrb t ht_lt (s - M) hs_deps) hu, hvu⟩))
      refine wire_eq_of_agree_wireLeaves C M hrb (oneEach i j) (oneEach r₀ j)
        (oneEach_length i j) (oneEach_length r₀ j) s (by omega) ?_
      intro v hv
      have hv_lt : v < M := wireLeaves_lt C M s v hv
      by_cases hvN : v < N
      · rw [oneEach_getD_left i j hvN, oneEach_getD_left r₀ j hvN]
        have hni : v ≠ i.val := fun he => hi_not (he ▸ hv)
        have hnr : v ≠ r₀.val := fun he => hr0_not (he ▸ hv)
        simp [hni, hnr]
      · have hvN' : v - N < N := by omega
        have hv_eq : N + (v - N) = v := by omega
        rw [← hv_eq, oneEach_getD_right i j hvN', oneEach_getD_right r₀ j hvN']
  · have hC2_lo : 4 * (colLeavesW (M + t) \ colLeavesW s).card ≥ N := by omega
    refine hcontra_of_maj (rowLeavesW s) (colLeavesW (M + t) \ colLeavesW s)
      (fun i hi => by
        refine (hrow_mem (M + t) i).2 ?_
        have his := (hrow_mem s i).1 hi
        have hs_eq : M + (s - M) = s := by omega
        rw [← hs_eq, ← gateInDeps_eq_wireLeaves C M hrb (s - M) (by omega)] at his
        rw [← gateInDeps_eq_wireLeaves C M hrb t ht_lt]
        rcases Finset.mem_biUnion.1 his with ⟨u, hu, hiu⟩
        exact Finset.mem_biUnion.2 ⟨u, (gateDeps_sub C M hrb t ht_lt (s - M) hs_deps) hu, hiu⟩)
      Finset.sdiff_subset (by omega) hC2_lo (Or.inr ?_)
    refine ⟨fun b j => evalSub C M s b (oneEach r₀ j) (M + t), ?_, ?_⟩
    · intro i hi j hj
      have hj_not : N + j.val ∉ wireLeaves C M s := fun h =>
        (Finset.mem_sdiff.1 hj).2 ((hcol_mem s j).2 h)
      have h_r0_not : r₀.val ∉ wireLeaves C M (M + t) := by
        rw [← gateInDeps_eq_wireLeaves C M hrb t ht_lt]
        intro h
        exact hr₀_not.2 (hEin_mem t ht r₀.val h)
      have hi_in_s : i.val ∈ wireLeaves C M s := (hrow_mem s i).1 hi
      have h1 := evalSub_eq_wires C M s hrb (oneEach i j) (oneEach_length i j) (M + t) (by omega)
      have h2 := hevalSub_agree ((C.wires (oneEach i j)).getD s false)
        (oneEach i j) (oneEach r₀ j) (oneEach_length i j) (oneEach_length r₀ j) ?_ t (mem_gateDeps_self C M t)
        (by by_cases hts : t = s - M
            · exact Or.inl hts
            · right; intro h; exact hts (Nat.le_antisymm (gateDeps_le C M (s - M) t h) (gateDeps_le C M t (s - M) hs_deps)))
      · rw [← h1, h2]
      · intro v hv
        have hv_lt : v < M := wireLeaves_lt C M (M + t) v (Finset.mem_sdiff.1 hv).1
        have hv_not_s : v ∉ wireLeaves C M s := (Finset.mem_sdiff.1 hv).2
        by_cases hvN : v < N
        · rw [oneEach_getD_left i j hvN, oneEach_getD_left r₀ j hvN]
          have hnvi : v ≠ i.val := fun he => hv_not_s (he ▸ hi_in_s)
          have hnvr : v ≠ r₀.val := fun he => h_r0_not (he ▸ (Finset.mem_sdiff.1 hv).1)
          simp [hnvi, hnvr]
        · have hvN' : v - N < N := by omega
          have hv_eq : N + (v - N) = v := by omega
          rw [← hv_eq, oneEach_getD_right i j hvN', oneEach_getD_right r₀ j hvN']
    · intro i hi
      refine ⟨(C.wires (oneEach i c₀)).getD s false, fun j hj => ?_⟩
      have hj_not : N + j.val ∉ wireLeaves C M s := fun h =>
        (Finset.mem_sdiff.1 hj).2 ((hcol_mem s j).2 h)
      have hc0_not : N + c₀.val ∉ wireLeaves C M s := fun h => by
        have hs_eq : M + (s - M) = s := by omega
        rw [← hs_eq, ← gateInDeps_eq_wireLeaves C M hrb (s - M) (by omega)] at h
        exact hc₀_not.2 (by
          rcases Finset.mem_biUnion.1 h with ⟨u, hu, hvu⟩
          exact hEin_mem t ht (N + c₀.val) (Finset.mem_biUnion.2 ⟨u, (gateDeps_sub C M hrb t ht_lt (s - M) hs_deps) hu, hvu⟩))
      refine wire_eq_of_agree_wireLeaves C M hrb (oneEach i j) (oneEach i c₀)
        (oneEach_length i j) (oneEach_length i c₀) s (by omega) ?_
      intro v hv
      have hv_lt : v < M := wireLeaves_lt C M s v hv
      by_cases hvN : v < N
      · rw [oneEach_getD_left i j hvN, oneEach_getD_left i c₀ hvN]
      · have hvN' : v - N < N := by omega
        have hv_eq : N + (v - N) = v := by omega
        rw [← hv_eq, oneEach_getD_right i j hvN', oneEach_getD_right i c₀ hvN']
        have hnj : v - N ≠ j.val := fun he => hj_not (by rw [← he, hv_eq]; exact hv)
        have hnc : v - N ≠ c₀.val := fun he => hc0_not (by rw [← he, hv_eq]; exact hv)
        simp [hnj, hnc]

theorem circuit_forest_structure (d : ℕ) (hd : 8 ≤ d)
    (B : (Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool))
    {g k : ℕ} (hk : 0 < k) (hgk : g + k + 2 = 2 * 2 ^ d)
    (C : Circuit) (tap : Fin k → ℕ) (L : (Fin k → Bool) → Bool)
    (hsize : C.size ≤ g) (hmono : Monotone2 C) (hrb : ReadsBack (2 ^ d + 2 ^ d) C)
    (htap : ∀ z, tap z < 2 ^ d + 2 ^ d + C.size)
    (hsat : ∀ i j : Fin (2 ^ d), L (fun z => (C.wires (oneEach i j)).getD (tap z) false) = matM d B i j) :
    ∃ (r₀ c₀ : Fin (2 ^ d)) (r c : Fin g ↪ Fin (2 ^ d)),
      (∀ t, r t ≠ r₀) ∧ (∀ t, c t ≠ c₀) ∧
      (∀ t, matM d B (r t) (c t) = matM d B (r t) c₀ ∧ matM d B (r t) (c t) = matM d B r₀ (c t)) ∧
      (∀ s t, s ≠ t → matM d B (r s) (c t) = matM d B (r t) (c s)) := by
  let N := 2 ^ d
  have hN256 : 256 ≤ N := by
    change 2 ^ 8 ≤ 2 ^ d
    exact Nat.pow_le_pow_right (by decide) hd
  have hN2_pos : 0 < N / 2 := by omega
  have hd1 : 1 ≤ d := by omega
  let M := N + N
  have hM_eq : M = 2 * N := by omega
  let sig : Fin N → Fin N → Fin k → Bool :=
    fun i j z => (C.wires (oneEach i j)).getD (tap z) false
  let T : Finset ℕ := Finset.univ.image tap
  have hT_card : T.card ≤ k := by
    simpa [T] using Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := tap)
  let T_R := (Finset.range N).filter (fun w => w ∈ T)
  let T_C := (Finset.range N).filter (fun w => N + w ∈ T)
  let T_G := (Finset.range C.size).filter (fun j => M + j ∈ T)
  have hT_sum : T_R.card + T_C.card + T_G.card ≤ k := by
    let S_all := T_R ∪ (T_C.image (fun w => N + w) ∪ T_G.image (fun j => M + j))
    have hsub : S_all ⊆ T := by
      intro w hw
      rcases Finset.mem_union.1 hw with hw1 | hw2
      · exact (Finset.mem_filter.1 hw1).2
      · rcases Finset.mem_union.1 hw2 with hw2a | hw2b
        · rcases Finset.mem_image.1 hw2a with ⟨a, ha, rfl⟩
          exact (Finset.mem_filter.1 ha).2
        · rcases Finset.mem_image.1 hw2b with ⟨j, hj, rfl⟩
          exact (Finset.mem_filter.1 hj).2
    have hdisj1 : Disjoint T_R (T_C.image (fun w => N + w) ∪ T_G.image (fun j => M + j)) := by
      refine Finset.disjoint_left.2 fun w hw1 hw2 => ?_
      have hwR := (Finset.mem_filter.1 hw1).1
      rw [Finset.mem_range] at hwR
      rcases Finset.mem_union.1 hw2 with ha | hb
      · rcases Finset.mem_image.1 ha with ⟨a, _, rfl⟩; omega
      · rcases Finset.mem_image.1 hb with ⟨j, _, rfl⟩; omega
    have hdisj2 : Disjoint (T_C.image (fun w => N + w)) (T_G.image (fun j => M + j)) := by
      refine Finset.disjoint_left.2 fun w hw1 hw2 => ?_
      rcases Finset.mem_image.1 hw1 with ⟨a, ha, rfl⟩
      have haN := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
      rcases Finset.mem_image.1 hw2 with ⟨j, _, hj⟩
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
        Finset.card_image_of_injective _ (fun x y h => by omega),
        Finset.card_image_of_injective _ (fun x y h => by omega)] at hcard
    omega
  let Act : Finset ℕ := T_G.biUnion (gateDeps C M)
  let E_in : Finset ℕ := T_G.biUnion (gateInDeps C M)
  have hAct_sub : Act ⊆ Finset.range C.size := by
    intro u hu
    rcases Finset.mem_biUnion.1 hu with ⟨j, hj, huj⟩
    have hj_lt := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    have hle := gateDeps_le C M j u huj
    exact Finset.mem_range.2 (by omega)
  have hAct_closed : ∀ u ∈ Act, ∀ w ∈ (gateAt C u).inputs, w ∈ E_in ∨ (M ≤ w ∧ w - M ∈ Act) := by
    intro u hu w hw
    rcases Finset.mem_biUnion.1 hu with ⟨j, hj, huj⟩
    have hj_lt := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    have hu_lt : u < C.size := Finset.mem_range.1 (hAct_sub hu)
    have hwm := hrb u hu_lt w hw
    by_cases hwM : w < M
    · exact Or.inl (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_biUnion.2 ⟨u, huj, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hw, hwM⟩⟩⟩)
    · refine Or.inr ⟨by omega, Finset.mem_biUnion.2 ⟨j, hj, ?_⟩⟩
      have hle : w - M < u := by omega
      have hu_sub := gateDeps_sub C M hrb j hj_lt u huj
      have : w - M ∈ gateDeps C M u := by
        unfold gateDeps
        refine Finset.mem_union_right _ ?_
        simp only [hu_lt, ↓reduceDIte]
        exact Finset.mem_biUnion.2 ⟨⟨w, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hw, by omega, hle⟩⟩,
          Finset.mem_attach _ _, mem_gateDeps_self _ _ _⟩
      exact hu_sub this
  have hAct_agree : ∀ x y : List Bool, x.length = M → y.length = M →
      (∀ w ∈ E_in, x.getD w false = y.getD w false) →
      ∀ j ∈ T_G, (C.wires x).getD (M + j) false = (C.wires y).getD (M + j) false := by
    intro x y hx hy hagree j hj
    have hj_lt := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    refine wire_eq_of_agree_wireLeaves C M hrb x y hx hy (M + j) (by omega) ?_
    intro v hv
    rw [← gateInDeps_eq_wireLeaves C M hrb j hj_lt] at hv
    exact hagree v (Finset.mem_biUnion.2 ⟨j, hj, hv⟩)
  let U_R := (Finset.range N).filter (fun w => w ∉ T_R ∧ w ∉ E_in)
  let U_C := (Finset.range N).filter (fun w => w ∉ T_C ∧ N + w ∉ E_in)
  have hUR_card : U_R.card ≤ 1 := by
    by_contra hgt
    have h1 : 1 < U_R.card := by omega
    rcases Finset.one_lt_card.1 h1 with ⟨w₁, hw1, w₂, hw2, hw12⟩
    have hw1_lt := Finset.mem_range.1 (Finset.mem_filter.1 hw1).1
    have hw2_lt := Finset.mem_range.1 (Finset.mem_filter.1 hw2).1
    let i₁ : Fin N := ⟨w₁, hw1_lt⟩
    let i₂ : Fin N := ⟨w₂, hw2_lt⟩
    have hi12 : i₁ ≠ i₂ := fun h => hw12 (congrArg Fin.val h)
    have hdis := row_disagree_card d hd1 B i₁ i₂ hi12
    have hne_ex : ∃ j : Fin N, matM d B i₁ j ≠ matM d B i₂ j := by
      have hpos : 0 < (Finset.univ.filter (fun j => matM d B i₁ j ≠ matM d B i₂ j)).card := by
        rw [hdis]; exact hN2_pos
      rcases Finset.card_pos.1 hpos with ⟨j, hj⟩
      exact ⟨j, (Finset.mem_filter.1 hj).2⟩
    rcases hne_ex with ⟨j, hj_ne⟩
    apply hj_ne
    rw [← hsat i₁ j, ← hsat i₂ j]
    congr 1
    ext z
    have htz := htap z
    let w := tap z
    have hwt : w ∈ T := Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩
    by_cases hwM : w < M
    · rw [wires_getD_lt C _ (by rw [oneEach_length]; omega),
          wires_getD_lt C _ (by rw [oneEach_length]; omega)]
      by_cases hwN : w < N
      · rw [oneEach_getD_left i₁ j hwN, oneEach_getD_left i₂ j hwN]
        have hwTR : w ∈ T_R := Finset.mem_filter.2 ⟨Finset.mem_range.2 hwN, hwt⟩
        have hnw1 : w ≠ w₁ := fun he => (Finset.mem_filter.1 hw1).2.1 (he ▸ hwTR)
        have hnw2 : w ≠ w₂ := fun he => (Finset.mem_filter.1 hw2).2.1 (he ▸ hwTR)
        simp [i₁, i₂, hnw1, hnw2]
      · have hwN' : w - N < N := by omega
        have hw_eq : N + (w - N) = w := by omega
        change (oneEach i₁ j).getD w false = (oneEach i₂ j).getD w false
        rw [← hw_eq, oneEach_getD_right i₁ j hwN', oneEach_getD_right i₂ j hwN']
    · have hj_lt : w - M < C.size := by omega
      have hw_eq : M + (w - M) = w := by omega
      have hwTG : w - M ∈ T_G := Finset.mem_filter.2 ⟨Finset.mem_range.2 hj_lt, by rwa [hw_eq]⟩
      change (C.wires (oneEach i₁ j)).getD w false = (C.wires (oneEach i₂ j)).getD w false
      rw [← hw_eq]
      refine hAct_agree (oneEach i₁ j) (oneEach i₂ j) (oneEach_length i₁ j) (oneEach_length i₂ j) ?_ (w - M) hwTG
      intro v hv
      have hv_lt : v < M := by
        rcases Finset.mem_biUnion.1 hv with ⟨a, _, hva⟩
        rcases Finset.mem_biUnion.1 hva with ⟨u, _, hvu⟩
        exact (Finset.mem_filter.1 hvu).2
      by_cases hvN : v < N
      · rw [oneEach_getD_left i₁ j hvN, oneEach_getD_left i₂ j hvN]
        have hnv1 : v ≠ w₁ := fun he => (Finset.mem_filter.1 hw1).2.2 (he ▸ hv)
        have hnv2 : v ≠ w₂ := fun he => (Finset.mem_filter.1 hw2).2.2 (he ▸ hv)
        simp [i₁, i₂, hnv1, hnv2]
      · have hvN' : v - N < N := by omega
        have hv_eq : N + (v - N) = v := by omega
        rw [← hv_eq, oneEach_getD_right i₁ j hvN', oneEach_getD_right i₂ j hvN']
  have hUC_card : U_C.card ≤ 1 := by
    by_contra hgt
    have h1 : 1 < U_C.card := by omega
    rcases Finset.one_lt_card.1 h1 with ⟨w₁, hw1, w₂, hw2, hw12⟩
    have hw1_lt := Finset.mem_range.1 (Finset.mem_filter.1 hw1).1
    have hw2_lt := Finset.mem_range.1 (Finset.mem_filter.1 hw2).1
    let j₁ : Fin N := ⟨w₁, hw1_lt⟩
    let j₂ : Fin N := ⟨w₂, hw2_lt⟩
    have hj12 : j₁ ≠ j₂ := fun h => hw12 (congrArg Fin.val h)
    have hdis := col_disagree_card d hd1 B j₁ j₂ hj12
    have hne_ex : ∃ i : Fin N, matM d B i j₁ ≠ matM d B i j₂ := by
      have hpos : 0 < (Finset.univ.filter (fun i => matM d B i j₁ ≠ matM d B i j₂)).card := by
        rw [hdis]; exact hN2_pos
      rcases Finset.card_pos.1 hpos with ⟨i, hi⟩
      exact ⟨i, (Finset.mem_filter.1 hi).2⟩
    rcases hne_ex with ⟨i, hi_ne⟩
    apply hi_ne
    rw [← hsat i j₁, ← hsat i j₂]
    congr 1
    ext z
    have htz := htap z
    let w := tap z
    have hwt : w ∈ T := Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩
    by_cases hwM : w < M
    · rw [wires_getD_lt C _ (by rw [oneEach_length]; omega),
          wires_getD_lt C _ (by rw [oneEach_length]; omega)]
      by_cases hwN : w < N
      · rw [oneEach_getD_left i j₁ hwN, oneEach_getD_left i j₂ hwN]
      · have hwN' : w - N < N := by omega
        have hw_eq : N + (w - N) = w := by omega
        change (oneEach i j₁).getD w false = (oneEach i j₂).getD w false
        rw [← hw_eq, oneEach_getD_right i j₁ hwN', oneEach_getD_right i j₂ hwN']
        have hwTC : w - N ∈ T_C := Finset.mem_filter.2 ⟨Finset.mem_range.2 hwN', by rwa [hw_eq]⟩
        have hnw1 : w - N ≠ w₁ := fun he => (Finset.mem_filter.1 hw1).2.1 (he ▸ hwTC)
        have hnw2 : w - N ≠ w₂ := fun he => (Finset.mem_filter.1 hw2).2.1 (he ▸ hwTC)
        simp [j₁, j₂, hnw1, hnw2]
    · have hj_lt : w - M < C.size := by omega
      have hw_eq : M + (w - M) = w := by omega
      have hwTG : w - M ∈ T_G := Finset.mem_filter.2 ⟨Finset.mem_range.2 hj_lt, by rwa [hw_eq]⟩
      change (C.wires (oneEach i j₁)).getD w false = (C.wires (oneEach i j₂)).getD w false
      rw [← hw_eq]
      refine hAct_agree (oneEach i j₁) (oneEach i j₂) (oneEach_length i j₁) (oneEach_length i j₂) ?_ (w - M) hwTG
      intro v hv
      have hv_lt : v < M := by
        rcases Finset.mem_biUnion.1 hv with ⟨a, _, hva⟩
        rcases Finset.mem_biUnion.1 hva with ⟨u, _, hvu⟩
        exact (Finset.mem_filter.1 hvu).2
      by_cases hvN : v < N
      · rw [oneEach_getD_left i j₁ hvN, oneEach_getD_left i j₂ hvN]
      · have hvN' : v - N < N := by omega
        have hv_eq : N + (v - N) = v := by omega
        rw [← hv_eq, oneEach_getD_right i j₁ hvN', oneEach_getD_right i j₂ hvN']
        have hnv1 : v - N ≠ w₁ := fun he => (Finset.mem_filter.1 hw1).2.2 (he ▸ hv_eq.symm ▸ hv)
        have hnv2 : v - N ≠ w₂ := fun he => (Finset.mem_filter.1 hw2).2.2 (he ▸ hv_eq.symm ▸ hv)
        simp [j₁, j₂, hnv1, hnv2]
  let E_R := E_in.filter (fun w => w < N)
  let E_C := (Finset.range N).filter (fun w => N + w ∈ E_in)
  have hE_RC_le : E_R.card + E_C.card ≤ E_in.card := by
    let E_R' := E_R
    let E_C' := E_C.image (fun w => N + w)
    have hsub : E_R' ∪ E_C' ⊆ E_in := by
      intro w hw
      rcases Finset.mem_union.1 hw with hw1 | hw2
      · exact (Finset.mem_filter.1 hw1).1
      · rcases Finset.mem_image.1 hw2 with ⟨a, ha, rfl⟩
        exact (Finset.mem_filter.1 ha).2
    have hdisj : Disjoint E_R' E_C' := by
      refine Finset.disjoint_left.2 fun w hw1 hw2 => ?_
      have hwN := (Finset.mem_filter.1 hw1).2
      rcases Finset.mem_image.1 hw2 with ⟨a, _, rfl⟩
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun x y h => by omega)] at hc
    exact hc
  have hER_lower : N ≤ T_R.card + U_R.card + E_R.card := by
    have hcov : Finset.range N ⊆ T_R ∪ U_R ∪ E_R := by
      intro w hw
      by_cases h1 : w ∈ T_R
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · by_cases h2 : w ∈ E_in
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h2, Finset.mem_range.1 hw⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, h1, h2⟩))
    have hc := Finset.card_le_card hcov
    rw [Finset.card_range] at hc
    have hc1 := Finset.card_union_le (T_R ∪ U_R) E_R
    have hc2 := Finset.card_union_le T_R U_R
    omega
  have hEC_lower : N ≤ T_C.card + U_C.card + E_C.card := by
    have hcov : Finset.range N ⊆ T_C ∪ U_C ∪ E_C := by
      intro w hw
      by_cases h1 : w ∈ T_C
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · by_cases h2 : N + w ∈ E_in
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, h1, h2⟩))
    have hc := Finset.card_le_card hcov
    rw [Finset.card_range] at hc
    have hc1 := Finset.card_union_le (T_C ∪ U_C) E_C
    have hc2 := Finset.card_union_le T_C U_C
    omega
  have hEin_lower : g + T_G.card ≤ E_in.card := by omega
  let Need := E_in ∪ (Act \ T_G).image (fun j => M + j)
  have hdisj_Need : Disjoint E_in ((Act \ T_G).image (fun j => M + j)) := by
    refine Finset.disjoint_left.2 fun w hw1 hw2 => ?_
    have hwM : w < M := by
      rcases Finset.mem_biUnion.1 hw1 with ⟨j, _, hwu⟩
      rcases Finset.mem_biUnion.1 hwu with ⟨u, _, hvu⟩
      exact (Finset.mem_filter.1 hvu).2
    rcases Finset.mem_image.1 hw2 with ⟨j, _, rfl⟩
    omega
  have hNeed_card : E_in.card + (Act \ T_G).card = Need.card := by
    rw [Finset.card_union_of_disjoint hdisj_Need, Finset.card_image_of_injective _ (fun x y h => by omega)]
  have hTG_sub_Act : T_G ⊆ Act := fun j hj =>
    Finset.mem_biUnion.2 ⟨j, hj, mem_gateDeps_self C M j⟩
  have hNeed_lower : g + Act.card ≤ Need.card := by
    have hs := Finset.card_sdiff_of_subset hTG_sub_Act
    have hTG_le : T_G.card ≤ Act.card := Finset.card_le_card hTG_sub_Act
    omega
  let allIn : List ℕ := Act.toList.flatMap (fun u => (gateAt C u).inputs)
  have hallIn_len : allIn.length ≤ 2 * Act.card := by
    have hmap : allIn.length = (Act.toList.map (fun u => (gateAt C u).inputs.length)).sum := by
      simp [allIn, List.length_flatMap]
    rw [hmap]
    have hle : ∀ u ∈ Act.toList, (gateAt C u).inputs.length ≤ 2 := fun u hu => by
      have hu_lt : u < C.gates.length := Finset.mem_range.1 (hAct_sub (Finset.mem_toList.1 hu))
      have hgm := hmono (gateAt C u) (by simp [gateAt, List.getD_eq_getElem?_getD, hu_lt])
      exact hgm.2
    have hsum_le : (Act.toList.map (fun u => (gateAt C u).inputs.length)).sum ≤ Act.toList.length * 2 :=
      list_map_sum_le_mul Act.toList (fun u => (gateAt C u).inputs.length) 2 hle
    rw [Finset.length_toList] at hsum_le
    omega
  have hNeed_sub_allIn : Need ⊆ allIn.toFinset := by
    intro w hw
    rw [List.mem_toFinset]
    simp only [allIn, List.mem_flatMap, Finset.mem_toList]
    rcases Finset.mem_union.1 hw with hwE | hwG
    · rcases Finset.mem_biUnion.1 hwE with ⟨j, _, hwj⟩
      rcases Finset.mem_biUnion.1 hwj with ⟨u, hu, hwu⟩
      refine ⟨u, Finset.mem_biUnion.2 ⟨_, ‹_›, hu⟩, List.mem_toFinset.1 (Finset.mem_filter.1 hwu).1⟩
    · rcases Finset.mem_image.1 hwG with ⟨u, hu, rfl⟩
      have huAct := (Finset.mem_sdiff.1 hu).1
      have huTG := (Finset.mem_sdiff.1 hu).2
      rcases Finset.mem_biUnion.1 huAct with ⟨j, hj, huj⟩
      have hne : u ≠ j := fun he => huTG (he ▸ hj)
      have hj_lt := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      rcases gateDeps_pred_input C M hrb j hj_lt u huj hne with ⟨p, hp, hpin⟩
      exact ⟨p, Finset.mem_biUnion.2 ⟨j, hj, hp⟩, hpin⟩
  have hNeed_le_allIn : Need.card ≤ allIn.length :=
    (Finset.card_le_card hNeed_sub_allIn).trans (List.toFinset_card_le allIn)
  have hAct_card_le : Act.card ≤ g := by
    have := Finset.card_le_card hAct_sub
    rw [Finset.card_range] at this
    exact this.trans hsize
  have hAct_eq : Act.card = g := by omega
  have hC_size_eq : C.size = g := by
    have := Finset.card_le_card hAct_sub
    rw [Finset.card_range, hAct_eq] at this
    omega
  have hC_len_eq : C.gates.length = g := hC_size_eq
  have hAct_eq_range : Act = Finset.range g := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · rw [← hC_size_eq]; exact hAct_sub
    · rw [hAct_eq, Finset.card_range]
  have hNeed_eq : Need.card = 2 * g := by omega
  have hallIn_toFinset_eq : allIn.toFinset.card = allIn.length := by
    have hcard1 := Finset.card_le_card hNeed_sub_allIn
    have hcard2 := List.toFinset_card_le allIn
    omega
  have hallIn_nodup : allIn.Nodup := (nodup_iff_toFinset_card allIn).1 hallIn_toFinset_eq
  have hallIn_len_eq : allIn.length = 2 * g := by omega
  have hNeed_eq_toFinset : allIn.toFinset = Need :=
    (Finset.eq_of_subset_of_card_le hNeed_sub_allIn (by omega)).symm
  have hgate_len2 : ∀ j < g, (gateAt C j).inputs.length = 2 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨j₀, hj₀, hlen_ne⟩
    have hlt2 : (gateAt C j₀).inputs.length < 2 := by
      have hu_lt : j₀ < C.gates.length := by unfold Circuit.size at hC_size_eq; omega
      have hgm := hmono (gateAt C j₀) (by simp [gateAt, List.getD_eq_getElem?_getD, hu_lt])
      have := hgm.2
      omega
    have hsum_strict : allIn.length < 2 * Act.card := by
      have hmap : allIn.length = (Act.toList.map (fun u => (gateAt C u).inputs.length)).sum := by
        simp [allIn, List.length_flatMap]
      rw [hmap]
      have hmem_j0 : j₀ ∈ Act.toList := by
        rw [Finset.mem_toList, hAct_eq_range]
        exact Finset.mem_range.2 hj₀
      have hle : ∀ u ∈ Act.toList, (gateAt C u).inputs.length ≤ 2 := fun u hu => by
        have hu_lt : u < C.gates.length := Finset.mem_range.1 (hAct_sub (Finset.mem_toList.1 hu))
        exact (hmono (gateAt C u) (by simp [gateAt, List.getD_eq_getElem?_getD, hu_lt])).2
      have hlt_sum : (Act.toList.map (fun u => (gateAt C u).inputs.length)).sum < Act.toList.length * 2 :=
        list_map_sum_lt_mul Act.toList (fun u => (gateAt C u).inputs.length) 2 hle hmem_j0 hlt2
      rw [Finset.length_toList] at hlt_sum
      omega
    omega
  have hEin_eq : E_in.card = g + T_G.card := by
    have hs := Finset.card_sdiff_of_subset hTG_sub_Act
    have hTG_le : T_G.card ≤ Act.card := Finset.card_le_card hTG_sub_Act
    omega
  have hUR_eq : U_R.card = 1 := by omega
  have hUC_eq : U_C.card = 1 := by omega
  have hTR_plus_ER : T_R.card + E_R.card = N - 1 := by omega
  have hTC_plus_EC : T_C.card + E_C.card = N - 1 := by omega
  have hERC_eq : E_R.card + E_C.card = E_in.card := by omega
  rcases Finset.card_eq_one.1 hUR_eq with ⟨r₀_val, hr₀_eq⟩
  rcases Finset.card_eq_one.1 hUC_eq with ⟨c₀_val, hc₀_eq⟩
  have hr₀_mem : r₀_val ∈ U_R := hr₀_eq ▸ Finset.mem_singleton_self r₀_val
  have hc₀_mem : c₀_val ∈ U_C := hc₀_eq ▸ Finset.mem_singleton_self c₀_val
  let r₀ : Fin N := ⟨r₀_val, Finset.mem_range.1 (Finset.mem_filter.1 hr₀_mem).1⟩
  let c₀ : Fin N := ⟨c₀_val, Finset.mem_range.1 (Finset.mem_filter.1 hc₀_mem).1⟩
  have hr₀_not : r₀.val ∉ T_R ∧ r₀.val ∉ E_in := (Finset.mem_filter.1 hr₀_mem).2
  have hc₀_not : c₀.val ∉ T_C ∧ N + c₀.val ∉ E_in := (Finset.mem_filter.1 hc₀_mem).2
  have hER_disj_TR : Disjoint E_R T_R := by
    by_contra hnot
    rw [Finset.not_disjoint_iff] at hnot
    rcases hnot with ⟨w, hwE, hwT⟩
    have hcov : Finset.range N ⊆ T_R ∪ U_R ∪ E_R := by
      intro x hx
      by_cases h1 : x ∈ T_R
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · by_cases h2 : x ∈ E_in
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h2, Finset.mem_range.1 hx⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h1, h2⟩))
    have hc := Finset.card_le_card hcov
    rw [Finset.card_range] at hc
    have hinter_pos : 0 < (T_R ∩ E_R).card := Finset.card_pos.2 ⟨w, Finset.mem_inter.2 ⟨hwT, hwE⟩⟩
    have h1 := Finset.card_union_add_card_inter T_R E_R
    have h2 : (T_R ∪ U_R ∪ E_R).card ≤ (T_R ∪ E_R).card + U_R.card := by
      rw [Finset.union_right_comm T_R U_R E_R]
      exact Finset.card_union_le _ _
    omega
  have hEC_disj_TC : Disjoint E_C T_C := by
    by_contra hnot
    rw [Finset.not_disjoint_iff] at hnot
    rcases hnot with ⟨w, hwE, hwT⟩
    have hcov : Finset.range N ⊆ T_C ∪ U_C ∪ E_C := by
      intro x hx
      by_cases h1 : x ∈ T_C
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · by_cases h2 : N + x ∈ E_in
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h1, h2⟩))
    have hc := Finset.card_le_card hcov
    rw [Finset.card_range] at hc
    have hinter_pos : 0 < (T_C ∩ E_C).card := Finset.card_pos.2 ⟨w, Finset.mem_inter.2 ⟨hwT, hwE⟩⟩
    have h1 := Finset.card_union_add_card_inter T_C E_C
    have h2 : (T_C ∪ U_C ∪ E_C).card ≤ (T_C ∪ E_C).card + U_C.card := by
      rw [Finset.union_right_comm T_C U_C E_C]
      exact Finset.card_union_le _ _
    omega
  have hEin_eq_union : E_in = E_R ∪ E_C.image (fun w => N + w) := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · refine Finset.union_subset (fun w hw => (Finset.mem_filter.1 hw).1) ?_
      intro w hw
      rcases Finset.mem_image.1 hw with ⟨a, ha, rfl⟩
      exact (Finset.mem_filter.1 ha).2
    · have hdisj : Disjoint E_R (E_C.image (fun w => N + w)) := by
        refine Finset.disjoint_left.2 fun w hw1 hw2 => ?_
        have := (Finset.mem_filter.1 hw1).2
        rcases Finset.mem_image.1 hw2 with ⟨a, _, rfl⟩
        omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun x y h => by omega)]
      omega
  have hunique_parent : ∀ {u₁ u₂ : ℕ}, u₁ ∈ Act → u₂ ∈ Act →
      ∀ {w : ℕ}, w ∈ (gateAt C u₁).inputs → w ∈ (gateAt C u₂).inputs → u₁ = u₂ := by
    intro u₁ u₂ hu1 hu2 w hw1 hw2
    by_contra hne
    let l1 := Act.toList
    have h1m : u₁ ∈ l1 := Finset.mem_toList.2 hu1
    have h2m : u₂ ∈ l1 := Finset.mem_toList.2 hu2
    have hnodup_l1 : l1.Nodup := Finset.nodup_toList Act
    have hcount_ge2 : 2 ≤ allIn.count w :=
      count_flatMap_ge_two l1 (fun u => (gateAt C u).inputs) hnodup_l1 h1m h2m hne hw1 hw2
    have hcount_le1 : allIn.count w ≤ 1 := List.nodup_iff_count_le_one.1 hallIn_nodup w
    omega
  have hgate_disj_deps : ∀ j₁ ∈ T_G, ∀ j₂ ∈ T_G, j₁ ≠ j₂ →
      Disjoint (gateDeps C M j₁) (gateDeps C M j₂) := by
    intro j₁ hj1 j₂ hj2 hne
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have hj1_lt : j₁ < C.size := Finset.mem_range.1 (Finset.mem_filter.1 hj1).1
    have hj2_lt : j₂ < C.size := Finset.mem_range.1 (Finset.mem_filter.1 hj2).1
    have hu1Act : u ∈ Act := Finset.mem_biUnion.2 ⟨j₁, hj1, hu1⟩
    by_cases hu_j1 : u = j₁
    · subst hu_j1
      have hne2 : u ≠ j₂ := hne
      rcases gateDeps_pred_input C M hrb j₂ hj2_lt u hu2 hne2 with ⟨p, hp, hpin⟩
      have hpAct : p ∈ Act := Finset.mem_biUnion.2 ⟨j₂, hj2, hp⟩
      have hp_mem_all : M + u ∈ allIn := by
        simp only [allIn, List.mem_flatMap, Finset.mem_toList]
        exact ⟨p, hpAct, hpin⟩
      have hmem_need : M + u ∈ Need := by rwa [← hNeed_eq_toFinset, List.mem_toFinset]
      rcases Finset.mem_union.1 hmem_need with hE | hG
      · have := wireLeaves_lt C M
        rcases Finset.mem_biUnion.1 hE with ⟨_, _, hva⟩
        rcases Finset.mem_biUnion.1 hva with ⟨_, _, hvu⟩
        have := (Finset.mem_filter.1 hvu).2
        omega
      · rcases Finset.mem_image.1 hG with ⟨a, ha, haeq⟩
        have haTG := (Finset.mem_sdiff.1 ha).2
        have : a = u := by omega
        subst this
        exact haTG hj1
    · by_cases hu_j2 : u = j₂
      · subst hu_j2
        rcases gateDeps_pred_input C M hrb j₁ hj1_lt u hu1 hu_j1 with ⟨p, hp, hpin⟩
        have hpAct : p ∈ Act := Finset.mem_biUnion.2 ⟨j₁, hj1, hp⟩
        have hp_mem_all : M + u ∈ allIn := by
          simp only [allIn, List.mem_flatMap, Finset.mem_toList]
          exact ⟨p, hpAct, hpin⟩
        have hmem_need : M + u ∈ Need := by rwa [← hNeed_eq_toFinset, List.mem_toFinset]
        rcases Finset.mem_union.1 hmem_need with hE | hG
        · rcases Finset.mem_biUnion.1 hE with ⟨_, _, hva⟩
          rcases Finset.mem_biUnion.1 hva with ⟨_, _, hvu⟩
          have := (Finset.mem_filter.1 hvu).2
          omega
        · rcases Finset.mem_image.1 hG with ⟨a, ha, haeq⟩
          have haTG := (Finset.mem_sdiff.1 ha).2
          have : a = u := by omega
          subst this
          exact haTG hj2
      · rcases gateDeps_pred_input C M hrb j₁ hj1_lt u hu1 hu_j1 with ⟨p₁, hp1, hpin1⟩
        rcases gateDeps_pred_input C M hrb j₂ hj2_lt u hu2 hu_j2 with ⟨p₂, hp2, hpin2⟩
        have hp_eq := hunique_parent (Finset.mem_biUnion.2 ⟨j₁, hj1, hp1⟩)
          (Finset.mem_biUnion.2 ⟨j₂, hj2, hp2⟩) hpin1 hpin2
        subst hp_eq
        let S_common := gateDeps C M j₁ ∩ gateDeps C M j₂
        have hmax := Finset.exists_max_image S_common id ⟨u, Finset.mem_inter.2 ⟨hu1, hu2⟩⟩
        rcases hmax with ⟨m, hm, hm_max⟩
        have hm1 := (Finset.mem_inter.1 hm).1
        have hm2 := (Finset.mem_inter.1 hm).2
        by_cases hmj1 : m = j₁
        · subst hmj1
          have hm_ne2 : m ≠ j₂ := hne
          rcases gateDeps_pred_input C M hrb j₂ hj2_lt m hm2 hm_ne2 with ⟨q, hq, hqin⟩
          have hq_mem_all : M + m ∈ allIn := by
            simp only [allIn, List.mem_flatMap, Finset.mem_toList]
            exact ⟨q, Finset.mem_biUnion.2 ⟨j₂, hj2, hq⟩, hqin⟩
          have hmem_need : M + m ∈ Need := by rwa [← hNeed_eq_toFinset, List.mem_toFinset]
          rcases Finset.mem_union.1 hmem_need with hE | hG
          · rcases Finset.mem_biUnion.1 hE with ⟨_, _, hva⟩
            rcases Finset.mem_biUnion.1 hva with ⟨_, _, hvu⟩
            have := (Finset.mem_filter.1 hvu).2
            omega
          · rcases Finset.mem_image.1 hG with ⟨a, ha, haeq⟩
            have haTG := (Finset.mem_sdiff.1 ha).2
            have : a = m := by omega
            subst this
            exact haTG hj1
        · by_cases hmj2 : m = j₂
          · subst hmj2
            rcases gateDeps_pred_input C M hrb j₁ hj1_lt m hm1 hmj1 with ⟨q, hq, hqin⟩
            have hq_mem_all : M + m ∈ allIn := by
              simp only [allIn, List.mem_flatMap, Finset.mem_toList]
              exact ⟨q, Finset.mem_biUnion.2 ⟨j₁, hj1, hq⟩, hqin⟩
            have hmem_need : M + m ∈ Need := by rwa [← hNeed_eq_toFinset, List.mem_toFinset]
            rcases Finset.mem_union.1 hmem_need with hE | hG
            · rcases Finset.mem_biUnion.1 hE with ⟨_, _, hva⟩
              rcases Finset.mem_biUnion.1 hva with ⟨_, _, hvu⟩
              have := (Finset.mem_filter.1 hvu).2
              omega
            · rcases Finset.mem_image.1 hG with ⟨a, ha, haeq⟩
              have haTG := (Finset.mem_sdiff.1 ha).2
              have : a = m := by omega
              subst this
              exact haTG hj2
          · rcases gateDeps_pred_input C M hrb j₁ hj1_lt m hm1 hmj1 with ⟨q₁, hq1, hqin1⟩
            rcases gateDeps_pred_input C M hrb j₂ hj2_lt m hm2 hmj2 with ⟨q₂, hq2, hqin2⟩
            have hq_eq := hunique_parent (Finset.mem_biUnion.2 ⟨j₁, hj1, hq1⟩)
              (Finset.mem_biUnion.2 ⟨j₂, hj2, hq2⟩) hqin1 hqin2
            subst hq_eq
            have hq_le := hm_max q₁ (Finset.mem_inter.2 ⟨hq1, hq2⟩)
            have hq_lt : m < q₁ := by
              have hq1_lt : q₁ < C.size := Finset.mem_range.1 (hAct_sub (Finset.mem_biUnion.2 ⟨j₁, hj1, hq1⟩))
              have := hrb q₁ hq1_lt (M + m) hqin1
              omega
            change q₁ ≤ m at hq_le
            omega
  have hdisj_inDeps : ∀ j₁ ∈ T_G, ∀ j₂ ∈ T_G, j₁ ≠ j₂ →
      Disjoint (gateInDeps C M j₁) (gateInDeps C M j₂) := by
    intro j₁ hj1 j₂ hj2 hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rcases Finset.mem_biUnion.1 hw1 with ⟨u₁, hu1, hwu1⟩
    rcases Finset.mem_biUnion.1 hw2 with ⟨u₂, hu2, hwu2⟩
    have hu_eq := hunique_parent (Finset.mem_biUnion.2 ⟨j₁, hj1, hu1⟩)
      (Finset.mem_biUnion.2 ⟨j₂, hj2, hu2⟩)
      (List.mem_toFinset.1 (Finset.mem_filter.1 hwu1).1)
      (List.mem_toFinset.1 (Finset.mem_filter.1 hwu2).1)
    subst hu_eq
    exact (Finset.disjoint_left.1 (hgate_disj_deps j₁ hj1 j₂ hj2 hne)) hu1 hu2
  let rowLeavesW : ℕ → Finset (Fin N) := fun w => Finset.univ.filter (fun i : Fin N => i.val ∈ wireLeaves C M w)
  let colLeavesW : ℕ → Finset (Fin N) := fun w => Finset.univ.filter (fun j : Fin N => N + j.val ∈ wireLeaves C M w)
  have hleaves_sum : ∀ j ∈ T_G, (rowLeavesW (M + j)).card + (colLeavesW (M + j)).card = (gateInDeps C M j).card := by
    intro j hj
    have hj_lt : j < C.size := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    have hR : (rowLeavesW (M + j)).card = ((gateInDeps C M j).filter (fun w => w < N)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        have hii := Finset.mem_filter.1 hi
        have := hii.2
        rw [← gateInDeps_eq_wireLeaves C M hrb j hj_lt] at this
        exact Finset.mem_filter.2 ⟨this, i.isLt⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro w hw
        have hwf := Finset.mem_filter.1 hw
        refine ⟨⟨w, hwf.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [← gateInDeps_eq_wireLeaves C M hrb j hj_lt]
        exact hwf.1
    have hC : (colLeavesW (M + j)).card = ((gateInDeps C M j).filter (fun w => N ≤ w)).card := by
      refine Finset.card_bij (fun c _ => N + c.val) ?_ ?_ ?_
      · intro c hc
        have hcc := Finset.mem_filter.1 hc
        have := hcc.2
        rw [← gateInDeps_eq_wireLeaves C M hrb j hj_lt] at this
        exact Finset.mem_filter.2 ⟨this, by omega⟩
      · intro a _ b _ h; exact Fin.ext (by omega)
      · intro w hw
        have hwf := Finset.mem_filter.1 hw
        have hwM : w < M := by
          rcases Finset.mem_biUnion.1 hwf.1 with ⟨_, _, hva⟩
          exact (Finset.mem_filter.1 hva).2
        refine ⟨⟨w - N, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
        rw [← gateInDeps_eq_wireLeaves C M hrb j hj_lt]
        have : N + (w - N) = w := by omega
        dsimp; rw [this]; exact hwf.1
    have hC' : (colLeavesW (M + j)).card = ((gateInDeps C M j).filter (fun w => ¬ w < N)).card := by
      rw [hC]
      congr 1
      apply Finset.filter_congr
      intro w _
      exact not_lt.symm
    rw [hR, hC', Finset.card_filter_add_card_filter_not]
  have hleaves_disj : ∀ w < M + g,
      w ≥ M → ∀ a b, (gateAt C (w - M)).inputs = [a, b] →
      a ≠ b ∧ Disjoint (wireLeaves C M a) (wireLeaves C M b) ∧
      (∀ _z : ℕ, M ≤ a → M ≤ b → Disjoint (gateDeps C M (a - M)) (gateDeps C M (b - M))) := by
    intro w hw hwm a b hab
    have hj_lt : w - M < g := by omega
    have hj_mem : w - M ∈ Act := by rw [hAct_eq_range]; exact Finset.mem_range.2 hj_lt
    have hab_nodup : ([a, b] : List ℕ).Nodup := by
      rw [← hab]
      have hsublist : List.Sublist (gateAt C (w - M)).inputs allIn :=
        list_sublist_flatMap (Finset.mem_toList.2 hj_mem) (fun u => (gateAt C u).inputs)
      exact hallIn_nodup.sublist hsublist
    have hab_ne : a ≠ b := by
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true] at hab_nodup
      exact hab_nodup
    have hsub_disj : ∀ (u₁ u₂ : ℕ), u₁ ∈ (gateAt C (w - M)).inputs → u₂ ∈ (gateAt C (w - M)).inputs → u₁ ≠ u₂ →
        Disjoint (wireLeaves C M u₁) (wireLeaves C M u₂) ∧
        (M ≤ u₁ → M ≤ u₂ → Disjoint (gateDeps C M (u₁ - M)) (gateDeps C M (u₂ - M))) := by
      intro u₁ u₂ hu1 hu2 hu12
      have hsub_gate : M ≤ u₁ → M ≤ u₂ → Disjoint (gateDeps C M (u₁ - M)) (gateDeps C M (u₂ - M)) := by
        intro hm1 hm2
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have hu1_lt : u₁ < M + (w - M) := hrb (w - M) (by omega) u₁ hu1
        have hu2_lt : u₂ < M + (w - M) := hrb (w - M) (by omega) u₂ hu2
        have hj1_lt : u₁ - M < g := by omega
        have hj2_lt : u₂ - M < g := by omega
        by_cases hqu1 : q = u₁ - M
        · have hqne2 : q ≠ u₂ - M := fun h => hu12 (by omega)
          rcases gateDeps_pred_input C M hrb (u₂ - M) (by omega) q hq2 hqne2 with ⟨p, hp, hpin⟩
          have hp_act : p ∈ Act := by
            rw [hAct_eq_range]; exact Finset.mem_range.2 (by have := gateDeps_le C M (u₂ - M) p hp; omega)
          have hmq : M + q = u₁ := by omega
          rw [hmq] at hpin
          have hpw := hunique_parent hj_mem hp_act hu1 hpin
          have := gateDeps_le C M (u₂ - M) p hp
          omega
        · by_cases hqu2 : q = u₂ - M
          · rcases gateDeps_pred_input C M hrb (u₁ - M) (by omega) q hq1 hqu1 with ⟨p, hp, hpin⟩
            have hp_act : p ∈ Act := by
              rw [hAct_eq_range]; exact Finset.mem_range.2 (by have := gateDeps_le C M (u₁ - M) p hp; omega)
            have hmq : M + q = u₂ := by omega
            rw [hmq] at hpin
            have hpw := hunique_parent hj_mem hp_act hu2 hpin
            have := gateDeps_le C M (u₁ - M) p hp
            omega
          · rcases gateDeps_pred_input C M hrb (u₁ - M) (by omega) q hq1 hqu1 with ⟨p₁, hp1, hpin1⟩
            rcases gateDeps_pred_input C M hrb (u₂ - M) (by omega) q hq2 hqu2 with ⟨p₂, hp2, hpin2⟩
            have hp1_act : p₁ ∈ Act := by
              rw [hAct_eq_range]; exact Finset.mem_range.2 (by have := gateDeps_le C M (u₁ - M) p₁ hp1; omega)
            have hp2_act : p₂ ∈ Act := by
              rw [hAct_eq_range]; exact Finset.mem_range.2 (by have := gateDeps_le C M (u₂ - M) p₂ hp2; omega)
            have hp_eq := hunique_parent hp1_act hp2_act hpin1 hpin2
            subst hp_eq
            let S_c := gateDeps C M (u₁ - M) ∩ gateDeps C M (u₂ - M)
            rcases Finset.exists_max_image S_c id ⟨q, Finset.mem_inter.2 ⟨hq1, hq2⟩⟩ with ⟨m, hm, hm_max⟩
            have hm1 := (Finset.mem_inter.1 hm).1
            have hm2 := (Finset.mem_inter.1 hm).2
            by_cases hmu1 : m = u₁ - M
            · have hne' : m ≠ u₂ - M := fun h => hu12 (by omega)
              rcases gateDeps_pred_input C M hrb (u₂ - M) (by omega) m hm2 hne' with ⟨q', hq', hqin'⟩
              have hq'_act : q' ∈ Act := by
                rw [hAct_eq_range]; exact Finset.mem_range.2 (by have := gateDeps_le C M (u₂ - M) q' hq'; omega)
              have hmm : M + m = u₁ := by omega
              rw [hmm] at hqin'
              have := hunique_parent hj_mem hq'_act hu1 hqin'
              have := gateDeps_le C M (u₂ - M) q' hq'
              omega
            · by_cases hmu2 : m = u₂ - M
              · rcases gateDeps_pred_input C M hrb (u₁ - M) (by omega) m hm1 hmu1 with ⟨q', hq', hqin'⟩
                have hq'_act : q' ∈ Act := by
                  rw [hAct_eq_range]; exact Finset.mem_range.2 (by have := gateDeps_le C M (u₁ - M) q' hq'; omega)
                have hmm : M + m = u₂ := by omega
                rw [hmm] at hqin'
                have := hunique_parent hj_mem hq'_act hu2 hqin'
                have := gateDeps_le C M (u₁ - M) q' hq'
                omega
              · rcases gateDeps_pred_input C M hrb (u₁ - M) (by omega) m hm1 hmu1 with ⟨q₁, hq1', hqin1⟩
                rcases gateDeps_pred_input C M hrb (u₂ - M) (by omega) m hm2 hmu2 with ⟨q₂, hq2', hqin2⟩
                have hq1_act : q₁ ∈ Act := by
                  rw [hAct_eq_range]; exact Finset.mem_range.2 (by have := gateDeps_le C M (u₁ - M) q₁ hq1'; omega)
                have hq2_act : q₂ ∈ Act := by
                  rw [hAct_eq_range]; exact Finset.mem_range.2 (by have := gateDeps_le C M (u₂ - M) q₂ hq2'; omega)
                have hq_eq := hunique_parent hq1_act hq2_act hqin1 hqin2
                subst hq_eq
                have hq_le : q₁ ≤ m := hm_max q₁ (Finset.mem_inter.2 ⟨hq1', hq2'⟩)
                have q1_lt : q₁ < C.size := by rw [hC_size_eq]; rw [hAct_eq_range] at hq1_act; exact Finset.mem_range.1 hq1_act
                have := hrb q₁ q1_lt (M + m) hqin1
                omega
      refine ⟨?_, hsub_gate⟩
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      by_cases hm1 : u₁ < M
      · rw [wireLeaves_lt_eq C M hm1, Finset.mem_singleton] at hz1
        subst hz1
        by_cases hm2 : u₂ < M
        · rw [wireLeaves_lt_eq C M hm2, Finset.mem_singleton] at hz2
          exact hu12 hz2
        · have hu2_lt := hrb (w - M) (by omega) u₂ hu2
          have hu2_eq : M + (u₂ - M) = u₂ := by omega
          rw [← hu2_eq, ← gateInDeps_eq_wireLeaves C M hrb (u₂ - M) (by omega)] at hz2
          rcases Finset.mem_biUnion.1 hz2 with ⟨p, hp, hzp⟩
          have hp_act : p ∈ Act := by
            rw [hAct_eq_range]; exact Finset.mem_range.2 (by have := gateDeps_le C M (u₂ - M) p hp; omega)
          have hpw := hunique_parent hj_mem hp_act hu1 (List.mem_toFinset.1 (Finset.mem_filter.1 hzp).1)
          have := gateDeps_le C M (u₂ - M) p hp
          omega
      · have hu1_lt := hrb (w - M) (by omega) u₁ hu1
        have hu1_eq : M + (u₁ - M) = u₁ := by omega
        rw [← hu1_eq, ← gateInDeps_eq_wireLeaves C M hrb (u₁ - M) (by omega)] at hz1
        rcases Finset.mem_biUnion.1 hz1 with ⟨p₁, hp1, hzp1⟩
        have hp1_act : p₁ ∈ Act := by
          rw [hAct_eq_range]; exact Finset.mem_range.2 (by have := gateDeps_le C M (u₁ - M) p₁ hp1; omega)
        by_cases hm2 : u₂ < M
        · rw [wireLeaves_lt_eq C M hm2, Finset.mem_singleton] at hz2
          subst hz2
          have hpw := hunique_parent hj_mem hp1_act hu2 (List.mem_toFinset.1 (Finset.mem_filter.1 hzp1).1)
          have := gateDeps_le C M (u₁ - M) p₁ hp1
          omega
        · have hu2_lt := hrb (w - M) (by omega) u₂ hu2
          have hu2_eq : M + (u₂ - M) = u₂ := by omega
          rw [← hu2_eq, ← gateInDeps_eq_wireLeaves C M hrb (u₂ - M) (by omega)] at hz2
          rcases Finset.mem_biUnion.1 hz2 with ⟨p₂, hp2, hzp2⟩
          have hp2_act : p₂ ∈ Act := by
            rw [hAct_eq_range]; exact Finset.mem_range.2 (by have := gateDeps_le C M (u₂ - M) p₂ hp2; omega)
          have hp_eq := hunique_parent hp1_act hp2_act
            (List.mem_toFinset.1 (Finset.mem_filter.1 hzp1).1)
            (List.mem_toFinset.1 (Finset.mem_filter.1 hzp2).1)
          subst hp_eq
          exact (Finset.disjoint_left.1 (hsub_gate (by omega) (by omega))) hp1 hp2
    have ha_in : a ∈ (gateAt C (w - M)).inputs := by rw [hab]; simp
    have hb_in : b ∈ (gateAt C (w - M)).inputs := by rw [hab]; simp
    have hs := hsub_disj a b ha_in hb_in hab_ne
    exact ⟨hab_ne, hs.1, fun _ hm1 hm2 => hs.2 hm1 hm2⟩
  have hleaves_gate_split : ∀ w < M + g, w ≥ M → ∀ a b, (gateAt C (w - M)).inputs = [a, b] →
      (rowLeavesW w).card = (rowLeavesW a).card + (rowLeavesW b).card ∧
      (colLeavesW w).card = (colLeavesW a).card + (colLeavesW b).card := by
    intro w hw hwm a b hab
    have hdisj := (hleaves_disj w hw hwm a b hab).2.1
    have hw_eq : M + (w - M) = w := by omega
    have hwl : wireLeaves C M w = wireLeaves C M a ∪ wireLeaves C M b := by
      rw [← hw_eq, wireLeaves_gate_eq C M hrb (by omega), hab]
      ext x
      simp
    constructor
    · have hrow_eq : rowLeavesW w = rowLeavesW a ∪ rowLeavesW b := by
        ext i; simp [rowLeavesW, hwl]
      have hdisj_r : Disjoint (rowLeavesW a) (rowLeavesW b) := Finset.disjoint_left.2 fun i ha hb =>
        (Finset.disjoint_left.1 hdisj) (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      rw [hrow_eq, Finset.card_union_of_disjoint hdisj_r]
    · have hcol_eq : colLeavesW w = colLeavesW a ∪ colLeavesW b := by
        ext j; simp [colLeavesW, hwl]
      have hdisj_c : Disjoint (colLeavesW a) (colLeavesW b) := Finset.disjoint_left.2 fun j ha hb =>
        (Finset.disjoint_left.1 hdisj) (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
      rw [hcol_eq, Finset.card_union_of_disjoint hdisj_c]
  have hwireLeaves_sub_child : ∀ w < M + g, w ≥ M → ∀ a ∈ (gateAt C (w - M)).inputs,
      wireLeaves C M a ⊆ wireLeaves C M w := by
    intro w hw hwm a ha
    have hw_eq : M + (w - M) = w := by omega
    rw [← hw_eq, wireLeaves_gate_eq C M hrb (by omega)]
    exact Finset.subset_biUnion_of_mem _ (List.mem_toFinset.2 ha)
  have hno_large_tree : ∀ t ∈ T_G, ¬ (N / 2 ≤ (rowLeavesW (M + t)).card ∧ N / 2 ≤ (colLeavesW (M + t)).card) :=
    no_large_tree_aux d hd B C tap L hmono hrb htap hsat hC_size_eq hgate_len2
      T T_R T_C T_G Act E_in E_R E_C rowLeavesW colLeavesW r₀ c₀
      (fun z => Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩)
      (fun w hw hwt => Finset.mem_filter.2 ⟨Finset.mem_range.2 hw, hwt⟩)
      (fun w hw hwt => Finset.mem_filter.2 ⟨Finset.mem_range.2 hw, hwt⟩)
      (fun j hj => Finset.mem_range.1 (Finset.mem_filter.1 hj).1)
      (fun j hj hjt => Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hjt⟩)
      (fun j hj w hw => Finset.mem_biUnion.2 ⟨j, hj, hw⟩)
      (fun i hi => Finset.mem_filter.2 ⟨hi, i.isLt⟩)
      (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_range.2 j.isLt, hj⟩)
      (fun j hj u hu => Finset.mem_biUnion.2 ⟨j, hj, hu⟩)
      hr₀_not hc₀_not hER_disj_TR hEC_disj_TC hunique_parent hdisj_inDeps
      (fun w i => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)
      (fun w j => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)
      hleaves_gate_split
  have hrow_agree_other : ∀ t ∈ T_G, ∀ i₁ ∈ insert r₀ (rowLeavesW (M + t)),
      ∀ i₂ ∈ insert r₀ (rowLeavesW (M + t)), ∀ j : Fin N,
      ∀ z, tap z ≠ M + t → (C.wires (oneEach i₁ j)).getD (tap z) false =
        (C.wires (oneEach i₂ j)).getD (tap z) false := by
    intro t ht i₁ hi1 i₂ hi2 j z hz
    have ht_lt : t < C.size := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
    have hzt := htap z
    let w := tap z
    have hwt : tap z ∈ T := Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩
    have hrow_in : ∀ i ∈ insert r₀ (rowLeavesW (M + t)), i.val ∉ T_R ∧ (∀ a ∈ T_G, a ≠ t → i.val ∉ gateInDeps C M a) := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hiL
      · exact ⟨hr₀_not.1, fun a ha _ ha_in => hr₀_not.2 (Finset.mem_biUnion.2 ⟨a, ha, ha_in⟩)⟩
      · have hi_dep : i.val ∈ gateInDeps C M t := by
          rw [gateInDeps_eq_wireLeaves C M hrb t ht_lt]
          exact (Finset.mem_filter.1 hiL).2
        have hi_in : i.val ∈ E_in := Finset.mem_biUnion.2 ⟨t, ht, hi_dep⟩
        refine ⟨fun hwTR => (Finset.disjoint_left.1 hER_disj_TR) (Finset.mem_filter.2 ⟨hi_in, i.isLt⟩) hwTR,
          fun a ha hne ha_in => (Finset.disjoint_left.1 (hdisj_inDeps t ht a ha hne.symm)) hi_dep ha_in⟩
    have h1_prop := hrow_in i₁ hi1
    have h2_prop := hrow_in i₂ hi2
    by_cases hwM : w < M
    · rw [wires_getD_lt C _ (by rw [oneEach_length]; omega), wires_getD_lt C _ (by rw [oneEach_length]; omega)]
      by_cases hwN : w < N
      · rw [oneEach_getD_left i₁ j hwN, oneEach_getD_left i₂ j hwN]
        have hwTR : w ∈ T_R := Finset.mem_filter.2 ⟨Finset.mem_range.2 hwN, hwt⟩
        have h1 : w ≠ i₁.val := fun he => h1_prop.1 (he ▸ hwTR)
        have h2 : w ≠ i₂.val := fun he => h2_prop.1 (he ▸ hwTR)
        simp [h1, h2]
      · have hwN' : w - N < N := by omega
        have hw_eq : N + (w - N) = tap z := by omega
        rw [← hw_eq, oneEach_getD_right i₁ j hwN', oneEach_getD_right i₂ j hwN']
    · have hw_lt' : w - M < C.size := by omega
      have hw_eq : M + (w - M) = tap z := by omega
      have hwTG : w - M ∈ T_G := Finset.mem_filter.2 ⟨Finset.mem_range.2 hw_lt', by rw [hw_eq]; exact hwt⟩
      have hne_t : w - M ≠ t := fun h => hz (by omega)
      rw [← hw_eq]
      refine wire_eq_of_agree_wireLeaves C M hrb (oneEach i₁ j) (oneEach i₂ j)
        (oneEach_length i₁ j) (oneEach_length i₂ j) (M + (w - M)) (by omega) ?_
      intro v hv
      rw [← gateInDeps_eq_wireLeaves C M hrb (w - M) hw_lt'] at hv
      have hv_lt : v < M := by
        rcases Finset.mem_biUnion.1 hv with ⟨_, _, hvf⟩
        exact (Finset.mem_filter.1 hvf).2
      by_cases hvN : v < N
      · rw [oneEach_getD_left i₁ j hvN, oneEach_getD_left i₂ j hvN]
        have h1 : v ≠ i₁.val := fun he => h1_prop.2 (w - M) hwTG hne_t (he ▸ hv)
        have h2 : v ≠ i₂.val := fun he => h2_prop.2 (w - M) hwTG hne_t (he ▸ hv)
        simp [h1, h2]
      · have hvN' : v - N < N := by omega
        have hv_eq : N + (v - N) = v := by omega
        rw [← hv_eq, oneEach_getD_right i₁ j hvN', oneEach_getD_right i₂ j hvN']
  have hcol_agree_other : ∀ t ∈ T_G, ∀ j₁ ∈ insert c₀ (colLeavesW (M + t)),
      ∀ j₂ ∈ insert c₀ (colLeavesW (M + t)), ∀ i : Fin N,
      ∀ z, tap z ≠ M + t → (C.wires (oneEach i j₁)).getD (tap z) false =
        (C.wires (oneEach i j₂)).getD (tap z) false := by
    intro t ht j₁ hj1 j₂ hj2 i z hz
    have ht_lt : t < C.size := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
    have hzt := htap z
    let w := tap z
    have hwt : tap z ∈ T := Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩
    have hcol_in : ∀ j ∈ insert c₀ (colLeavesW (M + t)), j.val ∉ T_C ∧ (∀ a ∈ T_G, a ≠ t → N + j.val ∉ gateInDeps C M a) := by
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hjL
      · exact ⟨hc₀_not.1, fun a ha _ ha_in => hc₀_not.2 (Finset.mem_biUnion.2 ⟨a, ha, ha_in⟩)⟩
      · have hj_dep : N + j.val ∈ gateInDeps C M t := by
          rw [gateInDeps_eq_wireLeaves C M hrb t ht_lt]
          exact (Finset.mem_filter.1 hjL).2
        have hj_in : N + j.val ∈ E_in := Finset.mem_biUnion.2 ⟨t, ht, hj_dep⟩
        refine ⟨fun hwTC => (Finset.disjoint_left.1 hEC_disj_TC) (Finset.mem_filter.2 ⟨Finset.mem_range.2 j.isLt, hj_in⟩) hwTC,
          fun a ha hne ha_in => (Finset.disjoint_left.1 (hdisj_inDeps t ht a ha hne.symm)) hj_dep ha_in⟩
    have h1_prop := hcol_in j₁ hj1
    have h2_prop := hcol_in j₂ hj2
    by_cases hwM : w < M
    · rw [wires_getD_lt C _ (by rw [oneEach_length]; omega), wires_getD_lt C _ (by rw [oneEach_length]; omega)]
      by_cases hwN : w < N
      · rw [oneEach_getD_left i j₁ hwN, oneEach_getD_left i j₂ hwN]
      · have hwN' : w - N < N := by omega
        have hw_eq : N + (w - N) = tap z := by omega
        rw [← hw_eq, oneEach_getD_right i j₁ hwN', oneEach_getD_right i j₂ hwN']
        have hwTC : w - N ∈ T_C := Finset.mem_filter.2 ⟨Finset.mem_range.2 hwN', by rw [hw_eq]; exact hwt⟩
        have h1 : w - N ≠ j₁.val := fun he => h1_prop.1 (he ▸ hwTC)
        have h2 : w - N ≠ j₂.val := fun he => h2_prop.1 (he ▸ hwTC)
        simp [h1, h2]
    · have hw_lt' : w - M < C.size := by omega
      have hw_eq : M + (w - M) = tap z := by omega
      have hwTG : w - M ∈ T_G := Finset.mem_filter.2 ⟨Finset.mem_range.2 hw_lt', by rw [hw_eq]; exact hwt⟩
      have hne_t : w - M ≠ t := fun h => hz (by omega)
      rw [← hw_eq]
      refine wire_eq_of_agree_wireLeaves C M hrb (oneEach i j₁) (oneEach i j₂)
        (oneEach_length i j₁) (oneEach_length i j₂) (M + (w - M)) (by omega) ?_
      intro v hv
      rw [← gateInDeps_eq_wireLeaves C M hrb (w - M) hw_lt'] at hv
      have hv_lt : v < M := by
        rcases Finset.mem_biUnion.1 hv with ⟨_, _, hvf⟩
        exact (Finset.mem_filter.1 hvf).2
      by_cases hvN : v < N
      · rw [oneEach_getD_left i j₁ hvN, oneEach_getD_left i j₂ hvN]
      · have hvN' : v - N < N := by omega
        have hv_eq : N + (v - N) = v := by omega
        rw [← hv_eq, oneEach_getD_right i j₁ hvN', oneEach_getD_right i j₂ hvN']
        have h1 : v - N ≠ j₁.val := fun he => h1_prop.2 (w - M) hwTG hne_t (by rw [← he, hv_eq]; exact hv)
        have h2 : v - N ≠ j₂.val := fun he => h2_prop.2 (w - M) hwTG hne_t (by rw [← he, hv_eq]; exact hv)
        simp [h1, h2]
  have hrow_small_implies_col : ∀ t ∈ T_G, (colLeavesW (M + t)).card < N / 2 →
      (rowLeavesW (M + t)).card ≤ 1 ∧ ∀ i ∈ rowLeavesW (M + t), (C.wires (oneEach i c₀)).getD (M + t) false = true := by
    intro t ht hC_lt
    have ht_lt : t < C.size := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
    have h_eq_c0 : ∀ i ∈ insert r₀ (rowLeavesW (M + t)), ∀ j ∉ colLeavesW (M + t),
        (C.wires (oneEach i j)).getD (M + t) false = (C.wires (oneEach i c₀)).getD (M + t) false := by
      intro i _ j hj
      refine wire_eq_of_agree_wireLeaves C M hrb (oneEach i j) (oneEach i c₀)
        (oneEach_length i j) (oneEach_length i c₀) (M + t) (by omega) ?_
      intro v hv
      have hv_lt := wireLeaves_lt C M (M + t) v hv
      by_cases hvN : v < N
      · rw [oneEach_getD_left i j hvN, oneEach_getD_left i c₀ hvN]
      · have hvN' : v - N < N := by omega
        have hv_eq : N + (v - N) = v := by omega
        rw [← hv_eq, oneEach_getD_right i j hvN', oneEach_getD_right i c₀ hvN']
        have hnj : v - N ≠ j.val := fun he => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [← he, hv_eq]⟩)
        have hnc : v - N ≠ c₀.val := fun he => by
          rw [← gateInDeps_eq_wireLeaves C M hrb t ht_lt] at hv
          exact hc₀_not.2 (Finset.mem_biUnion.2 ⟨t, ht, by rwa [← he, hv_eq]⟩)
        simp [hnj, hnc]
    have hr0_false : (C.wires (oneEach r₀ c₀)).getD (M + t) false = false := by
      refine wire_false_of_no_leaf C M hmono hrb (fun a ha => by rw [hgate_len2 a (by omega)]; decide)
        (oneEach r₀ c₀) (oneEach_length r₀ c₀) (M + t) (by omega) ?_
      intro v hv
      have hv_lt := wireLeaves_lt C M (M + t) v hv
      rw [← gateInDeps_eq_wireLeaves C M hrb t ht_lt] at hv
      by_cases hvN : v < N
      · rw [oneEach_getD_left r₀ c₀ hvN]
        have hnr : v ≠ r₀.val := fun he => hr₀_not.2 (Finset.mem_biUnion.2 ⟨t, ht, he ▸ hv⟩)
        simp [hnr]
      · have hvN' : v - N < N := by omega
        have hv_eq : N + (v - N) = v := by omega
        rw [← hv_eq, oneEach_getD_right r₀ c₀ hvN']
        have hnc : v - N ≠ c₀.val := fun he => hc₀_not.2 (Finset.mem_biUnion.2 ⟨t, ht, by rw [← he, hv_eq]; exact hv⟩)
        simp [hnc]
    have hpair_diff : ∀ i₁ ∈ insert r₀ (rowLeavesW (M + t)),
        ∀ i₂ ∈ insert r₀ (rowLeavesW (M + t)), i₁ ≠ i₂ →
        (C.wires (oneEach i₁ c₀)).getD (M + t) false ≠ (C.wires (oneEach i₂ c₀)).getD (M + t) false := by
      intro i₁ hi1 i₂ hi2 hne heq
      have hdis := row_disagree_card d hd1 B i₁ i₂ hne
      have hsub : Finset.univ.filter (fun j => matM d B i₁ j ≠ matM d B i₂ j) ⊆ colLeavesW (M + t) := by
        intro j hj
        by_contra hj_not
        apply (Finset.mem_filter.1 hj).2
        rw [← hsat i₁ j, ← hsat i₂ j]
        congr 1
        ext z
        by_cases hz : tap z = M + t
        · rw [hz, h_eq_c0 i₁ hi1 j hj_not, h_eq_c0 i₂ hi2 j hj_not, heq]
        · exact hrow_agree_other t ht i₁ hi1 i₂ hi2 j z hz
      have hc := Finset.card_le_card hsub
      omega
    have h_true : ∀ i ∈ rowLeavesW (M + t), (C.wires (oneEach i c₀)).getD (M + t) false = true := by
      intro i hi
      have hne : i ≠ r₀ := fun he => by
        have := (Finset.mem_filter.1 hi).2
        rw [← gateInDeps_eq_wireLeaves C M hrb t ht_lt] at this
        exact hr₀_not.2 (Finset.mem_biUnion.2 ⟨t, ht, he ▸ this⟩)
      have hne_val := hpair_diff i (Finset.mem_insert_of_mem hi) r₀ (Finset.mem_insert_self _ _) hne
      rw [hr0_false] at hne_val
      exact Bool.eq_true_of_not_eq_false hne_val
    refine ⟨?_, h_true⟩
    by_contra hgt
    rcases Finset.one_lt_card.1 (by omega : 1 < (rowLeavesW (M + t)).card) with ⟨i₁, hi1, i₂, hi2, hne⟩
    have hdiff := hpair_diff i₁ (Finset.mem_insert_of_mem hi1) i₂ (Finset.mem_insert_of_mem hi2) hne
    rw [h_true i₁ hi1, h_true i₂ hi2] at hdiff
    exact hdiff rfl
  have hcol_small_implies_row : ∀ t ∈ T_G, (rowLeavesW (M + t)).card < N / 2 →
      (colLeavesW (M + t)).card ≤ 1 ∧ ∀ j ∈ colLeavesW (M + t), (C.wires (oneEach r₀ j)).getD (M + t) false = true := by
    intro t ht hR_lt
    have ht_lt : t < C.size := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
    have h_eq_r0 : ∀ j ∈ insert c₀ (colLeavesW (M + t)), ∀ i ∉ rowLeavesW (M + t),
        (C.wires (oneEach i j)).getD (M + t) false = (C.wires (oneEach r₀ j)).getD (M + t) false := by
      intro j _ i hi
      refine wire_eq_of_agree_wireLeaves C M hrb (oneEach i j) (oneEach r₀ j)
        (oneEach_length i j) (oneEach_length r₀ j) (M + t) (by omega) ?_
      intro v hv
      have hv_lt := wireLeaves_lt C M (M + t) v hv
      by_cases hvN : v < N
      · rw [oneEach_getD_left i j hvN, oneEach_getD_left r₀ j hvN]
        have hni : v ≠ i.val := fun he => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [← he]⟩)
        have hnr : v ≠ r₀.val := fun he => by
          rw [← gateInDeps_eq_wireLeaves C M hrb t ht_lt] at hv
          exact hr₀_not.2 (Finset.mem_biUnion.2 ⟨t, ht, he ▸ hv⟩)
        simp [hni, hnr]
      · have hvN' : v - N < N := by omega
        have hv_eq : N + (v - N) = v := by omega
        rw [← hv_eq, oneEach_getD_right i j hvN', oneEach_getD_right r₀ j hvN']
    have hc0_false : (C.wires (oneEach r₀ c₀)).getD (M + t) false = false := by
      refine wire_false_of_no_leaf C M hmono hrb (fun a ha => by rw [hgate_len2 a (by omega)]; decide)
        (oneEach r₀ c₀) (oneEach_length r₀ c₀) (M + t) (by omega) ?_
      intro v hv
      have hv_lt := wireLeaves_lt C M (M + t) v hv
      rw [← gateInDeps_eq_wireLeaves C M hrb t ht_lt] at hv
      by_cases hvN : v < N
      · rw [oneEach_getD_left r₀ c₀ hvN]
        have hnr : v ≠ r₀.val := fun he => hr₀_not.2 (Finset.mem_biUnion.2 ⟨t, ht, he ▸ hv⟩)
        simp [hnr]
      · have hvN' : v - N < N := by omega
        have hv_eq : N + (v - N) = v := by omega
        rw [← hv_eq, oneEach_getD_right r₀ c₀ hvN']
        have hnc : v - N ≠ c₀.val := fun he => hc₀_not.2 (Finset.mem_biUnion.2 ⟨t, ht, by rw [← he, hv_eq]; exact hv⟩)
        simp [hnc]
    have hpair_diff : ∀ j₁ ∈ insert c₀ (colLeavesW (M + t)),
        ∀ j₂ ∈ insert c₀ (colLeavesW (M + t)), j₁ ≠ j₂ →
        (C.wires (oneEach r₀ j₁)).getD (M + t) false ≠ (C.wires (oneEach r₀ j₂)).getD (M + t) false := by
      intro j₁ hj1 j₂ hj2 hne heq
      have hdis := col_disagree_card d hd1 B j₁ j₂ hne
      have hsub : Finset.univ.filter (fun i => matM d B i j₁ ≠ matM d B i j₂) ⊆ rowLeavesW (M + t) := by
        intro i hi
        by_contra hi_not
        apply (Finset.mem_filter.1 hi).2
        rw [← hsat i j₁, ← hsat i j₂]
        congr 1
        ext z
        by_cases hz : tap z = M + t
        · rw [hz, h_eq_r0 j₁ hj1 i hi_not, h_eq_r0 j₂ hj2 i hi_not, heq]
        · exact hcol_agree_other t ht j₁ hj1 j₂ hj2 i z hz
      have hc := Finset.card_le_card hsub
      omega
    have h_true : ∀ j ∈ colLeavesW (M + t), (C.wires (oneEach r₀ j)).getD (M + t) false = true := by
      intro j hj
      have hne : j ≠ c₀ := fun he => by
        have := (Finset.mem_filter.1 hj).2
        rw [← gateInDeps_eq_wireLeaves C M hrb t ht_lt] at this
        exact hc₀_not.2 (Finset.mem_biUnion.2 ⟨t, ht, he ▸ this⟩)
      have hne_val := hpair_diff j (Finset.mem_insert_of_mem hj) c₀ (Finset.mem_insert_self _ _) hne
      rw [hc0_false] at hne_val
      exact Bool.eq_true_of_not_eq_false hne_val
    refine ⟨?_, h_true⟩
    by_contra hgt
    rcases Finset.one_lt_card.1 (by omega : 1 < (colLeavesW (M + t)).card) with ⟨j₁, hj1, j₂, hj2, hne⟩
    have hdiff := hpair_diff j₁ (Finset.mem_insert_of_mem hj1) j₂ (Finset.mem_insert_of_mem hj2) hne
    rw [h_true j₁ hj1, h_true j₂ hj2] at hdiff
    exact hdiff rfl
  have hboth_le1 : ∀ t ∈ T_G, (rowLeavesW (M + t)).card ≤ 1 ∧ (colLeavesW (M + t)).card ≤ 1 ∧
      (∀ i ∈ rowLeavesW (M + t), (C.wires (oneEach i c₀)).getD (M + t) false = true) ∧
      (∀ j ∈ colLeavesW (M + t), (C.wires (oneEach r₀ j)).getD (M + t) false = true) := by
    intro t ht
    have hnl := hno_large_tree t ht
    by_cases hR : (rowLeavesW (M + t)).card < N / 2
    · have hc := hcol_small_implies_row t ht hR
      have hC_lt : (colLeavesW (M + t)).card < N / 2 := by omega
      have hr := hrow_small_implies_col t ht hC_lt
      exact ⟨hr.1, hc.1, hr.2, hc.2⟩
    · have hC : (colLeavesW (M + t)).card < N / 2 := by omega
      have hr := hrow_small_implies_col t ht hC
      have hR_lt : (rowLeavesW (M + t)).card < N / 2 := by omega
      have hc := hcol_small_implies_row t ht hR_lt
      exact ⟨hr.1, hc.1, hr.2, hc.2⟩
  have hEin_sum : E_in.card = ∑ t ∈ T_G, ((rowLeavesW (M + t)).card + (colLeavesW (M + t)).card) := by
    have h1 : E_in.card = ∑ t ∈ T_G, (gateInDeps C M t).card := by
      unfold E_in
      exact Finset.card_biUnion (fun t₁ ht1 t₂ ht2 hne => hdisj_inDeps t₁ ht1 t₂ ht2 hne)
    rw [h1]
    exact Finset.sum_congr rfl fun t ht => (hleaves_sum t ht).symm
  have hTG_card_ge : E_in.card ≤ 2 * T_G.card := by
    rw [hEin_sum]
    calc ∑ t ∈ T_G, ((rowLeavesW (M + t)).card + (colLeavesW (M + t)).card)
        ≤ ∑ _ ∈ T_G, 2 := Finset.sum_le_sum fun t ht => by
          have := hboth_le1 t ht
          omega
      _ = 2 * T_G.card := by simp [mul_comm]
  have hTG_le_g : T_G.card ≤ g := by
    have := Finset.card_le_card hTG_sub_Act
    omega
  have hTG_eq_g : T_G.card = g := by omega
  have hTG_eq_range : T_G = Finset.range g := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro j hj; rw [← hAct_eq_range]; exact hTG_sub_Act hj
    · rw [Finset.card_range, hTG_eq_g]
  have hleaves_eq1 : ∀ t < g, (rowLeavesW (M + t)).card = 1 ∧ (colLeavesW (M + t)).card = 1 := by
    intro t ht
    have ht_mem : t ∈ T_G := by rw [hTG_eq_range]; exact Finset.mem_range.2 ht
    have hb := hboth_le1 t ht_mem
    by_contra hnot
    have hlt2 : (rowLeavesW (M + t)).card + (colLeavesW (M + t)).card < 2 := by omega
    have hsum_lt : (∑ s ∈ T_G, ((rowLeavesW (M + s)).card + (colLeavesW (M + s)).card)) < 2 * T_G.card := by
      rw [← Finset.add_sum_erase T_G _ ht_mem]
      have hrest : (∑ s ∈ T_G.erase t, ((rowLeavesW (M + s)).card + (colLeavesW (M + s)).card)) ≤
          2 * (T_G.erase t).card := by
        calc _ ≤ ∑ _ ∈ T_G.erase t, 2 := Finset.sum_le_sum fun s hs => by
              have := hboth_le1 s (Finset.erase_subset _ _ hs); omega
          _ = 2 * (T_G.erase t).card := by simp [mul_comm]
      have hcard_er := Finset.card_erase_add_one ht_mem
      omega
    omega
  have hrc_exists : ∀ t : Fin g, ∃ r_t c_t : Fin N,
      rowLeavesW (M + t.val) = {r_t} ∧ colLeavesW (M + t.val) = {c_t} ∧
      (C.wires (oneEach r_t c₀)).getD (M + t.val) false = true ∧
      (C.wires (oneEach r₀ c_t)).getD (M + t.val) false = true ∧
      (∀ i j : Fin N, (C.wires (oneEach i j)).getD (M + t.val) false = decide (i = r_t ∨ j = c_t)) := by
    intro t
    have ht_mem : t.val ∈ T_G := by rw [hTG_eq_range]; exact Finset.mem_range.2 t.isLt
    have hl := hleaves_eq1 t.val t.isLt
    rcases Finset.card_eq_one.1 hl.1 with ⟨rt, hrt_eq⟩
    rcases Finset.card_eq_one.1 hl.2 with ⟨ct, hct_eq⟩
    have hrt_mem : rt ∈ rowLeavesW (M + t.val) := hrt_eq ▸ Finset.mem_singleton_self rt
    have hct_mem : ct ∈ colLeavesW (M + t.val) := hct_eq ▸ Finset.mem_singleton_self ct
    have hbt := hboth_le1 t.val ht_mem
    have htrue_r := hbt.2.2.1 rt hrt_mem
    have htrue_c := hbt.2.2.2 ct hct_mem
    have hgate2 : ∀ x ∈ (gateAt C t.val).inputs, x < M := fun x hx => by
      have hx_all : x ∈ allIn := by
        simp only [allIn, List.mem_flatMap, Finset.mem_toList]
        exact ⟨t.val, hTG_sub_Act ht_mem, hx⟩
      have hx_need : x ∈ Need := by rwa [← hNeed_eq_toFinset, List.mem_toFinset]
      rcases Finset.mem_union.1 hx_need with hxE | hxG
      · rcases Finset.mem_biUnion.1 hxE with ⟨a, _, hva⟩
        rcases Finset.mem_biUnion.1 hva with ⟨_, _, hvu⟩
        exact (Finset.mem_filter.1 hvu).2
      · exfalso
        rcases Finset.mem_image.1 hxG with ⟨u, hu, _⟩
        have huAct := (Finset.mem_sdiff.1 hu).1
        rw [hAct_eq_range, ← hTG_eq_range] at huAct
        exact (Finset.mem_sdiff.1 hu).2 huAct
    have hlen2 := hgate_len2 t.val t.isLt
    rcases List.length_eq_two.1 hlen2 with ⟨a, b, hab⟩
    have haM : a < M := hgate2 a (by rw [hab]; simp)
    have hbM : b < M := hgate2 b (by rw [hab]; simp)
    have hwl : wireLeaves C M (M + t.val) = {a, b} := by
      rw [wireLeaves_gate_eq C M hrb (by omega), hab]
      ext w
      simp [wireLeaves_lt_eq C M haM, wireLeaves_lt_eq C M hbM]
    have hrt_in : rt.val ∈ ({a, b} : Finset ℕ) := by rw [← hwl]; exact (Finset.mem_filter.1 hrt_mem).2
    have hct_in : N + ct.val ∈ ({a, b} : Finset ℕ) := by rw [← hwl]; exact (Finset.mem_filter.1 hct_mem).2
    have hne_rc : rt.val ≠ N + ct.val := by omega
    have hop_or : (gateAt C t.val).op = GateOp.or := by
      have hgm := hmono (gateAt C t.val) (by simp [gateAt, List.getD_eq_getElem?_getD, show t.val < C.gates.length by omega])
      rcases hgm.1 with hand | hor
      · exfalso
        have hw_ev := wires_getD_gate C (oneEach rt c₀) (by rw [oneEach_length]; exact hrb) t.val (by omega)
        rw [oneEach_length] at hw_ev
        rw [hw_ev, hand, hab] at htrue_r
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq,
          Bool.and_true, Bool.and_eq_true] at htrue_r
        have hct_false : (C.wires (oneEach rt c₀)).getD (N + ct.val) false = false := by
          rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega), oneEach_getD_right rt c₀ ct.isLt]
          have hne_c : ct ≠ c₀ := fun he => by
            have hct_dep := (Finset.mem_filter.1 hct_mem).2
            rw [← gateInDeps_eq_wireLeaves C M hrb t.val (by omega)] at hct_dep
            exact hc₀_not.2 (Finset.mem_biUnion.2 ⟨t.val, ht_mem, he ▸ hct_dep⟩)
          have hne_c_val : ct.val ≠ c₀.val := fun h => hne_c (Fin.ext h)
          simp [hne_c_val]
        rcases Finset.mem_insert.1 hct_in with rfl | hcb
        · exact absurd htrue_r.1 (by rw [hct_false]; decide)
        · have hcb' := Finset.mem_singleton.1 hcb
          rw [← hcb'] at htrue_r
          exact absurd htrue_r.2 (by rw [hct_false]; decide)
      · exact hor
    refine ⟨rt, ct, hrt_eq, hct_eq, htrue_r, htrue_c, fun i j => ?_⟩
    have hw_ev := wires_getD_gate C (oneEach i j) (by rw [oneEach_length]; exact hrb) t.val (by omega)
    rw [oneEach_length] at hw_ev
    rw [hw_ev, hop_or, hab]
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
    rw [wires_getD_lt _ _ (by rw [oneEach_length]; omega), wires_getD_lt _ _ (by rw [oneEach_length]; omega)]
    have hcase : (a = rt.val ∧ b = N + ct.val) ∨ (a = N + ct.val ∧ b = rt.val) := by
      rcases Finset.mem_insert.1 hrt_in with rfl | hrt_b
      · rcases Finset.mem_insert.1 hct_in with h1 | hcb
        · exact absurd h1.symm hne_rc
        · exact Or.inl ⟨rfl, (Finset.mem_singleton.1 hcb).symm⟩
      · have hrt_b' := Finset.mem_singleton.1 hrt_b
        rcases Finset.mem_insert.1 hct_in with h1 | hcb
        · exact Or.inr ⟨h1.symm, hrt_b'.symm⟩
        · exact absurd (hrt_b'.trans (Finset.mem_singleton.1 hcb).symm) hne_rc
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [oneEach_getD_left i j rt.isLt, oneEach_getD_right i j ct.isLt]
      by_cases hi : i = rt <;> by_cases hj : j = ct
      · simp [hi, hj]
      · have hjv : j.val ≠ ct.val := fun h => hj (Fin.ext h)
        simp [hi, hj, hjv.symm]
      · have hiv : i.val ≠ rt.val := fun h => hi (Fin.ext h)
        simp [hi, hj, hiv.symm]
      · have hiv : i.val ≠ rt.val := fun h => hi (Fin.ext h)
        have hjv : j.val ≠ ct.val := fun h => hj (Fin.ext h)
        simp [hi, hj, hiv.symm, hjv.symm]
    · rw [oneEach_getD_right i j ct.isLt, oneEach_getD_left i j rt.isLt]
      by_cases hi : i = rt <;> by_cases hj : j = ct
      · simp [hi, hj]
      · have hjv : j.val ≠ ct.val := fun h => hj (Fin.ext h)
        simp [hi, hj, hjv.symm]
      · have hiv : i.val ≠ rt.val := fun h => hi (Fin.ext h)
        simp [hi, hj, hiv.symm]
      · have hiv : i.val ≠ rt.val := fun h => hi (Fin.ext h)
        have hjv : j.val ≠ ct.val := fun h => hj (Fin.ext h)
        simp [hi, hj, hiv.symm, hjv.symm]
  choose r_fn c_fn hrc_spec using hrc_exists
  have hr_gateIn : ∀ t : Fin g, (r_fn t).val ∈ gateInDeps C M t.val := fun t => by
    rw [gateInDeps_eq_wireLeaves C M hrb t.val (by omega)]
    have hmem : r_fn t ∈ rowLeavesW (M + t.val) := by rw [(hrc_spec t).1]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.1 hmem).2
  have hc_gateIn : ∀ t : Fin g, N + (c_fn t).val ∈ gateInDeps C M t.val := fun t => by
    rw [gateInDeps_eq_wireLeaves C M hrb t.val (by omega)]
    have hmem : c_fn t ∈ colLeavesW (M + t.val) := by rw [(hrc_spec t).2.1]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.1 hmem).2
  have hr_inj : Function.Injective r_fn := by
    intro s t heq
    by_contra hne
    have hs_mem : s.val ∈ T_G := by rw [hTG_eq_range]; exact Finset.mem_range.2 s.isLt
    have ht_mem : t.val ∈ T_G := by rw [hTG_eq_range]; exact Finset.mem_range.2 t.isLt
    have hdis := hdisj_inDeps s.val hs_mem t.val ht_mem (fun h => hne (Fin.ext h))
    exact (Finset.disjoint_left.1 hdis) (hr_gateIn s) (heq ▸ hr_gateIn t)
  have hc_inj : Function.Injective c_fn := by
    intro s t heq
    by_contra hne
    have hs_mem : s.val ∈ T_G := by rw [hTG_eq_range]; exact Finset.mem_range.2 s.isLt
    have ht_mem : t.val ∈ T_G := by rw [hTG_eq_range]; exact Finset.mem_range.2 t.isLt
    have hdis := hdisj_inDeps s.val hs_mem t.val ht_mem (fun h => hne (Fin.ext h))
    exact (Finset.disjoint_left.1 hdis) (hc_gateIn s) (heq ▸ hc_gateIn t)
  let r : Fin g ↪ Fin N := ⟨r_fn, hr_inj⟩
  let c : Fin g ↪ Fin N := ⟨c_fn, hc_inj⟩
  have hr_ne0 : ∀ t, r t ≠ r₀ := fun t heq => by
    have ht_mem : t.val ∈ T_G := by rw [hTG_eq_range]; exact Finset.mem_range.2 t.isLt
    exact hr₀_not.2 (Finset.mem_biUnion.2 ⟨t.val, ht_mem, heq ▸ hr_gateIn t⟩)
  have hc_ne0 : ∀ t, c t ≠ c₀ := fun t heq => by
    have ht_mem : t.val ∈ T_G := by rw [hTG_eq_range]; exact Finset.mem_range.2 t.isLt
    exact hc₀_not.2 (Finset.mem_biUnion.2 ⟨t.val, ht_mem, heq ▸ hc_gateIn t⟩)
  have htap_all_eq : ∀ (i₁ j₁ i₂ j₂ : Fin N),
      (i₁ ∈ insert r₀ (Finset.univ.image r)) → (i₂ ∈ insert r₀ (Finset.univ.image r)) →
      (j₁ ∈ insert c₀ (Finset.univ.image c)) → (j₂ ∈ insert c₀ (Finset.univ.image c)) →
      (∀ t : Fin g, (i₁ = r t ∨ j₁ = c t) ↔ (i₂ = r t ∨ j₂ = c t)) →
      matM d B i₁ j₁ = matM d B i₂ j₂ := by
    intro i₁ j₁ i₂ j₂ hi1 hi2 hj1 hj2 hgates
    rw [← hsat i₁ j₁, ← hsat i₂ j₂]
    congr 1
    ext z
    have hzt := htap z
    let w := tap z
    have hwt : tap z ∈ T := Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩
    have hnot_TR : ∀ i ∈ insert r₀ (Finset.univ.image r), i.val ∉ T_R := by
      intro i hi hwTR
      rcases Finset.mem_insert.1 hi with rfl | himg
      · exact hr₀_not.1 hwTR
      · rcases Finset.mem_image.1 himg with ⟨t, _, rfl⟩
        have ht_mem : t.val ∈ T_G := by rw [hTG_eq_range]; exact Finset.mem_range.2 t.isLt
        have hi_in : (r t).val ∈ E_in := Finset.mem_biUnion.2 ⟨t.val, ht_mem, hr_gateIn t⟩
        exact (Finset.disjoint_left.1 hER_disj_TR) (Finset.mem_filter.2 ⟨hi_in, (r t).isLt⟩) hwTR
    have hnot_TC : ∀ j ∈ insert c₀ (Finset.univ.image c), j.val ∉ T_C := by
      intro j hj hwTC
      rcases Finset.mem_insert.1 hj with rfl | himg
      · exact hc₀_not.1 hwTC
      · rcases Finset.mem_image.1 himg with ⟨t, _, rfl⟩
        have ht_mem : t.val ∈ T_G := by rw [hTG_eq_range]; exact Finset.mem_range.2 t.isLt
        have hj_in : N + (c t).val ∈ E_in := Finset.mem_biUnion.2 ⟨t.val, ht_mem, hc_gateIn t⟩
        exact (Finset.disjoint_left.1 hEC_disj_TC) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (c t).isLt, hj_in⟩) hwTC
    by_cases hwM : w < M
    · rw [wires_getD_lt C _ (by rw [oneEach_length]; omega), wires_getD_lt C _ (by rw [oneEach_length]; omega)]
      by_cases hwN : w < N
      · rw [oneEach_getD_left i₁ j₁ hwN, oneEach_getD_left i₂ j₂ hwN]
        have hwTR : w ∈ T_R := Finset.mem_filter.2 ⟨Finset.mem_range.2 hwN, hwt⟩
        have h1 : w ≠ i₁.val := fun he => hnot_TR i₁ hi1 (he ▸ hwTR)
        have h2 : w ≠ i₂.val := fun he => hnot_TR i₂ hi2 (he ▸ hwTR)
        simp [h1, h2]
      · have hwN' : w - N < N := by omega
        have hw_eq : N + (w - N) = tap z := by omega
        rw [← hw_eq, oneEach_getD_right i₁ j₁ hwN', oneEach_getD_right i₂ j₂ hwN']
        have hwTC : w - N ∈ T_C := Finset.mem_filter.2 ⟨Finset.mem_range.2 hwN', by rw [hw_eq]; exact hwt⟩
        have h1 : w - N ≠ j₁.val := fun he => hnot_TC j₁ hj1 (he ▸ hwTC)
        have h2 : w - N ≠ j₂.val := fun he => hnot_TC j₂ hj2 (he ▸ hwTC)
        simp [h1, h2]
    · have hw_lt : w - M < g := by omega
      have hw_eq : M + (w - M) = w := by omega
      let tg : Fin g := ⟨w - M, hw_lt⟩
      have hwg : tap z = M + (w - M) := by omega
      change tap z = M + tg.val at hwg
      rw [hwg, (hrc_spec tg).2.2.2.2 i₁ j₁, (hrc_spec tg).2.2.2.2 i₂ j₂]
      exact decide_eq_decide.2 (hgates tg)
  refine ⟨r₀, c₀, r, c, hr_ne0, hc_ne0, ?_, ?_⟩
  · intro t
    constructor
    · refine htap_all_eq (r t) (c t) (r t) c₀
        (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩))
        (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩))
        (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩))
        (Finset.mem_insert_self _ _) fun s => ?_
      by_cases hst : s = t
      · subst hst; simp
      · simp [r.injective.eq_iff, c.injective.eq_iff, Ne.symm hst, (hc_ne0 s).symm]
    · refine htap_all_eq (r t) (c t) r₀ (c t)
        (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩))
        (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩))
        (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩)) fun s => ?_
      by_cases hst : s = t
      · subst hst; simp
      · simp [r.injective.eq_iff, c.injective.eq_iff, Ne.symm hst, (hr_ne0 s).symm]
  · intro s t hst
    refine htap_all_eq (r s) (c t) (r t) (c s)
      (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩))
      (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩))
      (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨t, Finset.mem_univ _, rfl⟩))
      (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩)) fun u => ?_
    simp [r.injective.eq_iff, c.injective.eq_iff, or_comm]

theorem exists_linIndep_span_eq {d : ℕ} (S : Finset (Fin d → ZMod 2)) :
    ∃ J : Finset (Fin d → ZMod 2), J ⊆ S ∧
      LinearIndependent (ZMod 2) (fun v : J => v.1) ∧
      Submodule.span (ZMod 2) (J : Set (Fin d → ZMod 2)) =
        Submodule.span (ZMod 2) (S : Set (Fin d → ZMod 2)) := by
  classical
  let P : Finset (Finset (Fin d → ZMod 2)) :=
    S.powerset.filter (fun J : Finset (Fin d → ZMod 2) => LinearIndependent (ZMod 2) (fun v : J => v.1))
  have hP_ne : P.Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset S), ?_⟩⟩
    rw [Fintype.linearIndependent_iff]
    intro c _ v
    exact False.elim (Finset.notMem_empty v.1 v.2)
  rcases Finset.exists_max_image P (fun J : Finset (Fin d → ZMod 2) => J.card) hP_ne with
    ⟨J, hJP, hJmax⟩
  have hJS : J ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hJP).1
  have hJli : LinearIndependent (ZMod 2) (fun v : J => v.1) := (Finset.mem_filter.1 hJP).2
  refine ⟨J, hJS, hJli, le_antisymm (Submodule.span_mono hJS) ?_⟩
  rw [Submodule.span_le]
  intro w hwS
  by_contra hw_not
  let J' := insert w J
  have hwJ : w ∉ J := fun h => hw_not (Submodule.subset_span h)
  have hJ'S : J' ⊆ S := Finset.insert_subset_iff.2 ⟨hwS, hJS⟩
  have hJ'li : LinearIndependent (ZMod 2) (fun v : J' => v.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    have hcw : c ⟨w, Finset.mem_insert_self _ _⟩ = 0 := by
      by_contra hne
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      have hcw1 : c ⟨w, Finset.mem_insert_self _ _⟩ = 1 := (hz2 _).resolve_left hne
      have hw_comb : w ∈ Submodule.span (ZMod 2) (J : Set (Fin d → ZMod 2)) := by
        have hsum' : w + ∑ v : J, c ⟨v.1, Finset.mem_insert_of_mem v.2⟩ • v.1 = 0 := by
          have huniv : (Finset.univ : Finset J') =
              insert ⟨w, Finset.mem_insert_self _ _⟩ (J.attach.map ⟨fun v => ⟨v.1, Finset.mem_insert_of_mem v.2⟩,
                fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩) := by
            ext ⟨x, hx⟩
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Finset.mem_attach, true_and,
              Subtype.mk.injEq, true_iff]
            rcases Finset.mem_insert.1 hx with rfl | hxJ
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨x, hxJ⟩, rfl⟩
          have hnot : (⟨w, Finset.mem_insert_self _ _⟩ : J') ∉ J.attach.map
              ⟨fun v => ⟨v.1, Finset.mem_insert_of_mem v.2⟩,
                fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩ := by
            intro h
            rcases Finset.mem_map.1 h with ⟨⟨v, hv⟩, _, hveq⟩
            have hvw : v = w := congrArg Subtype.val hveq
            exact hwJ (hvw ▸ hv)
          rw [huniv, Finset.sum_insert hnot, hcw1, one_smul, Finset.sum_map] at hsum
          exact hsum
        have heq_w : w = ∑ v : J, c ⟨v.1, Finset.mem_insert_of_mem v.2⟩ • v.1 := by
          ext t
          have ht := congrFun hsum' t
          simp only [Pi.add_apply, Pi.zero_apply] at ht
          have hadd : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
          exact hadd _ _ ht
        rw [heq_w]
        exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (Submodule.subset_span v.2)
      exact hw_not hw_comb
    have hsumJ : ∑ v : J, c ⟨v.1, Finset.mem_insert_of_mem v.2⟩ • v.1 = 0 := by
      have huniv : (Finset.univ : Finset J') =
          insert ⟨w, Finset.mem_insert_self _ _⟩ (J.attach.map ⟨fun v => ⟨v.1, Finset.mem_insert_of_mem v.2⟩,
            fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩) := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Finset.mem_attach, true_and,
          Subtype.mk.injEq, true_iff]
        rcases Finset.mem_insert.1 hx with rfl | hxJ
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨x, hxJ⟩, rfl⟩
      have hnot : (⟨w, Finset.mem_insert_self _ _⟩ : J') ∉ J.attach.map
          ⟨fun v => ⟨v.1, Finset.mem_insert_of_mem v.2⟩,
            fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩ := by
        intro h
        rcases Finset.mem_map.1 h with ⟨⟨v, hv⟩, _, hveq⟩
        have hvw : v = w := congrArg Subtype.val hveq
        exact hwJ (hvw ▸ hv)
      rw [huniv, Finset.sum_insert hnot, hcw, zero_smul, zero_add, Finset.sum_map] at hsum
      exact hsum
    have hrest := (Fintype.linearIndependent_iff.1 hJli) (fun v => c ⟨v.1, Finset.mem_insert_of_mem v.2⟩) hsumJ
    intro ⟨v, hv⟩
    rcases Finset.mem_insert.1 hv with rfl | hvJ
    · exact hcw
    · exact hrest ⟨v, hvJ⟩
  have hJ'P : J' ∈ P := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hJ'S, hJ'li⟩
  have hcard_le := hJmax J' hJ'P
  have hcard_eq : J'.card = J.card + 1 := Finset.card_insert_of_notMem hwJ
  omega

def matToLM {d : ℕ} (M : Fin d → Fin d → ZMod 2) : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) where
  toFun u i := ∑ j : Fin d, u j * M j i
  map_add' u v := by ext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by ext i; simp [Finset.mul_sum, mul_assoc]

def lmToMat {d : ℕ} (L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) : Fin d → Fin d → ZMod 2 :=
  fun i j => L (Pi.single i 1) j

theorem matToLM_lmToMat {d : ℕ} (L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) :
    matToLM (lmToMat L) = L := by
  apply LinearMap.ext
  intro u
  ext j
  have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : ZMod 2) := by
    ext t
    rw [Finset.sum_apply, Finset.sum_eq_single t]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
    · intro h; exact absurd (Finset.mem_univ t) h
  conv_rhs => rw [hu]
  rw [map_sum]
  simp only [matToLM, LinearMap.coe_mk, AddHom.coe_mk, lmToMat, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, map_smul]

def transposeMat {d : ℕ} (M : Fin d → Fin d → ZMod 2) : Fin d → Fin d → ZMod 2 :=
  fun i j => M j i

theorem lin_inner_eq {d : ℕ} (M : Fin d → Fin d → ZMod 2) (u v : Fin d → ZMod 2) :
    (∑ i : Fin d, u i * (matToLM M v) i) = ∑ j : Fin d, (matToLM (transposeMat M) u) j * v j := by
  simp only [matToLM, LinearMap.coe_mk, AddHom.coe_mk, transposeMat, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem exists_perp_of_card_lt {d : ℕ} (J : Finset (Fin d → ZMod 2)) (hJ : J.card < d) :
    ∃ v₀ : Fin d → ZMod 2, v₀ ≠ 0 ∧ ∀ w ∈ J, (∑ t : Fin d, w t * v₀ t) = 0 := by
  let φ : (Fin d → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) :=
    { toFun := fun w v => ∑ t : Fin d, v.1 t * w t
      map_add' := fun u w => by
        ext v
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring }
  have hnot_inj : ¬ Function.Injective φ := by
    intro hinj
    have hfin := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card (ZMod 2), Fintype.card_coe] at hfin
    omega
  have hker : LinearMap.ker φ ≠ ⊥ := fun hbot => hnot_inj (LinearMap.ker_eq_bot.1 hbot)
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker with ⟨v₀, hv₀_ker, hv₀_ne⟩
  exact ⟨v₀, hv₀_ne, fun w hw => by simpa [φ] using congrFun (LinearMap.mem_ker.1 hv₀_ker) ⟨w, hw⟩⟩

private lemma badUpper_exp_bound (d N W : ℕ) (t : ℝ) (hd : 12 ≤ d) (hW1 : 1 ≤ W)
    (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 6)
    (htw : 2 * t * (W : ℝ) = 3 * (((d + 1 : ℕ) : ℝ)) ^ 2)
    (htN : t ^ 2 * (N : ℝ) ≤ (((d + 1 : ℕ) : ℝ)) ^ 2 / 4) :
    4 * t * ((W - 1 : ℕ) : ℝ) - 4 * t ^ 2 * ((N - 1 : ℕ) : ℝ) ≥ (((d + 1 : ℕ) : ℝ)) ^ 2 * 11 / 4 := by
  have hWm1 : ((W - 1 : ℕ) : ℝ) = (W : ℝ) - 1 := by
    rw [Nat.cast_sub hW1]
    simp
  have hNm1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
  have hNm1_mul : 4 * t ^ 2 * ((N - 1 : ℕ) : ℝ) ≤ 4 * t ^ 2 * (N : ℝ) :=
    mul_le_mul_of_nonneg_left hNm1 (by positivity)
  have hsq : (1 : ℝ) ≤ (((d + 1 : ℕ) : ℝ)) ^ 2 := by
    have hd12r : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    push_cast
    nlinarith
  rw [hWm1]
  have h4tW : 4 * t * ((W : ℝ) - 1) = 2 * (2 * t * (W : ℝ)) - 4 * t := by ring
  rw [h4tW]
  linarith

private lemma hyper_card_eq (d : ℕ) (a₀ v₀ : Fin (2 ^ d)) (hv₀ : v₀ ≠ 0) :
    (Finset.univ.filter (fun u : Fin (2 ^ d) => dot d (xorFin u a₀) v₀ = false)).card = 2 ^ d / 2 := by
  rcases exists_unit_dot_true hv₀ with ⟨e, hve⟩
  let D := Finset.univ.filter (fun u : Fin (2 ^ d) => dot d (xorFin u a₀) v₀ = false)
  let D' := Finset.univ.filter (fun u : Fin (2 ^ d) => dot d (xorFin u a₀) v₀ = true)
  have hflip : ∀ u : Fin (2 ^ d), dot d (xorFin (xorFin u e) a₀) v₀ = xor (dot d (xorFin u a₀) v₀) true := by
    intro u
    have hxor : xorFin (xorFin u e) a₀ = xorFin (xorFin u a₀) e := by
      rw [xorFin_assoc, xorFin_symm e a₀, ← xorFin_assoc]
    rw [hxor, dot_xor_left, dot_symm d e v₀, hve]
  have hbij : D.card = D'.card := by
    refine Finset.card_bij (fun u _ => xorFin u e) ?_ ?_ ?_
    · intro u hu
      have := (Finset.mem_filter.1 hu).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hflip u, this]; decide⟩
    · intro u₁ _ u₂ _ heq
      have := congrArg (fun z => xorFin z e) heq
      simpa [xorFin_cancel_right] using this
    · intro u hu
      refine ⟨xorFin u e, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, xorFin_cancel_right u e⟩
      have := (Finset.mem_filter.1 hu).2
      rw [hflip u, this]; decide
  have hsum : D.card + D'.card = 2 ^ d := by
    have hunion : D ∪ D' = Finset.univ := by
      ext u; simp only [D, D', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases dot d (xorFin u a₀) v₀ <;> simp
    have hdisj : Disjoint D D' := Finset.disjoint_left.2 fun u h1 h2 => by
      have ht1 := (Finset.mem_filter.1 h1).2
      have ht2 := (Finset.mem_filter.1 h2).2
      rw [ht1] at ht2; exact absurd ht2 (by decide)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  change D.card = 2 ^ d / 2
  omega

open Classical in
private noncomputable def BadUpperSet (d : ℕ) :
    Finset ((Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool)) :=
  let N := 2 ^ d
  let W := (3 * d + 3) * 2 ^ ((d + 1) / 2)
  (Finset.univ : Finset (Bool × Bool)).biUnion fun p =>
    Finset.univ.filter (fun B : (Fin N → Bool) × (Fin N → Bool) =>
      4 * (goodU B).card + 4 * (W - 1) ≤ (Finset.univ.erase (0 : Fin N)).card ∧
      B.1 0 = p.1 ∧ B.2 0 = p.2)

open Classical in
private noncomputable def BadFullSet (d : ℕ) :
    Finset ((Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool)) :=
  let N := 2 ^ d
  let W := (3 * d + 3) * 2 ^ ((d + 1) / 2)
  let ParamsFull := Fin N × Fin N × (Fin d → Fin d → ZMod 2) × Bool × Bool
  (Finset.univ : Finset ParamsFull).biUnion fun ⟨r₀, c₀, M_mat, b₁, b₂⟩ =>
    if Function.Bijective (matToLM M_mat) then
      Finset.univ.filter fun B : (Fin N → Bool) × (Fin N → Bool) =>
        N + 4 * W ≤ 4 * (Finset.univ.filter fun u : Fin N =>
          let x := xorFin u r₀
          let y := ofVec d (matToLM M_mat (toVec d x))
          B.1 u = xor b₁ (xor (dot d x c₀) (dot d x y)) ∧
          B.2 (xorFin c₀ y) = xor b₂ (xor (dot d r₀ y) (dot d x y))).card
    else ∅

open Classical in
private noncomputable def BadHalfXSet (d : ℕ) :
    Finset ((Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool)) :=
  let N := 2 ^ d
  let W := (3 * d + 3) * 2 ^ ((d + 1) / 2)
  let ParamsHalf := Fin N × Fin N × Fin N × (Fin d → Fin d → ZMod 2) × Bool
  (Finset.univ : Finset ParamsHalf).biUnion fun ⟨r₀, c₀, v₀, M_mat, b₁⟩ =>
    if v₀ ≠ 0 then
      let S_X := Finset.univ.filter (fun u : Fin N => dot d (xorFin u r₀) v₀ = false)
      Finset.univ.filter fun B : (Fin N → Bool) × (Fin N → Bool) =>
        S_X.card + 2 * W ≤ 2 * (S_X.filter fun u : Fin N =>
          let x := xorFin u r₀
          let y := ofVec d (matToLM M_mat (toVec d x))
          B.1 u = xor b₁ (xor (dot d x c₀) (dot d x y))).card
    else ∅

open Classical in
private noncomputable def BadHalfYSet (d : ℕ) :
    Finset ((Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool)) :=
  let N := 2 ^ d
  let W := (3 * d + 3) * 2 ^ ((d + 1) / 2)
  let ParamsHalf := Fin N × Fin N × Fin N × (Fin d → Fin d → ZMod 2) × Bool
  (Finset.univ : Finset ParamsHalf).biUnion fun ⟨c₀, r₀, v₀, M_mat, b₂⟩ =>
    if v₀ ≠ 0 then
      let S_Y := Finset.univ.filter (fun v : Fin N => dot d (xorFin v c₀) v₀ = false)
      Finset.univ.filter fun B : (Fin N → Bool) × (Fin N → Bool) =>
        S_Y.card + 2 * W ≤ 2 * (S_Y.filter fun v : Fin N =>
          let y := xorFin v c₀
          let x := ofVec d (matToLM M_mat (toVec d y))
          B.2 v = xor b₂ (xor (dot d r₀ y) (dot d x y))).card
    else ∅

private lemma bad_cover_d_ge_12 (d : ℕ) (hd : 12 ≤ d)
    (B : (Fin (2 ^ d) → Bool) × (Fin (2 ^ d) → Bool))
    (hnot : ¬ let N := 2 ^ d; let W := (3 * d + 3) * 2 ^ ((d + 1) / 2);
      ∀ g k : ℕ, 0 < k → g + k + 2 = 2 * N →
        let fits := ∃ (C : Circuit) (tap : Fin k → ℕ) (L : (Fin k → Bool) → Bool),
          C.size ≤ g ∧ Monotone2 C ∧ ReadsBack (N + N) C ∧
          (∀ i, tap i < N + N + C.size) ∧
          ∀ i j, L (fun z => (C.wires (oneEach i j)).getD (tap z) false) = matM d B i j
        (g + W + 1 ≤ N / 4 → fits) ∧ (fits → g ≤ N / 4 + W)) :
    B ∈ BadUpperSet d ∨ B ∈ BadFullSet d ∨ B ∈ BadHalfXSet d ∨ B ∈ BadHalfYSet d := by
  classical
  let N := 2 ^ d
  let W := (3 * d + 3) * 2 ^ ((d + 1) / 2)
  have hd8 : 8 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hhyper_card := hyper_card_eq d
  dsimp only at hnot
  push Not at hnot
  rcases hnot with ⟨g, k, hk, hgk, hbad⟩
  by_cases h1 : g + W + 1 ≤ N / 4 ∧ ¬ ∃ (C : Circuit) (tap : Fin k → ℕ) (L : (Fin k → Bool) → Bool),
      C.size ≤ g ∧ Monotone2 C ∧ ReadsBack (N + N) C ∧ (∀ i, tap i < N + N + C.size) ∧
        ∀ i j, L (fun z => (C.wires (oneEach i j)).getD (tap z) false) = matM d B i j
  · rcases h1 with ⟨hg_ub, hno_fits⟩
    have hU_lt : (goodU B).card < g := by
      by_contra hge
      push Not at hge
      exact hno_fits (upper_bound_construction hd1 B hk hgk hge)
    have hN_div4 : 4 * (N / 4) = N := by
      have h4 : 4 ∣ 2 ^ d := by
        rw [show d = (d - 2) + 2 by omega, pow_add]
        exact dvd_mul_left 4 _
      exact Nat.mul_div_cancel' h4
    have hW_pos : 1 ≤ W := by
      have : 1 ≤ 3 * d + 3 := by omega
      exact Nat.mul_pos this (Nat.pow_pos (by decide))
    have hbound_U : 4 * (goodU B).card + 4 * (W - 1) ≤ (Finset.univ.erase (0 : Fin N)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    refine Or.inl ?_
    dsimp only [BadUpperSet]
    exact Finset.mem_biUnion.2 ⟨(B.1 0, B.2 0), Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbound_U, rfl, rfl⟩⟩
  · have h2 := hbad (fun hg_ub => by by_contra hno_fits; exact h1 ⟨hg_ub, hno_fits⟩)
    rcases h2 with ⟨hfits, hg_lb⟩
    rcases hfits with ⟨C, tap, L, hsize, hmono, hrb, htap, hsat⟩
    rcases circuit_forest_structure d hd8 B hk hgk C tap L hsize hmono hrb htap hsat with
      ⟨r₀, c₀, r, c, hr0, hc0, hdiag, hsym⟩
    let m := N / 4 + W + 1
    have hm_le_g : m ≤ g := by omega
    have h4N : 4 * (N / 4) = N := by
      have h4 : 4 ∣ 2 ^ d := by
        rw [show d = (d - 2) + 2 by omega, pow_add]
        exact dvd_mul_left 4 _
      exact Nat.mul_div_cancel' h4
    have hm_pos : 0 < m := by omega
    let rm : Fin m ↪ Fin N := ⟨fun i => r ⟨i.val, by omega⟩, fun a b h => Fin.ext (by
      have := r.injective h; simpa using congrArg Fin.val this)⟩
    let cm : Fin m ↪ Fin N := ⟨fun i => c ⟨i.val, by omega⟩, fun a b h => Fin.ext (by
      have := c.injective h; simpa using congrArg Fin.val this)⟩
    let x : Fin m ↪ Fin N := ⟨fun i => xorFin (rm i) r₀, fun a b h => rm.injective (by
      have := congrArg (fun z => xorFin z r₀) h
      simpa [xorFin_cancel_right] using this)⟩
    let y : Fin m ↪ Fin N := ⟨fun i => xorFin (cm i) c₀, fun a b h => cm.injective (by
      have := congrArg (fun z => xorFin z c₀) h
      simpa [xorFin_cancel_right] using this)⟩
    have hB1_eq : ∀ i : Fin m, B.1 (rm i) = xor (B.1 r₀) (xor (dot d (x i) c₀) (dot d (x i) (y i))) := by
      intro i
      let i' : Fin g := ⟨i.val, by omega⟩
      have hd1 := (hdiag i').2
      have h1 : rm i = xorFin (x i) r₀ := (xorFin_cancel_right (rm i) r₀).symm
      have h2 : cm i = xorFin (y i) c₀ := (xorFin_cancel_right (cm i) c₀).symm
      unfold matM at hd1
      change xor (dot d (rm i) (cm i)) (xor (B.1 (rm i)) (B.2 (cm i))) =
          xor (dot d r₀ (cm i)) (xor (B.1 r₀) (B.2 (cm i))) at hd1
      have heq_dot : xor (dot d (rm i) (cm i)) (dot d r₀ (cm i)) = dot d (x i) (cm i) := by
        rw [h1, dot_xor_left]
        cases dot d (x i) (cm i) <;> cases dot d r₀ (cm i) <;> decide
      have hcm : dot d (x i) (cm i) = xor (dot d (x i) (y i)) (dot d (x i) c₀) := by
        rw [h2, dot_xor_right]
      have hxor_cancel : B.1 (rm i) = xor (B.1 r₀) (xor (dot d (rm i) (cm i)) (dot d r₀ (cm i))) := by
        revert hd1
        generalize dot d (rm i) (cm i) = a1
        generalize dot d r₀ (cm i) = a2
        generalize B.1 (rm i) = u1
        generalize B.1 r₀ = u2
        generalize B.2 (cm i) = v1
        revert a1 a2 u1 u2 v1
        decide
      rw [hxor_cancel, heq_dot, hcm]
      cases B.1 r₀ <;> cases dot d (x i) (y i) <;> cases dot d (x i) c₀ <;> decide
    have hB2_eq : ∀ i : Fin m, B.2 (cm i) = xor (B.2 c₀) (xor (dot d r₀ (y i)) (dot d (x i) (y i))) := by
      intro i
      let i' : Fin g := ⟨i.val, by omega⟩
      have hd1 := (hdiag i').1
      have h1 : rm i = xorFin (x i) r₀ := (xorFin_cancel_right (rm i) r₀).symm
      have h2 : cm i = xorFin (y i) c₀ := (xorFin_cancel_right (cm i) c₀).symm
      unfold matM at hd1
      change xor (dot d (rm i) (cm i)) (xor (B.1 (rm i)) (B.2 (cm i))) =
          xor (dot d (rm i) c₀) (xor (B.1 (rm i)) (B.2 c₀)) at hd1
      have heq_dot : xor (dot d (rm i) (cm i)) (dot d (rm i) c₀) = dot d (rm i) (y i) := by
        rw [h2, dot_xor_right]
        cases dot d (rm i) (y i) <;> cases dot d (rm i) c₀ <;> decide
      have hrm : dot d (rm i) (y i) = xor (dot d (x i) (y i)) (dot d r₀ (y i)) := by
        rw [h1, dot_xor_left]
      have hxor_cancel : B.2 (cm i) = xor (B.2 c₀) (xor (dot d (rm i) (cm i)) (dot d (rm i) c₀)) := by
        revert hd1
        generalize dot d (rm i) (cm i) = a1
        generalize dot d (rm i) c₀ = a2
        generalize B.2 (cm i) = u1
        generalize B.2 c₀ = u2
        generalize B.1 (rm i) = v1
        revert a1 a2 u1 u2 v1
        decide
      rw [hxor_cancel, heq_dot, hrm]
      cases B.2 c₀ <;> cases dot d (x i) (y i) <;> cases dot d r₀ (y i) <;> decide
    have hdot_sym : ∀ s t : Fin m, dot d (x s) (y t) = dot d (x t) (y s) := by
      intro s t
      by_cases hst : s = t
      · subst hst; rfl
      · let s' : Fin g := ⟨s.val, by omega⟩
        let t' : Fin g := ⟨t.val, by omega⟩
        have hst' : s' ≠ t' := fun h => hst (Fin.ext (by simpa [s', t'] using congrArg Fin.val h))
        have hs := hsym s' t' hst'
        unfold matM at hs
        change xor (dot d (rm s) (cm t)) (xor (B.1 (rm s)) (B.2 (cm t))) =
            xor (dot d (rm t) (cm s)) (xor (B.1 (rm t)) (B.2 (cm s))) at hs
        rw [hB1_eq s, hB2_eq t, hB1_eq t, hB2_eq s] at hs
        have h1s : rm s = xorFin (x s) r₀ := (xorFin_cancel_right (rm s) r₀).symm
        have h2t : cm t = xorFin (y t) c₀ := (xorFin_cancel_right (cm t) c₀).symm
        have h1t : rm t = xorFin (x t) r₀ := (xorFin_cancel_right (rm t) r₀).symm
        have h2s : cm s = xorFin (y s) c₀ := (xorFin_cancel_right (cm s) c₀).symm
        have hds : dot d (rm s) (cm t) =
            xor (dot d (x s) (y t)) (xor (dot d (x s) c₀) (xor (dot d r₀ (y t)) (dot d r₀ c₀))) := by
          rw [h1s, h2t, dot_xor_left, dot_xor_right, dot_xor_right]
          cases dot d (x s) (y t) <;> cases dot d (x s) c₀ <;> cases dot d r₀ (y t) <;> cases dot d r₀ c₀ <;> decide
        have hdt : dot d (rm t) (cm s) =
            xor (dot d (x t) (y s)) (xor (dot d (x t) c₀) (xor (dot d r₀ (y s)) (dot d r₀ c₀))) := by
          rw [h1t, h2s, dot_xor_left, dot_xor_right, dot_xor_right]
          cases dot d (x t) (y s) <;> cases dot d (x t) c₀ <;> cases dot d r₀ (y s) <;> cases dot d r₀ c₀ <;> decide
        rw [hds, hdt] at hs
        have hsimp8 : ∀ a b1 b2 b3 u1 u2 d1 d2 : Bool,
            (a ^^ (b1 ^^ (b2 ^^ b3)) ^^ (u1 ^^ (b1 ^^ d1) ^^ (u2 ^^ (b2 ^^ d2)))) =
              (a ^^ (b3 ^^ (u1 ^^ (u2 ^^ (d1 ^^ d2))))) := by decide
        have hsimp8' : ∀ a c1 c2 b3 u1 u2 d1 d2 : Bool,
            (a ^^ (c1 ^^ (c2 ^^ b3)) ^^ (u1 ^^ (c1 ^^ d2) ^^ (u2 ^^ (c2 ^^ d1)))) =
              (a ^^ (b3 ^^ (u1 ^^ (u2 ^^ (d1 ^^ d2))))) := by decide
        have hcancel : ∀ a1 a2 z : Bool, (a1 ^^ z) = (a2 ^^ z) → a1 = a2 := by decide
        rw [hsimp8, hsimp8'] at hs
        exact hcancel _ _ _ hs
    let SX : Finset (Fin d → ZMod 2) := Finset.univ.image (fun i : Fin m => toVec d (x i))
    let SY : Finset (Fin d → ZMod 2) := Finset.univ.image (fun i : Fin m => toVec d (y i))
    rcases exists_linIndep_span_eq SX with ⟨JX, hJXS, hJXli, hJX_span⟩
    rcases exists_linIndep_span_eq SY with ⟨JY, hJYS, hJYli, hJY_span⟩
    let bX := Module.Basis.span hJXli
    let bY := Module.Basis.span hJYli
    let VX : Submodule (ZMod 2) (Fin d → ZMod 2) := Submodule.span (ZMod 2) (Set.range (fun v : JX => v.1))
    let VY : Submodule (ZMod 2) (Fin d → ZMod 2) := Submodule.span (ZMod 2) (Set.range (fun v : JY => v.1))
    have hVX_eq : VX = Submodule.span (ZMod 2) (JX : Set (Fin d → ZMod 2)) :=
      congrArg (Submodule.span (ZMod 2)) (by ext w; simp)
    have hVY_eq : VY = Submodule.span (ZMod 2) (JY : Set (Fin d → ZMod 2)) :=
      congrArg (Submodule.span (ZMod 2)) (by ext w; simp)
    have hSX_card : SX.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h => x.injective (toVec_inj d h)), Finset.card_univ, Fintype.card_fin]
    have hSY_card : SY.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h => y.injective (toVec_inj d h)), Finset.card_univ, Fintype.card_fin]
    have hVX_card : Fintype.card ↥VX = 2 ^ JX.card := by
      rw [Fintype.card_congr bX.equivFun.toEquiv, Fintype.card_fun, Fintype.card_coe, ZMod.card]
    have hVY_card : Fintype.card ↥VY = 2 ^ JY.card := by
      rw [Fintype.card_congr bY.equivFun.toEquiv, Fintype.card_fun, Fintype.card_coe, ZMod.card]
    have hSX_le : SX.card ≤ 2 ^ JX.card := by
      rw [← hVX_card]
      refine Finset.card_le_card_of_injOn (fun v => if h : v ∈ VX then (⟨v, h⟩ : VX) else 0) ?_ ?_
      · intro v _; exact Finset.mem_univ _
      · intro a ha b hb h
        have haV : a ∈ VX := by rw [hVX_eq, hJX_span]; exact Submodule.subset_span ha
        have hbV : b ∈ VX := by rw [hVX_eq, hJX_span]; exact Submodule.subset_span hb
        simp only [haV, hbV, ↓reduceDIte] at h
        exact congrArg Subtype.val h
    have hSY_le : SY.card ≤ 2 ^ JY.card := by
      rw [← hVY_card]
      refine Finset.card_le_card_of_injOn (fun v => if h : v ∈ VY then (⟨v, h⟩ : VY) else 0) ?_ ?_
      · intro v _; exact Finset.mem_univ _
      · intro a ha b hb h
        have haV : a ∈ VY := by rw [hVY_eq, hJY_span]; exact Submodule.subset_span ha
        have hbV : b ∈ VY := by rw [hVY_eq, hJY_span]; exact Submodule.subset_span hb
        simp only [haV, hbV, ↓reduceDIte] at h
        exact congrArg Subtype.val h
    have hm_gt : 2 ^ (d - 2) < m := by
      have h4 : 4 * 2 ^ (d - 2) = N := by
        change 2 ^ 2 * 2 ^ (d - 2) = 2 ^ d
        rw [← pow_add]
        congr 1; omega
      omega
    have hJX_ge : d - 1 ≤ JX.card := by
      by_contra hlt
      have h1 : 2 ^ JX.card ≤ 2 ^ (d - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hJY_ge : d - 1 ≤ JY.card := by
      by_contra hlt
      have h1 : 2 ^ JY.card ≤ 2 ^ (d - 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hJX_le : JX.card ≤ d := by
      have hfin : Module.finrank (ZMod 2) ↥VX = JX.card := by
        rw [Module.finrank_eq_card_basis bX, Fintype.card_coe]
      have hle := Submodule.finrank_le VX
      rw [hfin, Module.finrank_fin_fun] at hle
      exact hle
    have hJY_le : JY.card ≤ d := by
      have hfin : Module.finrank (ZMod 2) ↥VY = JY.card := by
        rw [Module.finrank_eq_card_basis bY, Fintype.card_coe]
      have hle := Submodule.finrank_le VY
      rw [hfin, Module.finrank_fin_fun] at hle
      exact hle
    have hJX_pre : ∀ v : JX, ∃ i : Fin m, toVec d (x i) = v.1 := fun v => by
      rcases Finset.mem_image.1 (hJXS v.2) with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    choose idxX hidxX using hJX_pre
    have hJY_pre : ∀ v : JY, ∃ i : Fin m, toVec d (y i) = v.1 := fun v => by
      rcases Finset.mem_image.1 (hJYS v.2) with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    choose idxY hidxY using hJY_pre
    rcases VX.exists_isCompl with ⟨WX, hWX⟩
    rcases VY.exists_isCompl with ⟨WY, hWY⟩
    let fX_sub : VX →ₗ[ZMod 2] (Fin d → ZMod 2) := bX.constr (ZMod 2) (fun v => toVec d (y (idxX v)))
    let fX : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) := fX_sub.comp (VX.projectionOnto WX hWX)
    let fY_sub : VY →ₗ[ZMod 2] (Fin d → ZMod 2) := bY.constr (ZMod 2) (fun v => toVec d (x (idxY v)))
    let fY : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) := fY_sub.comp (VY.projectionOnto WY hWY)
    have h_dot_eq_inner : ∀ a b : Fin N, dot d a b = decide ((∑ t : Fin d, toVec d a t * toVec d b t) = 1) :=
      fun a b => dot_eq_inner d a b
    have hfX_inner : ∀ i : Fin m,
        (∑ t : Fin d, toVec d (x i) t * toVec d (y i) t) =
          ∑ t : Fin d, toVec d (x i) t * (fX (toVec d (x i))) t := by
      intro i
      have hiVX : toVec d (x i) ∈ VX := by
        rw [hVX_eq, hJX_span]
        exact Submodule.subset_span (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      let xi : VX := ⟨toVec d (x i), hiVX⟩
      have hproj : (VX.projectionOnto WX hWX) (toVec d (x i)) = xi := Submodule.projectionOnto_apply_left hWX xi
      have hfX_eq : fX (toVec d (x i)) = fX_sub xi := by
        simp only [fX, LinearMap.comp_apply, hproj]
      rw [hfX_eq]
      have hrep := (bX.sum_repr xi).symm
      have hlhs : (∑ t : Fin d, toVec d (x i) t * toVec d (y i) t) =
          ∑ v : JX, (bX.repr xi) v * ∑ t : Fin d, v.1 t * toVec d (y i) t := by
        have h1 : toVec d (x i) = ∑ v : JX, (bX.repr xi) v • v.1 := by
          have := congrArg Subtype.val hrep
          simpa [bX, Module.Basis.span_apply] using this
        conv_lhs => rw [h1]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => by ring
      have hsym_v : ∀ v : JX, (∑ t : Fin d, v.1 t * toVec d (y i) t) =
          ∑ t : Fin d, toVec d (x i) t * (toVec d (y (idxX v))) t := by
        intro v
        have h1 := hdot_sym i (idxX v)
        rw [dot_eq_inner, dot_eq_inner] at h1
        have hiff := decide_eq_decide.1 h1
        rw [hidxX v] at hiff
        have hz : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by decide
        exact (hz _ _ hiff).symm
      have hrhs : (∑ t : Fin d, toVec d (x i) t * (fX_sub xi) t) =
          ∑ v : JX, (bX.repr xi) v * ∑ t : Fin d, toVec d (x i) t * (toVec d (y (idxX v))) t := by
        conv_lhs =>
          rw [show fX_sub xi = ∑ v : JX, (bX.repr xi) v • toVec d (y (idxX v)) by
            conv_lhs => rw [hrep]
            simp only [map_sum, map_smul, fX_sub, Module.Basis.constr_basis]]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => by ring
      rw [hlhs, hrhs]
      refine Finset.sum_congr rfl fun v _ => congrArg _ (hsym_v v)
    have hfY_inner : ∀ i : Fin m,
        (∑ t : Fin d, toVec d (x i) t * toVec d (y i) t) =
          ∑ t : Fin d, (fY (toVec d (y i))) t * toVec d (y i) t := by
      intro i
      have hiVY : toVec d (y i) ∈ VY := by
        rw [hVY_eq, hJY_span]
        exact Submodule.subset_span (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      let yi : VY := ⟨toVec d (y i), hiVY⟩
      have hproj : (VY.projectionOnto WY hWY) (toVec d (y i)) = yi := Submodule.projectionOnto_apply_left hWY yi
      have hfY_eq : fY (toVec d (y i)) = fY_sub yi := by
        simp only [fY, LinearMap.comp_apply, hproj]
      rw [hfY_eq]
      have hrep := (bY.sum_repr yi).symm
      have hlhs : (∑ t : Fin d, toVec d (x i) t * toVec d (y i) t) =
          ∑ v : JY, (bY.repr yi) v * ∑ t : Fin d, toVec d (x i) t * v.1 t := by
        have h1 : toVec d (y i) = ∑ v : JY, (bY.repr yi) v • v.1 := by
          have := congrArg Subtype.val hrep
          simpa [bY, Module.Basis.span_apply] using this
        conv_lhs => rw [h1]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => by ring
      have hsym_v : ∀ v : JY, (∑ t : Fin d, toVec d (x i) t * v.1 t) =
          ∑ t : Fin d, (toVec d (x (idxY v))) t * toVec d (y i) t := by
        intro v
        have h1 := hdot_sym i (idxY v)
        rw [dot_eq_inner, dot_eq_inner] at h1
        have hiff := decide_eq_decide.1 h1
        rw [hidxY v] at hiff
        have hz : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by decide
        exact hz _ _ hiff
      have hrhs : (∑ t : Fin d, (fY_sub yi) t * toVec d (y i) t) =
          ∑ v : JY, (bY.repr yi) v * ∑ t : Fin d, (toVec d (x (idxY v))) t * toVec d (y i) t := by
        conv_lhs =>
          rw [show fY_sub yi = ∑ v : JY, (bY.repr yi) v • toVec d (x (idxY v)) by
            conv_lhs => rw [hrep]
            simp only [map_sum, map_smul, fY_sub, Module.Basis.constr_basis]]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => by ring
      rw [hlhs, hrhs]
      refine Finset.sum_congr rfl fun v _ => congrArg _ (hsym_v v)
    by_cases hJXd : JX.card = d
    · by_cases hJYd : JY.card = d
      · have hVX_top : VX = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [Module.finrank_eq_card_basis bX, Fintype.card_coe, hJXd, Module.finrank_fin_fun]
        have hVY_top : VY = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [Module.finrank_eq_card_basis bY, Fintype.card_coe, hJYd, Module.finrank_fin_fun]
        let M_mat := transposeMat (lmToMat fX)
        have hM_y : ∀ i : Fin m, matToLM M_mat (toVec d (x i)) = toVec d (y i) := by
          intro i
          have heq_dot : ∀ w : Fin d → ZMod 2, (∑ t : Fin d, w t * toVec d (y i) t) =
              ∑ t : Fin d, w t * (matToLM M_mat (toVec d (x i))) t := by
            intro w
            have hwVX : w ∈ VX := by rw [hVX_top]; trivial
            let wv : VX := ⟨w, hwVX⟩
            have hproj : (VX.projectionOnto WX hWX) w = wv := Submodule.projectionOnto_apply_left hWX wv
            have hfXw : fX w = fX_sub wv := by simp only [fX, LinearMap.comp_apply, hproj]
            have hrepw := (bX.sum_repr wv).symm
            have hw_sum : w = ∑ v : JX, (bX.repr wv) v • v.1 := by
              have := congrArg Subtype.val hrepw
              simpa [bX, Module.Basis.span_apply] using this
            have hl1 : (∑ t : Fin d, w t * toVec d (y i) t) =
                ∑ v : JX, (bX.repr wv) v * ∑ t : Fin d, v.1 t * toVec d (y i) t := by
              conv_lhs => rw [hw_sum]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by ring
            have hsym_w : ∀ v : JX, (∑ t : Fin d, v.1 t * toVec d (y i) t) =
                ∑ t : Fin d, toVec d (x i) t * (toVec d (y (idxX v))) t := by
              intro v
              have h1 := hdot_sym i (idxX v)
              rw [dot_eq_inner, dot_eq_inner] at h1
              have hiff := decide_eq_decide.1 h1
              rw [hidxX v] at hiff
              have hz : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by decide
              exact (hz _ _ hiff).symm
            have hr1 : (∑ t : Fin d, toVec d (x i) t * (fX w) t) =
                ∑ v : JX, (bX.repr wv) v * ∑ t : Fin d, toVec d (x i) t * (toVec d (y (idxX v))) t := by
              rw [hfXw]
              conv_lhs =>
                rw [show fX_sub wv = ∑ v : JX, (bX.repr wv) v • toVec d (y (idxX v)) by
                  conv_lhs => rw [hrepw]
                  simp only [map_sum, map_smul, fX_sub, Module.Basis.constr_basis]]
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun t _ => by ring
            have heq_fXw : (∑ t : Fin d, w t * toVec d (y i) t) = ∑ t : Fin d, toVec d (x i) t * (fX w) t := by
              rw [hl1, hr1]
              refine Finset.sum_congr rfl fun v _ => congrArg _ (hsym_w v)
            have hfw : matToLM (lmToMat fX) w = fX w :=
              congrFun (congrArg DFunLike.coe (matToLM_lmToMat fX)) w
            rw [heq_fXw, ← hfw]
            have hlin := lin_inner_eq (lmToMat fX) (toVec d (x i)) w
            calc ∑ t : Fin d, toVec d (x i) t * (matToLM (lmToMat fX) w) t
                = ∑ j : Fin d, (matToLM (transposeMat (lmToMat fX)) (toVec d (x i))) j * w j := hlin
              _ = ∑ t : Fin d, w t * (matToLM M_mat (toVec d (x i))) t := by
                  refine Finset.sum_congr rfl fun t _ => by simp [M_mat, mul_comm]
          ext t
          have ht := heq_dot (Pi.single t 1)
          simpa [Pi.single_apply] using ht.symm
        have hM_bij : Function.Bijective (matToLM M_mat) := by
          have hsurj : Function.Surjective (matToLM M_mat) := by
            have hrange_top : LinearMap.range (matToLM M_mat) = ⊤ := by
              rw [← top_le_iff, ← hVY_top, hVY_eq, Submodule.span_le]
              intro w hw
              exact ⟨toVec d (x (idxY ⟨w, hw⟩)), by rw [hM_y, hidxY]⟩
            intro w
            have hw : w ∈ LinearMap.range (matToLM M_mat) := by rw [hrange_top]; trivial
            exact hw
          exact (Fintype.bijective_iff_surjective_and_card (matToLM M_mat)).2 ⟨hsurj, rfl⟩
        refine Or.inr (Or.inl ?_)
        dsimp only [BadFullSet]
        refine Finset.mem_biUnion.2 ⟨(r₀, c₀, M_mat, B.1 r₀, B.2 c₀), Finset.mem_univ _, ?_⟩
        dsimp only
        simp only [hM_bij, ↓reduceIte, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        let img := Finset.univ.image (fun i : Fin m => rm i)
        have himg_card : img.card = m := by
          rw [Finset.card_image_of_injective _ rm.injective, Finset.card_univ, Fintype.card_fin]
        refine le_trans (by rw [himg_card]; have hm_eq : m = N / 4 + W + 1 := rfl; omega :
            N + 4 * W ≤ 4 * img.card) (Nat.mul_le_mul_left 4 (Finset.card_le_card fun u hu => ?_))
        rcases Finset.mem_image.1 hu with ⟨i, _, rfl⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have hxv : xorFin (rm i) r₀ = x i := rfl
        have hyv : ofVec d (matToLM M_mat (toVec d (x i))) = y i := by
          rw [hM_y i, ofVec_toVec]
        have hcm : xorFin c₀ (y i) = cm i := by
          rw [xorFin_symm]
          exact xorFin_cancel_right (cm i) c₀
        rw [hxv, hyv, hcm]
        exact ⟨hB1_eq i, hB2_eq i⟩
      · have hJY_eq : JY.card = d - 1 := by omega
        rcases exists_perp_of_card_lt JY (by omega) with ⟨v₀_vec, hv₀_ne, hv₀_orth⟩
        let v₀ := ofVec d v₀_vec
        have hv₀_fin_ne : v₀ ≠ 0 := fun h => hv₀_ne (by
          have := congrArg (toVec d) h
          rw [toVec_ofVec] at this
          ext t; simp [this, toVec])
        have hSY_null : ∀ i : Fin m, dot d (y i) v₀ = false := by
          intro i
          have hiVY : toVec d (y i) ∈ Submodule.span (ZMod 2) (JY : Set (Fin d → ZMod 2)) := by
            rw [hJY_span]
            exact Submodule.subset_span (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
          have h0 : (∑ t : Fin d, toVec d (y i) t * v₀_vec t) = 0 :=
            Submodule.span_induction (p := fun w _ => (∑ t : Fin d, w t * v₀_vec t) = 0)
              (fun w hw => hv₀_orth w hw) (by simp)
              (fun a b _ _ ha hb => by simp [add_mul, Finset.sum_add_distrib, ha, hb])
              (fun c a _ ha => by simp [smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha]) hiVY
          rw [dot_eq_inner, toVec_ofVec, h0]
          decide
        refine Or.inr (Or.inr (Or.inr ?_))
        dsimp only [BadHalfYSet]
        refine Finset.mem_biUnion.2 ⟨(c₀, r₀, v₀, lmToMat fY, B.2 c₀), Finset.mem_univ _, ?_⟩
        dsimp only
        simp only [hv₀_fin_ne, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        let S_Y := Finset.univ.filter (fun v : Fin N => dot d (xorFin v c₀) v₀ = false)
        have hSY_c := hhyper_card c₀ v₀ hv₀_fin_ne
        let img := Finset.univ.image (fun i : Fin m => cm i)
        have himg_card : img.card = m := by
          rw [Finset.card_image_of_injective _ cm.injective, Finset.card_univ, Fintype.card_fin]
        change S_Y.card + 2 * W ≤ 2 * _
        refine le_trans (by rw [hSY_c, himg_card]; have hm_eq : m = N / 4 + W + 1 := rfl; omega :
            S_Y.card + 2 * W ≤ 2 * img.card) (Nat.mul_le_mul_left 2 (Finset.card_le_card fun v hv => ?_))
        rcases Finset.mem_image.1 hv with ⟨i, _, rfl⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hSY_null i⟩, ?_⟩
        have hyv : xorFin (cm i) c₀ = y i := rfl
        have hdot_y : dot d (ofVec d (matToLM (lmToMat fY) (toVec d (y i)))) (y i) = dot d (x i) (y i) := by
          rw [matToLM_lmToMat, dot_eq_inner, dot_eq_inner, toVec_ofVec, hfY_inner i]
        rw [hyv, hdot_y]
        exact hB2_eq i
    · have hJX_eq : JX.card = d - 1 := by omega
      rcases exists_perp_of_card_lt JX (by omega) with ⟨v₀_vec, hv₀_ne, hv₀_orth⟩
      let v₀ := ofVec d v₀_vec
      have hv₀_fin_ne : v₀ ≠ 0 := fun h => hv₀_ne (by
        have := congrArg (toVec d) h
        rw [toVec_ofVec] at this
        ext t; simp [this, toVec])
      have hSX_null : ∀ i : Fin m, dot d (x i) v₀ = false := by
        intro i
        have hiVX : toVec d (x i) ∈ Submodule.span (ZMod 2) (JX : Set (Fin d → ZMod 2)) := by
          rw [hJX_span]
          exact Submodule.subset_span (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
        have h0 : (∑ t : Fin d, toVec d (x i) t * v₀_vec t) = 0 :=
          Submodule.span_induction (p := fun w _ => (∑ t : Fin d, w t * v₀_vec t) = 0)
            (fun w hw => hv₀_orth w hw) (by simp)
            (fun a b _ _ ha hb => by simp [add_mul, Finset.sum_add_distrib, ha, hb])
            (fun c a _ ha => by simp [smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha]) hiVX
        rw [dot_eq_inner, toVec_ofVec, h0]
        decide
      refine Or.inr (Or.inr (Or.inl ?_))
      dsimp only [BadHalfXSet]
      refine Finset.mem_biUnion.2 ⟨(r₀, c₀, v₀, lmToMat fX, B.1 r₀), Finset.mem_univ _, ?_⟩
      dsimp only
      simp only [hv₀_fin_ne, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      let S_X := Finset.univ.filter (fun u : Fin N => dot d (xorFin u r₀) v₀ = false)
      have hSX_c := hhyper_card r₀ v₀ hv₀_fin_ne
      let img := Finset.univ.image (fun i : Fin m => rm i)
      have himg_card : img.card = m := by
        rw [Finset.card_image_of_injective _ rm.injective, Finset.card_univ, Fintype.card_fin]
      change S_X.card + 2 * W ≤ 2 * _
      refine le_trans (by rw [hSX_c, himg_card]; have hm_eq : m = N / 4 + W + 1 := rfl; omega :
          S_X.card + 2 * W ≤ 2 * img.card) (Nat.mul_le_mul_left 2 (Finset.card_le_card fun u hu => ?_))
      rcases Finset.mem_image.1 hu with ⟨i, _, rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hSX_null i⟩, ?_⟩
      have hxv : xorFin (rm i) r₀ = x i := rfl
      have hdot_x : dot d (x i) (ofVec d (matToLM (lmToMat fX) (toVec d (x i)))) = dot d (x i) (y i) := by
        rw [matToLM_lmToMat, dot_eq_inner, dot_eq_inner, toVec_ofVec, hfX_inner i]
      rw [hxv, hdot_x]
      exact hB1_eq i

theorem bad_count_d_ge_12 (d : ℕ) (hd : 12 ≤ d) :
    let N := 2 ^ d
    let W := (3 * d + 3) * 2 ^ ((d + 1) / 2)
    let good := fun (B : (Fin N → Bool) × (Fin N → Bool)) =>
      ∀ g k : ℕ, 0 < k → g + k + 2 = 2 * N →
        let fits := ∃ (C : Circuit) (tap : Fin k → ℕ) (L : (Fin k → Bool) → Bool),
          C.size ≤ g ∧ Monotone2 C ∧ ReadsBack (N + N) C ∧
          (∀ i, tap i < N + N + C.size) ∧
          ∀ i j, L (fun z => (C.wires (oneEach i j)).getD (tap z) false) = matM d B i j
        (g + W + 1 ≤ N / 4 → fits) ∧ (fits → g ≤ N / 4 + W)
    ∀ (s_all : Finset ((Fin N → Bool) × (Fin N → Bool)))
      (dec : DecidablePred (fun B : (Fin N → Bool) × (Fin N → Bool) => ¬ good B)),
    2 ^ (d * d) * (@Finset.filter _ (fun B => ¬ good B) dec s_all).card ≤
      2 ^ (2 * N) := by
  intro N W good s_all dec
  classical
  have hd8 : 8 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hN4096 : 4096 ≤ N := by
    change 2 ^ 12 ≤ 2 ^ d
    exact Nat.pow_le_pow_right (by decide) hd
  let s := 2 ^ ((d + 1) / 2)
  have hs_sq_ge : N ≤ s ^ 2 := by
    change 2 ^ d ≤ (2 ^ ((d + 1) / 2)) ^ 2
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs_pos : 0 < s := Nat.pow_pos (by decide)
  let t : ℝ := ((d + 1 : ℕ) : ℝ) / (2 * (s : ℝ))
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 6 := by
    have hds : 3 * (d + 1) ≤ s := by
      have hs_ge : 2 ^ ((d + 1) / 2) ≥ 3 * (d + 1) := by
        clear hs_sq_ge hs_pos t ht0
        have hstep : ∀ m : ℕ, 6 ≤ m → 2 ^ m ≥ 6 * m + 3 := by
          intro m hm
          induction m with
          | zero => omega
          | succ k ih =>
            by_cases hk : 6 ≤ k
            · have := ih hk
              rw [pow_succ]; omega
            · have : k = 5 := by omega
              subst this; decide
        have := hstep ((d + 1) / 2) (by omega)
        omega
      exact hs_ge
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hds_r : (3 : ℝ) * ((d + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hds
    linarith
  have htw : (2 : ℝ) * t * (W : ℝ) = 3 * (((d + 1 : ℕ) : ℝ)) ^ 2 := by
    have hs_ne : (s : ℝ) ≠ 0 := by positivity
    have hW_r : (W : ℝ) = 3 * ((d + 1 : ℕ) : ℝ) * (s : ℝ) := by
      simp only [W, s]
      push_cast
      ring
    simp only [t, hW_r]
    field_simp [hs_ne]
  have htN : t ^ 2 * (N : ℝ) ≤ (((d + 1 : ℕ) : ℝ)) ^ 2 / 4 := by
    have hs_ne : (s : ℝ) ≠ 0 := by positivity
    have hNs : (N : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hs_sq_ge
    calc t ^ 2 * (N : ℝ) ≤ t ^ 2 * (s : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hNs (sq_nonneg t)
      _ = (((d + 1 : ℕ) : ℝ)) ^ 2 / 4 := by simp only [t]; field_simp [hs_ne]; ring
  let BadUpper := BadUpperSet d
  have hBadUpper_card : (BadUpper.card : ℝ) * Real.exp (4 * t * ((W - 1 : ℕ) : ℝ)) ≤
      4 * (2 ^ (2 * N) : ℝ) * Real.exp (4 * t ^ 2 * ((N - 1 : ℕ) : ℝ)) := by
    have hsub : ∀ p : Bool × Bool,
        ((Finset.univ.filter (fun B : (Fin N → Bool) × (Fin N → Bool) =>
          4 * (goodU B).card + 4 * (W - 1) ≤ (Finset.univ.erase (0 : Fin N)).card ∧
          B.1 0 = p.1 ∧ B.2 0 = p.2)).card : ℝ) * Real.exp (4 * t * ((W - 1 : ℕ) : ℝ)) ≤
          (2 ^ (2 * N) : ℝ) * Real.exp (4 * t ^ 2 * ((N - 1 : ℕ) : ℝ)) := by
      intro p
      let S := Finset.univ.erase (0 : Fin N)
      have hScard : S.card = N - 1 := by simp [S, Finset.card_erase_of_mem]
      rw [← hScard]
      refine chernoff_quarter_lower S (Equiv.refl _) (fun u => xor p.1 (dot d u u))
        (fun u => xor p.2 (dot d u u)) (W - 1) t ht0 ht1 _ fun B hB => ?_
      have hBf := (Finset.mem_filter.1 hB).2
      have hcard_le : (S.filter (fun u => B.1 u = xor p.1 (dot d u u) ∧
          B.2 ((Equiv.refl (Fin N)) u) = xor p.2 (dot d u u))).card ≤ (goodU B).card := by
        refine Finset.card_le_card fun u hu => ?_
        have huf := Finset.mem_filter.1 hu
        exact Finset.mem_filter.2 ⟨huf.1, hBf.2.1 ▸ huf.2.1, hBf.2.2 ▸ huf.2.2⟩
      have hBf1 : 4 * (goodU B).card + 4 * (W - 1) ≤ S.card := hBf.1
      omega
    let termU : Bool × Bool → Finset ((Fin N → Bool) × (Fin N → Bool)) := fun p =>
      Finset.univ.filter (fun B : (Fin N → Bool) × (Fin N → Bool) =>
        4 * (goodU B).card + 4 * (W - 1) ≤ (Finset.univ.erase (0 : Fin N)).card ∧
        B.1 0 = p.1 ∧ B.2 0 = p.2)
    have hsum : BadUpper.card ≤ ∑ p : Bool × Bool, (termU p).card := by
      dsimp only [BadUpper, BadUpperSet]
      exact Finset.card_biUnion_le (s := (Finset.univ : Finset (Bool × Bool))) (t := termU)
    have hsum_r : (BadUpper.card : ℝ) ≤ ∑ p : Bool × Bool, ((termU p).card : ℝ) := by exact_mod_cast hsum
    calc (BadUpper.card : ℝ) * Real.exp (4 * t * ((W - 1 : ℕ) : ℝ))
        ≤ (∑ p : Bool × Bool, ((termU p).card : ℝ)) * Real.exp (4 * t * ((W - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_r (Real.exp_pos _).le
      _ = ∑ p : Bool × Bool, ((termU p).card : ℝ) * Real.exp (4 * t * ((W - 1 : ℕ) : ℝ)) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _ : Bool × Bool, (2 ^ (2 * N) : ℝ) * Real.exp (4 * t ^ 2 * ((N - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun p _ => hsub p
      _ = 4 * (2 ^ (2 * N) : ℝ) * Real.exp (4 * t ^ 2 * ((N - 1 : ℕ) : ℝ)) := by
          simp; ring
  let ParamsFull := Fin N × Fin N × (Fin d → Fin d → ZMod 2) × Bool × Bool
  let BadFull := BadFullSet d
  have hParamsFull_card : (Fintype.card ParamsFull : ℝ) = (2 ^ (d * d + 2 * d + 2) : ℝ) := by
    have hcard : Fintype.card ParamsFull = N * (N * (2 ^ (d * d) * (2 * 2))) := by
      simp [ParamsFull, Fintype.card_prod, Fintype.card_pi, pow_mul]
    rw [hcard]
    have heq : N * (N * (2 ^ (d * d) * (2 * 2))) = 2 ^ (d * d + 2 * d + 2) := by
      calc N * (N * (2 ^ (d * d) * (2 * 2)))
          = 2 ^ d * 2 ^ d * 2 ^ (d * d) * 2 ^ 2 := by simp only [N]; ring
        _ = 2 ^ (d + d + d * d + 2) := by rw [← pow_add, ← pow_add, ← pow_add]
        _ = 2 ^ (d * d + 2 * d + 2) := by congr 1; omega
    rw [heq]; norm_cast
  have hBadFull_card : (BadFull.card : ℝ) * Real.exp (4 * t * (W : ℝ)) ≤
      (2 ^ (d * d + 2 * d + 2) : ℝ) * (2 ^ (2 * N) : ℝ) * Real.exp (6 * t ^ 2 * (N : ℝ)) := by
    have heach : ∀ p : ParamsFull,
        ((if Function.Bijective (matToLM p.2.2.1) then
          Finset.univ.filter fun B : (Fin N → Bool) × (Fin N → Bool) =>
            N + 4 * W ≤ 4 * (Finset.univ.filter fun u : Fin N =>
              let x := xorFin u p.1
              let y := ofVec d (matToLM p.2.2.1 (toVec d x))
              B.1 u = xor p.2.2.2.1 (xor (dot d x p.2.1) (dot d x y)) ∧
              B.2 (xorFin p.2.1 y) = xor p.2.2.2.2 (xor (dot d p.1 y) (dot d x y))).card
          else ∅).card : ℝ) *
          Real.exp (4 * t * (W : ℝ)) ≤ (2 ^ (2 * N) : ℝ) * Real.exp (6 * t ^ 2 * (N : ℝ)) := by
      rintro ⟨r₀, c₀, M_mat, b₁, b₂⟩
      by_cases hbij : Function.Bijective (matToLM M_mat)
      · simp only [hbij, ↓reduceIte]
        let L_lm := matToLM M_mat
        let σ : Fin N ≃ Fin N :=
          ⟨fun u => xorFin c₀ (ofVec d (L_lm (toVec d (xorFin u r₀)))),
           fun v => xorFin (ofVec d ((Equiv.ofBijective L_lm hbij).symm (toVec d (xorFin c₀ v)))) r₀,
           fun u => by
             dsimp only
             have : xorFin c₀ (xorFin c₀ (ofVec d (L_lm (toVec d (xorFin u r₀))))) =
                 ofVec d (L_lm (toVec d (xorFin u r₀))) := by
               rw [← xorFin_assoc, xorFin_self, xorFin_zero_left]
             rw [this, toVec_ofVec]
             change xorFin (ofVec d ((Equiv.ofBijective L_lm hbij).symm
               ((Equiv.ofBijective L_lm hbij) (toVec d (xorFin u r₀))))) r₀ = u
             rw [Equiv.symm_apply_apply, ofVec_toVec, xorFin_cancel_right],
           fun v => by
             dsimp only
             have : xorFin (xorFin (ofVec d ((Equiv.ofBijective L_lm hbij).symm (toVec d (xorFin c₀ v)))) r₀) r₀ =
                 ofVec d ((Equiv.ofBijective L_lm hbij).symm (toVec d (xorFin c₀ v))) :=
               xorFin_cancel_right _ _
             rw [this, toVec_ofVec]
             change xorFin c₀ (ofVec d ((Equiv.ofBijective L_lm hbij)
               ((Equiv.ofBijective L_lm hbij).symm (toVec d (xorFin c₀ v))))) = v
             rw [Equiv.apply_symm_apply, ofVec_toVec, ← xorFin_assoc, xorFin_self, xorFin_zero_left]⟩
        simpa [Finset.card_univ, Fintype.card_fin] using chernoff_quarter_upper Finset.univ σ
          (fun u => xor b₁ (xor (dot d (xorFin u r₀) c₀) (dot d (xorFin u r₀) (ofVec d (L_lm (toVec d (xorFin u r₀)))))))
          (fun u => xor b₂ (xor (dot d r₀ (ofVec d (L_lm (toVec d (xorFin u r₀)))))
            (dot d (xorFin u r₀) (ofVec d (L_lm (toVec d (xorFin u r₀))))))) W t ht0 ht1 _
          (fun B hB => by simpa [Finset.card_univ, Fintype.card_fin, σ, L_lm] using (Finset.mem_filter.1 hB).2)
      · simp only [hbij, ↓reduceIte]; simp; positivity
    let termF : ParamsFull → Finset ((Fin N → Bool) × (Fin N → Bool)) := fun p =>
      if Function.Bijective (matToLM p.2.2.1) then
        Finset.univ.filter fun B : (Fin N → Bool) × (Fin N → Bool) =>
          N + 4 * W ≤ 4 * (Finset.univ.filter fun u : Fin N =>
            let x := xorFin u p.1
            let y := ofVec d (matToLM p.2.2.1 (toVec d x))
            B.1 u = xor p.2.2.2.1 (xor (dot d x p.2.1) (dot d x y)) ∧
            B.2 (xorFin p.2.1 y) = xor p.2.2.2.2 (xor (dot d p.1 y) (dot d x y))).card
      else ∅
    have hsum : BadFull.card ≤ ∑ p : ParamsFull, (termF p).card := by
      dsimp only [BadFull, BadFullSet]
      exact Finset.card_biUnion_le (s := (Finset.univ : Finset ParamsFull)) (t := termF)
    have hsum_r : (BadFull.card : ℝ) ≤ ∑ p : ParamsFull, ((termF p).card : ℝ) := by exact_mod_cast hsum
    calc (BadFull.card : ℝ) * Real.exp (4 * t * (W : ℝ))
        ≤ (∑ p : ParamsFull, ((termF p).card : ℝ)) * Real.exp (4 * t * (W : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_r (Real.exp_pos _).le
      _ = ∑ p : ParamsFull, ((termF p).card : ℝ) * Real.exp (4 * t * (W : ℝ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ _ : ParamsFull, (2 ^ (2 * N) : ℝ) * Real.exp (6 * t ^ 2 * (N : ℝ)) :=
          Finset.sum_le_sum fun p _ => heach p
      _ = (Fintype.card ParamsFull : ℝ) * ((2 ^ (2 * N) : ℝ) * Real.exp (6 * t ^ 2 * (N : ℝ))) := by simp
      _ = (2 ^ (d * d + 2 * d + 2) : ℝ) * (2 ^ (2 * N) : ℝ) * Real.exp (6 * t ^ 2 * (N : ℝ)) := by
          rw [hParamsFull_card]; ring
  have hhyper_card := hyper_card_eq d
  let ParamsHalf := Fin N × Fin N × Fin N × (Fin d → Fin d → ZMod 2) × Bool
  have hParamsHalf_card : (Fintype.card ParamsHalf : ℝ) = (2 ^ (d * d + 3 * d + 1) : ℝ) := by
    have hcard : Fintype.card ParamsHalf = N * (N * (N * (2 ^ (d * d) * 2))) := by
      simp [ParamsHalf, Fintype.card_prod, Fintype.card_pi, pow_mul, mul_comm]
    rw [hcard]
    have heq : N * (N * (N * (2 ^ (d * d) * 2))) = 2 ^ (d * d + 3 * d + 1) := by
      calc N * (N * (N * (2 ^ (d * d) * 2)))
          = 2 ^ d * 2 ^ d * 2 ^ d * 2 ^ (d * d) * 2 ^ 1 := by simp only [N]; ring
        _ = 2 ^ (d + d + d + d * d + 1) := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        _ = 2 ^ (d * d + 3 * d + 1) := by congr 1; omega
    rw [heq]; norm_cast
  let BadHalfX := BadHalfXSet d
  let BadHalfY := BadHalfYSet d
  have hBadHalfX_card : (BadHalfX.card : ℝ) * Real.exp (2 * t * (W : ℝ)) ≤
      (2 ^ (d * d + 3 * d + 1) : ℝ) * (2 ^ (2 * N) : ℝ) * Real.exp (2 * t ^ 2 * ((N / 2 : ℕ) : ℝ)) := by
    have heach : ∀ p : ParamsHalf,
        ((if p.2.2.1 ≠ 0 then
          let S_X := Finset.univ.filter (fun u : Fin N => dot d (xorFin u p.1) p.2.2.1 = false)
          Finset.univ.filter fun B : (Fin N → Bool) × (Fin N → Bool) =>
            S_X.card + 2 * W ≤ 2 * (S_X.filter fun u : Fin N =>
              let x := xorFin u p.1
              let y := ofVec d (matToLM p.2.2.2.1 (toVec d x))
              B.1 u = xor p.2.2.2.2 (xor (dot d x p.2.1) (dot d x y))).card
          else ∅).card : ℝ) * Real.exp (2 * t * (W : ℝ)) ≤
            (2 ^ (2 * N) : ℝ) * Real.exp (2 * t ^ 2 * ((N / 2 : ℕ) : ℝ)) := by
      rintro ⟨r₀, c₀, v₀, M_mat, b₁⟩
      by_cases hv₀ : v₀ ≠ 0
      · simp only [hv₀, ne_eq, not_false_eq_true, ↓reduceIte]
        have hsc := hhyper_card r₀ v₀ hv₀
        let S_X := Finset.univ.filter (fun u : Fin N => dot d (xorFin u r₀) v₀ = false)
        have hch := chernoff_half_upper S_X
          (fun u => xor b₁ (xor (dot d (xorFin u r₀) c₀) (dot d (xorFin u r₀) (ofVec d (matToLM M_mat (toVec d (xorFin u r₀)))))))
          W t ht0 ht1 true
          (Finset.univ.filter fun B : (Fin N → Bool) × (Fin N → Bool) =>
            S_X.card + 2 * W ≤ 2 * (S_X.filter fun u : Fin N =>
              B.1 u = xor b₁ (xor (dot d (xorFin u r₀) c₀) (dot d (xorFin u r₀) (ofVec d (matToLM M_mat (toVec d (xorFin u r₀))))))).card)
          (fun B hB => by
            have hBf := (Finset.mem_filter.1 hB).2
            simpa using hBf)
        have hsc' : S_X.card = N / 2 := hsc
        conv_rhs at hch => rw [hsc']
        exact hch
      · simp only [hv₀, ↓reduceIte]; simp; positivity
    let termHX : ParamsHalf → Finset ((Fin N → Bool) × (Fin N → Bool)) := fun p =>
      if p.2.2.1 ≠ 0 then
        let S_X := Finset.univ.filter (fun u : Fin N => dot d (xorFin u p.1) p.2.2.1 = false)
        Finset.univ.filter fun B : (Fin N → Bool) × (Fin N → Bool) =>
          S_X.card + 2 * W ≤ 2 * (S_X.filter fun u : Fin N =>
            let x := xorFin u p.1
            let y := ofVec d (matToLM p.2.2.2.1 (toVec d x))
            B.1 u = xor p.2.2.2.2 (xor (dot d x p.2.1) (dot d x y))).card
      else ∅
    have hsum : BadHalfX.card ≤ ∑ p : ParamsHalf, (termHX p).card := by
      dsimp only [BadHalfX, BadHalfXSet]
      exact Finset.card_biUnion_le (s := (Finset.univ : Finset ParamsHalf)) (t := termHX)
    have hsum_r : (BadHalfX.card : ℝ) ≤ ∑ p : ParamsHalf, ((termHX p).card : ℝ) := by exact_mod_cast hsum
    calc (BadHalfX.card : ℝ) * Real.exp (2 * t * (W : ℝ))
        ≤ (∑ p : ParamsHalf, ((termHX p).card : ℝ)) * Real.exp (2 * t * (W : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_r (Real.exp_pos _).le
      _ = ∑ p : ParamsHalf, ((termHX p).card : ℝ) * Real.exp (2 * t * (W : ℝ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ _ : ParamsHalf, (2 ^ (2 * N) : ℝ) * Real.exp (2 * t ^ 2 * ((N / 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun p _ => heach p
      _ = (Fintype.card ParamsHalf : ℝ) * ((2 ^ (2 * N) : ℝ) * Real.exp (2 * t ^ 2 * ((N / 2 : ℕ) : ℝ))) := by simp
      _ = (2 ^ (d * d + 3 * d + 1) : ℝ) * (2 ^ (2 * N) : ℝ) * Real.exp (2 * t ^ 2 * ((N / 2 : ℕ) : ℝ)) := by
          rw [hParamsHalf_card]; ring
  have hBadHalfY_card : (BadHalfY.card : ℝ) * Real.exp (2 * t * (W : ℝ)) ≤
      (2 ^ (d * d + 3 * d + 1) : ℝ) * (2 ^ (2 * N) : ℝ) * Real.exp (2 * t ^ 2 * ((N / 2 : ℕ) : ℝ)) := by
    have heach : ∀ p : ParamsHalf,
        ((if p.2.2.1 ≠ 0 then
          let S_Y := Finset.univ.filter (fun v : Fin N => dot d (xorFin v p.1) p.2.2.1 = false)
          Finset.univ.filter fun B : (Fin N → Bool) × (Fin N → Bool) =>
            S_Y.card + 2 * W ≤ 2 * (S_Y.filter fun v : Fin N =>
              let y := xorFin v p.1
              let x := ofVec d (matToLM p.2.2.2.1 (toVec d y))
              B.2 v = xor p.2.2.2.2 (xor (dot d p.2.1 y) (dot d x y))).card
          else ∅).card : ℝ) * Real.exp (2 * t * (W : ℝ)) ≤
            (2 ^ (2 * N) : ℝ) * Real.exp (2 * t ^ 2 * ((N / 2 : ℕ) : ℝ)) := by
      rintro ⟨c₀, r₀, v₀, M_mat, b₂⟩
      by_cases hv₀ : v₀ ≠ 0
      · simp only [hv₀, ne_eq, not_false_eq_true, ↓reduceIte]
        have hsc := hhyper_card c₀ v₀ hv₀
        let S_Y := Finset.univ.filter (fun v : Fin N => dot d (xorFin v c₀) v₀ = false)
        have hch := chernoff_half_upper S_Y
          (fun v => xor b₂ (xor (dot d r₀ (xorFin v c₀)) (dot d (ofVec d (matToLM M_mat (toVec d (xorFin v c₀)))) (xorFin v c₀))))
          W t ht0 ht1 false
          (Finset.univ.filter fun B : (Fin N → Bool) × (Fin N → Bool) =>
            S_Y.card + 2 * W ≤ 2 * (S_Y.filter fun v : Fin N =>
              B.2 v = xor b₂ (xor (dot d r₀ (xorFin v c₀)) (dot d (ofVec d (matToLM M_mat (toVec d (xorFin v c₀)))) (xorFin v c₀)))).card)
          (fun B hB => by
            have hBf := (Finset.mem_filter.1 hB).2
            simpa using hBf)
        have hsc' : S_Y.card = N / 2 := hsc
        conv_rhs at hch => rw [hsc']
        exact hch
      · simp only [hv₀, ↓reduceIte]; simp; positivity
    let termHY : ParamsHalf → Finset ((Fin N → Bool) × (Fin N → Bool)) := fun p =>
      if p.2.2.1 ≠ 0 then
        let S_Y := Finset.univ.filter (fun v : Fin N => dot d (xorFin v p.1) p.2.2.1 = false)
        Finset.univ.filter fun B : (Fin N → Bool) × (Fin N → Bool) =>
          S_Y.card + 2 * W ≤ 2 * (S_Y.filter fun v : Fin N =>
            let y := xorFin v p.1
            let x := ofVec d (matToLM p.2.2.2.1 (toVec d y))
            B.2 v = xor p.2.2.2.2 (xor (dot d p.2.1 y) (dot d x y))).card
      else ∅
    have hsum : BadHalfY.card ≤ ∑ p : ParamsHalf, (termHY p).card := by
      dsimp only [BadHalfY, BadHalfYSet]
      exact Finset.card_biUnion_le (s := (Finset.univ : Finset ParamsHalf)) (t := termHY)
    have hsum_r : (BadHalfY.card : ℝ) ≤ ∑ p : ParamsHalf, ((termHY p).card : ℝ) := by exact_mod_cast hsum
    calc (BadHalfY.card : ℝ) * Real.exp (2 * t * (W : ℝ))
        ≤ (∑ p : ParamsHalf, ((termHY p).card : ℝ)) * Real.exp (2 * t * (W : ℝ)) :=
          mul_le_mul_of_nonneg_right hsum_r (Real.exp_pos _).le
      _ = ∑ p : ParamsHalf, ((termHY p).card : ℝ) * Real.exp (2 * t * (W : ℝ)) := Finset.sum_mul _ _ _
      _ ≤ ∑ _ : ParamsHalf, (2 ^ (2 * N) : ℝ) * Real.exp (2 * t ^ 2 * ((N / 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun p _ => heach p
      _ = (Fintype.card ParamsHalf : ℝ) * ((2 ^ (2 * N) : ℝ) * Real.exp (2 * t ^ 2 * ((N / 2 : ℕ) : ℝ))) := by simp
      _ = (2 ^ (d * d + 3 * d + 1) : ℝ) * (2 ^ (2 * N) : ℝ) * Real.exp (2 * t ^ 2 * ((N / 2 : ℕ) : ℝ)) := by
          rw [hParamsHalf_card]; ring
  have hcover : ∀ B : (Fin N → Bool) × (Fin N → Bool), ¬ good B →
      B ∈ BadUpper ∪ BadFull ∪ BadHalfX ∪ BadHalfY := fun B hB => by
    rcases bad_cover_d_ge_12 d hd B hB with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _ h
  let Kexp := 2 * d * d + 3 * d + 5
  have hK_bound : 4 * (Kexp : ℝ) ≤ 11 * (((d + 1 : ℕ) : ℝ)) ^ 2 := by
    have hnat : 4 * Kexp ≤ 11 * (d + 1) ^ 2 := by
      simp only [Kexp]
      nlinarith
    exact_mod_cast hnat
  have hexp_K : (2 : ℝ) ^ Kexp ≤ Real.exp (((d + 1 : ℕ) : ℝ) ^ 2 * 11 / 4) := by
    refine (two_pow_le_exp Kexp).trans (Real.exp_le_exp.2 ?_)
    linarith
  have hBadU_r : (BadUpper.card : ℝ) * (2 : ℝ) ^ Kexp ≤ 4 * (2 ^ (2 * N) : ℝ) := by
    have h4t : 4 * t * ((W - 1 : ℕ) : ℝ) - 4 * t ^ 2 * ((N - 1 : ℕ) : ℝ) ≥
        (((d + 1 : ℕ) : ℝ)) ^ 2 * 11 / 4 :=
      badUpper_exp_bound d N W t hd (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))) ht0 ht1 htw htN
    have h1 := mul_le_mul_of_nonneg_left hexp_K (Nat.cast_nonneg BadUpper.card)
    have h2 : (BadUpper.card : ℝ) * Real.exp (((d + 1 : ℕ) : ℝ) ^ 2 * 11 / 4) ≤
        (BadUpper.card : ℝ) * Real.exp (4 * t * ((W - 1 : ℕ) : ℝ) - 4 * t ^ 2 * ((N - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4t) (Nat.cast_nonneg _)
    have h3 : (BadUpper.card : ℝ) * Real.exp (4 * t * ((W - 1 : ℕ) : ℝ) - 4 * t ^ 2 * ((N - 1 : ℕ) : ℝ)) ≤
        4 * (2 ^ (2 * N) : ℝ) := by
      rw [Real.exp_sub, mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
      exact hBadUpper_card
    exact h1.trans (h2.trans h3)
  have hBadF_r : (BadFull.card : ℝ) * (2 : ℝ) ^ Kexp ≤ (2 ^ (d * d + 2 * d + 2) : ℝ) * (2 ^ (2 * N) : ℝ) := by
    have h4t : 4 * t * (W : ℝ) - 6 * t ^ 2 * (N : ℝ) ≥ (((d + 1 : ℕ) : ℝ)) ^ 2 * 11 / 4 := by
      linarith [htw, htN]
    have h1 := mul_le_mul_of_nonneg_left hexp_K (Nat.cast_nonneg BadFull.card)
    have h2 : (BadFull.card : ℝ) * Real.exp (((d + 1 : ℕ) : ℝ) ^ 2 * 11 / 4) ≤
        (BadFull.card : ℝ) * Real.exp (4 * t * (W : ℝ) - 6 * t ^ 2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h4t) (Nat.cast_nonneg _)
    have h3 : (BadFull.card : ℝ) * Real.exp (4 * t * (W : ℝ) - 6 * t ^ 2 * (N : ℝ)) ≤
        (2 ^ (d * d + 2 * d + 2) : ℝ) * (2 ^ (2 * N) : ℝ) := by
      rw [Real.exp_sub, mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
      exact hBadFull_card
    exact h1.trans (h2.trans h3)
  have hNd2 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
    have hmul : ((N / 2 : ℕ) : ℝ) * 2 ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N 2
    linarith
  have h2t_half : 2 * t * (W : ℝ) - 2 * t ^ 2 * ((N / 2 : ℕ) : ℝ) ≥ (((d + 1 : ℕ) : ℝ)) ^ 2 * 11 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hNd2 (by positivity : 0 ≤ 2 * t ^ 2)
    linarith [htw, htN, hmul]
  have hBadX_r : (BadHalfX.card : ℝ) * (2 : ℝ) ^ Kexp ≤ (2 ^ (d * d + 3 * d + 1) : ℝ) * (2 ^ (2 * N) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_K (Nat.cast_nonneg BadHalfX.card)
    have h2 : (BadHalfX.card : ℝ) * Real.exp (((d + 1 : ℕ) : ℝ) ^ 2 * 11 / 4) ≤
        (BadHalfX.card : ℝ) * Real.exp (2 * t * (W : ℝ) - 2 * t ^ 2 * ((N / 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2t_half) (Nat.cast_nonneg _)
    have h3 : (BadHalfX.card : ℝ) * Real.exp (2 * t * (W : ℝ) - 2 * t ^ 2 * ((N / 2 : ℕ) : ℝ)) ≤
        (2 ^ (d * d + 3 * d + 1) : ℝ) * (2 ^ (2 * N) : ℝ) := by
      rw [Real.exp_sub, mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
      exact hBadHalfX_card
    exact h1.trans (h2.trans h3)
  have hBadY_r : (BadHalfY.card : ℝ) * (2 : ℝ) ^ Kexp ≤ (2 ^ (d * d + 3 * d + 1) : ℝ) * (2 ^ (2 * N) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_K (Nat.cast_nonneg BadHalfY.card)
    have h2 : (BadHalfY.card : ℝ) * Real.exp (((d + 1 : ℕ) : ℝ) ^ 2 * 11 / 4) ≤
        (BadHalfY.card : ℝ) * Real.exp (2 * t * (W : ℝ) - 2 * t ^ 2 * ((N / 2 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2t_half) (Nat.cast_nonneg _)
    have h3 : (BadHalfY.card : ℝ) * Real.exp (2 * t * (W : ℝ) - 2 * t ^ 2 * ((N / 2 : ℕ) : ℝ)) ≤
        (2 ^ (d * d + 3 * d + 1) : ℝ) * (2 ^ (2 * N) : ℝ) := by
      rw [Real.exp_sub, mul_div_assoc', div_le_iff₀ (Real.exp_pos _)]
      exact hBadHalfY_card
    exact h1.trans (h2.trans h3)
  let BadSet := @Finset.filter _ (fun B : (Fin N → Bool) × (Fin N → Bool) => ¬ good B) dec s_all
  have hbad_sub : BadSet ⊆
      BadUpper ∪ BadFull ∪ BadHalfX ∪ BadHalfY := fun B hB => hcover B (Finset.mem_filter.1 hB).2
  have hbad_card_le : BadSet.card ≤
      BadUpper.card + BadFull.card + BadHalfX.card + BadHalfY.card := by
    have hc := Finset.card_le_card hbad_sub
    have h1 := Finset.card_union_le (BadUpper ∪ BadFull ∪ BadHalfX) BadHalfY
    have h2 := Finset.card_union_le (BadUpper ∪ BadFull) BadHalfX
    have h3 := Finset.card_union_le BadUpper BadFull
    omega
  have hbad_real : (BadSet.card : ℝ) *
      (2 : ℝ) ^ Kexp ≤ (4 + 2 ^ (d * d + 2 * d + 2) + 2 ^ (d * d + 3 * d + 1) + 2 ^ (d * d + 3 * d + 1) : ℝ) *
      (2 ^ (2 * N) : ℝ) := by
    have hcast : (BadSet.card : ℝ) ≤
        (BadUpper.card : ℝ) + BadFull.card + BadHalfX.card + BadHalfY.card := by exact_mod_cast hbad_card_le
    calc _ ≤ ((BadUpper.card : ℝ) + BadFull.card + BadHalfX.card + BadHalfY.card) * (2 : ℝ) ^ Kexp :=
          mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = (BadUpper.card : ℝ) * (2 : ℝ) ^ Kexp + (BadFull.card : ℝ) * (2 : ℝ) ^ Kexp +
          (BadHalfX.card : ℝ) * (2 : ℝ) ^ Kexp + (BadHalfY.card : ℝ) * (2 : ℝ) ^ Kexp := by ring
      _ ≤ 4 * (2 ^ (2 * N) : ℝ) + (2 ^ (d * d + 2 * d + 2) : ℝ) * (2 ^ (2 * N) : ℝ) +
          (2 ^ (d * d + 3 * d + 1) : ℝ) * (2 ^ (2 * N) : ℝ) + (2 ^ (d * d + 3 * d + 1) : ℝ) * (2 ^ (2 * N) : ℝ) := by
          linarith
      _ = _ := by ring
  have hcoef_le : 4 + 2 ^ (d * d + 2 * d + 2) + 2 ^ (d * d + 3 * d + 1) + 2 ^ (d * d + 3 * d + 1) ≤
      2 ^ (d * d + 3 * d + 4) := by
    have h4 : 4 ≤ 2 ^ (d * d + 2 * d + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (d * d + 2 * d + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hf : 2 ^ (d * d + 2 * d + 2) ≤ 2 ^ (d * d + 3 * d + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h4_mul : 4 * 2 ^ (d * d + 3 * d + 1) ≤ 2 ^ (d * d + 3 * d + 4) := by
      rw [show 4 = 2 ^ 2 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hnat_mul : BadSet.card * 2 ^ Kexp ≤
      2 ^ (d * d + 3 * d + 4) * 2 ^ (2 * N) := by
    have hreal' : (BadSet.card : ℝ) *
        (2 : ℝ) ^ Kexp ≤ ((2 ^ (d * d + 3 * d + 4) : ℕ) : ℝ) * (2 ^ (2 * N) : ℝ) := by
      refine hbad_real.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hcoef_le
    exact_mod_cast hreal'
  have hpow_split : 2 ^ Kexp = 2 ^ (d * d) * 2 ^ (d * d + 3 * d + 5) := by
    rw [← pow_add]
    congr 1; simp only [Kexp]; ring
  rw [hpow_split] at hnat_mul
  have hmul_le : 2 ^ (d * d) * BadSet.card *
      2 ^ (d * d + 3 * d + 5) ≤ 2 ^ (2 * N) * 2 ^ (d * d + 3 * d + 5) := by
    have h1 : 2 ^ (d * d + 3 * d + 4) ≤ 2 ^ (d * d + 3 * d + 5) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    calc 2 ^ (d * d) * BadSet.card *
          2 ^ (d * d + 3 * d + 5)
        = BadSet.card *
          (2 ^ (d * d) * 2 ^ (d * d + 3 * d + 5)) := by ring
      _ ≤ 2 ^ (d * d + 3 * d + 4) * 2 ^ (2 * N) := hnat_mul
      _ ≤ 2 ^ (d * d + 3 * d + 5) * 2 ^ (2 * N) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (2 * N) * 2 ^ (d * d + 3 * d + 5) := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul_le (Nat.pow_pos (by decide))

end PEqualNP.Outside.L_lib_2347

open PEqualNP.Outside.L_lib_2347

theorem PEqualNP.Outside.L_lib_2347 : (
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ d : ℕ, 2 ≤ d →
    let N := 2^d
    let W := (3*d+3)*2^((d+1)/2)
    let dot := fun (i j : Fin N) => decide (
      ((List.range d).countP (fun t => i.val.testBit t && j.val.testBit t)) % 2 = 1)
    let good := fun (B : (Fin N → Bool) × (Fin N → Bool)) =>
      ∀ g k : ℕ, 0 < k → g+k+2 = 2*N →
        let fits := ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ℕ)
            (L : (Fin k → Bool) → Bool),
          C.size ≤ g ∧ PEqualNP.MetaComplexity.Monotone2 C ∧
          PEqualNP.MetaComplexity.NestedCover.ReadsBack (N+N) C ∧
          (∀ i, tap i < N+N+C.size) ∧
          ∀ i j, L (fun z => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap z) false) =
            xor (dot i j) (xor (B.1 i) (B.2 j))
        (g+W+1 ≤ N/4 → fits) ∧ (fits → g ≤ N/4+W)
    2^(d*d) * (Finset.univ.filter (fun B : (Fin N → Bool) × (Fin N → Bool) => ¬ good B)).card
      ≤ 2^(2*N)
  ) := by
  intro d hd2 N W dotFn goodFn
  have hdot_eq : ∀ i j : Fin N, dotFn i j = dot d i j := fun i j => by
    unfold dot
    dsimp only [dotFn]
    simp only [decide_eq_decide]
  have hmat_eq : ∀ (B : (Fin N → Bool) × (Fin N → Bool)) (i j : Fin N),
      xor (dotFn i j) (xor (B.1 i) (B.2 j)) = matM d B i j := fun B i j => by
    unfold matM
    rw [hdot_eq i j]
  by_cases hd12 : 12 ≤ d
  · have hbad := bad_count_d_ge_12 d hd12
    dsimp only at hbad
    have hcard_eq : ∀ (s_all : Finset ((Fin N → Bool) × (Fin N → Bool)))
        (dec1 : DecidablePred (fun B : (Fin N → Bool) × (Fin N → Bool) => ¬ goodFn B))
        (dec2 : DecidablePred (fun B : (Fin N → Bool) × (Fin N → Bool) => ¬ (
          ∀ g k : ℕ, 0 < k → g + k + 2 = 2 * N →
            let fits := ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ℕ)
                (L : (Fin k → Bool) → Bool),
              C.size ≤ g ∧ PEqualNP.MetaComplexity.Monotone2 C ∧
              PEqualNP.MetaComplexity.NestedCover.ReadsBack (N + N) C ∧
              (∀ i, tap i < N + N + C.size) ∧
              ∀ i j, L (fun z => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap z) false) =
                matM d B i j
            (g + W + 1 ≤ N / 4 → fits) ∧ (fits → g ≤ N / 4 + W)))),
        (@Finset.filter _ (fun B => ¬ goodFn B) dec1 s_all).card =
        (@Finset.filter _ (fun B => ¬ (
          ∀ g k : ℕ, 0 < k → g + k + 2 = 2 * N →
            let fits := ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → ℕ)
                (L : (Fin k → Bool) → Bool),
              C.size ≤ g ∧ PEqualNP.MetaComplexity.Monotone2 C ∧
              PEqualNP.MetaComplexity.NestedCover.ReadsBack (N + N) C ∧
              (∀ i, tap i < N + N + C.size) ∧
              ∀ i j, L (fun z => (C.wires (PEqualNP.Represents.oneEach i j)).getD (tap z) false) =
                matM d B i j
            (g + W + 1 ≤ N / 4 → fits) ∧ (fits → g ≤ N / 4 + W))) dec2 s_all).card := fun s_all dec1 dec2 => by
      refine congrArg Finset.card (Finset.ext fun B => ?_)
      simp only [Finset.mem_filter]
      dsimp only [goodFn, N, W]
      simp_rw [hmat_eq B]
    exact (Nat.mul_le_mul_left (2 ^ (d * d)) (hcard_eq _ _ (Classical.decPred _)).le).trans
      (hbad _ (Classical.decPred _))
  · have hall_good : ∀ B : (Fin N → Bool) × (Fin N → Bool), goodFn B := by
      intro B g k hk hgk fits
      have hW_big : N / 4 < W + 1 := by
        have hlt : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
            d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
        rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          dsimp only [N, W] <;> decide
      constructor
      · intro h; omega
      · intro hfits
        by_cases hd8 : 8 ≤ d
        · rcases hfits with ⟨C, tap, L, hsize, hmono, hrb, htap, hsat⟩
          rcases circuit_forest_structure d hd8 B hk hgk C tap L hsize hmono hrb htap
              (fun i j => (hsat i j).trans (hmat_eq B i j)) with
            ⟨r₀, c₀, r, c, hr0, hc0, _⟩
          have hcard_le : (insert r₀ (Finset.univ.image r)).card ≤ N := by
            simpa [N] using Finset.card_le_univ (insert r₀ (Finset.univ.image r))
          have hr0_not : r₀ ∉ Finset.univ.image r := by
            intro h
            rcases Finset.mem_image.1 h with ⟨t, _, ht⟩
            exact hr0 t ht
          rw [Finset.card_insert_of_notMem hr0_not, Finset.card_image_of_injective _ r.injective,
              Finset.card_univ, Fintype.card_fin] at hcard_le
          have hN_le : N ≤ N / 4 + W := by
            have hlt : d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 := by omega
            rcases hlt with rfl | rfl | rfl | rfl <;> dsimp only [N, W] <;> decide
          omega
        · have h2N_le : 2 * N - 3 ≤ N / 4 + W := by
            have hlt : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
            rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [N, W] <;> decide
          omega
    have hcard0 : ∀ (s_all : Finset ((Fin N → Bool) × (Fin N → Bool)))
        (dec : DecidablePred (fun B : (Fin N → Bool) × (Fin N → Bool) => ¬ goodFn B)),
        (@Finset.filter _ (fun B => ¬ goodFn B) dec s_all).card = 0 := fun s_all dec => by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B _
      exact not_not.2 (hall_good B)
    exact (Nat.mul_le_mul_left (2 ^ (d * d)) (hcard0 _ _).le).trans (by simp)
