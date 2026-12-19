/-
Copyright (c) 2026 Keven Crick.
Licensed under the Apache-2.0 License.
-/
import Leech24SelfDual

/-!
# The `2^24` classes of `L_24` modulo `2 L_24`

Stage B of the Leech24 index/coset companion. Imports `Leech24SelfDual` (stage A1), which imports
`Leech24AndMoETier` unmodified.

* `leech24_twoL_iff_tests`: for `x ∈ L_24`, `x ∈ 2 L_24` iff `⟨x, testVec l⟩ ≡ 0 (mod 16)` for the
  24 explicit test vectors `testVec l` (11 pair vectors, 11 Golay rows, one pair vector, one odd minimal vector).
* `leech24_mod2L_classes`: the class map `clsL x l = (⟨x, testVec l⟩ / 8) mod 2` satisfies
  `clsL u = clsL v ↔ u - v ∈ 2 L_24` on `L_24`, and every `k : Fin 24 → Bool` is attained.
  Hence `L_24 / 2 L_24` is in bijection with the `2^24` Boolean vectors of length 24.
-/

namespace Leech24AndMoETier

/-- `v ∈ 2 L_24`. -/
def inTwoL24 (v : Vec24) : Prop :=
  ∃ w : Vec24, inLeech24 w ∧ ∀ i : Fin 24, v i = 2 * w i

/-- The 24 test vectors. -/
def testVec (l : Fin 24) : Vec24 :=
  if h : l.val < 11 then pairFourVec ⟨0, by decide⟩ ⟨l.val + 1, by omega⟩ 1 (-1)
  else if h2 : l.val < 22 then fun i => 2 * golayInt (rowMsg12 ⟨l.val - 10, by omega⟩) i
  else if l.val = 22 then pairFourVec ⟨0, by decide⟩ ⟨1, by decide⟩ 1 1
  else minVecOdd

/-- The class map `L_24 → (Fin 24 → Bool)`. -/
def clsL (x : Vec24) (l : Fin 24) : Bool :=
  decide ((dotInt24 x (testVec l) / 8) % 2 = 1)

/-! ### Small helpers -/

theorem re1083_sum24_mod4_congr {f g : Fin 24 → Int} (h : ∀ i : Fin 24, f i % 4 = g i % 4) :
    sum24 f % 4 = sum24 g % 4 := by
  have h0 := h ⟨0, by decide⟩;  have h1 := h ⟨1, by decide⟩;  have h2 := h ⟨2, by decide⟩
  have h3 := h ⟨3, by decide⟩;  have h4 := h ⟨4, by decide⟩;  have h5 := h ⟨5, by decide⟩
  have h6 := h ⟨6, by decide⟩;  have h7 := h ⟨7, by decide⟩;  have h8 := h ⟨8, by decide⟩
  have h9 := h ⟨9, by decide⟩;  have h10 := h ⟨10, by decide⟩; have h11 := h ⟨11, by decide⟩
  have h12 := h ⟨12, by decide⟩; have h13 := h ⟨13, by decide⟩; have h14 := h ⟨14, by decide⟩
  have h15 := h ⟨15, by decide⟩; have h16 := h ⟨16, by decide⟩; have h17 := h ⟨17, by decide⟩
  have h18 := h ⟨18, by decide⟩; have h19 := h ⟨19, by decide⟩; have h20 := h ⟨20, by decide⟩
  have h21 := h ⟨21, by decide⟩; have h22 := h ⟨22, by decide⟩; have h23 := h ⟨23, by decide⟩
  unfold sum24
  omega

theorem re1083_even_mul_even (a b : Int) (ha : a % 2 = 0) (hb : b % 2 = 0) : (a * b) % 4 = 0 := by
  rw [Int.mul_emod]
  have h1 : a % 4 = 0 ∨ a % 4 = 2 := by omega
  have h2 : b % 4 = 0 ∨ b % 4 = 2 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide

theorem re1083_dot_add_left (u v t : Vec24) :
    dotInt24 (fun i => u i + v i) t = dotInt24 u t + dotInt24 v t := by
  unfold dotInt24
  rw [← sum24_add]
  apply sum24_congr
  intro i
  exact Int.add_mul (u i) (v i) (t i)

theorem re1083_dot_sub_left (u v t : Vec24) :
    dotInt24 (fun i => u i - v i) t = dotInt24 u t - dotInt24 v t := by
  unfold dotInt24
  rw [← sum24_sub]
  apply sum24_congr
  intro i
  exact Int.sub_mul (u i) (v i) (t i)

theorem re1083_dot_pairFour_pp (y : Vec24) (i j : Fin 24) :
    dotInt24 y (pairFourVec i j 1 1) = 4 * y i + 4 * y j := by
  unfold dotInt24 pairFourVec
  have hpt : ∀ k : Fin 24,
      y k * ((if k = i then 4 * 1 else 0) + (if k = j then 4 * 1 else 0)) =
        (if k = i then 4 * y k else 0) + (if k = j then 4 * y k else 0) := by
    intro k
    have e1 : y k * (if k = i then 4 * 1 else 0) = (if k = i then 4 * y k else 0) := by
      by_cases h : k = i
      · rw [ite_eq_left h, ite_eq_left h]; omega
      · rw [ite_eq_right h, ite_eq_right h]; omega
    have e2 : y k * (if k = j then 4 * 1 else 0) = (if k = j then 4 * y k else 0) := by
      by_cases h : k = j
      · rw [ite_eq_left h, ite_eq_left h]; omega
      · rw [ite_eq_right h, ite_eq_right h]; omega
    rw [Int.mul_add, e1, e2]
  rw [sum24_congr hpt, sum24_add, re1083_sum24_single_mul, re1083_sum24_single_mul]

theorem re1083_testVec_mem (l : Fin 24) : inLeech24 (testVec l) := by
  unfold testVec
  split
  · exact pairFourVec_inLeech24 _ _ (fun h => absurd (Fin.mk.inj h) (by omega)) 1 (-1)
      (Or.inl rfl) (Or.inr rfl)
  · split
    · exact re1083_two_codeword_inLeech24 _
    · split
      · exact pairFourVec_inLeech24 _ _ (by decide) 1 1 (Or.inl rfl) (Or.inl rfl)
      · exact leech24_min_norm_sq_32.2.2.2.1

theorem re1083_testVec_T1 (j : Fin 24) (h1 : 1 ≤ j.val) (h2 : j.val ≤ 11) :
    testVec ⟨j.val - 1, by omega⟩ = pairFourVec ⟨0, by decide⟩ j 1 (-1) := by
  unfold testVec
  rw [dite_eq_left (show j.val - 1 < 11 by omega)]
  exact congrArg (fun k => pairFourVec ⟨0, by decide⟩ k 1 (-1))
    (Fin.ext (by show j.val - 1 + 1 = j.val; omega))

theorem re1083_testVec_row (r : Fin 12) (hr : 1 ≤ r.val) :
    testVec ⟨r.val + 10, by have := r.isLt; omega⟩ = fun i => 2 * golayInt (rowMsg12 r) i := by
  have hlt := r.isLt
  unfold testVec
  rw [dite_eq_right (show ¬ (r.val + 10 < 11) by omega), dite_eq_left (show r.val + 10 < 22 by omega)]
  exact congrArg (fun k => fun i => 2 * golayInt (rowMsg12 k) i)
    (Fin.ext (by show r.val + 10 - 10 = r.val; omega))

theorem re1083_row_vec (r : Fin 12) :
    (fun i : Fin 24 => 2 * golayInt (rowMsg12 r) i) =
      fun i => if (golayRowMask r).testBit i.val then 2 else 0 := by
  funext i
  unfold golayInt
  rw [golayBit_rowMsg12, golayRowMask_testBit]
  cases golayGenMat r i <;> simp

theorem re1083_word_vec (c : Fin 4096) :
    (fun i : Fin 24 => 2 * golayInt c i) =
      fun i => if (golayMask c.val).testBit i.val then 2 else 0 := by
  funext i
  unfold golayInt golayBit
  cases (golayMask c.val).testBit i.val <;> simp

theorem re1083_rowbits (r : Fin 12) :
    (fun i : Fin 24 => (golayRowMask r).testBit i.val) = golayGenMat r :=
  funext (golayRowMask_testBit r)

theorem re1083_row_orth (r s : Fin 12) :
    boolOverlap24 (golayGenMat r) (golayGenMat s) % 2 = 0 := by
  have h := golay24_pairwise_orthogonal (rowMsg12 r) (rowMsg12 s)
  have e1 : golayBit (rowMsg12 r) = golayGenMat r := funext (golayBit_rowMsg12 r)
  have e2 : golayBit (rowMsg12 s) = golayGenMat s := funext (golayBit_rowMsg12 s)
  rw [e1, e2] at h
  exact h

/-! ### (a) evenness and (b) coordinates agree mod 4 -/

theorem re1083_even_of_tests {x : Vec24} (hx : inLeech24 x)
    (h1 : dotInt24 x (pairFourVec ⟨0, by decide⟩ ⟨1, by decide⟩ 1 (-1)) % 16 = 0)
    (h2 : dotInt24 x (pairFourVec ⟨0, by decide⟩ ⟨1, by decide⟩ 1 1) % 16 = 0) :
    ∀ i : Fin 24, x i % 2 = 0 := by
  rw [re1083_dot_pairFour_pm] at h1
  rw [re1083_dot_pairFour_pp] at h2
  have h0 : x ⟨0, by decide⟩ % 2 = 0 := by omega
  rcases leech24_coord_same_parity hx with h | h
  · exact h
  · have := h ⟨0, by decide⟩; omega

theorem re1083_mod4_of_tests {x : Vec24} (hx : inLeech24 x) (hev : ∀ i : Fin 24, x i % 2 = 0)
    (ht : ∀ j : Fin 24, 1 ≤ j.val → j.val ≤ 11 →
      dotInt24 x (pairFourVec ⟨0, by decide⟩ j 1 (-1)) % 16 = 0) :
    ∀ i : Fin 24, (x ⟨0, by decide⟩ - x i) % 4 = 0 := by
  obtain ⟨β, hβ⟩ : ∃ β : Fin 24 → Bool, ∀ i, β i = decide ((x ⟨0, by decide⟩ - x i) % 4 = 2) :=
    ⟨fun i => decide ((x ⟨0, by decide⟩ - x i) % 4 = 2), fun _ => rfl⟩
  have horth : ∀ c : Fin 4096, boolOverlap24 β (golayBit c) % 2 = 0 := by
    intro c
    have hd := leech24_dot_div8 hx (re1083_two_codeword_inLeech24 c)
    have hdot : dotInt24 x (fun i => 2 * golayInt c i) = 2 * sum24 (fun j => golayInt c j * x j) := by
      unfold dotInt24
      rw [← sum24_scale]
      apply sum24_congr
      intro j
      rw [Int.mul_comm (x j), Int.mul_assoc]
    rw [hdot] at hd
    have hS : sum24 (fun j => golayInt c j * (x ⟨0, by decide⟩ - x j)) =
        x ⟨0, by decide⟩ * sum24 (golayInt c) - sum24 (fun j => golayInt c j * x j) := by
      have hp : ∀ j, golayInt c j * (x ⟨0, by decide⟩ - x j) =
          x ⟨0, by decide⟩ * golayInt c j - golayInt c j * x j := by
        intro j
        rw [Int.mul_sub, Int.mul_comm (golayInt c j) (x ⟨0, by decide⟩)]
      rw [sum24_congr hp, sum24_sub, sum24_scale]
    have hw := golayInt_sum_eq_weight c
    have hdbl := golay24_doubly_even c
    obtain ⟨q, hq⟩ : (4 : Int) ∣ sum24 (golayInt c) := Int.dvd_of_emod_eq_zero (by omega)
    have hx0q : x ⟨0, by decide⟩ * sum24 (golayInt c) = 4 * (x ⟨0, by decide⟩ * q) := by
      rw [hq, Int.mul_left_comm]
    have hS4 : sum24 (fun j => golayInt c j * (x ⟨0, by decide⟩ - x j)) % 4 = 0 := by
      rw [hS, hx0q]
      omega
    have hcong : ∀ j : Fin 24, (golayInt c j * (x ⟨0, by decide⟩ - x j)) % 4 =
        (if β j && golayBit c j then (2 : Int) else 0) % 4 := by
      intro j
      have hej := hev j
      have he0 := hev ⟨0, by decide⟩
      rw [hβ j]
      unfold golayInt
      generalize x ⟨0, by decide⟩ = a at he0 ⊢
      cases golayBit c j <;> by_cases hb : (a - x j) % 4 = 2 <;> simp [hb] <;> omega
    have h2 := re1083_sum24_mod4_congr hcong
    have h3 : sum24 (fun j => if β j && golayBit c j then (2 : Int) else 0) =
        2 * (boolOverlap24 β (golayBit c) : Int) := by
      have hc2 : ∀ j : Fin 24, (if β j && golayBit c j then (2 : Int) else 0) =
          2 * ((if β j && golayBit c j then 1 else 0 : Nat) : Int) := by
        intro j; cases (β j && golayBit c j) <;> rfl
      rw [sum24_congr hc2, sum24_scale]
      unfold boolOverlap24 sum24Nat sum24
      simp only [Int.natCast_add]
    omega
  obtain ⟨m0, hm0⟩ := (golay24_self_dual.2 β).mp horth
  have hlow : ∀ r : Fin 12, m0.val.testBit r.val = false := by
    intro r
    have hrl := r.isLt
    have key : (x ⟨0, by decide⟩ - x ⟨r.val, by omega⟩) % 4 = 0 := by
      by_cases hr0 : r.val = 0
      · have e : (⟨r.val, by omega⟩ : Fin 24) = ⟨0, by decide⟩ := Fin.ext hr0
        rw [e]
        simp
      · have h := ht ⟨r.val, by omega⟩ (by show 1 ≤ r.val; omega) (by show r.val ≤ 11; omega)
        rw [re1083_dot_pairFour_pm] at h
        omega
    have hs := golayBit_systematic_left m0 r
    rw [← hs, ← hm0 ⟨r.val, by omega⟩, hβ, key]
    all_goals decide
  have hm0z : m0 = ⟨0, by decide⟩ := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < 12
    · exact hlow ⟨k, hk⟩
    · have h1 : m0.val < 2 ^ 12 := m0.isLt
      have hpow : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.testBit_lt_two_pow (by omega)
  intro i
  have h1 := hm0 i
  rw [hm0z, golay24_zero, hβ] at h1
  have h2 : ¬ ((x ⟨0, by decide⟩ - x i) % 4 = 2) := of_decide_eq_false h1
  have := hev i
  have := hev ⟨0, by decide⟩
  omega

/-! ### (c) all codeword tests from the row tests -/

/-- Invariant: the mask is orthogonal to every generator row, and its doubled indicator passes the test. -/
def re1083_Iinv (x : Vec24) (M : Nat) : Prop :=
  (∀ r : Fin 12, boolOverlap24 (fun i => M.testBit i.val) (golayGenMat r) % 2 = 0) ∧
  dotInt24 x (fun i => if M.testBit i.val then 2 else 0) % 16 = 0

theorem re1083_dot_mask_xor (x : Vec24) (a b : Nat) :
    dotInt24 x (fun i => if (a ^^^ b).testBit i.val then 2 else 0) =
      dotInt24 x (fun i => if a.testBit i.val then 2 else 0) +
        dotInt24 x (fun i => if b.testBit i.val then 2 else 0) -
        4 * sum24 (fun i => if (a.testBit i.val && b.testBit i.val) then x i else 0) := by
  have hp : ∀ i : Fin 24, x i * (if (a ^^^ b).testBit i.val then 2 else 0) =
      x i * (if a.testBit i.val then 2 else 0) + x i * (if b.testBit i.val then 2 else 0) -
        4 * (if (a.testBit i.val && b.testBit i.val) then x i else 0) := by
    intro i
    rw [Nat.testBit_xor]
    cases a.testBit i.val <;> cases b.testBit i.val <;> simp <;> omega
  unfold dotInt24
  rw [sum24_congr hp, sum24_sub, sum24_add, sum24_scale]

theorem re1083_masked_sum_mod4 (x : Vec24) (u v : Fin 24 → Bool)
    (h4 : ∀ i : Fin 24, (x ⟨0, by decide⟩ - x i) % 4 = 0) (he : x ⟨0, by decide⟩ % 2 = 0)
    (hov : boolOverlap24 u v % 2 = 0) :
    sum24 (fun i => if (u i && v i) then x i else 0) % 4 = 0 := by
  have hc : ∀ i : Fin 24, (if (u i && v i) then x i else 0) % 4 =
      (if (u i && v i) then x ⟨0, by decide⟩ else 0) % 4 := by
    intro i
    have h4i := h4 i
    generalize x ⟨0, by decide⟩ = a at h4i ⊢
    cases (u i && v i) <;> simp <;> omega
  rw [re1083_sum24_mod4_congr hc]
  have hpt : ∀ i : Fin 24, (if (u i && v i) then x ⟨0, by decide⟩ else 0) =
      x ⟨0, by decide⟩ * ((if (u i && v i) then 1 else 0 : Nat) : Int) := by
    intro i
    cases (u i && v i) <;> simp
  rw [sum24_congr hpt, sum24_scale]
  have hcast : sum24 (fun i => ((if (u i && v i) then 1 else 0 : Nat) : Int)) =
      ((boolOverlap24 u v : Nat) : Int) := by
    unfold boolOverlap24 sum24Nat sum24
    simp only [Int.natCast_add]
  rw [hcast]
  exact re1083_even_mul_even _ _ he (by omega)

theorem re1083_Iinv_step {x : Vec24} (h4 : ∀ i : Fin 24, (x ⟨0, by decide⟩ - x i) % 4 = 0)
    (he : x ⟨0, by decide⟩ % 2 = 0) {M : Nat} (r : Fin 12) (hI : re1083_Iinv x M)
    (hq : dotInt24 x (fun i => if (golayRowMask r).testBit i.val then 2 else 0) % 16 = 0) :
    re1083_Iinv x (M ^^^ golayRowMask r) := by
  have hbits : (fun i : Fin 24 => (M ^^^ golayRowMask r).testBit i.val) =
      fun i => xor (M.testBit i.val) ((golayRowMask r).testBit i.val) := by
    funext i
    rw [Nat.testBit_xor]
  refine ⟨fun s => ?_, ?_⟩
  · rw [hbits, boolOverlap24_xor_left_mod2, re1083_rowbits]
    have h1 := hI.1 s
    have h2 := re1083_row_orth r s
    omega
  · rw [re1083_dot_mask_xor]
    have hov : boolOverlap24 (fun i => M.testBit i.val) (fun i => (golayRowMask r).testBit i.val) % 2 = 0 := by
      rw [re1083_rowbits]; exact hI.1 r
    have hb : sum24 (fun i => if (M.testBit i.val && (golayRowMask r).testBit i.val) then x i else 0) % 4 = 0 :=
      re1083_masked_sum_mod4 x _ _ h4 he hov
    have h1 := hI.2
    omega

theorem re1083_Iinv_prefix {x : Vec24} (h4 : ∀ i : Fin 24, (x ⟨0, by decide⟩ - x i) % 4 = 0)
    (he : x ⟨0, by decide⟩ % 2 = 0)
    (hrow : ∀ r : Fin 12, dotInt24 x (fun i => if (golayRowMask r).testBit i.val then 2 else 0) % 16 = 0)
    (m : Nat) : ∀ k : Nat, re1083_Iinv x (golayPrefixMask m k)
  | 0 => by
    refine ⟨fun r => ?_, ?_⟩
    · simp [golayPrefixMask, boolOverlap24, sum24Nat]
    · simp [golayPrefixMask, dotInt24, sum24]
  | k + 1 => by
    have ih := re1083_Iinv_prefix h4 he hrow m k
    simp only [golayPrefixMask]
    by_cases hk : k < 12
    · rw [dite_eq_left hk]
      cases hb : m.testBit k
      · simp
        exact ih
      · simp
        exact re1083_Iinv_step h4 he ⟨k, hk⟩ ih (hrow _)
    · rw [dite_eq_right hk, Nat.xor_zero]
      exact ih

theorem re1083_Iinv_fold {x : Vec24} (h4 : ∀ i : Fin 24, (x ⟨0, by decide⟩ - x i) % 4 = 0)
    (he : x ⟨0, by decide⟩ % 2 = 0) :
    ∀ (l : List (Fin 12)) (M : Nat), re1083_Iinv x M →
      (∀ r ∈ l, dotInt24 x (fun i => if (golayRowMask r).testBit i.val then 2 else 0) % 16 = 0) →
      re1083_Iinv x (l.foldl (fun a r => a ^^^ golayRowMask r) M)
  | [], _, hI, _ => hI
  | r :: l, _, hI, hq =>
    re1083_Iinv_fold h4 he l _ (re1083_Iinv_step h4 he r hI (hq r (by simp)))
      (fun s hs => hq s (by simp [hs]))

theorem re1083_allones_bits : ∀ i : Fin 24, (16777215 : Nat).testBit i.val = true := by
  decide

theorem re1083_allones_orth :
    ∀ r : Fin 12, boolOverlap24 (fun i => (16777215 : Nat).testBit i.val) (golayGenMat r) % 2 = 0 := by
  decide

/-- The 11 rows 1..11 used as tests. -/
def re1083_rows111 : List (Fin 12) :=
  [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩,
   ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩]

theorem re1083_rows111_pos : ∀ r ∈ re1083_rows111, 1 ≤ r.val := by
  decide

theorem re1083_row0_chain :
    re1083_rows111.foldl (fun a r => a ^^^ golayRowMask r) 16777215 = golayRowMask ⟨0, by decide⟩ := by
  decide

/-! ### (e) all lattice tests, (f) membership in `2 L_24` -/

theorem re1083_all_tests {x : Vec24} (hev : ∀ i : Fin 24, x i % 2 = 0)
    (h4 : ∀ i : Fin 24, (x ⟨0, by decide⟩ - x i) % 4 = 0)
    (hQ : ∀ c : Fin 4096, dotInt24 x (fun i => 2 * golayInt c i) % 16 = 0)
    (hT4 : dotInt24 x minVecOdd % 16 = 0) :
    ∀ t : Vec24, inLeech24 t → dotInt24 x t % 16 = 0 := by
  intro t ht
  have hxz : ∀ z : Vec24, sum24 (fun i => x i * z i) % 4 = (x ⟨0, by decide⟩ * sum24 z) % 4 := by
    intro z
    have hc : ∀ i : Fin 24, (x i * z i) % 4 = (x ⟨0, by decide⟩ * z i) % 4 := by
      intro i
      have h' : (x i - x ⟨0, by decide⟩) % 4 = 0 := by have := h4 i; omega
      have hd : (x i * z i - x ⟨0, by decide⟩ * z i) % 4 = 0 := by
        rw [← Int.sub_mul, Int.mul_emod, h']
        simp
      omega
    rw [re1083_sum24_mod4_congr hc, sum24_scale]
  have hT4' := hT4
  rw [re1083_dot_minVecOdd] at hT4'
  have he := hev ⟨0, by decide⟩
  rcases ht with ⟨c, z, ht_eq, hsum⟩ | ⟨c, z, ht_eq, hsum⟩
  · have hdot : dotInt24 x t = dotInt24 x (fun i => 2 * golayInt c i) + 4 * sum24 (fun i => x i * z i) := by
      unfold dotInt24
      have hp : ∀ i : Fin 24, x i * t i = x i * (2 * golayInt c i) + 4 * (x i * z i) := by
        intro i
        rw [ht_eq i, Int.mul_add, Int.mul_left_comm (x i) 4 (z i)]
      rw [sum24_congr hp, sum24_add, sum24_scale]
    have hst : sum24 t = 2 * sum24 (golayInt c) + 4 * sum24 z := by
      rw [sum24_congr ht_eq, sum24_add, sum24_scale, sum24_scale]
    have hw := golayInt_sum_eq_weight c
    have hd := golay24_doubly_even c
    have hz : sum24 z % 2 = 0 := by omega
    have hm := re1083_even_mul_even (x ⟨0, by decide⟩) (sum24 z) he hz
    have h1 := hxz z
    have h2 := hQ c
    rw [hdot]
    omega
  · have hdot : dotInt24 x t = sum24 x + dotInt24 x (fun i => 2 * golayInt c i) +
        4 * sum24 (fun i => x i * z i) := by
      unfold dotInt24
      have hp : ∀ i : Fin 24, x i * t i = x i + x i * (2 * golayInt c i) + 4 * (x i * z i) := by
        intro i
        rw [ht_eq i, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_left_comm (x i) 4 (z i)]
      rw [sum24_congr hp, sum24_add, sum24_add, sum24_scale]
    have h24 : sum24 (fun _ : Fin 24 => (1 : Int)) = 24 := by
      unfold sum24; rfl
    have hst : sum24 t = 24 + 2 * sum24 (golayInt c) + 4 * sum24 z := by
      rw [sum24_congr ht_eq, sum24_add, sum24_add, sum24_scale, sum24_scale, h24]
    have hw := golayInt_sum_eq_weight c
    have hd := golay24_doubly_even c
    have hz : sum24 z % 2 = 1 := by omega
    have hm := re1083_even_mul_even (x ⟨0, by decide⟩) (1 + sum24 z) he (by omega)
    have hexp : x ⟨0, by decide⟩ * (1 + sum24 z) = x ⟨0, by decide⟩ + x ⟨0, by decide⟩ * sum24 z := by
      rw [Int.mul_add, Int.mul_one]
    rw [hexp] at hm
    have h1 := hxz z
    have h2 := hQ c
    rw [hdot]
    omega

theorem re1083_twoL_of_all {x : Vec24} (hev : ∀ i : Fin 24, x i % 2 = 0)
    (hall : ∀ t : Vec24, inLeech24 t → dotInt24 x t % 16 = 0) : inTwoL24 x := by
  obtain ⟨y, hy⟩ : ∃ y : Vec24, ∀ i, y i = x i / 2 := ⟨fun i => x i / 2, fun _ => rfl⟩
  have hx2 : ∀ i : Fin 24, x i = 2 * y i := by
    intro i; have := hev i; have := hy i; omega
  refine ⟨y, leech24_dual_subset y (fun t ht => ?_), hx2⟩
  have h := hall t ht
  have e : dotInt24 x t = 2 * dotInt24 y t := by
    unfold dotInt24
    rw [← sum24_scale]
    apply sum24_congr
    intro i
    rw [hx2 i, Int.mul_assoc]
  omega

/-! ### The test characterization of `2 L_24` -/

/-- For `x ∈ L_24`: passing the 24 tests implies `x ∈ 2 L_24`. -/
theorem leech24_twoL_of_tests {x : Vec24} (hx : inLeech24 x)
    (ht : ∀ l : Fin 24, dotInt24 x (testVec l) % 16 = 0) : inTwoL24 x := by
  have hT1 : ∀ j : Fin 24, 1 ≤ j.val → j.val ≤ 11 →
      dotInt24 x (pairFourVec ⟨0, by decide⟩ j 1 (-1)) % 16 = 0 := by
    intro j h1 h2
    have h := ht ⟨j.val - 1, by omega⟩
    rw [re1083_testVec_T1 j h1 h2] at h
    exact h
  have hT2 : dotInt24 x (pairFourVec ⟨0, by decide⟩ ⟨1, by decide⟩ 1 1) % 16 = 0 := ht ⟨22, by decide⟩
  have hT4 : dotInt24 x minVecOdd % 16 = 0 := ht ⟨23, by decide⟩
  have hR1 : ∀ r : Fin 12, 1 ≤ r.val →
      dotInt24 x (fun i => if (golayRowMask r).testBit i.val then 2 else 0) % 16 = 0 := by
    intro r hr
    have h := ht ⟨r.val + 10, by have := r.isLt; omega⟩
    rw [re1083_testVec_row r hr, re1083_row_vec] at h
    exact h
  have hev := re1083_even_of_tests hx (hT1 ⟨1, by decide⟩ (by decide) (by decide)) hT2
  have h4 := re1083_mod4_of_tests hx hev hT1
  have he : x ⟨0, by decide⟩ % 2 = 0 := hev _
  have hA : dotInt24 x (fun i => if (16777215 : Nat).testBit i.val then 2 else 0) % 16 = 0 := by
    have e : (fun i : Fin 24 => if (16777215 : Nat).testBit i.val then (2 : Int) else 0) = fun _ => 2 :=
      funext fun i => by simp [re1083_allones_bits i]
    rw [e]
    have h := hT4
    rw [re1083_dot_minVecOdd] at h
    have e2 : dotInt24 x (fun _ => 2) = 2 * sum24 x := by
      unfold dotInt24 sum24
      simp <;> omega
    rw [e2]
    omega
  have hrow : ∀ r : Fin 12,
      dotInt24 x (fun i => if (golayRowMask r).testBit i.val then 2 else 0) % 16 = 0 := by
    intro r
    by_cases hr : r.val = 0
    · have e : r = ⟨0, by decide⟩ := Fin.ext hr
      rw [e, ← re1083_row0_chain]
      exact (re1083_Iinv_fold h4 he re1083_rows111 16777215 ⟨re1083_allones_orth, hA⟩
        (fun s hs => hR1 s (re1083_rows111_pos s hs))).2
    · exact hR1 r (by omega)
  have hQ : ∀ c : Fin 4096, dotInt24 x (fun i => 2 * golayInt c i) % 16 = 0 := by
    intro c
    rw [re1083_word_vec]
    exact (re1083_Iinv_prefix h4 he hrow c.val 12).2
  exact re1083_twoL_of_all hev (re1083_all_tests hev h4 hQ hT4)

theorem re1083_tests_of_twoL {x : Vec24} (h : inTwoL24 x) (l : Fin 24) :
    dotInt24 x (testVec l) % 16 = 0 := by
  obtain ⟨w, hw, hx⟩ := h
  have e : dotInt24 x (testVec l) = 2 * dotInt24 w (testVec l) := by
    unfold dotInt24
    rw [← sum24_scale]
    apply sum24_congr
    intro i
    rw [hx i, Int.mul_assoc]
  have := leech24_dot_div8 hw (re1083_testVec_mem l)
  omega

/-- **Test characterization of `2 L_24`** inside `L_24`. -/
theorem leech24_twoL_iff_tests {x : Vec24} (hx : inLeech24 x) :
    inTwoL24 x ↔ ∀ l : Fin 24, dotInt24 x (testVec l) % 16 = 0 :=
  ⟨fun h l => re1083_tests_of_twoL h l, leech24_twoL_of_tests hx⟩

/-! ### The class map -/

theorem leech24_cls_eq_iff {u v : Vec24} (hu : inLeech24 u) (hv : inLeech24 v) :
    clsL u = clsL v ↔ inTwoL24 (fun i => u i - v i) := by
  have hsub := leech24_closed_sub hu hv
  constructor
  · intro h
    apply leech24_twoL_of_tests hsub
    intro l
    have hl := congrFun h l
    unfold clsL at hl
    have h1 := leech24_dot_div8 hu (re1083_testVec_mem l)
    have h2 := leech24_dot_div8 hv (re1083_testVec_mem l)
    rw [re1083_dot_sub_left]
    generalize dotInt24 u (testVec l) = A at hl h1 ⊢
    generalize dotInt24 v (testVec l) = B at hl h2 ⊢
    have hiff := decide_eq_decide.mp hl
    by_cases hp : (A / 8) % 2 = 1
    · have hq := hiff.mp hp
      omega
    · have hq : ¬ ((B / 8) % 2 = 1) := fun hq => hp (hiff.mpr hq)
      omega
  · intro h
    funext l
    have hd := re1083_tests_of_twoL h l
    rw [re1083_dot_sub_left] at hd
    have h1 := leech24_dot_div8 hu (re1083_testVec_mem l)
    have h2 := leech24_dot_div8 hv (re1083_testVec_mem l)
    unfold clsL
    generalize dotInt24 u (testVec l) = A at hd h1 ⊢
    generalize dotInt24 v (testVec l) = B at hd h2 ⊢
    exact decide_eq_decide.mpr ⟨fun _ => by omega, fun _ => by omega⟩

theorem re1083_dot_zero_left (t : Vec24) : dotInt24 (fun _ => 0) t = 0 := by
  unfold dotInt24 sum24
  simp only [Int.zero_mul, Int.add_zero]

theorem re1083_cls_add {u v : Vec24} (hu : inLeech24 u) (hv : inLeech24 v) (l : Fin 24) :
    clsL (fun i => u i + v i) l = xor (clsL u l) (clsL v l) := by
  unfold clsL
  rw [re1083_dot_add_left]
  have h1 := leech24_dot_div8 hu (re1083_testVec_mem l)
  have h2 := leech24_dot_div8 hv (re1083_testVec_mem l)
  generalize dotInt24 u (testVec l) = A at h1 ⊢
  generalize dotInt24 v (testVec l) = B at h2 ⊢
  by_cases ha : (A / 8) % 2 = 1 <;> by_cases hb : (B / 8) % 2 = 1 <;> simp [ha, hb] <;> omega

/-! ### Explicit dual family (rep vectors) -/

/-- 24 explicit vectors of `L_24` (rows of a 24 × 24 table) dual to the tests. -/
def re1083_bTbl : List Int := [-3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 1, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 2, 0, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 0, 0, 0, 2, 2, 2, 0, 4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def re1083_bmTbl : List Int := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

def re1083_bcTbl : List Nat := [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def bvec (j : Fin 24) : Vec24 := fun i => re1083_bTbl.getD (24 * j.val + i.val) 0

def re1083_bm (j : Fin 24) : Int := re1083_bmTbl.getD j.val 0

def re1083_bc (j : Fin 24) : Fin 4096 := ⟨re1083_bcTbl.getD j.val 0 % 4096, Nat.mod_lt _ (by decide)⟩

theorem re1083_bvec_wit : ∀ j : Fin 24,
    (∀ i : Fin 24, (bvec j i - re1083_bm j - 2 * golayInt (re1083_bc j) i) % 4 = 0) ∧
    sum24 (bvec j) % 8 = 4 * re1083_bm j := by
  decide +kernel

theorem re1083_bm01 : ∀ j : Fin 24, re1083_bm j = 0 ∨ re1083_bm j = 1 := by
  decide

theorem bvec_mem (j : Fin 24) : inLeech24 (bvec j) := by
  obtain ⟨h1, h2⟩ := re1083_bvec_wit j
  rcases re1083_bm01 j with h | h
  · left
    refine ⟨re1083_bc j, fun i => (bvec j i - 2 * golayInt (re1083_bc j) i) / 4, fun i => ?_, by omega⟩
    show bvec j i = 2 * golayInt (re1083_bc j) i + 4 * ((bvec j i - 2 * golayInt (re1083_bc j) i) / 4)
    have := h1 i
    omega
  · right
    refine ⟨re1083_bc j, fun i => (bvec j i - 1 - 2 * golayInt (re1083_bc j) i) / 4, fun i => ?_, by omega⟩
    show bvec j i = 1 + 2 * golayInt (re1083_bc j) i + 4 * ((bvec j i - 1 - 2 * golayInt (re1083_bc j) i) / 4)
    have := h1 i
    omega

theorem bvec_cls : ∀ j l : Fin 24, clsL (bvec j) l = decide (j = l) := by
  decide +kernel

theorem re1083_cls_surj_aux (k : Fin 24 → Bool) :
    ∀ n : Nat, ∃ v : Vec24, inLeech24 v ∧ ∀ l : Fin 24, clsL v l = (k l && decide (l.val < n))
  | 0 => ⟨fun _ => 0, leech24_zero, fun l => by
      unfold clsL
      rw [re1083_dot_zero_left]
      simp⟩
  | n + 1 => by
    obtain ⟨v, hv, hc⟩ := re1083_cls_surj_aux k n
    by_cases hn : n < 24
    · by_cases hk : k ⟨n, hn⟩ = true
      · refine ⟨fun i => v i + bvec ⟨n, hn⟩ i, leech24_closed_add hv (bvec_mem _), fun l => ?_⟩
        rw [re1083_cls_add hv (bvec_mem _), hc l, bvec_cls]
        by_cases hl : l.val < n
        · have hne : (⟨n, hn⟩ : Fin 24) ≠ l := fun h => by rw [← h] at hl; exact Nat.lt_irrefl _ hl
          simp [hl, hne, show l.val < n + 1 by omega]
        · by_cases hle : l.val = n
          · have he : l = ⟨n, hn⟩ := Fin.ext hle
            subst he
            simp [hk]
          · have hne : (⟨n, hn⟩ : Fin 24) ≠ l := fun h => hle (by rw [← h])
            simp [hl, hne, show ¬ (l.val < n + 1) by omega]
      · refine ⟨v, hv, fun l => ?_⟩
        rw [hc l]
        by_cases hle : l.val = n
        · have he : l = ⟨n, hn⟩ := Fin.ext hle
          subst he
          simp [hk]
        · by_cases hl : l.val < n
          · simp [hl, show l.val < n + 1 by omega]
          · simp [hl, show ¬ (l.val < n + 1) by omega]
    · refine ⟨v, hv, fun l => ?_⟩
      rw [hc l]
      have h1 : l.val < n := by have := l.isLt; omega
      simp [h1, show l.val < n + 1 by omega]

theorem leech24_cls_surj (k : Fin 24 → Bool) : ∃ v : Vec24, inLeech24 v ∧ clsL v = k := by
  obtain ⟨v, hv, hc⟩ := re1083_cls_surj_aux k 24
  refine ⟨v, hv, funext fun l => ?_⟩
  rw [hc l]
  simp [l.isLt]

/-- **`L_24 / 2 L_24` has exactly `2^24` classes:** on `L_24` the class map `clsL` identifies exactly
    the pairs differing by an element of `2 L_24`, and it attains every `k : Fin 24 → Bool`. -/
theorem leech24_mod2L_classes :
    (∀ u v : Vec24, inLeech24 u → inLeech24 v → (clsL u = clsL v ↔ inTwoL24 (fun i => u i - v i))) ∧
    (∀ k : Fin 24 → Bool, ∃ v : Vec24, inLeech24 v ∧ clsL v = k) :=
  ⟨fun _ _ hu hv => leech24_cls_eq_iff hu hv, leech24_cls_surj⟩

end Leech24AndMoETier
