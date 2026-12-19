/-
Copyright (c) 2026 Keven Crick.
Licensed under the Apache-2.0 License.
-/
import Init

/-!
Extended Binary Golay Code `G_24` (`[24, 12, 8]_2`) via its explicit `12 x 24`
systematic generator matrix `[I_12 | B]` over `F_2` / `BitVec 24` (with symmetric
orthogonal bordered Paley-11 block `B`): exact `GF(2)`-linearity, `4,096` distinct
codewords, self-duality, doubly-even weight divisibility (`wt(c) % 4 = 0`), exact
weight enumerator `(1, 759, 2576, 759, 1)`, minimum nonzero Hamming weight `= 8`,
and pair-swap automorphism used for the Leech lattice `Λ_24`.
-/

namespace Leech24AndMoETier

/-- Explicit integer sum over `Fin 24`. -/
def sum24 (f : Fin 24 → Int) : Int :=
  f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
  f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ +
  f ⟨8, by omega⟩ + f ⟨9, by omega⟩ + f ⟨10, by omega⟩ + f ⟨11, by omega⟩ +
  f ⟨12, by omega⟩ + f ⟨13, by omega⟩ + f ⟨14, by omega⟩ + f ⟨15, by omega⟩ +
  f ⟨16, by omega⟩ + f ⟨17, by omega⟩ + f ⟨18, by omega⟩ + f ⟨19, by omega⟩ +
  f ⟨20, by omega⟩ + f ⟨21, by omega⟩ + f ⟨22, by omega⟩ + f ⟨23, by omega⟩

/-- Explicit natural-number sum over `Fin 24`. -/
def sum24Nat (f : Fin 24 → Nat) : Nat :=
  f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
  f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ +
  f ⟨8, by omega⟩ + f ⟨9, by omega⟩ + f ⟨10, by omega⟩ + f ⟨11, by omega⟩ +
  f ⟨12, by omega⟩ + f ⟨13, by omega⟩ + f ⟨14, by omega⟩ + f ⟨15, by omega⟩ +
  f ⟨16, by omega⟩ + f ⟨17, by omega⟩ + f ⟨18, by omega⟩ + f ⟨19, by omega⟩ +
  f ⟨20, by omega⟩ + f ⟨21, by omega⟩ + f ⟨22, by omega⟩ + f ⟨23, by omega⟩

/-- Explicit natural-number sum over `Fin 12`. -/
def sum12Nat (f : Fin 12 → Nat) : Nat :=
  f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
  f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ +
  f ⟨8, by omega⟩ + f ⟨9, by omega⟩ + f ⟨10, by omega⟩ + f ⟨11, by omega⟩

private theorem sum12Nat_congr {f g : Fin 12 → Nat} (h : ∀ i : Fin 12, f i = g i) :
    sum12Nat f = sum12Nat g := by
  unfold sum12Nat; simp only [h]

private theorem sum12Nat_add (f g : Fin 12 → Nat) :
    sum12Nat (fun i => f i + g i) = sum12Nat f + sum12Nat g := by
  unfold sum12Nat; dsimp only; omega

private theorem sum12Nat_mul_left (a : Nat) (f : Fin 12 → Nat) :
    a * sum12Nat f = sum12Nat (fun i => a * f i) := by
  unfold sum12Nat; dsimp only; simp only [Nat.mul_add]

private theorem sum12Nat_swap (F : Fin 12 → Fin 12 → Nat) :
    sum12Nat (fun r => sum12Nat (fun k => F r k)) =
    sum12Nat (fun k => sum12Nat (fun r => F r k)) := by
  change
    sum12Nat (F ⟨0, by omega⟩) + sum12Nat (F ⟨1, by omega⟩) +
    sum12Nat (F ⟨2, by omega⟩) + sum12Nat (F ⟨3, by omega⟩) +
    sum12Nat (F ⟨4, by omega⟩) + sum12Nat (F ⟨5, by omega⟩) +
    sum12Nat (F ⟨6, by omega⟩) + sum12Nat (F ⟨7, by omega⟩) +
    sum12Nat (F ⟨8, by omega⟩) + sum12Nat (F ⟨9, by omega⟩) +
    sum12Nat (F ⟨10, by omega⟩) + sum12Nat (F ⟨11, by omega⟩) =
    sum12Nat (fun k => sum12Nat (fun r => F r k))
  rw [← sum12Nat_add, ← sum12Nat_add, ← sum12Nat_add, ← sum12Nat_add,
      ← sum12Nat_add, ← sum12Nat_add, ← sum12Nat_add, ← sum12Nat_add,
      ← sum12Nat_add, ← sum12Nat_add, ← sum12Nat_add]
  rfl

private theorem sum12Nat_mod2_congr {f g : Fin 12 → Nat}
    (h : ∀ r : Fin 12, f r % 2 = g r % 2) :
    sum12Nat f % 2 = sum12Nat g % 2 := by
  have h0 := h ⟨0, by omega⟩; have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩; have h3 := h ⟨3, by omega⟩
  have h4 := h ⟨4, by omega⟩; have h5 := h ⟨5, by omega⟩
  have h6 := h ⟨6, by omega⟩; have h7 := h ⟨7, by omega⟩
  have h8 := h ⟨8, by omega⟩; have h9 := h ⟨9, by omega⟩
  have h10 := h ⟨10, by omega⟩; have h11 := h ⟨11, by omega⟩
  unfold sum12Nat; omega

private theorem sum12Nat_delta (c : Fin 12) (f : Fin 12 → Nat) :
    sum12Nat (fun k => if c = k then f k else 0) = f c := by
  unfold sum12Nat
  rcases c with ⟨cv, hcv⟩
  match cv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp
  | _ + 12 => omega

theorem sum24_add (f g : Fin 24 → Int) :
    sum24 (fun i => f i + g i) = sum24 f + sum24 g := by
  unfold sum24; dsimp only; omega

theorem sum24_sub (f g : Fin 24 → Int) :
    sum24 (fun i => f i - g i) = sum24 f - sum24 g := by
  unfold sum24; dsimp only; omega

theorem sum24_neg (f : Fin 24 → Int) :
    sum24 (fun i => -f i) = -sum24 f := by
  unfold sum24; dsimp only; omega

theorem sum24_scale (c : Int) (f : Fin 24 → Int) :
    sum24 (fun i => c * f i) = c * sum24 f := by
  unfold sum24; dsimp only
  simp only [Int.mul_add]

theorem sum24_congr {f g : Fin 24 → Int} (h : ∀ i : Fin 24, f i = g i) :
    sum24 f = sum24 g := by
  unfold sum24
  simp only [h]

theorem sum24Nat_congr {f g : Fin 24 → Nat} (h : ∀ i : Fin 24, f i = g i) :
    sum24Nat f = sum24Nat g := by
  unfold sum24Nat
  simp only [h]

theorem sum24_le_sum24 {f g : Fin 24 → Int} (h : ∀ i : Fin 24, f i ≤ g i) :
    sum24 f ≤ sum24 g := by
  unfold sum24
  have h0 := h ⟨0, by omega⟩; have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩; have h3 := h ⟨3, by omega⟩
  have h4 := h ⟨4, by omega⟩; have h5 := h ⟨5, by omega⟩
  have h6 := h ⟨6, by omega⟩; have h7 := h ⟨7, by omega⟩
  have h8 := h ⟨8, by omega⟩; have h9 := h ⟨9, by omega⟩
  have h10 := h ⟨10, by omega⟩; have h11 := h ⟨11, by omega⟩
  have h12 := h ⟨12, by omega⟩; have h13 := h ⟨13, by omega⟩
  have h14 := h ⟨14, by omega⟩; have h15 := h ⟨15, by omega⟩
  have h16 := h ⟨16, by omega⟩; have h17 := h ⟨17, by omega⟩
  have h18 := h ⟨18, by omega⟩; have h19 := h ⟨19, by omega⟩
  have h20 := h ⟨20, by omega⟩; have h21 := h ⟨21, by omega⟩
  have h22 := h ⟨22, by omega⟩; have h23 := h ⟨23, by omega⟩
  omega

theorem sum24_nonneg {f : Fin 24 → Int} (h : ∀ i : Fin 24, 0 ≤ f i) :
    0 ≤ sum24 f := by
  have h0 : sum24 (fun _ => 0) = 0 := by unfold sum24; dsimp only; omega
  rw [← h0]
  exact sum24_le_sum24 h

theorem sum24_single_le {f : Fin 24 → Int} (h : ∀ j : Fin 24, 0 ≤ f j) (i : Fin 24) :
    f i ≤ sum24 f := by
  unfold sum24
  have h0 := h ⟨0, by omega⟩; have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩; have h3 := h ⟨3, by omega⟩
  have h4 := h ⟨4, by omega⟩; have h5 := h ⟨5, by omega⟩
  have h6 := h ⟨6, by omega⟩; have h7 := h ⟨7, by omega⟩
  have h8 := h ⟨8, by omega⟩; have h9 := h ⟨9, by omega⟩
  have h10 := h ⟨10, by omega⟩; have h11 := h ⟨11, by omega⟩
  have h12 := h ⟨12, by omega⟩; have h13 := h ⟨13, by omega⟩
  have h14 := h ⟨14, by omega⟩; have h15 := h ⟨15, by omega⟩
  have h16 := h ⟨16, by omega⟩; have h17 := h ⟨17, by omega⟩
  have h18 := h ⟨18, by omega⟩; have h19 := h ⟨19, by omega⟩
  have h20 := h ⟨20, by omega⟩; have h21 := h ⟨21, by omega⟩
  have h22 := h ⟨22, by omega⟩; have h23 := h ⟨23, by omega⟩
  rcases i with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
  | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => omega
  | _ + 24 => omega

/-- Hamming weight of a 24-bit Boolean vector. -/
def hammingWeight24 (w : Fin 24 → Bool) : Nat :=
  sum24Nat (fun i => if w i then 1 else 0)

/-- Pairwise bit-overlap `|supp(u) ∩ supp(v)|` of two 24-bit Boolean vectors. -/
def boolOverlap24 (u v : Fin 24 → Bool) : Nat :=
  sum24Nat (fun i => if u i && v i then 1 else 0)

/-- Two-level lower bound on `sum24 f`: if `A ≤ f i` everywhere and `B ≤ f i`
    whenever `p i = true`, then `24 * A + (B - A) * wt(p) ≤ sum24 f`. -/
theorem sum24_two_tier_bound {p : Fin 24 → Bool} {f : Fin 24 → Int} {A B : Int}
    (hA : ∀ i : Fin 24, A ≤ f i) (_hAB : A ≤ B)
    (hB : ∀ i : Fin 24, p i = true → B ≤ f i) :
    24 * A + (B - A) * (hammingWeight24 p : Int) ≤ sum24 f := by
  let g : Fin 24 → Int := fun i => A + (B - A) * (if p i then (1 : Int) else 0)
  have hpt : ∀ i : Fin 24, g i ≤ f i := by
    intro i
    dsimp only [g]
    cases hp : p i
    · have ha := hA i; simp; exact ha
    · have hb := hB i hp; simp; omega
  have hsum_g : sum24 g = 24 * A + (B - A) * (hammingWeight24 p : Int) := by
    have hg_split :
        sum24 g = sum24 (fun _ => A) + (B - A) * sum24 (fun i => if p i then (1 : Int) else 0) := by
      unfold g
      rw [sum24_add, sum24_scale]
    have hconst : sum24 (fun _ => A) = 24 * A := by unfold sum24; dsimp only; omega
    have hwt : sum24 (fun i => if p i then (1 : Int) else 0) = (hammingWeight24 p : Int) := by
      have hcast : ∀ i : Fin 24,
          (if p i then (1 : Int) else 0) = ((if p i then 1 else 0 : Nat) : Int) := by
        intro i; cases p i <;> rfl
      unfold sum24 hammingWeight24 sum24Nat
      simp only [hcast, Int.natCast_add]
    rw [hg_split, hconst, hwt]
  rw [← hsum_g]
  exact sum24_le_sum24 hpt

/-! ### Explicit `[I_12 | B]` Generator Matrix of `G_24` -/

/-- Paley-11 quadratic residue + zero indicator `{0, 1, 3, 4, 5, 9}` mod `11`. -/
def isPaley11Set (x : Nat) : Bool :=
  x == 0 || x == 1 || x == 3 || x == 4 || x == 5 || x == 9

/-- Symmetric `12 x 12` bordered Paley-11 parity block `B` satisfying `B^T = B`
    and `B * B = I_12` over `GF(2)`. -/
def golayB (r c : Fin 12) : Bool :=
  if r.val = 0 then decide (c.val ≠ 0)
  else if c.val = 0 then true
  else isPaley11Set ((22 - (r.val - 1) - (c.val - 1)) % 11)

/-- Explicit `12 x 24` systematic generator matrix `[I_12 | B]` of `G_24`. -/
def golayGenMat (r : Fin 12) (i : Fin 24) : Bool :=
  if _ : i.val < 12 then decide (i.val = r.val)
  else golayB r ⟨i.val - 12, by omega⟩

/-- Symmetry (`B^T = B`) and `GF(2)`-orthogonality (`B * B^T = I_12 mod 2`) of `golayB`. -/
theorem golay24_B_symmetric_orthogonal :
    (∀ r c : Fin 12, golayB r c = golayB c r) ∧
    (∀ r1 r2 : Fin 12,
      (sum12Nat (fun k => if golayB r1 k && golayB r2 k then 1 else 0)) % 2 =
        if r1 = r2 then 1 else 0) := by
  refine ⟨?_, ?_⟩
  · intro r c; revert r c; decide
  · intro r1 r2; revert r1 r2; decide

/-- Packed 24-bit `Nat` mask for row `r` of `[I_12 | B]`. -/
def golayRowMask (r : Fin 12) : Nat :=
  sum24Nat (fun i => if golayGenMat r i then 1 <<< i.val else 0)

theorem golayRowMask_lt (r : Fin 12) : golayRowMask r < 2 ^ 24 := by
  revert r; decide

theorem golayRowMask_testBit (r : Fin 12) (i : Fin 24) :
    (golayRowMask r).testBit i.val = golayGenMat r i := by
  revert r i; decide

/-- Prefix XOR mask of the initial `k` generator rows (`0 ≤ k ≤ 12`). -/
def golayPrefixMask (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    golayPrefixMask m k ^^^
      (if hk : k < 12 then (if m.testBit k then golayRowMask ⟨k, hk⟩ else 0) else 0)

/-- Packed 24-bit codeword mask for 12-bit message index `m : Nat`. -/
def golayMask (m : Nat) : Nat :=
  golayPrefixMask m 12

private theorem golayPrefixMask_lt (m : Nat) : ∀ k : Nat, golayPrefixMask m k < 2 ^ 24
  | 0 => by simp [golayPrefixMask]
  | k + 1 => by
    simp only [golayPrefixMask]
    apply Nat.xor_lt_two_pow (n := 24) (golayPrefixMask_lt m k)
    by_cases hk : k < 12
    · simp only [hk, ↓reduceDIte]
      cases m.testBit k
      · simp
      · exact golayRowMask_lt ⟨k, hk⟩
    · simp [hk]

theorem golayMask_lt (m : Nat) : golayMask m < 2 ^ 24 :=
  golayPrefixMask_lt m 12

/-- `BitVec 24` codeword of `G_24` for message `m : Fin 4096`. -/
def golayWordBV (m : Fin 4096) : BitVec 24 :=
  BitVec.ofNat 24 (golayMask m.val)

/-- Coordinate `i` of the `G_24` codeword for message `m : Fin 4096`. -/
def golayBit (m : Fin 4096) (i : Fin 24) : Bool :=
  (golayMask m.val).testBit i.val

/-- `{0, 1}` integer embedding of `golayBit`. -/
def golayInt (m : Fin 4096) (i : Fin 24) : Int :=
  if golayBit m i then 1 else 0

theorem golayWordBV_getLsbD (m : Fin 4096) (i : Fin 24) :
    (golayWordBV m).getLsbD i.val = golayBit m i := by
  unfold golayWordBV golayBit
  rw [BitVec.getLsbD_ofNat]
  simp [i.isLt]

/-- Bitwise XOR on 12-bit messages `Fin 4096`. -/
def xor12 (m1 m2 : Fin 4096) : Fin 4096 :=
  ⟨m1.val ^^^ m2.val, Nat.xor_lt_two_pow (n := 12) m1.isLt m2.isLt⟩

private theorem ite_xor_mask (a b : Bool) (M : Nat) :
    (if xor a b then M else 0) = (if a then M else 0) ^^^ (if b then M else 0) := by
  cases a <;> cases b <;> simp

private theorem nat_xor_swap4 (a b c d : Nat) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> cases d.testBit k <;> rfl

private theorem golayPrefixMask_xor (a b : Nat) :
    ∀ k : Nat, golayPrefixMask (a ^^^ b) k = golayPrefixMask a k ^^^ golayPrefixMask b k
  | 0 => by simp [golayPrefixMask]
  | k + 1 => by
    simp only [golayPrefixMask, golayPrefixMask_xor a b k, Nat.testBit_xor]
    by_cases hk : k < 12
    · simp only [hk, ↓reduceDIte, ite_xor_mask]
      exact nat_xor_swap4 _ _ _ _
    · simp [hk]

theorem golayMask_xor (a b : Nat) :
    golayMask (a ^^^ b) = golayMask a ^^^ golayMask b :=
  golayPrefixMask_xor a b 12

theorem golay24_linear (m1 m2 : Fin 4096) (i : Fin 24) :
    golayBit (xor12 m1 m2) i = xor (golayBit m1 i) (golayBit m2 i) := by
  unfold golayBit xor12
  dsimp only
  rw [golayMask_xor, Nat.testBit_xor]

theorem golay24_zero (i : Fin 24) : golayBit ⟨0, by decide⟩ i = false := by
  revert i; decide

theorem golay24_all_ones (i : Fin 24) : golayBit ⟨4095, by decide⟩ i = true := by
  revert i; decide

/-! ### Fast 12-Bit Packing & Systematic Left-Inverse (`< 10ms`) -/

/-- Recursive `k`-bit Boolean-to-`Nat` packer (`0 ≤ k ≤ 12`). -/
def packBitsAux (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => (if f 0 then 1 else 0) + 2 * packBitsAux (fun j => f (j + 1)) k

private theorem packBitsAux_lt : ∀ (k : Nat) (f : Nat → Bool), packBitsAux f k < 2 ^ k
  | 0, _ => by simp [packBitsAux]
  | k + 1, f => by
    simp only [packBitsAux]
    have ih := packBitsAux_lt k (fun j => f (j + 1))
    have hb : (if f 0 then 1 else 0) ≤ 1 := by cases f 0 <;> simp
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    omega

private theorem bit0_add_two_mul (b : Bool) (x : Nat) :
    ((if b then 1 else 0) + 2 * x).testBit 0 = b := by
  unfold Nat.testBit
  rw [Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
  cases b <;> simp <;> omega

private theorem bitSucc_add_two_mul (b : Bool) (x j : Nat) :
    ((if b then 1 else 0) + 2 * x).testBit (j + 1) = x.testBit j := by
  rw [Nat.testBit_succ]
  have hdiv : ((if b then 1 else 0) + 2 * x) / 2 = x := by cases b <;> simp <;> omega
  rw [hdiv]

private theorem packBitsAux_testBit :
    ∀ (k : Nat) (f : Nat → Bool) (j : Nat), j < k →
      (packBitsAux f k).testBit j = f j
  | 0, _, _, hj => by omega
  | k + 1, f, 0, _ => by
    simp only [packBitsAux]
    exact bit0_add_two_mul (f 0) _
  | k + 1, f, j + 1, hj => by
    simp only [packBitsAux]
    rw [bitSucc_add_two_mul]
    exact packBitsAux_testBit k (fun t => f (t + 1)) j (by omega)

/-- Systematic decoder extracting the 12 message bits from coordinates `0..11`. -/
def golayDecode12 (w : Fin 24 → Bool) : Fin 4096 :=
  ⟨packBitsAux (fun j => if hj : j < 24 then w ⟨j, hj⟩ else false) 12,
   by have h := packBitsAux_lt 12 (fun j => if hj : j < 24 then w ⟨j, hj⟩ else false); exact h⟩

theorem golayDecode12_testBit (w : Fin 24 → Bool) (r : Fin 12) :
    (golayDecode12 w).val.testBit r.val = w ⟨r.val, by omega⟩ := by
  unfold golayDecode12
  dsimp only
  rw [packBitsAux_testBit 12 _ r.val r.isLt]
  have hr24 : r.val < 24 := by omega
  simp [hr24]

private theorem golayPrefix_systematic_left (m : Nat) (r : Fin 12) :
    ∀ k : Nat, (golayPrefixMask m k).testBit r.val = (decide (r.val < k) && m.testBit r.val)
  | 0 => by simp [golayPrefixMask]
  | k + 1 => by
    simp only [golayPrefixMask, Nat.testBit_xor, golayPrefix_systematic_left m r k]
    by_cases hk : k < 12
    · simp only [hk, ↓reduceDIte]
      have hite :
          (if m.testBit k then golayRowMask ⟨k, hk⟩ else 0).testBit r.val =
            (m.testBit k && decide (r.val = k)) := by
        cases m.testBit k
        · simp
        · simp only [↓reduceIte, Bool.true_and]
          have ht := golayRowMask_testBit ⟨k, hk⟩ ⟨r.val, by omega⟩
          unfold golayGenMat at ht
          have hr12 : r.val < 12 := r.isLt
          simp only [hr12, ↓reduceDIte] at ht
          exact ht
      rw [hite]
      by_cases hrk : r.val < k
      · have hne : r.val ≠ k := by omega
        have hlt1 : r.val < k + 1 := by omega
        simp [hrk, hne, hlt1]
      · by_cases hreq : r.val = k
        · subst hreq
          have hlt1 : r.val < r.val + 1 := by omega
          simp [hrk, hlt1]
        · have hnot1 : ¬ (r.val < k + 1) := by omega
          simp [hrk, hreq, hnot1]
    · have hrk : r.val < k := by omega
      have hlt1 : r.val < k + 1 := by omega
      simp [hk, hrk, hlt1]

theorem golayBit_systematic_left (m : Fin 4096) (r : Fin 12) :
    golayBit m ⟨r.val, by omega⟩ = m.val.testBit r.val := by
  unfold golayBit golayMask
  rw [golayPrefix_systematic_left m.val r 12]
  simp [r.isLt]

theorem golayDecode12_left_inv (m : Fin 4096) :
    golayDecode12 (golayBit m) = m := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 12
  · have ht := golayDecode12_testBit (golayBit m) ⟨k, hk⟩
    dsimp only at ht
    rw [ht, golayBit_systematic_left m ⟨k, hk⟩]
  · have h1 : (golayDecode12 (golayBit m)).val < 2 ^ 12 := (golayDecode12 (golayBit m)).isLt
    have h2 : m.val < 2 ^ 12 := m.isLt
    have hpow : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- Exact `GF(2)`-linearity and `4,096` distinct codewords in `G_24`. -/
theorem golay24_distinct_4096 :
    (List.finRange 4096).length = 4096 ∧
    (∀ m1 m2 : Fin 4096, (∀ i : Fin 24, golayBit m1 i = golayBit m2 i) → m1 = m2) ∧
    (∀ m1 m2 : Fin 4096, ∀ i : Fin 24,
      golayBit (xor12 m1 m2) i = xor (golayBit m1 i) (golayBit m2 i)) := by
  refine ⟨List.length_finRange, ?_, golay24_linear⟩
  intro m1 m2 h
  have hf : golayBit m1 = golayBit m2 := funext h
  have h1 := golayDecode12_left_inv m1
  have h2 := golayDecode12_left_inv m2
  rw [hf] at h1
  rw [← h1, h2]

/-! ### Algebraic Proofs of Doubly-Evenness and Self-Duality -/

private theorem bool_xor_wt_step (a b : Bool) :
    (if xor a b then 1 else 0) + 2 * (if a && b then 1 else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> rfl

theorem boolOverlap24_wt_identity (u v : Fin 24 → Bool) :
    hammingWeight24 (fun i => xor (u i) (v i)) + 2 * boolOverlap24 u v =
      hammingWeight24 u + hammingWeight24 v := by
  unfold hammingWeight24 boolOverlap24 sum24Nat
  dsimp only
  have s0 := bool_xor_wt_step (u ⟨0, by omega⟩) (v ⟨0, by omega⟩)
  have s1 := bool_xor_wt_step (u ⟨1, by omega⟩) (v ⟨1, by omega⟩)
  have s2 := bool_xor_wt_step (u ⟨2, by omega⟩) (v ⟨2, by omega⟩)
  have s3 := bool_xor_wt_step (u ⟨3, by omega⟩) (v ⟨3, by omega⟩)
  have s4 := bool_xor_wt_step (u ⟨4, by omega⟩) (v ⟨4, by omega⟩)
  have s5 := bool_xor_wt_step (u ⟨5, by omega⟩) (v ⟨5, by omega⟩)
  have s6 := bool_xor_wt_step (u ⟨6, by omega⟩) (v ⟨6, by omega⟩)
  have s7 := bool_xor_wt_step (u ⟨7, by omega⟩) (v ⟨7, by omega⟩)
  have s8 := bool_xor_wt_step (u ⟨8, by omega⟩) (v ⟨8, by omega⟩)
  have s9 := bool_xor_wt_step (u ⟨9, by omega⟩) (v ⟨9, by omega⟩)
  have s10 := bool_xor_wt_step (u ⟨10, by omega⟩) (v ⟨10, by omega⟩)
  have s11 := bool_xor_wt_step (u ⟨11, by omega⟩) (v ⟨11, by omega⟩)
  have s12 := bool_xor_wt_step (u ⟨12, by omega⟩) (v ⟨12, by omega⟩)
  have s13 := bool_xor_wt_step (u ⟨13, by omega⟩) (v ⟨13, by omega⟩)
  have s14 := bool_xor_wt_step (u ⟨14, by omega⟩) (v ⟨14, by omega⟩)
  have s15 := bool_xor_wt_step (u ⟨15, by omega⟩) (v ⟨15, by omega⟩)
  have s16 := bool_xor_wt_step (u ⟨16, by omega⟩) (v ⟨16, by omega⟩)
  have s17 := bool_xor_wt_step (u ⟨17, by omega⟩) (v ⟨17, by omega⟩)
  have s18 := bool_xor_wt_step (u ⟨18, by omega⟩) (v ⟨18, by omega⟩)
  have s19 := bool_xor_wt_step (u ⟨19, by omega⟩) (v ⟨19, by omega⟩)
  have s20 := bool_xor_wt_step (u ⟨20, by omega⟩) (v ⟨20, by omega⟩)
  have s21 := bool_xor_wt_step (u ⟨21, by omega⟩) (v ⟨21, by omega⟩)
  have s22 := bool_xor_wt_step (u ⟨22, by omega⟩) (v ⟨22, by omega⟩)
  have s23 := bool_xor_wt_step (u ⟨23, by omega⟩) (v ⟨23, by omega⟩)
  omega

private theorem bool_overlap_xor_mod2_step (a b c : Bool) :
    ((if xor a b && c then 1 else 0) + (if a && c then 1 else 0) + (if b && c then 1 else 0)) % 2 = 0 := by
  cases a <;> cases b <;> cases c <;> rfl

theorem boolOverlap24_xor_left_mod2 (u v w : Fin 24 → Bool) :
    boolOverlap24 (fun i => xor (u i) (v i)) w % 2 =
      (boolOverlap24 u w + boolOverlap24 v w) % 2 := by
  unfold boolOverlap24 sum24Nat
  dsimp only
  have s0 := bool_overlap_xor_mod2_step (u ⟨0, by omega⟩) (v ⟨0, by omega⟩) (w ⟨0, by omega⟩)
  have s1 := bool_overlap_xor_mod2_step (u ⟨1, by omega⟩) (v ⟨1, by omega⟩) (w ⟨1, by omega⟩)
  have s2 := bool_overlap_xor_mod2_step (u ⟨2, by omega⟩) (v ⟨2, by omega⟩) (w ⟨2, by omega⟩)
  have s3 := bool_overlap_xor_mod2_step (u ⟨3, by omega⟩) (v ⟨3, by omega⟩) (w ⟨3, by omega⟩)
  have s4 := bool_overlap_xor_mod2_step (u ⟨4, by omega⟩) (v ⟨4, by omega⟩) (w ⟨4, by omega⟩)
  have s5 := bool_overlap_xor_mod2_step (u ⟨5, by omega⟩) (v ⟨5, by omega⟩) (w ⟨5, by omega⟩)
  have s6 := bool_overlap_xor_mod2_step (u ⟨6, by omega⟩) (v ⟨6, by omega⟩) (w ⟨6, by omega⟩)
  have s7 := bool_overlap_xor_mod2_step (u ⟨7, by omega⟩) (v ⟨7, by omega⟩) (w ⟨7, by omega⟩)
  have s8 := bool_overlap_xor_mod2_step (u ⟨8, by omega⟩) (v ⟨8, by omega⟩) (w ⟨8, by omega⟩)
  have s9 := bool_overlap_xor_mod2_step (u ⟨9, by omega⟩) (v ⟨9, by omega⟩) (w ⟨9, by omega⟩)
  have s10 := bool_overlap_xor_mod2_step (u ⟨10, by omega⟩) (v ⟨10, by omega⟩) (w ⟨10, by omega⟩)
  have s11 := bool_overlap_xor_mod2_step (u ⟨11, by omega⟩) (v ⟨11, by omega⟩) (w ⟨11, by omega⟩)
  have s12 := bool_overlap_xor_mod2_step (u ⟨12, by omega⟩) (v ⟨12, by omega⟩) (w ⟨12, by omega⟩)
  have s13 := bool_overlap_xor_mod2_step (u ⟨13, by omega⟩) (v ⟨13, by omega⟩) (w ⟨13, by omega⟩)
  have s14 := bool_overlap_xor_mod2_step (u ⟨14, by omega⟩) (v ⟨14, by omega⟩) (w ⟨14, by omega⟩)
  have s15 := bool_overlap_xor_mod2_step (u ⟨15, by omega⟩) (v ⟨15, by omega⟩) (w ⟨15, by omega⟩)
  have s16 := bool_overlap_xor_mod2_step (u ⟨16, by omega⟩) (v ⟨16, by omega⟩) (w ⟨16, by omega⟩)
  have s17 := bool_overlap_xor_mod2_step (u ⟨17, by omega⟩) (v ⟨17, by omega⟩) (w ⟨17, by omega⟩)
  have s18 := bool_overlap_xor_mod2_step (u ⟨18, by omega⟩) (v ⟨18, by omega⟩) (w ⟨18, by omega⟩)
  have s19 := bool_overlap_xor_mod2_step (u ⟨19, by omega⟩) (v ⟨19, by omega⟩) (w ⟨19, by omega⟩)
  have s20 := bool_overlap_xor_mod2_step (u ⟨20, by omega⟩) (v ⟨20, by omega⟩) (w ⟨20, by omega⟩)
  have s21 := bool_overlap_xor_mod2_step (u ⟨21, by omega⟩) (v ⟨21, by omega⟩) (w ⟨21, by omega⟩)
  have s22 := bool_overlap_xor_mod2_step (u ⟨22, by omega⟩) (v ⟨22, by omega⟩) (w ⟨22, by omega⟩)
  have s23 := bool_overlap_xor_mod2_step (u ⟨23, by omega⟩) (v ⟨23, by omega⟩) (w ⟨23, by omega⟩)
  omega

theorem boolOverlap24_comm (u v : Fin 24 → Bool) :
    boolOverlap24 u v = boolOverlap24 v u := by
  unfold boolOverlap24
  apply sum24Nat_congr
  intro i
  rw [Bool.and_comm]

private theorem boolOverlap24_zero_left (w : Fin 24 → Bool) :
    boolOverlap24 (fun _ => false) w = 0 := by
  unfold boolOverlap24 sum24Nat; simp

private theorem boolOverlap24_zero_right (u : Fin 24 → Bool) :
    boolOverlap24 u (fun _ => false) = 0 := by
  unfold boolOverlap24 sum24Nat; simp

private theorem hammingWeight24_zero :
    hammingWeight24 (fun _ => false) = 0 := by
  unfold hammingWeight24 sum24Nat; simp

private theorem golayGenMat_rows_doubly_even_and_orth :
    (∀ r : Fin 12, hammingWeight24 (golayGenMat r) % 4 = 0) ∧
    (∀ r1 r2 : Fin 12, boolOverlap24 (golayGenMat r1) (golayGenMat r2) % 2 = 0) := by
  refine ⟨?_, ?_⟩
  · intro r; revert r; decide
  · intro r1 r2; revert r1 r2; decide

private theorem golayPrefix_orth_word (m1 : Nat) (w : Fin 24 → Bool)
    (hw : ∀ r : Fin 12, boolOverlap24 (golayGenMat r) w % 2 = 0) :
    ∀ k : Nat, boolOverlap24 (fun i => (golayPrefixMask m1 k).testBit i.val) w % 2 = 0
  | 0 => by
    simp only [golayPrefixMask, Nat.zero_testBit, boolOverlap24_zero_left]
  | k + 1 => by
    have ih := golayPrefix_orth_word m1 w hw k
    have hfun :
        (fun i : Fin 24 => (golayPrefixMask m1 (k + 1)).testBit i.val) =
        (fun i : Fin 24 =>
          xor ((golayPrefixMask m1 k).testBit i.val)
              ((if hk : k < 12 then (if m1.testBit k then golayRowMask ⟨k, hk⟩ else 0) else 0).testBit i.val)) := by
      funext i; simp only [golayPrefixMask, Nat.testBit_xor]
    rw [hfun, boolOverlap24_xor_left_mod2]
    have hterm :
        boolOverlap24
          (fun i => (if hk : k < 12 then (if m1.testBit k then golayRowMask ⟨k, hk⟩ else 0) else 0).testBit i.val)
          w % 2 = 0 := by
      by_cases hk : k < 12
      · simp only [hk, ↓reduceDIte]
        cases m1.testBit k
        · simp [boolOverlap24_zero_left]
        · simp only [↓reduceIte]
          have hrow : (fun i : Fin 24 => (golayRowMask ⟨k, hk⟩).testBit i.val) = golayGenMat ⟨k, hk⟩ := by
            funext i; exact golayRowMask_testBit ⟨k, hk⟩ i
          rw [hrow, hw ⟨k, hk⟩]
      · simp [hk, boolOverlap24_zero_left]
    omega

private theorem golayBit_orth_row (m : Fin 4096) (r : Fin 12) :
    boolOverlap24 (golayBit m) (golayGenMat r) % 2 = 0 :=
  golayPrefix_orth_word m.val (golayGenMat r)
    (fun s => golayGenMat_rows_doubly_even_and_orth.2 s r) 12

private theorem golayPrefix_doubly_even (m : Nat) :
    ∀ k : Nat, hammingWeight24 (fun i => (golayPrefixMask m k).testBit i.val) % 4 = 0
  | 0 => by
    simp only [golayPrefixMask, Nat.zero_testBit, hammingWeight24_zero]
  | k + 1 => by
    have ih := golayPrefix_doubly_even m k
    let u : Fin 24 → Bool := fun i => (golayPrefixMask m k).testBit i.val
    let v : Fin 24 → Bool :=
      fun i => (if hk : k < 12 then (if m.testBit k then golayRowMask ⟨k, hk⟩ else 0) else 0).testBit i.val
    have hfun : (fun i : Fin 24 => (golayPrefixMask m (k + 1)).testBit i.val) =
        (fun i => xor (u i) (v i)) := by
      funext i; simp only [golayPrefixMask, Nat.testBit_xor]; rfl
    rw [hfun]
    have hid := boolOverlap24_wt_identity u v
    have hv_wt_orth : hammingWeight24 v % 4 = 0 ∧ boolOverlap24 u v % 2 = 0 := by
      dsimp only [u, v]
      by_cases hk : k < 12
      · simp only [hk, ↓reduceDIte]
        cases m.testBit k
        · simp [hammingWeight24_zero, boolOverlap24_zero_right]
        · simp only [↓reduceIte]
          have hrow : (fun i : Fin 24 => (golayRowMask ⟨k, hk⟩).testBit i.val) = golayGenMat ⟨k, hk⟩ := by
            funext i; exact golayRowMask_testBit ⟨k, hk⟩ i
          rw [hrow]
          exact ⟨golayGenMat_rows_doubly_even_and_orth.1 ⟨k, hk⟩,
                 golayPrefix_orth_word m (golayGenMat ⟨k, hk⟩)
                   (fun s => golayGenMat_rows_doubly_even_and_orth.2 s ⟨k, hk⟩) k⟩
      · simp [hk, hammingWeight24_zero, boolOverlap24_zero_right]
    have hu4 : hammingWeight24 u % 4 = 0 := ih
    omega

/-- **Doubly-Even Theorem:** Every codeword of `G_24` has Hamming weight divisible by `4`. -/
theorem golay24_doubly_even (m : Fin 4096) :
    hammingWeight24 (golayBit m) % 4 = 0 :=
  golayPrefix_doubly_even m.val 12

/-- Pairwise self-orthogonality of all `4,096` codewords in `G_24`. -/
theorem golay24_pairwise_orthogonal (m1 m2 : Fin 4096) :
    boolOverlap24 (golayBit m1) (golayBit m2) % 2 = 0 := by
  have hw : ∀ r : Fin 12, boolOverlap24 (golayGenMat r) (golayBit m2) % 2 = 0 := by
    intro r; rw [boolOverlap24_comm]; exact golayBit_orth_row m2 r
  exact golayPrefix_orth_word m1.val (golayBit m2) hw 12

/-- Basis message `2^r` selecting row `r` of `[I_12 | B]`. -/
def rowMsg12 (r : Fin 12) : Fin 4096 :=
  ⟨1 <<< r.val, by revert r; decide⟩

theorem golayBit_rowMsg12 (r : Fin 12) (i : Fin 24) :
    golayBit (rowMsg12 r) i = golayGenMat r i := by
  revert r i; decide

/-- **Exact Self-Duality of `G_24` (`G_24^⊥ = G_24`):**
    1. Every pair of codewords in `G_24` has even overlap (`G_24 ⊆ G_24^⊥`).
    2. A 24-bit vector `w` has even overlap with every codeword of `G_24` if and only if
       `w` is itself a codeword of `G_24` (`w = golayBit (golayDecode12 w)`). -/
theorem golay24_self_dual :
    (∀ m1 m2 : Fin 4096, boolOverlap24 (golayBit m1) (golayBit m2) % 2 = 0) ∧
    (∀ w : Fin 24 → Bool,
      (∀ m : Fin 4096, boolOverlap24 w (golayBit m) % 2 = 0) ↔
      (∃ m : Fin 4096, ∀ i : Fin 24, w i = golayBit m i)) := by
  refine ⟨golay24_pairwise_orthogonal, ?_⟩
  intro w
  constructor
  · intro horth
    let m := golayDecode12 w
    refine ⟨m, ?_⟩
    let d : Fin 24 → Bool := fun i => xor (w i) (golayBit m i)
    have hd_left : ∀ r : Fin 12, d ⟨r.val, by omega⟩ = false := by
      intro r
      unfold d
      rw [golayBit_systematic_left m r, golayDecode12_testBit w r]
      cases w ⟨r.val, by omega⟩ <;> rfl
    have hd_orth_row : ∀ r : Fin 12, boolOverlap24 d (golayGenMat r) % 2 = 0 := by
      intro r
      have h1 := horth (rowMsg12 r)
      have h2 := golay24_pairwise_orthogonal m (rowMsg12 r)
      have hrow : golayBit (rowMsg12 r) = golayGenMat r := funext (golayBit_rowMsg12 r)
      rw [hrow] at h1 h2
      unfold d
      have hx := boolOverlap24_xor_left_mod2 w (golayBit m) (golayGenMat r)
      omega
    -- Prove every d[12 + c] = false directly from B^2 = I_12 mod 2 (`golay24_B_symmetric_orthogonal`)!
    have hBu_zero : ∀ r : Fin 12,
        (sum12Nat (fun k => if d ⟨12 + k.val, by omega⟩ && golayB r k then 1 else 0)) % 2 = 0 := by
      intro r
      have ho := hd_orth_row r
      have heq_sum :
          boolOverlap24 d (golayGenMat r) =
          sum12Nat (fun k => if d ⟨12 + k.val, by omega⟩ && golayB r k then 1 else 0) := by
        unfold boolOverlap24 sum24Nat sum12Nat golayGenMat
        dsimp only
        simp only [hd_left ⟨0, by decide⟩, hd_left ⟨1, by decide⟩, hd_left ⟨2, by decide⟩,
                   hd_left ⟨3, by decide⟩, hd_left ⟨4, by decide⟩, hd_left ⟨5, by decide⟩,
                   hd_left ⟨6, by decide⟩, hd_left ⟨7, by decide⟩, hd_left ⟨8, by decide⟩,
                   hd_left ⟨9, by decide⟩, hd_left ⟨10, by decide⟩, hd_left ⟨11, by decide⟩]
        simp
      rw [← heq_sum]
      exact ho
    have hd_right : ∀ c : Fin 12, d ⟨12 + c.val, by omega⟩ = false := by
      intro c
      have hmul_c :
          (sum12Nat (fun r =>
            (if golayB c r then 1 else 0) *
              sum12Nat (fun k => if d ⟨12 + k.val, by omega⟩ && golayB r k then 1 else 0))) % 2 = 0 := by
        have hzero12 : sum12Nat (fun _ => 0) % 2 = 0 := by unfold sum12Nat; rfl
        conv => rhs; rw [← hzero12]
        apply sum12Nat_mod2_congr
        intro r
        rw [Nat.mul_mod, hBu_zero r]; simp
      have hswap :
          sum12Nat (fun r =>
            (if golayB c r then 1 else 0) *
              sum12Nat (fun k => if d ⟨12 + k.val, by omega⟩ && golayB r k then 1 else 0)) =
          sum12Nat (fun k =>
            (if d ⟨12 + k.val, by omega⟩ then 1 else 0) *
              sum12Nat (fun r => if golayB c r && golayB r k then 1 else 0)) := by
        have hcell : ∀ (r k : Fin 12),
            (if golayB c r then 1 else 0) * (if d ⟨12 + k.val, by omega⟩ && golayB r k then 1 else 0) =
            (if d ⟨12 + k.val, by omega⟩ then 1 else 0) * (if golayB c r && golayB r k then 1 else 0) := by
          intro r k
          cases golayB c r <;> cases d ⟨12 + k.val, by omega⟩ <;> cases golayB r k <;> rfl
        have hlhs :
            sum12Nat (fun r =>
              (if golayB c r then 1 else 0) *
                sum12Nat (fun k => if d ⟨12 + k.val, by omega⟩ && golayB r k then 1 else 0)) =
            sum12Nat (fun r => sum12Nat (fun k =>
              (if d ⟨12 + k.val, by omega⟩ then 1 else 0) * (if golayB c r && golayB r k then 1 else 0))) := by
          apply sum12Nat_congr; intro r
          rw [sum12Nat_mul_left]
          apply sum12Nat_congr; intro k
          exact hcell r k
        rw [hlhs, sum12Nat_swap]
        apply sum12Nat_congr; intro k
        rw [sum12Nat_mul_left]
      rw [hswap] at hmul_c
      have horthB : ∀ k : Fin 12,
          (sum12Nat (fun r => if golayB c r && golayB r k then 1 else 0)) % 2 =
            if c = k then 1 else 0 := by
        intro k
        have hsym : (fun r : Fin 12 => if golayB c r && golayB r k then 1 else 0) =
            (fun r : Fin 12 => if golayB c r && golayB k r then 1 else 0) := by
          funext r; rw [golay24_B_symmetric_orthogonal.1 r k]
        rw [hsym]
        exact golay24_B_symmetric_orthogonal.2 c k
      have hsum_mod2 :
          (sum12Nat (fun k =>
            (if d ⟨12 + k.val, by omega⟩ then 1 else 0) *
              sum12Nat (fun r => if golayB c r && golayB r k then 1 else 0))) % 2 =
          (sum12Nat (fun k => if c = k then (if d ⟨12 + k.val, by omega⟩ then 1 else 0) else 0)) % 2 := by
        apply sum12Nat_mod2_congr
        intro k
        rw [Nat.mul_mod, horthB k]
        by_cases hck : c = k
        · subst hck; cases d ⟨12 + c.val, by omega⟩ <;> simp
        · simp [hck]
      rw [hsum_mod2, sum12Nat_delta c (fun k => if d ⟨12 + k.val, by omega⟩ then 1 else 0)] at hmul_c
      cases hd_c : d ⟨12 + c.val, by omega⟩
      · rfl
      · simp [hd_c] at hmul_c
    have hd_zero : ∀ i : Fin 24, d i = false := by
      intro i
      by_cases hlt : i.val < 12
      · exact hd_left ⟨i.val, hlt⟩
      · let c : Fin 12 := ⟨i.val - 12, by omega⟩
        have hi_eq : i = ⟨12 + c.val, by omega⟩ := by apply Fin.ext; dsimp [c]; omega
        rw [hi_eq, hd_right c]
    intro i
    have hdi := hd_zero i
    unfold d at hdi
    cases hw_i : w i <;> cases hg_i : golayBit m i <;> simp_all
  · rintro ⟨m, hm⟩ m2
    have hfun : w = golayBit m := funext hm
    rw [hfun]
    exact golay24_pairwise_orthogonal m m2

/-! ### Exact Weight Enumerator and Minimum Nonzero Hamming Weight `= 8` -/

/-- Exact weight-distribution accumulator over `G_24`. -/
structure GolayWeightCounts where
  w0 : Nat
  w8 : Nat
  w12 : Nat
  w16 : Nat
  w24 : Nat
  other : Nat
  deriving Repr, DecidableEq

def addCounts (a b : GolayWeightCounts) : GolayWeightCounts :=
  { w0 := a.w0 + b.w0
    w8 := a.w8 + b.w8
    w12 := a.w12 + b.w12
    w16 := a.w16 + b.w16
    w24 := a.w24 + b.w24
    other := a.other + b.other }

def singleWeightCount (wt : Nat) : GolayWeightCounts :=
  if wt == 0 then ⟨1, 0, 0, 0, 0, 0⟩
  else if wt == 8 then ⟨0, 1, 0, 0, 0, 0⟩
  else if wt == 12 then ⟨0, 0, 1, 0, 0, 0⟩
  else if wt == 16 then ⟨0, 0, 0, 1, 0, 0⟩
  else if wt == 24 then ⟨0, 0, 0, 0, 1, 0⟩
  else ⟨0, 0, 0, 0, 0, 1⟩

/-- Fast 24-bit popcount via bitwise shift-and-mask. -/
def fastPop24 (mask : Nat) : Nat :=
  (mask &&& 1) + ((mask >>> 1) &&& 1) + ((mask >>> 2) &&& 1) + ((mask >>> 3) &&& 1) +
  ((mask >>> 4) &&& 1) + ((mask >>> 5) &&& 1) + ((mask >>> 6) &&& 1) + ((mask >>> 7) &&& 1) +
  ((mask >>> 8) &&& 1) + ((mask >>> 9) &&& 1) + ((mask >>> 10) &&& 1) + ((mask >>> 11) &&& 1) +
  ((mask >>> 12) &&& 1) + ((mask >>> 13) &&& 1) + ((mask >>> 14) &&& 1) + ((mask >>> 15) &&& 1) +
  ((mask >>> 16) &&& 1) + ((mask >>> 17) &&& 1) + ((mask >>> 18) &&& 1) + ((mask >>> 19) &&& 1) +
  ((mask >>> 20) &&& 1) + ((mask >>> 21) &&& 1) + ((mask >>> 22) &&& 1) + ((mask >>> 23) &&& 1)

private theorem shift_and_one_eq_testBit (mask k : Nat) :
    ((mask >>> k) &&& 1) = if mask.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod]
  unfold Nat.testBit
  rw [Nat.and_comm, Nat.and_one_is_mod]
  by_cases h : (mask >>> k) % 2 = 1
  · simp [h]
  · have h0 : (mask >>> k) % 2 = 0 := by omega
    simp [h0]

theorem fastPop24_eq_hammingWeight24 (mask : Nat) :
    fastPop24 mask = hammingWeight24 (fun i => mask.testBit i.val) := by
  unfold fastPop24 hammingWeight24 sum24Nat
  have s0 := shift_and_one_eq_testBit mask 0
  rw [Nat.shiftRight_zero] at s0
  rw [s0,
      shift_and_one_eq_testBit mask 1, shift_and_one_eq_testBit mask 2,
      shift_and_one_eq_testBit mask 3, shift_and_one_eq_testBit mask 4,
      shift_and_one_eq_testBit mask 5, shift_and_one_eq_testBit mask 6,
      shift_and_one_eq_testBit mask 7, shift_and_one_eq_testBit mask 8,
      shift_and_one_eq_testBit mask 9, shift_and_one_eq_testBit mask 10,
      shift_and_one_eq_testBit mask 11, shift_and_one_eq_testBit mask 12,
      shift_and_one_eq_testBit mask 13, shift_and_one_eq_testBit mask 14,
      shift_and_one_eq_testBit mask 15, shift_and_one_eq_testBit mask 16,
      shift_and_one_eq_testBit mask 17, shift_and_one_eq_testBit mask 18,
      shift_and_one_eq_testBit mask 19, shift_and_one_eq_testBit mask 20,
      shift_and_one_eq_testBit mask 21, shift_and_one_eq_testBit mask 22,
      shift_and_one_eq_testBit mask 23]

/-- Depth-`d` binary tree computing exact weight counts across `G_24`. -/
def golayEnumTree : Nat → Nat → GolayWeightCounts
  | 0, acc => singleWeightCount (fastPop24 acc)
  | d + 1, acc =>
    let row := if h : d < 12 then golayRowMask ⟨d, h⟩ else 0
    addCounts (golayEnumTree d acc) (golayEnumTree d (acc ^^^ row))

/-- Direct binary-tree minimum-weight check indexed by `m` (`2^12 = 4,096` leaves). -/
def golayDirectMinWtTree : Nat → Nat → Bool
  | 0, m => (m == 0) || decide (8 ≤ fastPop24 (golayMask m))
  | d + 1, m => golayDirectMinWtTree d (2 * m) && golayDirectMinWtTree d (2 * m + 1)

private theorem golayDirectMinWtTree_sound :
    ∀ (d m0 : Nat), golayDirectMinWtTree d m0 = true →
      ∀ j : Nat, j < 2 ^ d →
        let m := m0 * 2 ^ d + j;
        m = 0 ∨ 8 ≤ fastPop24 (golayMask m)
  | 0, m0, h, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [golayDirectMinWtTree, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    dsimp only
    have heq : m0 * 2 ^ 0 + 0 = m0 := by omega
    rw [heq]
    exact h
  | d + 1, m0, h, j, hj => by
    simp only [golayDirectMinWtTree, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    dsimp only
    by_cases hlt : j < 2 ^ d
    · have ih := golayDirectMinWtTree_sound d (2 * m0) h.1 j hlt
      dsimp only at ih
      have heq : 2 * m0 * 2 ^ d + j = m0 * 2 ^ (d + 1) + j := by rw [hpow]; ac_rfl
      rw [← heq]; exact ih
    · have hj' : j - 2 ^ d < 2 ^ d := by omega
      have ih := golayDirectMinWtTree_sound d (2 * m0 + 1) h.2 (j - 2 ^ d) hj'
      dsimp only at ih
      have hm1 : (2 * m0 + 1) * 2 ^ d = 2 * (m0 * 2 ^ d) + 2 ^ d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      have hm2 : m0 * 2 ^ (d + 1) = 2 * (m0 * 2 ^ d) := by rw [hpow]; ac_rfl
      have heq : (2 * m0 + 1) * 2 ^ d + (j - 2 ^ d) = m0 * 2 ^ (d + 1) + j := by
        rw [hm1, hm2]; omega
      rw [← heq]; exact ih

/-- Exact weight enumerator of `G_24`: `(w0, w8, w12, w16, w24, other) = (1, 759, 2576, 759, 1, 0)`. -/
theorem golay24_weight_enumerator :
    golayEnumTree 12 0 = ⟨1, 759, 2576, 759, 1, 0⟩ := by
  decide

/-- **Exact Minimum Nonzero Hamming Weight `= 8` of `G_24` (`[24, 12, 8]_2`):**
    Every nonzero codeword `m : Fin 4096` (`m.val ≠ 0`) has Hamming weight `≥ 8`,
    and weight `8` is attained (`m = 2`, weight `= 8`). -/
theorem golay24_min_weight_eight :
    (∀ m : Fin 4096, m.val ≠ 0 → 8 ≤ hammingWeight24 (golayBit m)) ∧
    (∃ m : Fin 4096, m.val ≠ 0 ∧ hammingWeight24 (golayBit m) = 8) := by
  constructor
  · have htree : golayDirectMinWtTree 12 0 = true := by decide
    have hsound := golayDirectMinWtTree_sound 12 0 htree
    intro m hm
    have hj : m.val < 2 ^ 12 := m.isLt
    have hres := hsound m.val hj
    dsimp only at hres
    have heq : 0 * 2 ^ 12 + m.val = m.val := by omega
    rw [heq] at hres
    rcases hres with h0 | h8
    · exact absurd h0 hm
    · rw [fastPop24_eq_hammingWeight24] at h8
      exact h8
  · refine ⟨⟨2, by decide⟩, by decide, ?_⟩
    decide

/-! ### Pair-Swap Involution Automorphism `τ : k ↔ k + 12` of `G_24` -/

/-- Fixed-point-free involution `k ↔ k + 12` swapping left and right halves of `Fin 24`. -/
def swapHalf24 (w : Fin 24 → Bool) (i : Fin 24) : Bool :=
  if _ : i.val < 12 then w ⟨i.val + 12, by omega⟩
  else w ⟨i.val - 12, by omega⟩

private theorem boolOverlap24_swapHalf (a b : Fin 24 → Bool) :
    boolOverlap24 (swapHalf24 a) b = boolOverlap24 a (swapHalf24 b) := by
  have hsplit : ∀ f : Fin 24 → Nat,
      sum24Nat f =
        sum12Nat (fun k => f ⟨k.val, by omega⟩) +
        sum12Nat (fun k => f ⟨k.val + 12, by omega⟩) := by
    intro f; unfold sum24Nat sum12Nat; simp only [Nat.add_assoc]
  unfold boolOverlap24
  rw [hsplit, hsplit]
  have hL :
      sum12Nat (fun k => if swapHalf24 a ⟨k.val, by omega⟩ && b ⟨k.val, by omega⟩ then 1 else 0) =
      sum12Nat (fun k => if a ⟨k.val + 12, by omega⟩ && swapHalf24 b ⟨k.val + 12, by omega⟩ then 1 else 0) := by
    unfold sum12Nat swapHalf24; dsimp only; rfl
  have hR :
      sum12Nat (fun k => if swapHalf24 a ⟨k.val + 12, by omega⟩ && b ⟨k.val + 12, by omega⟩ then 1 else 0) =
      sum12Nat (fun k => if a ⟨k.val, by omega⟩ && swapHalf24 b ⟨k.val, by omega⟩ then 1 else 0) := by
    unfold sum12Nat swapHalf24; dsimp only; rfl
  rw [hL, hR, Nat.add_comm]

/-- Because `B^T = B` and `B^2 = I_12`, swapping `[I_12 | B] ↔ [B | I_12]` preserves `G_24`,
    and the signed-pair dodecad `(0, 1^11 | 1, 0^11)` (`golayBit 4094`) lies in `G_24`. -/
theorem golay24_swapHalf_automorphism :
    (∀ m : Fin 4096, ∃ m' : Fin 4096, ∀ i : Fin 24,
      swapHalf24 (golayBit m) i = golayBit m' i) ∧
    (∀ i : Fin 24,
      golayBit ⟨4094, by decide⟩ i =
        if i.val = 0 then false
        else if i.val < 12 then true
        else if i.val = 12 then true
        else false) := by
  refine ⟨?_, ?_⟩
  · intro m
    apply (golay24_self_dual.2 (swapHalf24 (golayBit m))).mp
    intro m2
    rw [boolOverlap24_swapHalf]
    have hrow_in_G : ∀ r : Fin 12,
        ∃ mr : Fin 4096, ∀ i : Fin 24, swapHalf24 (golayGenMat r) i = golayBit mr i := by
      intro r
      refine ⟨golayDecode12 (swapHalf24 (golayGenMat r)), ?_⟩
      intro i; revert r i; decide
    have hpref : ∀ k : Nat,
        boolOverlap24 (golayBit m) (swapHalf24 (fun i => (golayPrefixMask m2.val k).testBit i.val)) % 2 = 0 := by
      intro k
      induction k with
      | zero =>
        have hz : swapHalf24 (fun i : Fin 24 => (golayPrefixMask m2.val 0).testBit i.val) = (fun _ => false) := by
          funext i; unfold swapHalf24 golayPrefixMask; split <;> simp
        rw [hz, boolOverlap24_zero_right]
      | succ k ih =>
        have hxor :
            swapHalf24 (fun i : Fin 24 => (golayPrefixMask m2.val (k + 1)).testBit i.val) =
            (fun i : Fin 24 =>
              xor (swapHalf24 (fun j => (golayPrefixMask m2.val k).testBit j.val) i)
                  (swapHalf24 (fun j => (if hk : k < 12 then (if m2.val.testBit k then golayRowMask ⟨k, hk⟩ else 0) else 0).testBit j.val) i)) := by
          funext i
          unfold swapHalf24
          split <;> simp only [golayPrefixMask, Nat.testBit_xor]
        rw [boolOverlap24_comm, hxor, boolOverlap24_xor_left_mod2]
        rw [boolOverlap24_comm _ (golayBit m)]
        have hterm :
            boolOverlap24
              (swapHalf24 (fun j => (if hk : k < 12 then (if m2.val.testBit k then golayRowMask ⟨k, hk⟩ else 0) else 0).testBit j.val))
              (golayBit m) % 2 = 0 := by
          by_cases hk : k < 12
          · simp only [hk, ↓reduceDIte]
            cases m2.val.testBit k
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hz : swapHalf24 (fun j : Fin 24 => (0 : Nat).testBit j.val) = (fun _ => false) := by
                funext i; unfold swapHalf24; split <;> simp
              rw [hz, boolOverlap24_zero_left]
            · simp only [↓reduceIte]
              have hrg : (fun j : Fin 24 => (golayRowMask ⟨k, hk⟩).testBit j.val) = golayGenMat ⟨k, hk⟩ := by
                funext j; exact golayRowMask_testBit ⟨k, hk⟩ j
              rw [hrg]
              rcases hrow_in_G ⟨k, hk⟩ with ⟨mr, hmr⟩
              have hfg : swapHalf24 (golayGenMat ⟨k, hk⟩) = golayBit mr := funext hmr
              rw [hfg, golay24_pairwise_orthogonal mr m]
          · simp only [hk, ↓reduceDIte]
            have hz : swapHalf24 (fun j : Fin 24 => (0 : Nat).testBit j.val) = (fun _ => false) := by
              funext i; unfold swapHalf24; split <;> simp
            rw [hz, boolOverlap24_zero_left]
        omega
    exact hpref 12
  · intro i; revert i; decide

/-! ### Integer Helpers for `golayInt` -/

theorem golayInt_sum_eq_weight (m : Fin 4096) :
    sum24 (golayInt m) = (hammingWeight24 (golayBit m) : Int) := by
  have hcast : ∀ i : Fin 24,
      golayInt m i = ((if golayBit m i then 1 else 0 : Nat) : Int) := by
    intro i; unfold golayInt; cases golayBit m i <;> rfl
  unfold sum24 hammingWeight24 sum24Nat
  simp only [hcast, Int.natCast_add]

theorem golayInt_sq (m : Fin 4096) (i : Fin 24) :
    golayInt m i * golayInt m i = golayInt m i := by
  unfold golayInt
  cases golayBit m i <;> rfl

theorem golayInt_add_decomp (m1 m2 : Fin 4096) (i : Fin 24) :
    golayInt m1 i + golayInt m2 i =
      golayInt (xor12 m1 m2) i + 2 * (if golayBit m1 i && golayBit m2 i then (1 : Int) else 0) := by
  unfold golayInt
  rw [golay24_linear]
  cases golayBit m1 i <;> cases golayBit m2 i <;> rfl

theorem golayInt_complement_4095 (m : Fin 4096) (i : Fin 24) :
    1 - golayInt m i = golayInt (xor12 ⟨4095, by decide⟩ m) i := by
  unfold golayInt
  rw [golay24_linear, golay24_all_ones]
  cases golayBit m i <;> rfl

end Leech24AndMoETier
