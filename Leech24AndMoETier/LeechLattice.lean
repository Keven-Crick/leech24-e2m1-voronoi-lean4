/-
Copyright (c) 2026 Keven Crick.
Licensed under the Apache-2.0 License.
-/
import Init
import Leech24AndMoETier.Golay24

/-!
24-dimensional Leech lattice `Λ_24` via the standard Conway-Sloane integer-scaled
construction `L_24 = √8 · Λ_24 ⊂ Z^24` from the extended binary Golay code `G_24`:
- Even sublattice (`m = 0`): `v_i = 2 * c_i + 4 * z_i` (`c ∈ G_24`, `z ∈ Z^24`)
  with `∑_{i=0}^{23} v_i ≡ 0 (mod 8)`,
- Odd coset (`m = 1`): `v_i = 1 + 2 * c_i + 4 * z_i` (`c ∈ G_24`, `z ∈ Z^24`)
  with `∑_{i=0}^{23} v_i ≡ 4 (mod 8)`.

Proves exact `Z`-lattice closure (`zero`, `neg`, `add`, `sub`, `scale`), even
unimodular norm divisibility (`normSqInt24 v % 16 = 0`, i.e., canonical
`leechNormSq v = normSqInt24 v / 8` is always even), and exact minimum nonzero
squared norm `= 32` (`leechNormSq = 4`, proving zero norm-2 roots) with explicit
octad, cross-polytope, and odd minimal witnesses.
-/

namespace Leech24AndMoETier

/-- A 24-dimensional integer vector `Z^24`. -/
abbrev Vec24 := Fin 24 → Int

/-- Standard integer inner product on `Z^24`. -/
def dotInt24 (u v : Vec24) : Int :=
  sum24 (fun i => u i * v i)

/-- Squared Euclidean norm on `Z^24` (`= 8 * ‖x‖_{Λ_24}^2`). -/
def normSqInt24 (v : Vec24) : Int :=
  dotInt24 v v

/-- Canonical `(1 / √8)`-scaled unimodular Leech squared norm `normSqInt24 v / 8`. -/
def leechNormSq (v : Vec24) : Int :=
  normSqInt24 v / 8

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    rw [heq] at hm
    exact hm

theorem normSqInt24_nonneg (v : Vec24) : 0 ≤ normSqInt24 v := by
  unfold normSqInt24 dotInt24
  exact sum24_nonneg (fun i => sq_nonneg_int (v i))

theorem normSqInt24_neg (v : Vec24) : normSqInt24 (fun i => -v i) = normSqInt24 v := by
  unfold normSqInt24 dotInt24
  apply sum24_congr
  intro i
  dsimp only
  rw [Int.neg_mul_neg]

theorem normSqInt24_sub (u v : Vec24) :
    normSqInt24 (fun i => u i - v i) = normSqInt24 u - 2 * dotInt24 u v + normSqInt24 v := by
  have hpt : ∀ i : Fin 24,
      (u i - v i) * (u i - v i) = u i * u i - 2 * (u i * v i) + v i * v i := by
    intro i
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : v i * u i = u i * v i := Int.mul_comm (v i) (u i)
    omega
  unfold normSqInt24 dotInt24
  rw [sum24_congr hpt, sum24_add, sum24_sub, sum24_scale]

/-- Even-coordinate Golay sublattice (`m = 0`): `v ≡ 2c (mod 4)` with `c ∈ G_24`
    and `∑ v_i ≡ 0 (mod 8)`. -/
def inEvenGolaySub24 (v : Vec24) : Prop :=
  ∃ (c : Fin 4096) (z : Vec24),
    (∀ i : Fin 24, v i = 2 * golayInt c i + 4 * z i) ∧
    sum24 v % 8 = 0

/-- Odd-coordinate Golay coset (`m = 1`): `v ≡ 1 + 2c (mod 4)` with `c ∈ G_24`
    and `∑ v_i ≡ 4 (mod 8)`. -/
def inOddGolayCoset24 (v : Vec24) : Prop :=
  ∃ (c : Fin 4096) (z : Vec24),
    (∀ i : Fin 24, v i = 1 + 2 * golayInt c i + 4 * z i) ∧
    sum24 v % 8 = 4

/-- Full Conway-Sloane scaled integer Leech lattice `L_24 = √8 · Λ_24 ⊂ Z^24`. -/
def inLeech24 (v : Vec24) : Prop :=
  inEvenGolaySub24 v ∨ inOddGolayCoset24 v

theorem evenGolaySub24_subset_leech24 {v : Vec24} (h : inEvenGolaySub24 v) :
    inLeech24 v := Or.inl h

theorem leech24_zero : inLeech24 (fun _ => 0) := by
  left
  refine ⟨⟨0, by decide⟩, fun _ => 0, ?_, ?_⟩
  · intro i; unfold golayInt; rw [golay24_zero i]; rfl
  · unfold sum24; dsimp only; rfl

theorem leech24_coord_same_parity {v : Vec24} (hv : inLeech24 v) :
    (∀ i : Fin 24, v i % 2 = 0) ∨ (∀ i : Fin 24, v i % 2 = 1) := by
  rcases hv with ⟨c, z, hv_eq, _⟩ | ⟨c, z, hv_eq, _⟩
  · left; intro i; have hi := hv_eq i; omega
  · right; intro i; have hi := hv_eq i; omega

/-- Exact closure of `Λ_24` under negation (`-v ∈ Λ_24`). -/
theorem leech24_closed_neg {v : Vec24} (hv : inLeech24 v) :
    inLeech24 (fun i => -v i) := by
  rcases hv with ⟨c, z, hv_eq, hsum⟩ | ⟨c, z, hv_eq, hsum⟩
  · left
    refine ⟨c, fun i => -z i - golayInt c i, ?_, ?_⟩
    · intro i; dsimp only; have hi := hv_eq i; omega
    · rw [sum24_neg]; omega
  · right
    refine ⟨xor12 ⟨4095, by decide⟩ c, fun i => -z i - 1, ?_, ?_⟩
    · intro i
      dsimp only
      have hi := hv_eq i
      have hc := golayInt_complement_4095 c i
      omega
    · rw [sum24_neg]; omega

private theorem leech24_add_even_even {u v : Vec24}
    (hu : inEvenGolaySub24 u) (hv : inEvenGolaySub24 v) :
    inEvenGolaySub24 (fun i => u i + v i) := by
  rcases hu with ⟨c1, z1, hu_eq, hu_sum⟩
  rcases hv with ⟨c2, z2, hv_eq, hv_sum⟩
  refine ⟨xor12 c1 c2,
    fun i => z1 i + z2 i + (if golayBit c1 i && golayBit c2 i then 1 else 0), ?_, ?_⟩
  · intro i
    dsimp only
    have h1 := hu_eq i; have h2 := hv_eq i
    have hd := golayInt_add_decomp c1 c2 i
    omega
  · rw [sum24_add]; omega

private theorem leech24_add_odd_odd {u v : Vec24}
    (hu : inOddGolayCoset24 u) (hv : inOddGolayCoset24 v) :
    inEvenGolaySub24 (fun i => u i + v i) := by
  rcases hu with ⟨c1, z1, hu_eq, hu_sum⟩
  rcases hv with ⟨c2, z2, hv_eq, hv_sum⟩
  let c12 := xor12 c1 c2
  refine ⟨xor12 ⟨4095, by decide⟩ c12,
    fun i => z1 i + z2 i + golayInt c12 i + (if golayBit c1 i && golayBit c2 i then 1 else 0),
    ?_, ?_⟩
  · intro i
    have h1 := hu_eq i; have h2 := hv_eq i
    have hd := golayInt_add_decomp c1 c2 i
    have hc := golayInt_complement_4095 c12 i
    dsimp only [c12] at hc ⊢
    omega
  · rw [sum24_add]; omega

private theorem leech24_add_even_odd {u v : Vec24}
    (hu : inEvenGolaySub24 u) (hv : inOddGolayCoset24 v) :
    inOddGolayCoset24 (fun i => u i + v i) := by
  rcases hu with ⟨c1, z1, hu_eq, hu_sum⟩
  rcases hv with ⟨c2, z2, hv_eq, hv_sum⟩
  refine ⟨xor12 c1 c2,
    fun i => z1 i + z2 i + (if golayBit c1 i && golayBit c2 i then 1 else 0), ?_, ?_⟩
  · intro i
    dsimp only
    have h1 := hu_eq i; have h2 := hv_eq i
    have hd := golayInt_add_decomp c1 c2 i
    omega
  · rw [sum24_add]; omega

/-- Exact closure of `Λ_24` under vector addition (`u + v ∈ Λ_24`). -/
theorem leech24_closed_add {u v : Vec24} (hu : inLeech24 u) (hv : inLeech24 v) :
    inLeech24 (fun i => u i + v i) := by
  rcases hu with hu_e | hu_o <;> rcases hv with hv_e | hv_o
  · exact Or.inl (leech24_add_even_even hu_e hv_e)
  · exact Or.inr (leech24_add_even_odd hu_e hv_o)
  · have hcomm : (fun i => u i + v i) = (fun i => v i + u i) := by funext i; omega
    rw [hcomm]
    exact Or.inr (leech24_add_even_odd hv_e hu_o)
  · exact Or.inl (leech24_add_odd_odd hu_o hv_o)

/-- Exact closure of `Λ_24` under subtraction (`u - v ∈ Λ_24`). -/
theorem leech24_closed_sub {u v : Vec24} (hu : inLeech24 u) (hv : inLeech24 v) :
    inLeech24 (fun i => u i - v i) := by
  have heq : (fun i => u i - v i) = (fun i => u i + (-v i)) := by funext i; omega
  rw [heq]
  exact leech24_closed_add hu (leech24_closed_neg hv)

private theorem leech24_closed_natScale (n : Nat) {v : Vec24} (hv : inLeech24 v) :
    inLeech24 (fun i => (n : Int) * v i) := by
  induction n with
  | zero =>
    have hz : (fun i : Fin 24 => ((0 : Nat) : Int) * v i) = (fun _ => 0) := by funext i; simp
    rw [hz]; exact leech24_zero
  | succ k ih =>
    have hstep : (fun i : Fin 24 => (((k + 1 : Nat) : Int) * v i)) =
        (fun i => (k : Int) * v i + v i) := by
      funext i
      have hc : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hc, Int.add_mul, Int.one_mul]
    rw [hstep]
    exact leech24_closed_add ih hv

/-- Exact closure of `Λ_24` under arbitrary integer scalar multiplication (`k * v ∈ Λ_24`). -/
theorem leech24_closed_scale (k : Int) {v : Vec24} (hv : inLeech24 v) :
    inLeech24 (fun i => k * v i) := by
  by_cases hk : 0 ≤ k
  · have heq : k = (k.toNat : Int) := by omega
    rw [heq]
    exact leech24_closed_natScale k.toNat hv
  · have hkneg : (-k) = ((-k).toNat : Int) := by omega
    have hp := leech24_closed_natScale (-k).toNat hv
    have hn := leech24_closed_neg hp
    have hfun : (fun i : Fin 24 => -(((-k).toNat : Int) * v i)) = (fun i => k * v i) := by
      funext i; rw [← hkneg, Int.neg_mul_eq_neg_mul, Int.neg_neg]
    rw [← hfun]
    exact hn

/-! ### Even Unimodular Norm Divisibility (`normSqInt24 v % 16 = 0`) and `min_norm^2 = 32` -/

private theorem sum24_parity_sq (z : Vec24) :
    sum24 (fun i => z i * z i) % 2 = sum24 z % 2 := by
  have hpt : ∀ x : Int, (x * x - x) % 2 = 0 := by
    intro x
    by_cases he : x % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k : Int, x = 2 * k := ⟨x / 2, by omega⟩
      have hsq : (2 * k) * (2 * k) - 2 * k = 2 * (2 * (k * k) - k) := by
        have h4 : (2 * k) * (2 * k) = 2 * (2 * (k * k)) := by ac_rfl
        rw [h4, ← Int.mul_sub]
      rw [hsq]; omega
    · obtain ⟨k, rfl⟩ : ∃ k : Int, x = 2 * k + 1 := ⟨(x - 1) / 2, by omega⟩
      have hsq : (2 * k + 1) * (2 * k + 1) - (2 * k + 1) = 2 * (2 * (k * k) + k) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
        have h4 : (2 * k) * (2 * k) = 2 * (2 * (k * k)) := by ac_rfl
        rw [h4]; omega
      rw [hsq]; omega
  have h0 := hpt (z ⟨0, by omega⟩); have h1 := hpt (z ⟨1, by omega⟩)
  have h2 := hpt (z ⟨2, by omega⟩); have h3 := hpt (z ⟨3, by omega⟩)
  have h4 := hpt (z ⟨4, by omega⟩); have h5 := hpt (z ⟨5, by omega⟩)
  have h6 := hpt (z ⟨6, by omega⟩); have h7 := hpt (z ⟨7, by omega⟩)
  have h8 := hpt (z ⟨8, by omega⟩); have h9 := hpt (z ⟨9, by omega⟩)
  have h10 := hpt (z ⟨10, by omega⟩); have h11 := hpt (z ⟨11, by omega⟩)
  have h12 := hpt (z ⟨12, by omega⟩); have h13 := hpt (z ⟨13, by omega⟩)
  have h14 := hpt (z ⟨14, by omega⟩); have h15 := hpt (z ⟨15, by omega⟩)
  have h16 := hpt (z ⟨16, by omega⟩); have h17 := hpt (z ⟨17, by omega⟩)
  have h18 := hpt (z ⟨18, by omega⟩); have h19 := hpt (z ⟨19, by omega⟩)
  have h20 := hpt (z ⟨20, by omega⟩); have h21 := hpt (z ⟨21, by omega⟩)
  have h22 := hpt (z ⟨22, by omega⟩); have h23 := hpt (z ⟨23, by omega⟩)
  unfold sum24; dsimp only; omega

/-- Every `v ∈ Λ_24` satisfies `normSqInt24 v % 16 = 0` (hence `leechNormSq v = normSqInt24 v / 8`
    is an even integer and `normSqInt24 v = 8 * leechNormSq v`). -/
theorem leech24_normSq_div16 {v : Vec24} (hv : inLeech24 v) :
    normSqInt24 v % 16 = 0 ∧
    normSqInt24 v = 8 * leechNormSq v ∧
    leechNormSq v % 2 = 0 := by
  suffices h16 : normSqInt24 v % 16 = 0 by
    unfold leechNormSq
    exact ⟨h16, by omega, by omega⟩
  have hwt_div4 : ∀ c : Fin 4096, (hammingWeight24 (golayBit c) : Int) % 4 = 0 := by
    intro c
    have hd := golay24_doubly_even c
    omega
  rcases hv with ⟨c, z, hv_eq, hsum⟩ | ⟨c, z, hv_eq, hsum⟩
  · have hpt_sq : ∀ i : Fin 24,
        v i * v i = 4 * golayInt c i + 16 * (golayInt c i * z i + z i * z i) := by
      intro i
      rw [hv_eq i, Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : (2 * golayInt c i) * (2 * golayInt c i) = 4 * (golayInt c i * golayInt c i) := by ac_rfl
      have h2 : (2 * golayInt c i) * (4 * z i) = 8 * (golayInt c i * z i) := by ac_rfl
      have h3 : (4 * z i) * (2 * golayInt c i) = 8 * (golayInt c i * z i) := by ac_rfl
      have h4 : (4 * z i) * (4 * z i) = 16 * (z i * z i) := by ac_rfl
      rw [h1, golayInt_sq, h2, h3, h4]
      omega
    unfold normSqInt24 dotInt24
    rw [sum24_congr hpt_sq, sum24_add, sum24_scale, sum24_scale, golayInt_sum_eq_weight]
    have hc4 := hwt_div4 c
    omega
  · have hsum_decomp : sum24 v = 24 + 2 * (hammingWeight24 (golayBit c) : Int) + 4 * sum24 z := by
      have hv_fun : v = (fun i => 1 + (2 * golayInt c i + 4 * z i)) := by
        funext i; rw [hv_eq i]; omega
      rw [hv_fun, sum24_add, sum24_add, sum24_scale, sum24_scale, golayInt_sum_eq_weight]
      have h24 : sum24 (fun _ => 1) = 24 := by unfold sum24; dsimp only; omega
      rw [h24]; omega
    have hc4 := hwt_div4 c
    have hz_odd : sum24 z % 2 = 1 := by omega
    have hpt_sq : ∀ i : Fin 24,
        v i * v i = 1 + 8 * golayInt c i + 8 * z i + 16 * (golayInt c i * z i + z i * z i) := by
      intro i
      have h1 : (1 + 2 * golayInt c i) * (1 + 2 * golayInt c i) = 1 + 8 * golayInt c i := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
        have hcc : (2 * golayInt c i) * (2 * golayInt c i) = 4 * (golayInt c i * golayInt c i) := by ac_rfl
        rw [hcc, golayInt_sq]; omega
      have h2 : (1 + 2 * golayInt c i) * (4 * z i) = 4 * z i + 8 * (golayInt c i * z i) := by
        rw [Int.add_mul, Int.one_mul]
        have hm : (2 * golayInt c i) * (4 * z i) = 8 * (golayInt c i * z i) := by ac_rfl
        rw [hm]
      have h3 : (4 * z i) * (1 + 2 * golayInt c i) = 4 * z i + 8 * (golayInt c i * z i) := by
        rw [Int.mul_add, Int.mul_one]
        have hm : (4 * z i) * (2 * golayInt c i) = 8 * (golayInt c i * z i) := by ac_rfl
        rw [hm]
      have h4 : (4 * z i) * (4 * z i) = 16 * (z i * z i) := by ac_rfl
      rw [hv_eq i]
      generalize ht : 1 + 2 * golayInt c i = t at h1 h2 h3 ⊢
      rw [Int.add_mul, Int.mul_add, Int.mul_add, h1, h2, h3, h4]
      omega
    unfold normSqInt24 dotInt24
    rw [sum24_congr hpt_sq, sum24_add, sum24_add, sum24_add,
        sum24_scale, sum24_scale, sum24_scale, golayInt_sum_eq_weight]
    have h24 : sum24 (fun _ => 1) = 24 := by unfold sum24; dsimp only; omega
    rw [h24]
    omega

/-- Explicit minimal-norm witnesses in `Λ_24` (`normSqInt24 = 32`, `leechNormSq = 4`):
    1. Golay octad vector `2 * golayInt 2`,
    2. Cross-polytope vector `(4, 4, 0^22)`,
    3. Odd Leech vector `(-3, 1^23)`. -/
def minVecOctad : Vec24 := fun i => 2 * golayInt ⟨2, by decide⟩ i
def minVecCross : Vec24 := fun i => if i.val = 0 ∨ i.val = 1 then 4 else 0
def minVecOdd : Vec24 := fun i => if i.val = 0 then -3 else 1

/-- Cross-polytope pair vector `s1 * 4 * e_i + s2 * 4 * e_j` (`i ≠ j`, `s1, s2 ∈ {-1, 1}`). -/
def pairFourVec (i j : Fin 24) (s1 s2 : Int) : Vec24 :=
  fun k => (if k = i then 4 * s1 else 0) + (if k = j then 4 * s2 else 0)

theorem pairFourVec_inLeech24 (i j : Fin 24) (_hij : i ≠ j)
    (s1 s2 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    inLeech24 (pairFourVec i j s1 s2) := by
  left
  refine ⟨⟨0, by decide⟩,
    fun k => (if k = i then s1 else 0) + (if k = j then s2 else 0), ?_, ?_⟩
  · intro k
    unfold pairFourVec golayInt
    rw [golay24_zero k]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj] <;> omega
  · unfold pairFourVec
    rw [sum24_add]
    have hs_single : ∀ (p : Fin 24) (s : Int), sum24 (fun k => if k = p then 4 * s else 0) = 4 * s := by
      intro p s
      unfold sum24
      rcases p with ⟨pv, hpv⟩
      match pv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
      | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => simp
      | _ + 24 => omega
    rw [hs_single i s1, hs_single j s2]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> omega

/-- Coordinate axis multiple `8 * s * e_i ∈ Λ_24` for every `i : Fin 24` and `s : Int`. -/
def axisEightVec (i : Fin 24) (s : Int) : Vec24 :=
  fun k => if k = i then 8 * s else 0

theorem axisEightVec_inLeech24 (i : Fin 24) (s : Int) :
    inLeech24 (axisEightVec i s) := by
  left
  refine ⟨⟨0, by decide⟩, fun k => if k = i then 2 * s else 0, ?_, ?_⟩
  · intro k
    unfold axisEightVec golayInt
    rw [golay24_zero k]
    by_cases hki : k = i <;> simp [hki] <;> omega
  · unfold axisEightVec sum24
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
    | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => simp
    | _ + 24 => omega

/-- **Exact Minimum Nonzero Squared Norm of `Λ_24` (`min_norm^2 = 32`, `leechNormSq = 4`,
    Zero Norm-2 Roots):**
    1. Every nonzero `v ∈ Λ_24` satisfies `32 ≤ normSqInt24 v` and `4 ≤ leechNormSq v`
       (so `leechNormSq v ≠ 2`: `Λ_24` has zero roots of norm `2`).
    2. Minimum squared norm `32` (`leechNormSq = 4`) is attained on all three classical
       minimal families (`minVecOctad`, `minVecCross`, and `minVecOdd`). -/
theorem leech24_min_norm_sq_32 :
    (∀ v : Vec24, inLeech24 v → (∃ i : Fin 24, v i ≠ 0) →
      32 ≤ normSqInt24 v ∧ 4 ≤ leechNormSq v ∧ leechNormSq v ≠ 2) ∧
    (inLeech24 minVecOctad ∧ normSqInt24 minVecOctad = 32 ∧ leechNormSq minVecOctad = 4) ∧
    (inLeech24 minVecCross ∧ normSqInt24 minVecCross = 32 ∧ leechNormSq minVecCross = 4) ∧
    (inLeech24 minVecOdd ∧ normSqInt24 minVecOdd = 32 ∧ leechNormSq minVecOdd = 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv ⟨i0, hi0⟩
    have hdiv := leech24_normSq_div16 hv
    suffices h32 : 32 ≤ normSqInt24 v by
      exact ⟨h32, by omega, by omega⟩
    rcases hv with ⟨c, z, hv_eq, hsum⟩ | ⟨c, z, hv_eq, _⟩
    · by_cases hc0 : c.val = 0
      · have hc_eq : c = ⟨0, by decide⟩ := Fin.ext hc0
        subst hc_eq
        have hv4 : ∀ i : Fin 24, v i = 4 * z i := by
          intro i; rw [hv_eq i]; unfold golayInt; rw [golay24_zero i]; simp
        have hsum_z_even : sum24 z % 2 = 0 := by
          have hsv : sum24 v = 4 * sum24 z := by
            have hvf : v = (fun i => 4 * z i) := funext hv4
            rw [hvf, sum24_scale]
          omega
        have hz_sq_even : sum24 (fun i => z i * z i) % 2 = 0 := by
          rw [sum24_parity_sq]; exact hsum_z_even
        have hzi0 : z i0 ≠ 0 := by have h := hv4 i0; omega
        have hz_pos : 1 ≤ sum24 (fun i => z i * z i) := by
          have h1 : 1 ≤ z i0 * z i0 := by
            by_cases hp : 1 ≤ z i0
            · exact Int.mul_le_mul hp hp (by omega) (by omega)
            · have hn : 1 ≤ -z i0 := by omega
              have hm := Int.mul_le_mul hn hn (by omega) (by omega)
              rw [Int.neg_mul_neg] at hm; exact hm
          have hle := sum24_single_le (fun j => sq_nonneg_int (z j)) i0
          omega
        have hz_ge2 : 2 ≤ sum24 (fun i => z i * z i) := by omega
        have hns : normSqInt24 v = 16 * sum24 (fun i => z i * z i) := by
          unfold normSqInt24 dotInt24
          have hpt : ∀ i : Fin 24, v i * v i = 16 * (z i * z i) := by
            intro i; rw [hv4 i]; ac_rfl
          rw [sum24_congr hpt, sum24_scale]
        omega
      · have hwt8 : 8 ≤ hammingWeight24 (golayBit c) := golay24_min_weight_eight.1 c hc0
        have htier := sum24_two_tier_bound
          (p := golayBit c) (f := fun i => v i * v i) (A := 0) (B := 4)
          (fun i => sq_nonneg_int (v i)) (by omega) ?_
        · unfold normSqInt24 dotInt24
          omega
        · intro i hbit
          have hvi : v i = 2 + 4 * z i := by
            rw [hv_eq i]; unfold golayInt; simp [hbit]
          by_cases hz0 : 0 ≤ z i
          · have hge2 : 2 ≤ v i := by omega
            exact Int.mul_le_mul hge2 hge2 (by omega) (by omega)
          · have hle_neg2 : 2 ≤ -v i := by omega
            have hm := Int.mul_le_mul hle_neg2 hle_neg2 (by omega) (by omega)
            rw [Int.neg_mul_neg] at hm; exact hm
    · -- Odd case: every coordinate is odd (`v_i^2 ≥ 1`), so `normSqInt24 v ≥ 24`,
      -- and `normSqInt24 v % 16 = 0` immediately forces `normSqInt24 v ≥ 32`!
      have hodd_ge1 : ∀ i : Fin 24, 1 ≤ v i * v i := by
        intro i
        have hvi := hv_eq i
        have hnz : v i ≠ 0 := by omega
        by_cases hp : 1 ≤ v i
        · exact Int.mul_le_mul hp hp (by omega) (by omega)
        · have hn : 1 ≤ -v i := by omega
          have hm := Int.mul_le_mul hn hn (by omega) (by omega)
          rw [Int.neg_mul_neg] at hm; exact hm
      have hge24 : 24 ≤ normSqInt24 v := by
        have h24 : sum24 (fun _ => 1) = 24 := by unfold sum24; dsimp only; omega
        unfold normSqInt24 dotInt24
        rw [← h24]
        exact sum24_le_sum24 hodd_ge1
      omega
  · refine ⟨?_, by decide, by decide⟩
    left
    refine ⟨⟨2, by decide⟩, fun _ => 0, ?_, ?_⟩
    · intro i; unfold minVecOctad; dsimp only; omega
    · unfold minVecOctad sum24 golayInt golayBit; decide
  · refine ⟨?_, by decide, by decide⟩
    have hp := pairFourVec_inLeech24 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) 1 1 (Or.inl rfl) (Or.inl rfl)
    have hfun : pairFourVec ⟨0, by decide⟩ ⟨1, by decide⟩ 1 1 = minVecCross := by
      funext i; revert i; decide
    rw [← hfun]; exact hp
  · refine ⟨?_, by decide, by decide⟩
    right
    refine ⟨⟨0, by decide⟩, fun i => if i.val = 0 then -1 else 0, ?_, ?_⟩
    · intro i; revert i; unfold minVecOdd golayInt; decide
    · unfold minVecOdd sum24; decide

end Leech24AndMoETier
