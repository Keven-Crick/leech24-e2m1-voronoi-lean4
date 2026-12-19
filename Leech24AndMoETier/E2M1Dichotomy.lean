/-
Copyright (c) 2026 Keven Crick.
Licensed under the Apache-2.0 License.
-/
import Init
import Leech24AndMoETier.Golay24
import Leech24AndMoETier.LeechLattice

/-!
Sharp `Λ_24 → E2M1^{24}` Voronoi representability dichotomy completing the
8 / 16 / 24-dimensional exact `E2M1` lattice staircase:

1. **Positive Theorem A (`1.0 bpw`, Rotated `Λ_24 / 2 Λ_24`, `2^{24}` cosets):**
   Under the symmetric orthogonal similarity `R_0` (`R_0^T = R_0`, `R_0^2 = 2 I_{24}`,
   `R_0(Λ_24) ⊆ Λ_24`), every `x ∈ Λ_24` maps to an exact integer vector
   `rotHalf24 x = R_0(x) / 2 ∈ Z^{24}` with inverse `R_0`. Every Voronoi vector
   `x ∈ V(2 Λ_24)` (and every coset of `Λ_24 / 2 Λ_24`) satisfies
   `rotHalf24 x ∈ [-4, 4]^{24}`, encoding 100% losslessly in OCP `E2M1^{24}`
   with zero `±5` and zero magnitude-nibble 7. Moreover, across the entire
   shell `normSqInt24 x ≤ 64` (`leechNormSq x ≤ 8`), `(x_u ± x_v) / 2 ∈ [-4, 4]`
   holds for **every** pair of distinct coordinates `u ≠ v`.

2. **Positive Theorem B (`0.5 bpw`, Unrotated `Λ_24 / R_0 Λ_24`, `2^{12}` cosets):**
   `R_0(Λ_24)` contains `±8 e_i` for every `i : Fin 24`, forcing every unrotated
   Voronoi vector of `Λ_24 / R_0 Λ_24` into `[-4, 4]^{24} ⊂ E2M1^{24}`.

3. **Sharp Negative Obstructions:**
   - **Unrotated `1.0 bpw` (`Λ_24 / 2 Λ_24`):** `(5, 1^{23}) ∈ Λ_24`
     (`normSqInt24 = 48`) has unique minimal coset representatives `±(5, 1^{23})`
     modulo `2 Λ_24`, both containing `±5 ∉ E2M1`.
   - **Higher rates `1.5 bpw` (`Λ_24 / 2 R_0 Λ_24`, `2^{36}` cosets) and
     `2.0 bpw` (`Λ_24 / 4 Λ_24`, `2^{48}` cosets):** Both unrotated `(5, 1^{23})`
     and rotated `rotObstructionVec80` (`normSqInt24 = 80`, `(R_0 x / 2)_3 = 5`,
     `normSqInt24 (R_0 x / 2) = 40`) are strict Voronoi interior points with
     coordinate `5 ∉ E2M1`.
-/

namespace Leech24AndMoETier

/-! ### Exact 4-Bit OCP `E2M1` Encoding and Non-Representability of `±5` -/

/-- Exact dyadic rational `num * 2^(-negExp)`. -/
structure Dyadic where
  num : Int
  negExp : Nat
  deriving Repr, DecidableEq

namespace Dyadic

def equiv (a b : Dyadic) : Prop :=
  a.num * ((2 ^ b.negExp : Nat) : Int) = b.num * ((2 ^ a.negExp : Nat) : Int)

end Dyadic

/-- Exact dyadic rational value of a 4-bit OCP `E2M1` code `c : Fin 16`. -/
def e2m1FP (c : Fin 16) : Dyadic :=
  let s : Int := if c.val / 8 = 1 then -1 else 1
  let e : Nat := (c.val / 2) % 4
  let m : Nat := c.val % 2
  match e with
  | 0 => ⟨s * m, 1⟩
  | 1 => ⟨s * (2 + m), 1⟩
  | 2 => ⟨s * (2 + m), 0⟩
  | _ => ⟨s * (2 * (2 + m)), 0⟩

/-- Magnitude nibble 7 (`0x7 = +6.0` or `0xF = -6.0`). -/
def isNibble7 (c : Fin 16) : Prop :=
  c.val % 8 = 7

/-- Closed-form encoder from `{-6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6}` to `Fin 16`. -/
def encodeE2M1 (x : Int) : Fin 16 :=
  if x = 0 then ⟨0, by decide⟩
  else if x = 1 then ⟨2, by decide⟩
  else if x = 2 then ⟨4, by decide⟩
  else if x = 3 then ⟨5, by decide⟩
  else if x = 4 then ⟨6, by decide⟩
  else if x = 6 then ⟨7, by decide⟩
  else if x = -1 then ⟨10, by decide⟩
  else if x = -2 then ⟨12, by decide⟩
  else if x = -3 then ⟨13, by decide⟩
  else if x = -4 then ⟨14, by decide⟩
  else if x = -6 then ⟨15, by decide⟩
  else ⟨0, by decide⟩

/-- Every integer in `[-4, 4]` encodes losslessly in OCP `E2M1` with zero nibble-7. -/
theorem e2m1_encode_exact_zero_nibble7 (x : Int) (hx : -4 ≤ x ∧ x ≤ 4) :
    Dyadic.equiv (e2m1FP (encodeE2M1 x)) ⟨x, 0⟩ ∧ ¬ isNibble7 (encodeE2M1 x) := by
  have hcases :
      x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold Dyadic.equiv e2m1FP encodeE2M1 isNibble7; decide)

/-- Neither `+5` nor `-5` is representable by any 4-bit OCP `E2M1` code. -/
theorem e2m1_no_five :
    ∀ c : Fin 16, ¬ Dyadic.equiv (e2m1FP c) ⟨5, 0⟩ ∧ ¬ Dyadic.equiv (e2m1FP c) ⟨-5, 0⟩ := by
  unfold Dyadic.equiv e2m1FP
  decide

/-! ### 24-Dimensional Cauchy-Schwarz and Voronoi Coset Existence -/

theorem cauchy_schwarz_24 (a b : Vec24) :
    dotInt24 a b * dotInt24 a b ≤ normSqInt24 a * normSqInt24 b := by
  by_cases ha : normSqInt24 a = 0
  · have haz : ∀ i : Fin 24, a i = 0 := by
      intro i
      have hle := sum24_single_le (fun j => sq_nonneg_int (a j)) i
      unfold normSqInt24 dotInt24 at ha
      have h0 : a i * a i = 0 := by
        have hnn := sq_nonneg_int (a i)
        omega
      rcases Int.mul_eq_zero.mp h0 with h | h <;> exact h
    have hdot : dotInt24 a b = 0 := by
      unfold dotInt24
      have hpt : ∀ i : Fin 24, a i * b i = 0 := by intro i; rw [haz i]; simp
      rw [sum24_congr hpt]; unfold sum24; dsimp only; omega
    rw [hdot, ha]; simp
  · have hapos : 0 < normSqInt24 a := by have := normSqInt24_nonneg a; omega
    let A := normSqInt24 a
    let D := dotInt24 a b
    have hnn : 0 ≤ sum24 (fun i => (A * b i - D * a i) * (A * b i - D * a i)) :=
      sum24_nonneg (fun i => sq_nonneg_int _)
    have hexp : ∀ i : Fin 24,
        (A * b i - D * a i) * (A * b i - D * a i) =
          (A * A) * (b i * b i) - (2 * A * D) * (a i * b i) + (D * D) * (a i * a i) := by
      intro i
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h1 : (A * b i) * (A * b i) = (A * A) * (b i * b i) := by ac_rfl
      have h2 : (A * b i) * (D * a i) = (A * D) * (a i * b i) := by ac_rfl
      have h3 : (D * a i) * (A * b i) = (A * D) * (a i * b i) := by ac_rfl
      have h4 : (D * a i) * (D * a i) = (D * D) * (a i * a i) := by ac_rfl
      have h5 : (2 * A * D) * (a i * b i) = (A * D) * (a i * b i) + (A * D) * (a i * b i) := by
        calc (2 * A * D) * (a i * b i) = 2 * ((A * D) * (a i * b i)) := by ac_rfl
          _ = (A * D) * (a i * b i) + (A * D) * (a i * b i) := by omega
      rw [h1, h2, h3, h4, h5]; omega
    rw [sum24_congr hexp, sum24_add, sum24_sub, sum24_scale, sum24_scale, sum24_scale] at hnn
    have hA : sum24 (fun i => a i * a i) = A := by dsimp [A]; unfold normSqInt24 dotInt24; rfl
    have hD : sum24 (fun i => a i * b i) = D := by dsimp [D]; unfold dotInt24; rfl
    have hB : sum24 (fun i => b i * b i) = normSqInt24 b := by unfold normSqInt24 dotInt24; rfl
    rw [hA, hD, hB] at hnn
    have hfactor : (A * A) * normSqInt24 b - (2 * A * D) * D + (D * D) * A =
        A * (A * normSqInt24 b - D * D) := by
      rw [Int.mul_sub]
      have e1 : (A * A) * normSqInt24 b = A * (A * normSqInt24 b) := by ac_rfl
      have e2 : (2 * A * D) * D = A * (D * D) + A * (D * D) := by
        calc (2 * A * D) * D = 2 * (A * (D * D)) := by ac_rfl
          _ = A * (D * D) + A * (D * D) := by omega
      have e3 : (D * D) * A = A * (D * D) := by ac_rfl
      rw [e1, e2, e3]; omega
    rw [hfactor] at hnn
    by_cases hgoal : D * D ≤ A * normSqInt24 b
    · exact hgoal
    · exfalso
      have hneg : 0 < D * D - A * normSqInt24 b := by omega
      have hpos : 0 < A * (D * D - A * normSqInt24 b) := Int.mul_pos hapos hneg
      have hneg_eq : A * (A * normSqInt24 b - D * D) = -(A * (D * D - A * normSqInt24 b)) := by
        rw [Int.mul_sub, Int.mul_sub]; omega
      omega

/-- Voronoi minimality of `v ∈ Λ_24` with respect to a sublattice `subP`. -/
def isVoronoiSub24 (subP : Vec24 → Prop) (v : Vec24) : Prop :=
  inLeech24 v ∧ ∀ w : Vec24, subP w → normSqInt24 v ≤ normSqInt24 (fun i => v i - w i)

private theorem voronoi_descent_aux {subP : Vec24 → Prop}
    (hadd : ∀ a b : Vec24, subP a → subP b → subP (fun i => a i + b i))
    (hsubL : ∀ w : Vec24, subP w → inLeech24 w)
    (v : Vec24) (hv : inLeech24 v) :
    ∀ (fuel : Nat) (u0 : Vec24), subP u0 →
      normSqInt24 (fun i => v i - u0 i) ≤ (fuel : Int) →
      ∃ u : Vec24, subP u ∧ isVoronoiSub24 subP (fun i => v i - u i)
  | 0, u0, hu0, hle => by
    refine ⟨u0, hu0, leech24_closed_sub hv (hsubL u0 hu0), ?_⟩
    intro w _
    dsimp only
    have hnn0 := normSqInt24_nonneg (fun i => v i - u0 i)
    have hnn1 := normSqInt24_nonneg (fun i => v i - u0 i - w i)
    omega
  | fuel + 1, u0, hu0, hle => by
    let cur : Vec24 := fun i => v i - u0 i
    by_cases hex : ∃ w : Vec24, subP w ∧ normSqInt24 (fun i => cur i - w i) < normSqInt24 cur
    · rcases hex with ⟨w, hw, hlt⟩
      let u1 : Vec24 := fun i => u0 i + w i
      have hu1 : subP u1 := hadd u0 w hu0 hw
      have hcur1 : (fun i => v i - u1 i) = (fun i => cur i - w i) := by
        funext i; dsimp [cur, u1]; omega
      have hle1 : normSqInt24 (fun i => v i - u1 i) ≤ (fuel : Int) := by
        rw [hcur1]
        have hnn := normSqInt24_nonneg (fun i => cur i - w i)
        dsimp only [cur] at hlt hnn ⊢
        omega
      exact voronoi_descent_aux hadd hsubL v hv fuel u1 hu1 hle1
    · refine ⟨u0, hu0, leech24_closed_sub hv (hsubL u0 hu0), ?_⟩
      intro w hw
      by_cases hge : normSqInt24 cur ≤ normSqInt24 (fun i => cur i - w i)
      · exact hge
      · exfalso; exact hex ⟨w, hw, by omega⟩

theorem exists_voronoi_coset_rep24 {subP : Vec24 → Prop}
    (hzero : subP (fun _ => 0))
    (hadd : ∀ a b : Vec24, subP a → subP b → subP (fun i => a i + b i))
    (hsubL : ∀ w : Vec24, subP w → inLeech24 w)
    (v : Vec24) (hv : inLeech24 v) :
    ∃ u : Vec24, subP u ∧ isVoronoiSub24 subP (fun i => v i - u i) := by
  have hsub0 : (fun i => v i - (0 : Int)) = v := by funext i; omega
  have hnn := normSqInt24_nonneg v
  let fuel := (normSqInt24 v).toNat
  have hle : normSqInt24 (fun i => v i - 0) ≤ (fuel : Int) := by
    rw [hsub0]; dsimp [fuel]; omega
  exact voronoi_descent_aux hadd hsubL v hv fuel (fun _ => 0) hzero hle

/-! ### Symmetric Orthogonal Similarity `pairR0_24` (`M^T = M`, `M^2 = 2 I_{24}`) -/

/-- Explicit `24 x 24` symmetric Hadamard-pair similarity `R_0` on `Z^{24}`:
    - Pair `(0, 12)`: `(-v_0 + v_{12}, v_0 + v_{12})`,
    - Pairs `(k, k + 12)` (`1 ≤ k < 12`): `(v_k + v_{k+12}, v_k - v_{k+12})`. -/
def pairR0_24 (v : Vec24) (i : Fin 24) : Int :=
  match i.val with
  | 0 => -v ⟨0, by omega⟩ + v ⟨12, by omega⟩
  | 1 => v ⟨1, by omega⟩ + v ⟨13, by omega⟩
  | 2 => v ⟨2, by omega⟩ + v ⟨14, by omega⟩
  | 3 => v ⟨3, by omega⟩ + v ⟨15, by omega⟩
  | 4 => v ⟨4, by omega⟩ + v ⟨16, by omega⟩
  | 5 => v ⟨5, by omega⟩ + v ⟨17, by omega⟩
  | 6 => v ⟨6, by omega⟩ + v ⟨18, by omega⟩
  | 7 => v ⟨7, by omega⟩ + v ⟨19, by omega⟩
  | 8 => v ⟨8, by omega⟩ + v ⟨20, by omega⟩
  | 9 => v ⟨9, by omega⟩ + v ⟨21, by omega⟩
  | 10 => v ⟨10, by omega⟩ + v ⟨22, by omega⟩
  | 11 => v ⟨11, by omega⟩ + v ⟨23, by omega⟩
  | 12 => v ⟨0, by omega⟩ + v ⟨12, by omega⟩
  | 13 => v ⟨1, by omega⟩ - v ⟨13, by omega⟩
  | 14 => v ⟨2, by omega⟩ - v ⟨14, by omega⟩
  | 15 => v ⟨3, by omega⟩ - v ⟨15, by omega⟩
  | 16 => v ⟨4, by omega⟩ - v ⟨16, by omega⟩
  | 17 => v ⟨5, by omega⟩ - v ⟨17, by omega⟩
  | 18 => v ⟨6, by omega⟩ - v ⟨18, by omega⟩
  | 19 => v ⟨7, by omega⟩ - v ⟨19, by omega⟩
  | 20 => v ⟨8, by omega⟩ - v ⟨20, by omega⟩
  | 21 => v ⟨9, by omega⟩ - v ⟨21, by omega⟩
  | 22 => v ⟨10, by omega⟩ - v ⟨22, by omega⟩
  | 23 => v ⟨11, by omega⟩ - v ⟨23, by omega⟩
  | _ => 0

/-- Exact half-scaled rotated map `rotHalf24 v = R_0(v) / 2` on `Λ_24`. -/
def rotHalf24 (v : Vec24) (i : Fin 24) : Int :=
  (pairR0_24 v i) / 2

theorem pairR0_24_add (u v : Vec24) (i : Fin 24) :
    pairR0_24 (fun j => u j + v j) i = pairR0_24 u i + pairR0_24 v i := by
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
  | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
    simp [pairR0_24]; omega
  | _ + 24 => omega

theorem pairR0_24_sub (u v : Vec24) (i : Fin 24) :
    pairR0_24 (fun j => u j - v j) i = pairR0_24 u i - pairR0_24 v i := by
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
  | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
    simp [pairR0_24]; omega
  | _ + 24 => omega

theorem pairR0_24_neg (v : Vec24) (i : Fin 24) :
    pairR0_24 (fun j => -v j) i = -pairR0_24 v i := by
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
  | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
    simp [pairR0_24]; omega
  | _ + 24 => omega

theorem pairR0_24_scale (k : Int) (v : Vec24) (i : Fin 24) :
    pairR0_24 (fun j => k * v j) i = k * pairR0_24 v i := by
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => simp [pairR0_24]; rw [Int.mul_add, Int.mul_neg]
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    simp [pairR0_24]; rw [Int.mul_add]
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
    simp [pairR0_24]; rw [Int.mul_sub]
  | _ + 24 => omega

/-- Exact involutive similarity `R_0(R_0(v)) = 2 * v` (`R_0^2 = 2 I_{24}`) and
    norm doubling `normSqInt24 (R_0(v)) = 2 * normSqInt24 v` (`R_0^T R_0 = 2 I_{24}`). -/
theorem pairR0_24_sq_and_normSq (v : Vec24) :
    (∀ i : Fin 24, pairR0_24 (pairR0_24 v) i = 2 * v i) ∧
    normSqInt24 (pairR0_24 v) = 2 * normSqInt24 v := by
  constructor
  · intro i
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
    | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
      simp [pairR0_24]; omega
    | _ + 24 => omega
  · have hpair0 : ∀ a b : Int, (-a + b) * (-a + b) + (a + b) * (a + b) = 2 * (a * a + b * b) := by
      intro a b
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : (-a) * (-a) = a * a := Int.neg_mul_neg a a
      have h2 : (-a) * b = -(a * b) := Int.neg_mul a b
      have h3 : b * (-a) = -(a * b) := by rw [Int.mul_neg, Int.mul_comm]
      have h4 : b * a = a * b := Int.mul_comm b a
      rw [h1, h2, h3, h4]; omega
    have hpairk : ∀ a b : Int, (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
      intro a b
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h4 : b * a = a * b := Int.mul_comm b a
      rw [h4]; omega
    unfold normSqInt24 dotInt24 sum24 pairR0_24
    simp
    have p0 := hpair0 (v 0) (v 12)
    have p1 := hpairk (v 1) (v 13)
    have p2 := hpairk (v 2) (v 14)
    have p3 := hpairk (v 3) (v 15)
    have p4 := hpairk (v 4) (v 16)
    have p5 := hpairk (v 5) (v 17)
    have p6 := hpairk (v 6) (v 18)
    have p7 := hpairk (v 7) (v 19)
    have p8 := hpairk (v 8) (v 20)
    have p9 := hpairk (v 9) (v 21)
    have p10 := hpairk (v 10) (v 22)
    have p11 := hpairk (v 11) (v 23)
    omega

private theorem xor_pm_parity (a b : Bool) :
    (-(if a then (1 : Int) else 0) + (if b then 1 else 0) - (if xor a b then 1 else 0)) % 2 = 0 ∧
    ((if a then (1 : Int) else 0) + (if b then 1 else 0) - (if xor a b then 1 else 0)) % 2 = 0 ∧
    ((if a then (1 : Int) else 0) + (if b then 1 else 0) - (if xor b a then 1 else 0)) % 2 = 0 ∧
    ((if a then (1 : Int) else 0) - (if b then 1 else 0) - (if xor b a then 1 else 0)) % 2 = 0 := by
  cases a <;> cases b <;> decide

private theorem pairR0_bool_parity (f : Fin 24 → Bool) (i : Fin 24) :
    (pairR0_24 (fun j => if f j then (1 : Int) else 0) i -
      (if xor (f i) (swapHalf24 f i) then (1 : Int) else 0)) % 2 = 0 := by
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => dsimp [pairR0_24, swapHalf24]; exact (xor_pm_parity _ _).1
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    dsimp [pairR0_24, swapHalf24]; exact (xor_pm_parity _ _).2.1
  | 12 => dsimp [pairR0_24, swapHalf24]; exact (xor_pm_parity _ _).2.2.1
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
    dsimp [pairR0_24, swapHalf24]; exact (xor_pm_parity _ _).2.2.2
  | _ + 24 => omega

private theorem boolOverlap24_dodecad_sum (f : Fin 24 → Bool) :
    (boolOverlap24 f (golayBit ⟨4094, by decide⟩) : Int) =
      (if f ⟨1, by omega⟩ then 1 else 0) + (if f ⟨2, by omega⟩ then 1 else 0) + (if f ⟨3, by omega⟩ then 1 else 0) +
      (if f ⟨4, by omega⟩ then 1 else 0) + (if f ⟨5, by omega⟩ then 1 else 0) + (if f ⟨6, by omega⟩ then 1 else 0) +
      (if f ⟨7, by omega⟩ then 1 else 0) + (if f ⟨8, by omega⟩ then 1 else 0) + (if f ⟨9, by omega⟩ then 1 else 0) +
      (if f ⟨10, by omega⟩ then 1 else 0) + (if f ⟨11, by omega⟩ then 1 else 0) + (if f ⟨12, by omega⟩ then 1 else 0) := by
  have hdod := golay24_swapHalf_automorphism.2
  have hnat :
      boolOverlap24 f (golayBit ⟨4094, by decide⟩) =
        (if f ⟨1, by omega⟩ then 1 else 0) + (if f ⟨2, by omega⟩ then 1 else 0) + (if f ⟨3, by omega⟩ then 1 else 0) +
        (if f ⟨4, by omega⟩ then 1 else 0) + (if f ⟨5, by omega⟩ then 1 else 0) + (if f ⟨6, by omega⟩ then 1 else 0) +
        (if f ⟨7, by omega⟩ then 1 else 0) + (if f ⟨8, by omega⟩ then 1 else 0) + (if f ⟨9, by omega⟩ then 1 else 0) +
        (if f ⟨10, by omega⟩ then 1 else 0) + (if f ⟨11, by omega⟩ then 1 else 0) + (if f ⟨12, by omega⟩ then 1 else 0) := by
    unfold boolOverlap24 sum24Nat
    simp only [hdod ⟨0, by decide⟩, hdod ⟨1, by decide⟩, hdod ⟨2, by decide⟩,
               hdod ⟨3, by decide⟩, hdod ⟨4, by decide⟩, hdod ⟨5, by decide⟩,
               hdod ⟨6, by decide⟩, hdod ⟨7, by decide⟩, hdod ⟨8, by decide⟩,
               hdod ⟨9, by decide⟩, hdod ⟨10, by decide⟩, hdod ⟨11, by decide⟩,
               hdod ⟨12, by decide⟩, hdod ⟨13, by decide⟩, hdod ⟨14, by decide⟩,
               hdod ⟨15, by decide⟩, hdod ⟨16, by decide⟩, hdod ⟨17, by decide⟩,
               hdod ⟨18, by decide⟩, hdod ⟨19, by decide⟩, hdod ⟨20, by decide⟩,
               hdod ⟨21, by decide⟩, hdod ⟨22, by decide⟩, hdod ⟨23, by decide⟩]
    simp
  have hcast : ∀ b : Bool, ((if b then (1 : Nat) else 0 : Nat) : Int) = if b then 1 else 0 := by
    intro b; cases b <;> rfl
  rw [hnat]
  simp only [Int.natCast_add, hcast]

/-- `pairR0_24` maps ALL of `Λ_24` into `inEvenGolaySub24 ⊆ Λ_24`! -/
theorem pairR0_24_inEvenGolaySub24 {v : Vec24} (hv : inLeech24 v) :
    inEvenGolaySub24 (pairR0_24 v) := by
  have heven_case : ∀ u : Vec24, inEvenGolaySub24 u → inEvenGolaySub24 (pairR0_24 u) := by
    rintro u ⟨c, z, hu_eq, _⟩
    rcases golay24_swapHalf_automorphism.1 c with ⟨cSwap, hcSwap⟩
    let c' := xor12 c cSwap
    have hmod4 : ∀ i : Fin 24, (pairR0_24 u i - 2 * golayInt c' i) % 4 = 0 := by
      have hu_fn : u = fun j => 2 * golayInt c j + 4 * z j := funext hu_eq
      intro i
      have hu_r0 : pairR0_24 u i = 2 * pairR0_24 (golayInt c) i + 4 * pairR0_24 z i := by
        rw [hu_fn, pairR0_24_add, pairR0_24_scale, pairR0_24_scale]
      have hci : golayInt c' i = (if xor (golayBit c i) (swapHalf24 (golayBit c) i) then 1 else 0) := by
        unfold golayInt; dsimp [c']; rw [golay24_linear, hcSwap i]
      have hp := pairR0_bool_parity (golayBit c) i
      have hg_def : (fun j => if golayBit c j then (1 : Int) else 0) = golayInt c := rfl
      rw [hg_def] at hp
      rw [hu_r0, hci]
      omega
    refine ⟨c', fun i => (pairR0_24 u i - 2 * golayInt c' i) / 4, ?_, ?_⟩
    · intro i
      dsimp only
      have hm := hmod4 i
      omega
    · have hsum_pair : sum24 (pairR0_24 u) =
          2 * (u 12 + u 1 + u 2 + u 3 +
               u 4 + u 5 + u 6 + u 7 +
               u 8 + u 9 + u 10 + u 11) := by
        unfold sum24 pairR0_24; simp; omega
      have hov_even : (boolOverlap24 (golayBit c) (golayBit ⟨4094, by decide⟩) : Int) % 2 = 0 := by
        have h := golay24_pairwise_orthogonal c ⟨4094, by decide⟩
        omega
      have hov_eq := boolOverlap24_dodecad_sum (golayBit c)
      have hg_def : ∀ k : Fin 24, (if golayBit c k then (1 : Int) else 0) = golayInt c k := fun _ => rfl
      simp only [hg_def] at hov_eq
      have u1 := hu_eq ⟨1, by omega⟩; have u2 := hu_eq ⟨2, by omega⟩
      have u3 := hu_eq ⟨3, by omega⟩; have u4 := hu_eq ⟨4, by omega⟩
      have u5 := hu_eq ⟨5, by omega⟩; have u6 := hu_eq ⟨6, by omega⟩
      have u7 := hu_eq ⟨7, by omega⟩; have u8 := hu_eq ⟨8, by omega⟩
      have u9 := hu_eq ⟨9, by omega⟩; have u10 := hu_eq ⟨10, by omega⟩
      have u11 := hu_eq ⟨11, by omega⟩; have u12 := hu_eq ⟨12, by omega⟩
      have hsum_pair' : sum24 (pairR0_24 u) =
          2 * (u ⟨12, by omega⟩ + u ⟨1, by omega⟩ + u ⟨2, by omega⟩ + u ⟨3, by omega⟩ +
               u ⟨4, by omega⟩ + u ⟨5, by omega⟩ + u ⟨6, by omega⟩ + u ⟨7, by omega⟩ +
               u ⟨8, by omega⟩ + u ⟨9, by omega⟩ + u ⟨10, by omega⟩ + u ⟨11, by omega⟩) := hsum_pair
      rw [hsum_pair', u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]
      omega
  rcases hv with hv_even | hv_odd
  · exact heven_case v hv_even
  · have hmin_odd : inOddGolayCoset24 minVecOdd := by
      refine ⟨⟨0, by decide⟩, fun i => if i.val = 0 then -1 else 0, ?_, ?_⟩
      · intro i; revert i; unfold minVecOdd golayInt; decide
      · unfold minVecOdd sum24; decide
    have hneg_min : inOddGolayCoset24 (fun i => -minVecOdd i) := by
      rcases leech24_closed_neg (Or.inr hmin_odd) with he | ho
      · exfalso
        rcases he with ⟨c, z, heq, _⟩
        have h0 := heq 0
        simp [minVecOdd] at h0; omega
      · exact ho
    let diff : Vec24 := fun i => v i - minVecOdd i
    have hdiff_even : inEvenGolaySub24 diff := by
      rcases leech24_closed_add (Or.inr hv_odd) (Or.inr hneg_min) with he | ho
      · have hfun : (fun i => v i + -minVecOdd i) = diff := by funext i; dsimp [diff]; omega
        rw [hfun] at he; exact he
      · exfalso
        rcases ho with ⟨c, z, ho_eq, _⟩
        rcases hv_odd with ⟨cv, zv, hv_eq, _⟩
        have h0 := ho_eq 0
        have hv0 := hv_eq 0
        simp [minVecOdd] at h0; omega
    have hR0_min : inEvenGolaySub24 (pairR0_24 minVecOdd) := by
      refine ⟨⟨4094, by decide⟩,
        fun i => if i.val = 0 then 1 else if i.val = 12 then -1 else 0, ?_, ?_⟩
      · intro i; revert i; unfold pairR0_24 minVecOdd golayInt golayBit; decide
      · unfold sum24 pairR0_24 minVecOdd; decide
    have hR0_diff := heven_case diff hdiff_even
    have hsum_even : inEvenGolaySub24 (fun i => pairR0_24 diff i + pairR0_24 minVecOdd i) := by
      rcases leech24_closed_add (Or.inl hR0_diff) (Or.inl hR0_min) with he | ho
      · exact he
      · exfalso
        rcases ho with ⟨c, z, ho_eq, _⟩
        rcases hR0_diff with ⟨cd, zd, hd_eq, _⟩
        rcases hR0_min with ⟨cm, zm, hm_eq, _⟩
        have h0 := ho_eq 0; have hd0 := hd_eq 0; have hm0 := hm_eq 0
        dsimp only at h0
        omega
    have hv_eq : pairR0_24 v = (fun i => pairR0_24 diff i + pairR0_24 minVecOdd i) := by
      funext i
      rw [← pairR0_24_add]
      congr 1; funext j; dsimp [diff]; omega
    rw [hv_eq]
    exact hsum_even

theorem pairR0_24_inLeech24 {v : Vec24} (hv : inLeech24 v) :
    inLeech24 (pairR0_24 v) :=
  Or.inl (pairR0_24_inEvenGolaySub24 hv)

/-- Exact integer invertibility of `rotHalf24 = R_0 / 2` on `Λ_24`:
    `pairR0_24 x i = 2 * rotHalf24 x i`, `pairR0_24 (rotHalf24 x) i = x i`,
    and `2 * normSqInt24 (rotHalf24 x) = normSqInt24 x`. -/
theorem rotHalf24_exact_on_leech24 {x : Vec24} (hx : inLeech24 x) :
    (∀ i : Fin 24, pairR0_24 x i = 2 * rotHalf24 x i) ∧
    (∀ i : Fin 24, pairR0_24 (rotHalf24 x) i = x i) ∧
    2 * normSqInt24 (rotHalf24 x) = normSqInt24 x := by
  have hev := pairR0_24_inEvenGolaySub24 hx
  have h2 : ∀ i : Fin 24, pairR0_24 x i = 2 * rotHalf24 x i := by
    rcases hev with ⟨c, z, heq, _⟩
    intro i
    have hi := heq i
    unfold rotHalf24
    omega
  have hinv : ∀ i : Fin 24, pairR0_24 (rotHalf24 x) i = x i := by
    intro i
    have hsq := (pairR0_24_sq_and_normSq x).1 i
    have hfun : pairR0_24 x = (fun j => 2 * rotHalf24 x j) := funext h2
    rw [hfun, pairR0_24_scale] at hsq
    omega
  have hnorm : 2 * normSqInt24 (rotHalf24 x) = normSqInt24 x := by
    have hsq := (pairR0_24_sq_and_normSq (rotHalf24 x)).2
    have hfun : pairR0_24 (rotHalf24 x) = x := funext hinv
    rw [hfun] at hsq
    omega
  exact ⟨h2, hinv, hnorm⟩

/-! ### Positive Theorem B (`0.5 bpw`, Unrotated `Λ_24 / R_0 Λ_24`, `2^{12}` Cosets) -/

/-- `R_0(Λ_24)` contains `±8 * e_i` for every coordinate `i : Fin 24`. -/
theorem pairR0_24_contains_pm8_basis (i : Fin 24) (s : Int) (hs : s = 1 ∨ s = -1) :
    ∃ u : Vec24, inLeech24 u ∧ pairR0_24 u = axisEightVec i s := by
  let u : Vec24 := fun j => (pairR0_24 (axisEightVec i s) j) / 2
  refine ⟨u, ?_, ?_⟩
  · left
    refine ⟨⟨0, by decide⟩, fun j => u j / 4, ?_, ?_⟩
    · intro j; unfold golayInt u; rw [golay24_zero j]; dsimp only
      rcases hs with rfl | rfl <;> (revert i j; decide)
    · unfold u
      rcases hs with rfl | rfl <;> (revert i; decide)
  · funext j
    unfold u
    rcases hs with rfl | rfl <;> (revert i j; decide)

/-- Sublattice predicate `w ∈ R_0(Λ_24)`. -/
def inR0Leech24 (w : Vec24) : Prop :=
  ∃ u : Vec24, inLeech24 u ∧ w = pairR0_24 u

private theorem normSq_axisEight24 (i : Fin 24) (s : Int) (hs : s = 1 ∨ s = -1) :
    normSqInt24 (axisEightVec i s) = 64 := by
  rcases hs with rfl | rfl <;> (revert i; decide)

/-- Unrotated `0.5 bpw` Voronoi exactness (`Λ_24 / R_0 Λ_24`, `4,096` cosets):
    every Voronoi vector lies in `[-4, 4]^{24} ⊂ E2M1^{24}` with zero `±5` and
    zero nibble-7, and every `v ∈ Λ_24` admits such a Voronoi coset representative. -/
theorem leech24_voronoi_R0_unrotated_exact_e2m1 :
    (∀ v : Vec24, isVoronoiSub24 inR0Leech24 v →
      ∀ i : Fin 24,
        -4 ≤ v i ∧ v i ≤ 4 ∧
        Dyadic.equiv (e2m1FP (encodeE2M1 (v i))) ⟨v i, 0⟩ ∧
        ¬ isNibble7 (encodeE2M1 (v i))) ∧
    (∀ v : Vec24, inLeech24 v →
      ∃ u : Vec24, inLeech24 u ∧
        let r := fun i => v i - pairR0_24 u i;
        isVoronoiSub24 inR0Leech24 r ∧
        ∀ i : Fin 24, -4 ≤ r i ∧ r i ≤ 4 ∧
          Dyadic.equiv (e2m1FP (encodeE2M1 (r i))) ⟨r i, 0⟩ ∧
          ¬ isNibble7 (encodeE2M1 (r i))) := by
  have hbound : ∀ v : Vec24, isVoronoiSub24 inR0Leech24 v → ∀ i : Fin 24, -4 ≤ v i ∧ v i ≤ 4 := by
    intro v hv i
    rcases pairR0_24_contains_pm8_basis i 1 (Or.inl rfl) with ⟨up, hup, heqp⟩
    rcases pairR0_24_contains_pm8_basis i (-1) (Or.inr rfl) with ⟨un, hun, heqn⟩
    have hp := hv.2 (axisEightVec i 1) ⟨up, hup, heqp.symm⟩
    have hn := hv.2 (axisEightVec i (-1)) ⟨un, hun, heqn.symm⟩
    rw [normSqInt24_sub] at hp hn
    have hdot_p : dotInt24 v (axisEightVec i 1) = 8 * v i := by
      unfold dotInt24 axisEightVec sum24
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
      | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => simp; omega
      | _ + 24 => omega
    have hdot_n : dotInt24 v (axisEightVec i (-1)) = -8 * v i := by
      unfold dotInt24 axisEightVec sum24
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
      | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => simp; omega
      | _ + 24 => omega
    have hns_p : normSqInt24 (axisEightVec i 1) = 64 := normSq_axisEight24 i 1 (Or.inl rfl)
    have hns_n : normSqInt24 (axisEightVec i (-1)) = 64 := normSq_axisEight24 i (-1) (Or.inr rfl)
    rw [hdot_p, hns_p] at hp
    rw [hdot_n, hns_n] at hn
    omega
  refine ⟨?_, ?_⟩
  · intro v hv i
    have hb := hbound v hv i
    have he := e2m1_encode_exact_zero_nibble7 (v i) hb
    exact ⟨hb.1, hb.2, he.1, he.2⟩
  · intro v hv
    have hex := exists_voronoi_coset_rep24
      (subP := inR0Leech24)
      ⟨fun _ => 0, leech24_zero, by funext i; revert i; decide⟩
      (fun a b ⟨ua, hua, ha⟩ ⟨ub, hub, hb⟩ =>
        ⟨fun i => ua i + ub i, leech24_closed_add hua hub,
         by funext i; rw [ha, hb, ← pairR0_24_add]⟩)
      (fun w ⟨u, hu, hw⟩ => by rw [hw]; exact pairR0_24_inLeech24 hu)
      v hv
    rcases hex with ⟨w, ⟨u, hu, rfl⟩, hvor⟩
    refine ⟨u, hu, hvor, ?_⟩
    intro i
    have hb := hbound _ hvor i
    have he := e2m1_encode_exact_zero_nibble7 _ hb
    exact ⟨hb.1, hb.2, he.1, he.2⟩

/-! ### Crown-Jewel Positive Theorem A (`1.0 bpw`, Rotated `Λ_24 / 2 Λ_24`, `2^{24}` Cosets) -/

/-- **Golay `d_min = 8` + Parity Shell-64 Exactness Theorem:**
    For EVERY `x ∈ Λ_24` with `normSqInt24 x ≤ 64` (`leechNormSq x ≤ 8`) and EVERY
    pair of distinct coordinates `u ≠ v : Fin 24`, `(x u + x v) / 2` and `(x u - x v) / 2`
    are exact integers in `[-4, 4]` and encode losslessly in OCP `E2M1` with zero
    `±5` and zero magnitude-nibble 7. -/
theorem leech24_shell64_any_pair_rot_exact_e2m1
    {x : Vec24} (hx : inLeech24 x) (hnorm : normSqInt24 x ≤ 64)
    (u v : Fin 24) (huv : u ≠ v) :
    (x u + x v) % 2 = 0 ∧ (x u - x v) % 2 = 0 ∧
    -4 ≤ (x u + x v) / 2 ∧ (x u + x v) / 2 ≤ 4 ∧
    -4 ≤ (x u - x v) / 2 ∧ (x u - x v) / 2 ≤ 4 ∧
    Dyadic.equiv (e2m1FP (encodeE2M1 ((x u + x v) / 2))) ⟨(x u + x v) / 2, 0⟩ ∧
    ¬ isNibble7 (encodeE2M1 ((x u + x v) / 2)) ∧
    Dyadic.equiv (e2m1FP (encodeE2M1 ((x u - x v) / 2))) ⟨(x u - x v) / 2, 0⟩ ∧
    ¬ isNibble7 (encodeE2M1 ((x u - x v) / 2)) := by
  have hpar := leech24_coord_same_parity hx
  have hev_sum : (x u + x v) % 2 = 0 := by
    rcases hpar with he | ho
    · have hu := he u; have hv := he v; omega
    · have hu := ho u; have hv := ho v; omega
  have hev_diff : (x u - x v) % 2 = 0 := by
    rcases hpar with he | ho
    · have hu := he u; have hv := he v; omega
    · have hu := ho u; have hv := ho v; omega
  have hpair_bound : ∀ s : Int, (s = 1 ∨ s = -1) → -4 ≤ (x u + s * x v) / 2 ∧ (x u + s * x v) / 2 ≤ 4 := by
    intro s hs
    let y := (x u + s * x v) / 2
    have h2y : x u + s * x v = 2 * y := by
      dsimp [y]
      rcases hs with rfl | rfl <;> omega
    have hsq_id : 2 * (x u * x u + x v * x v) =
        (x u + s * x v) * (x u + s * x v) + (x u - s * x v) * (x u - s * x v) := by
      rcases hs with rfl | rfl
      · simp only [Int.one_mul, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
        have hc : x v * x u = x u * x v := Int.mul_comm _ _; rw [hc]; omega
      · have hs1 : x u + (-1) * x v = x u - x v := by omega
        have hs2 : x u - (-1) * x v = x u + x v := by omega
        rw [hs1, hs2]
        simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
        have hc : x v * x u = x u * x v := Int.mul_comm _ _; rw [hc]; omega
    -- Step 1: show |y| ≤ 5: if |y| ≥ 6, 2*(x_u^2 + x_v^2) ≥ (2*y)^2 ≥ 144 => x_u^2 + x_v^2 ≥ 72 > 64!
    have hpair_le_norm : x u * x u + x v * x v ≤ normSqInt24 x := by
      let pairFn : Fin 24 → Int := fun i =>
        if i = u then x u * x u else if i = v then x v * x v else 0
      have hle_pt : ∀ i : Fin 24, pairFn i ≤ x i * x i := by
        intro i; dsimp [pairFn]
        split
        · next hiu => subst hiu; omega
        · split
          · next hiv => subst hiv; omega
          · exact sq_nonneg_int (x i)
      have hsum_pair : sum24 pairFn = x u * x u + x v * x v := by
        have hsplit : pairFn = (fun i => (if i = u then x u * x u else 0) + (if i = v then x v * x v else 0)) := by
          funext i; dsimp [pairFn]
          by_cases hiu : i = u
          · subst hiu; simp [huv]
          · simp [hiu]
        rw [hsplit, sum24_add]
        have hsingle : ∀ (p : Fin 24) (val : Int), sum24 (fun i => if i = p then val else 0) = val := by
          intro p val; unfold sum24
          rcases p with ⟨pv, hpv⟩
          match pv with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
          | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => simp
          | _ + 24 => omega
        rw [hsingle u, hsingle v]
      unfold normSqInt24 dotInt24
      rw [← hsum_pair]
      exact sum24_le_sum24 hle_pt
    have hy_le5 : -5 ≤ y ∧ y ≤ 5 := by
      have hnn_other := sq_nonneg_int (x u - s * x v)
      constructor
      · by_cases hlt : y ≤ -6
        · have hp : 12 ≤ -(2 * y) := by omega
          have hm := Int.mul_le_mul hp hp (by omega) (by omega)
          rw [Int.neg_mul_neg, ← h2y] at hm
          omega
        · omega
      · by_cases hgt : 6 ≤ y
        · have hp : 12 ≤ 2 * y := by omega
          have hm := Int.mul_le_mul hp hp (by omega) (by omega)
          rw [← h2y] at hm
          omega
        · omega
    -- Now rule out y = 5 and y = -5 via the 2-case parity + Golay d_min = 8 proof!
    have hy_ne_pm5 : y ≠ 5 ∧ y ≠ -5 := by
      have rule_out : (y = 5 ∨ y = -5) → False := by
        intro hy5
        have h2y_sq : (x u + s * x v) * (x u + s * x v) = 100 := by
          rw [h2y]
          rcases hy5 with hy_p | hy_n
          · rw [hy_p]; decide
          · rw [hy_n]; decide
        have h50 : 50 ≤ x u * x u + x v * x v := by
          have hnn_other := sq_nonneg_int (x u - s * x v)
          omega
        rcases hx with ⟨c, z, hx_eq, _⟩ | ⟨c, z, hx_eq, _⟩
        · -- Even case (m = 0): x_i = 2*c_i + 4*z_i; (x_u ± x_v) = ±10 == 2 mod 4 => c_u ≠ c_v,
          -- so x_u - s*x_v ≠ 0 is even (|x_u - s*x_v| ≥ 2 => x_u^2 + x_v^2 ≥ 52) AND c ≠ 0 => wt(c) ≥ 8!
          have hdiff_mod4 : (x u - s * x v) % 4 = 2 := by
            have hu_eq := hx_eq u; have hv_eq := hx_eq v
            rcases hs with rfl | rfl <;> (rcases hy5 with hy_p | hy_n <;> omega)
          have hdiff_ge4 : 4 ≤ (x u - s * x v) * (x u - s * x v) := by
            by_cases hd0 : 0 ≤ x u - s * x v
            · have hge2 : 2 ≤ x u - s * x v := by omega
              exact Int.mul_le_mul hge2 hge2 (by omega) (by omega)
            · have hge2 : 2 ≤ -(x u - s * x v) := by omega
              have hm := Int.mul_le_mul hge2 hge2 (by omega) (by omega)
              rw [Int.neg_mul_neg] at hm; exact hm
          have h52 : 52 ≤ x u * x u + x v * x v := by omega
          have hcu_ne_cv : golayBit c u ≠ golayBit c v := by
            intro heq_bit
            have hu_eq := hx_eq u; have hv_eq := hx_eq v
            unfold golayInt at hu_eq hv_eq
            rw [heq_bit] at hu_eq
            rcases hs with rfl | rfl <;>
              (cases golayBit c v <;> (rcases hy5 with hy_p | hy_n <;> omega))
          have hc_ne0 : c.val ≠ 0 := by
            intro hc0
            have hc_eq : c = ⟨0, by decide⟩ := Fin.ext hc0
            subst hc_eq
            apply hcu_ne_cv
            rw [golay24_zero u, golay24_zero v]
          have hwt8 : 8 ≤ hammingWeight24 (golayBit c) := golay24_min_weight_eight.1 c hc_ne0
          -- At most ONE of {u, v} has golayBit c = true (in fact, exactly one since golayBit c u ≠ golayBit c v)!
          let remBit : Fin 24 → Bool := fun i => golayBit c i && decide (i ≠ u) && decide (i ≠ v)
          have hwt_rem : 7 ≤ hammingWeight24 remBit := by
            have hpt_wt : ∀ i : Fin 24,
                (if golayBit c i then 1 else 0) =
                (if remBit i then 1 else 0) +
                (if i = u then (if golayBit c u then 1 else 0) else 0) +
                (if i = v then (if golayBit c v then 1 else 0) else 0) := by
              intro i; dsimp [remBit]
              by_cases hiu : i = u
              · subst hiu; simp [huv]
              · by_cases hiv : i = v
                · subst hiv; simp [hiu]
                · simp [hiu, hiv]
            have hsingle_nat : ∀ (p : Fin 24) (val : Nat),
                sum24Nat (fun i => if i = p then val else 0) = val := by
              intro p val; unfold sum24Nat
              rcases p with ⟨pv, hpv⟩
              match pv with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
              | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => simp
              | _ + 24 => omega
            have hsum_add_nat : ∀ f g : Fin 24 → Nat,
                sum24Nat (fun i => f i + g i) = sum24Nat f + sum24Nat g := by
              intro f g; unfold sum24Nat; dsimp only; omega
            have htot : hammingWeight24 (golayBit c) =
                hammingWeight24 remBit +
                (if golayBit c u then 1 else 0) +
                (if golayBit c v then 1 else 0) := by
              unfold hammingWeight24
              rw [sum24Nat_congr hpt_wt, hsum_add_nat, hsum_add_nat, hsingle_nat u, hsingle_nat v]
            have hpair1 : (if golayBit c u then 1 else 0) + (if golayBit c v then 1 else 0) = 1 := by
              cases hbu : golayBit c u <;> cases hbv : golayBit c v
              · exfalso; apply hcu_ne_cv; rw [hbu, hbv]
              · rfl
              · rfl
              · exfalso; apply hcu_ne_cv; rw [hbu, hbv]
            omega
          -- Pointwise lower bound: x_u^2 at u, x_v^2 at v, and 4 at each remBit coordinate!
          let lb : Fin 24 → Int := fun i =>
            (if i = u then x u * x u else 0) +
            (if i = v then x v * x v else 0) +
            4 * (if remBit i then 1 else 0)
          have hlb_pt : ∀ i : Fin 24, lb i ≤ x i * x i := by
            intro i; dsimp [lb, remBit]
            by_cases hiu : i = u
            · subst hiu; simp [huv]
            · by_cases hiv : i = v
              · subst hiv; simp [hiu]
              · simp only [hiu, hiv, ↓reduceIte, not_false_eq_true, decide_true, Bool.and_true, Int.zero_add]
                cases hbi : golayBit c i
                · simp; exact sq_nonneg_int (x i)
                · simp only [↓reduceIte, Int.mul_one]
                  have hxi : x i = 2 + 4 * z i := by rw [hx_eq i]; unfold golayInt; simp [hbi]
                  by_cases hz0 : 0 ≤ z i
                  · have hge2 : 2 ≤ x i := by omega
                    exact Int.mul_le_mul hge2 hge2 (by omega) (by omega)
                  · have hge2 : 2 ≤ -x i := by omega
                    have hm := Int.mul_le_mul hge2 hge2 (by omega) (by omega)
                    rw [Int.neg_mul_neg] at hm; exact hm
          have hsingle_int : ∀ (p : Fin 24) (val : Int),
              sum24 (fun i => if i = p then val else 0) = val := by
            intro p val; unfold sum24
            rcases p with ⟨pv, hpv⟩
            match pv with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
            | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => simp
            | _ + 24 => omega
          have hrem_sum : sum24 (fun i => if remBit i then (1 : Int) else 0) = (hammingWeight24 remBit : Int) := by
            have hcast : ∀ i : Fin 24,
                (if remBit i then (1 : Int) else 0) = ((if remBit i then 1 else 0 : Nat) : Int) := by
              intro i; cases remBit i <;> rfl
            unfold sum24 hammingWeight24 sum24Nat
            simp only [hcast, Int.natCast_add]
          have hsum_lb : sum24 lb = x u * x u + x v * x v + 4 * (hammingWeight24 remBit : Int) := by
            unfold lb
            rw [sum24_add, sum24_add, hsingle_int u, hsingle_int v, sum24_scale, hrem_sum]
          have hle_tot : sum24 lb ≤ normSqInt24 x := by
            unfold normSqInt24 dotInt24; exact sum24_le_sum24 hlb_pt
          omega
        · -- Odd case (m = 1): all 22 other odd coordinates contribute ≥ 1 each => 50 + 22 = 72 > 64!
          let lbOdd : Fin 24 → Int := fun i =>
            if i = u then x u * x u else if i = v then x v * x v else 1
          have hlb_pt : ∀ i : Fin 24, lbOdd i ≤ x i * x i := by
            intro i; dsimp [lbOdd]
            by_cases hiu : i = u
            · subst hiu; simp
            · by_cases hiv : i = v
              · subst hiv; simp [hiu]
              · simp only [hiu, hiv, ↓reduceIte]
                have hxi := hx_eq i
                by_cases hp : 1 ≤ x i
                · exact Int.mul_le_mul hp hp (by omega) (by omega)
                · have hn : 1 ≤ -x i := by omega
                  have hm := Int.mul_le_mul hn hn (by omega) (by omega)
                  rw [Int.neg_mul_neg] at hm; exact hm
          have hsingle_int : ∀ (p : Fin 24) (val : Int),
              sum24 (fun i => if i = p then val else 0) = val := by
            intro p val; unfold sum24
            rcases p with ⟨pv, hpv⟩
            match pv with
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
            | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => simp
            | _ + 24 => omega
          have hlb_eq : lbOdd = (fun i =>
              1 + (if i = u then x u * x u - 1 else 0) + (if i = v then x v * x v - 1 else 0)) := by
            funext i; dsimp [lbOdd]
            by_cases hiu : i = u
            · subst hiu; simp [huv]; omega
            · by_cases hiv : i = v
              · subst hiv; simp [hiu]; omega
              · simp [hiu, hiv]
          have hsum_lb : sum24 lbOdd = 22 + (x u * x u + x v * x v) := by
            rw [hlb_eq, sum24_add, sum24_add, hsingle_int u, hsingle_int v]
            have h24 : sum24 (fun _ => 1) = 24 := by unfold sum24; dsimp only; omega
            rw [h24]; omega
          have hle_tot : sum24 lbOdd ≤ normSqInt24 x := by
            unfold normSqInt24 dotInt24; exact sum24_le_sum24 hlb_pt
          omega
      exact ⟨fun h5 => rule_out (Or.inl h5), fun hm5 => rule_out (Or.inr hm5)⟩
    dsimp [y] at hy_le5 hy_ne_pm5
    omega
  have hp := hpair_bound 1 (Or.inl rfl)
  have hn := hpair_bound (-1) (Or.inr rfl)
  simp only [Int.one_mul] at hp
  have hn' : -4 ≤ (x u - x v) / 2 ∧ (x u - x v) / 2 ≤ 4 := by
    have heq : x u + (-1) * x v = x u - x v := by omega
    rw [heq] at hn; exact hn
  have hep := e2m1_encode_exact_zero_nibble7 ((x u + x v) / 2) hp
  have hen := e2m1_encode_exact_zero_nibble7 ((x u - x v) / 2) hn'
  exact ⟨hev_sum, hev_diff, hp.1, hp.2, hn'.1, hn'.2, hep.1, hep.2, hen.1, hen.2⟩

/-- Sublattice predicate `w ∈ 2 Λ_24`. -/
def inTwoLeech24 (w : Vec24) : Prop :=
  ∃ u : Vec24, inLeech24 u ∧ w = fun i => 2 * u i

private theorem normSq_two_pairFour24 (a b : Fin 24) (hab : a ≠ b)
    (s1 s2 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
    normSqInt24 (fun j => 2 * pairFourVec a b s1 s2 j) = 128 := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> (revert a b hab; decide)

/-- **Unconditional `1.0 bpw` Rotated `Λ_24 / 2 Λ_24` `E2M1^{24}` Exactness Theorem:**
    1. Every Voronoi vector `x ∈ V(2 Λ_24)` (without any auxiliary norm assumption)
       maps under `rotHalf24 = R_0 / 2` into `[-4, 4]^{24}`, reconstructs `x` losslessly
       via `pairR0_24 (rotHalf24 x) = x`, encodes 100% losslessly in OCP `E2M1^{24}`
       with zero `±5` and zero magnitude-nibble 7, and is centrosymmetric (`-x ∈ V(2 Λ_24)`).
    2. Every vector `x ∈ Λ_24` admits a Voronoi coset representative `r = x - 2 u ∈ V(2 Λ_24)`
       whose rotated image `rotHalf24 r` lies in `[-4, 4]^{24} ⊂ E2M1^{24}` with zero
       `±5` and zero magnitude-nibble 7. -/
theorem leech24_voronoi_2L_rot_exact_e2m1 :
    (∀ x : Vec24, isVoronoiSub24 inTwoLeech24 x →
      isVoronoiSub24 inTwoLeech24 (fun i => -x i) ∧
      (∀ i : Fin 24,
        pairR0_24 x i = 2 * rotHalf24 x i ∧
        pairR0_24 (rotHalf24 x) i = x i ∧
        -4 ≤ rotHalf24 x i ∧ rotHalf24 x i ≤ 4 ∧
        Dyadic.equiv (e2m1FP (encodeE2M1 (rotHalf24 x i))) ⟨rotHalf24 x i, 0⟩ ∧
        ¬ isNibble7 (encodeE2M1 (rotHalf24 x i)))) ∧
    (∀ x : Vec24, inLeech24 x →
      ∃ u : Vec24, inLeech24 u ∧
        let r := fun i => x i - 2 * u i;
        isVoronoiSub24 inTwoLeech24 r ∧
        ∀ i : Fin 24,
          -4 ≤ rotHalf24 r i ∧ rotHalf24 r i ≤ 4 ∧
          Dyadic.equiv (e2m1FP (encodeE2M1 (rotHalf24 r i))) ⟨rotHalf24 r i, 0⟩ ∧
          ¬ isNibble7 (encodeE2M1 (rotHalf24 r i))) := by
  have hrot_bound : ∀ x : Vec24, isVoronoiSub24 inTwoLeech24 x →
      ∀ i : Fin 24, -4 ≤ rotHalf24 x i ∧ rotHalf24 x i ≤ 4 := by
    intro x hx i
    -- Test Voronoi inequality against 2 * pairFourVec a b s1 s2 ∈ 2 Λ_24 (`normSqInt24 = 128`)!
    have pair_le8 : ∀ (a b : Fin 24), a ≠ b →
        ∀ (s1 s2 : Int), (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
          s1 * x a + s2 * x b ≤ 8 := by
      intro a b hab s1 s2 hs1 hs2
      let u := pairFourVec a b s1 s2
      have hu : inLeech24 u := pairFourVec_inLeech24 a b hab s1 s2 hs1 hs2
      have hvor := hx.2 (fun j => 2 * u j) ⟨u, hu, rfl⟩
      rw [normSqInt24_sub] at hvor
      have hdot_2u : dotInt24 x (fun j => 2 * u j) = 8 * (s1 * x a + s2 * x b) := by
        unfold dotInt24 u pairFourVec
        dsimp only
        have hpt : ∀ j : Fin 24,
            x j * (2 * ((if j = a then 4 * s1 else 0) + (if j = b then 4 * s2 else 0))) =
            (if j = a then 8 * (s1 * x a) else 0) + (if j = b then 8 * (s2 * x b) else 0) := by
          intro j
          by_cases hja : j = a
          · subst hja; simp only [↓reduceIte, hab, Int.add_zero]; ac_rfl
          · by_cases hjb : j = b
            · subst hjb; simp only [hja, ↓reduceIte, Int.zero_add]; ac_rfl
            · simp [hja, hjb]
        have hsingle : ∀ (p : Fin 24) (val : Int), sum24 (fun j => if j = p then val else 0) = val := by
          intro p val; unfold sum24
          rcases p with ⟨pv, hpv⟩
          match pv with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
          | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => simp
          | _ + 24 => omega
        rw [sum24_congr hpt, sum24_add, hsingle a, hsingle b, Int.mul_add]
      have hns_2u : normSqInt24 (fun j => 2 * u j) = 128 :=
        normSq_two_pairFour24 a b hab s1 s2 hs1 hs2
      rw [hdot_2u, hns_2u] at hvor
      omega
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => have hp := pair_le8 0 12 (by decide) (-1) 1 (Or.inr rfl) (Or.inl rfl); have hn := pair_le8 0 12 (by decide) 1 (-1) (Or.inl rfl) (Or.inr rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 1 => have hp := pair_le8 1 13 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl); have hn := pair_le8 1 13 (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 2 => have hp := pair_le8 2 14 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl); have hn := pair_le8 2 14 (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 3 => have hp := pair_le8 3 15 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl); have hn := pair_le8 3 15 (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 4 => have hp := pair_le8 4 16 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl); have hn := pair_le8 4 16 (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 5 => have hp := pair_le8 5 17 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl); have hn := pair_le8 5 17 (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 6 => have hp := pair_le8 6 18 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl); have hn := pair_le8 6 18 (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 7 => have hp := pair_le8 7 19 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl); have hn := pair_le8 7 19 (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 8 => have hp := pair_le8 8 20 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl); have hn := pair_le8 8 20 (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 9 => have hp := pair_le8 9 21 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl); have hn := pair_le8 9 21 (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 10 => have hp := pair_le8 10 22 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl); have hn := pair_le8 10 22 (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 11 => have hp := pair_le8 11 23 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl); have hn := pair_le8 11 23 (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 12 => have hp := pair_le8 0 12 (by decide) 1 1 (Or.inl rfl) (Or.inl rfl); have hn := pair_le8 0 12 (by decide) (-1) (-1) (Or.inr rfl) (Or.inr rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 13 => have hp := pair_le8 1 13 (by decide) 1 (-1) (Or.inl rfl) (Or.inr rfl); have hn := pair_le8 1 13 (by decide) (-1) 1 (Or.inr rfl) (Or.inl rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 14 => have hp := pair_le8 2 14 (by decide) 1 (-1) (Or.inl rfl) (Or.inr rfl); have hn := pair_le8 2 14 (by decide) (-1) 1 (Or.inr rfl) (Or.inl rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 15 => have hp := pair_le8 3 15 (by decide) 1 (-1) (Or.inl rfl) (Or.inr rfl); have hn := pair_le8 3 15 (by decide) (-1) 1 (Or.inr rfl) (Or.inl rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 16 => have hp := pair_le8 4 16 (by decide) 1 (-1) (Or.inl rfl) (Or.inr rfl); have hn := pair_le8 4 16 (by decide) (-1) 1 (Or.inr rfl) (Or.inl rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 17 => have hp := pair_le8 5 17 (by decide) 1 (-1) (Or.inl rfl) (Or.inr rfl); have hn := pair_le8 5 17 (by decide) (-1) 1 (Or.inr rfl) (Or.inl rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 18 => have hp := pair_le8 6 18 (by decide) 1 (-1) (Or.inl rfl) (Or.inr rfl); have hn := pair_le8 6 18 (by decide) (-1) 1 (Or.inr rfl) (Or.inl rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 19 => have hp := pair_le8 7 19 (by decide) 1 (-1) (Or.inl rfl) (Or.inr rfl); have hn := pair_le8 7 19 (by decide) (-1) 1 (Or.inr rfl) (Or.inl rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 20 => have hp := pair_le8 8 20 (by decide) 1 (-1) (Or.inl rfl) (Or.inr rfl); have hn := pair_le8 8 20 (by decide) (-1) 1 (Or.inr rfl) (Or.inl rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 21 => have hp := pair_le8 9 21 (by decide) 1 (-1) (Or.inl rfl) (Or.inr rfl); have hn := pair_le8 9 21 (by decide) (-1) 1 (Or.inr rfl) (Or.inl rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 22 => have hp := pair_le8 10 22 (by decide) 1 (-1) (Or.inl rfl) (Or.inr rfl); have hn := pair_le8 10 22 (by decide) (-1) 1 (Or.inr rfl) (Or.inl rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | 23 => have hp := pair_le8 11 23 (by decide) 1 (-1) (Or.inl rfl) (Or.inr rfl); have hn := pair_le8 11 23 (by decide) (-1) 1 (Or.inr rfl) (Or.inl rfl); simp [rotHalf24, pairR0_24] at hp hn ⊢; omega
    | _ + 24 => omega
  refine ⟨?_, ?_⟩
  · intro x hx
    have hneg_vor : isVoronoiSub24 inTwoLeech24 (fun i => -x i) := by
      refine ⟨leech24_closed_neg hx.1, ?_⟩
      intro w ⟨u, hu, hw⟩
      subst hw
      have hw_neg := hx.2 (fun i => 2 * (-u i)) ⟨fun i => -u i, leech24_closed_neg hu, rfl⟩
      have heq_neg : (fun i => -x i - 2 * u i) = (fun i => -(x i - 2 * (-u i))) := by
        funext i; omega
      rw [normSqInt24_neg, heq_neg, normSqInt24_neg]
      exact hw_neg
    refine ⟨hneg_vor, ?_⟩
    intro i
    have hrot := rotHalf24_exact_on_leech24 hx.1
    have hb := hrot_bound x hx i
    have he := e2m1_encode_exact_zero_nibble7 (rotHalf24 x i) hb
    exact ⟨hrot.1 i, hrot.2.1 i, hb.1, hb.2, he.1, he.2⟩
  · intro x hx
    have hex := exists_voronoi_coset_rep24
      (subP := inTwoLeech24)
      ⟨fun _ => 0, leech24_zero, by funext i; simp⟩
      (fun a b ⟨ua, hua, ha⟩ ⟨ub, hub, hb⟩ =>
        ⟨fun i => ua i + ub i, leech24_closed_add hua hub,
         by funext i; rw [ha, hb]; dsimp only; omega⟩)
      (fun w ⟨u, hu, hw⟩ => by rw [hw]; exact leech24_closed_scale 2 hu)
      x hx
    rcases hex with ⟨w, ⟨u, hu, rfl⟩, hvor⟩
    refine ⟨u, hu, hvor, ?_⟩
    intro i
    have hb := hrot_bound _ hvor i
    have he := e2m1_encode_exact_zero_nibble7 _ hb
    exact ⟨hb.1, hb.2, he.1, he.2⟩

/-! ### Sharp Negative Obstructions (`1.0 bpw` Unrotated, `1.5 bpw`, and `2.0 bpw`) -/

/-- Unrotated `1.0 bpw` obstruction witness `(5, 1^{23}) ∈ Λ_24` (`normSqInt24 = 48`). -/
def unrotObstructionVec : Vec24 :=
  fun i => if i.val = 0 then 5 else 1

/-- **Sharp Negative Law 1 (Unrotated `1.0 bpw`, `Λ_24 / 2 Λ_24`):**
    `unrotObstructionVec = (5, 1^{23}) ∈ Λ_24` (`normSqInt24 = 48`, `leechNormSq = 6`)
    is Voronoi-minimal modulo `2 Λ_24`, strictly beats `unrotObstructionVec - 2 u` for
    every `u ∈ Λ_24 \ {0, unrotObstructionVec}`, and its ONLY two minimal coset
    representatives `±(5, 1^{23})` both have coordinate `0` equal to `±5` (not
    representable in OCP `E2M1`) — whereas its rotated image `rotHalf24 unrotObstructionVec`
    lies strictly inside `[-4, 4]^{24}`. -/
theorem leech24_unrotated_2L_five_obstruction :
    inLeech24 unrotObstructionVec ∧
    normSqInt24 unrotObstructionVec = 48 ∧
    leechNormSq unrotObstructionVec = 6 ∧
    isVoronoiSub24 inTwoLeech24 unrotObstructionVec ∧
    (∀ u : Vec24, inLeech24 u →
      normSqInt24 (fun i => unrotObstructionVec i - 2 * u i) ≤ 48 →
      ((∀ i : Fin 24, u i = 0) ∧ (unrotObstructionVec ⟨0, by decide⟩ - 2 * u ⟨0, by decide⟩ = 5)) ∨
      ((∀ i : Fin 24, u i = unrotObstructionVec i) ∧
        (unrotObstructionVec ⟨0, by decide⟩ - 2 * u ⟨0, by decide⟩ = -5))) ∧
    (∀ c : Fin 16, ¬ Dyadic.equiv (e2m1FP c) ⟨5, 0⟩ ∧ ¬ Dyadic.equiv (e2m1FP c) ⟨-5, 0⟩) ∧
    (∀ i : Fin 24, -4 ≤ rotHalf24 unrotObstructionVec i ∧ rotHalf24 unrotObstructionVec i ≤ 4) := by
  have hmem : inLeech24 unrotObstructionVec := by
    right
    refine ⟨⟨0, by decide⟩, fun i => if i.val = 0 then 1 else 0, ?_, ?_⟩
    · intro i; revert i; unfold unrotObstructionVec golayInt; decide
    · unfold unrotObstructionVec sum24; decide
  have hns : normSqInt24 unrotObstructionVec = 48 := by decide
  have hlns : leechNormSq unrotObstructionVec = 6 := by decide
  have hunique : ∀ u : Vec24, inLeech24 u →
      normSqInt24 (fun i => unrotObstructionVec i - 2 * u i) ≤ 48 →
      (∀ i : Fin 24, u i = 0) ∨ (∀ i : Fin 24, u i = unrotObstructionVec i) := by
    intro u hu hle
    have hexp2 : normSqInt24 (fun i => unrotObstructionVec i - 2 * u i) =
        48 - 4 * dotInt24 unrotObstructionVec u + 4 * normSqInt24 u := by
      rw [normSqInt24_sub, hns]
      have hd : dotInt24 unrotObstructionVec (fun i => 2 * u i) = 2 * dotInt24 unrotObstructionVec u := by
        unfold dotInt24
        have hpt : ∀ i : Fin 24, unrotObstructionVec i * (2 * u i) = 2 * (unrotObstructionVec i * u i) := by
          intro i; ac_rfl
        rw [sum24_congr hpt, sum24_scale]
      have hn2 : normSqInt24 (fun i => 2 * u i) = 4 * normSqInt24 u := by
        unfold normSqInt24 dotInt24
        have hpt : ∀ i : Fin 24, (2 * u i) * (2 * u i) = 4 * (u i * u i) := by intro i; ac_rfl
        rw [sum24_congr hpt, sum24_scale]
      rw [hd, hn2]; omega
    have hu_le_dot : normSqInt24 u ≤ dotInt24 unrotObstructionVec u := by omega
    by_cases huz : ∀ i : Fin 24, u i = 0
    · exact Or.inl huz
    · right
      have hnz : ∃ i : Fin 24, u i ≠ 0 := by
        by_cases hex : ∃ i : Fin 24, u i ≠ 0
        · exact hex
        · exfalso; apply huz; intro i
          by_cases hi : u i = 0
          · exact hi
          · exfalso; exact hex ⟨i, hi⟩
      have hu32 : 32 ≤ normSqInt24 u := (leech24_min_norm_sq_32.1 u hu hnz).1
      let diff : Vec24 := fun i => unrotObstructionVec i - u i
      have hdiff_in : inLeech24 diff := leech24_closed_sub hmem hu
      have hdiff_ns : normSqInt24 diff ≤ 16 := by
        dsimp [diff]
        rw [normSqInt24_sub, hns]
        omega
      have hdiff_zero : ∀ i : Fin 24, diff i = 0 := by
        intro i
        by_cases hdi : diff i = 0
        · exact hdi
        · exfalso
          have hd32 := (leech24_min_norm_sq_32.1 diff hdiff_in ⟨i, hdi⟩).1
          omega
      intro i
      have h0 := hdiff_zero i
      dsimp [diff] at h0
      omega
  have hvor : isVoronoiSub24 inTwoLeech24 unrotObstructionVec := by
    refine ⟨hmem, ?_⟩
    intro w ⟨u, hu, hw⟩
    subst hw
    dsimp only
    by_cases hgt : 48 < normSqInt24 (fun i => unrotObstructionVec i - 2 * u i)
    · rw [hns]; omega
    · have hcases := hunique u hu (by omega)
      rcases hcases with huz | huv
      · have heq : (fun i => unrotObstructionVec i - 2 * u i) = unrotObstructionVec := by
          funext i; rw [huz i]; omega
        rw [heq]; exact Int.le_refl _
      · have heq : (fun i => unrotObstructionVec i - 2 * u i) = (fun i => -unrotObstructionVec i) := by
          funext i; rw [huv i]; omega
        rw [heq, normSqInt24_neg]; exact Int.le_refl _
  refine ⟨hmem, hns, hlns, hvor, ?_, e2m1_no_five, ?_⟩
  · intro u hu hle
    rcases hunique u hu hle with huz | huv
    · left; refine ⟨huz, ?_⟩; rw [huz ⟨0, by decide⟩]; decide
    · right; refine ⟨huv, ?_⟩; rw [huv ⟨0, by decide⟩]; decide
  · intro i; revert i; decide

/-- Rotated `1.5 bpw` / `2.0 bpw` obstruction witness `x_{80} ∈ Λ_24` (`normSqInt24 = 80`,
    `leechNormSq = 10`, minimal Leech shell strictly above `64`), constructed from row 3
    of `G_24` (`golayBit 8`) with `x_3 = 6`, `x_{15} = 4`, and `+2` on the remaining 7
    support bits of `golayBit 8`. Its rotated image `y_{40} = rotHalf24 x_{80}` has
    `normSqInt24 y_{40} = 40` and `y_{40}[3] = 5 ∉ E2M1`. -/
def rotObstructionVec80 : Vec24 :=
  fun i =>
    if i.val = 3 then 6
    else if i.val = 15 then 4
    else if golayBit ⟨8, by decide⟩ i then 2
    else 0

private theorem cs_strict_voronoi_step {x w : Vec24}
    (_hx_pos : 0 ≤ normSqInt24 x) (hw_pos : 0 < normSqInt24 w)
    (hgap : 4 * normSqInt24 x < normSqInt24 w) :
    normSqInt24 x < normSqInt24 (fun i => x i - w i) := by
  rw [normSqInt24_sub]
  have hcs := cauchy_schwarz_24 x w
  by_cases hd_pos : 0 ≤ dotInt24 x w
  · have h4cs : (2 * dotInt24 x w) * (2 * dotInt24 x w) < normSqInt24 w * normSqInt24 w := by
      have h1 : (2 * dotInt24 x w) * (2 * dotInt24 x w) = 4 * (dotInt24 x w * dotInt24 x w) := by ac_rfl
      have h2 : 4 * (dotInt24 x w * dotInt24 x w) ≤ (4 * normSqInt24 x) * normSqInt24 w := by
        calc 4 * (dotInt24 x w * dotInt24 x w)
            ≤ 4 * (normSqInt24 x * normSqInt24 w) := Int.mul_le_mul_of_nonneg_left hcs (by omega)
          _ = (4 * normSqInt24 x) * normSqInt24 w := by ac_rfl
      have h3 : (4 * normSqInt24 x) * normSqInt24 w < normSqInt24 w * normSqInt24 w :=
        Int.mul_lt_mul_of_pos_right hgap hw_pos
      omega
    have hlt_lin : 2 * dotInt24 x w < normSqInt24 w := by
      by_cases hge : normSqInt24 w ≤ 2 * dotInt24 x w
      · have hm := Int.mul_le_mul hge hge (by omega) (by omega)
        omega
      · omega
    omega
  · omega

/-- **Sharp Negative Law 2 (`1.5 bpw` `Λ_24 / 2 R_0 Λ_24` and `2.0 bpw` `Λ_24 / 4 Λ_24`,
    Both Unrotated and Rotated):**
    1. Unrotated `(5, 1^{23}) ∈ Λ_24` (`normSqInt24 = 48`) is a **strict Voronoi interior
       point** of both `2 R_0(Λ_24)` (`1.5 bpw`) and `4 Λ_24` (`2.0 bpw`) with coordinate
       `0` equal to `5 ∉ E2M1`.
    2. `rotObstructionVec80 ∈ Λ_24` (`normSqInt24 = 80`, `leechNormSq = 10`) is a **strict
       Voronoi interior point** of both `2 R_0(Λ_24)` (`1.5 bpw`) and `4 Λ_24` (`2.0 bpw`)
       whose rotated vector `y_{40} = rotHalf24 rotObstructionVec80` (`normSqInt24 = 40`)
       has coordinate `3` equal to `5 ∉ E2M1` — simultaneously proving that the `normSqInt24 ≤ 64`
       bound in `leech24_shell64_any_pair_rot_exact_e2m1` is **sharp**. -/
theorem leech24_higher_rate_1p5bpw_and_2bpw_five_obstructions :
    -- (1) Unrotated strict interior ±5 witness at 1.5 bpw and 2.0 bpw:
    (inLeech24 unrotObstructionVec ∧
     unrotObstructionVec ⟨0, by decide⟩ = 5 ∧
     (∀ u : Vec24, inLeech24 u → (∃ i : Fin 24, u i ≠ 0) →
       normSqInt24 unrotObstructionVec <
         normSqInt24 (fun i => unrotObstructionVec i - 2 * pairR0_24 u i) ∧
       normSqInt24 unrotObstructionVec <
         normSqInt24 (fun i => unrotObstructionVec i - 4 * u i))) ∧
    -- (2) Rotated strict interior ±5 witness at 1.5 bpw and 2.0 bpw (sharpness of shell 64):
    (inLeech24 rotObstructionVec80 ∧
     normSqInt24 rotObstructionVec80 = 80 ∧
     normSqInt24 (rotHalf24 rotObstructionVec80) = 40 ∧
     rotHalf24 rotObstructionVec80 ⟨3, by decide⟩ = 5 ∧
     (∀ c : Fin 16, ¬ Dyadic.equiv (e2m1FP c) ⟨rotHalf24 rotObstructionVec80 ⟨3, by decide⟩, 0⟩) ∧
     (∀ u : Vec24, inLeech24 u → (∃ i : Fin 24, u i ≠ 0) →
       normSqInt24 rotObstructionVec80 <
         normSqInt24 (fun i => rotObstructionVec80 i - 2 * pairR0_24 u i) ∧
       normSqInt24 rotObstructionVec80 <
         normSqInt24 (fun i => rotObstructionVec80 i - 4 * u i))) := by
  have hmem5 := leech24_unrotated_2L_five_obstruction.1
  have hns5 : normSqInt24 unrotObstructionVec = 48 := by decide
  refine ⟨⟨hmem5, by decide, ?_⟩, ?_⟩
  · intro u hu hnz
    have hu32 := (leech24_min_norm_sq_32.1 u hu hnz).1
    have hns_2r0 : normSqInt24 (fun i => 2 * pairR0_24 u i) = 8 * normSqInt24 u := by
      have h4 : normSqInt24 (fun i => 2 * pairR0_24 u i) = 4 * normSqInt24 (pairR0_24 u) := by
        unfold normSqInt24 dotInt24
        have hpt : ∀ i : Fin 24, (2 * pairR0_24 u i) * (2 * pairR0_24 u i) =
            4 * (pairR0_24 u i * pairR0_24 u i) := by intro i; ac_rfl
        rw [sum24_congr hpt, sum24_scale]
      rw [h4, (pairR0_24_sq_and_normSq u).2]; omega
    have hns_4u : normSqInt24 (fun i => 4 * u i) = 16 * normSqInt24 u := by
      unfold normSqInt24 dotInt24
      have hpt : ∀ i : Fin 24, (4 * u i) * (4 * u i) = 16 * (u i * u i) := by intro i; ac_rfl
      rw [sum24_congr hpt, sum24_scale]
    exact ⟨cs_strict_voronoi_step (by omega) (by omega) (by omega),
           cs_strict_voronoi_step (by omega) (by omega) (by omega)⟩
  · have hmem80 : inLeech24 rotObstructionVec80 := by
      left
      refine ⟨⟨8, by decide⟩,
        fun i => if i.val = 3 ∨ i.val = 15 then 1 else 0, ?_, ?_⟩
      · intro i; revert i; unfold rotObstructionVec80 golayInt golayBit; decide
      · unfold rotObstructionVec80 sum24 golayBit; decide
    have hns80 : normSqInt24 rotObstructionVec80 = 80 := by decide
    let y40 := rotHalf24 rotObstructionVec80
    have hy40_ns : normSqInt24 y40 = 40 := by decide
    have hy40_3 : y40 ⟨3, by decide⟩ = 5 := by decide
    have hno5 : ∀ c : Fin 16, ¬ Dyadic.equiv (e2m1FP c) ⟨y40 ⟨3, by decide⟩, 0⟩ := by
      rw [hy40_3]
      intro c; exact (e2m1_no_five c).1
    refine ⟨hmem80, hns80, hy40_ns, hy40_3, hno5, ?_⟩
    intro u hu hnz
    have hu32 := (leech24_min_norm_sq_32.1 u hu hnz).1
    have hu16 := (leech24_normSq_div16 hu).1
    constructor
    · -- 1.5 bpw: rotObstructionVec80 - 2 * pairR0_24 u = pairR0_24 (y40 - 2 * u)!
      have hrel : (fun i => rotObstructionVec80 i - 2 * pairR0_24 u i) =
          pairR0_24 (fun i => y40 i - 2 * u i) := by
        have hinv := (rotHalf24_exact_on_leech24 hmem80).2.1
        funext i
        rw [pairR0_24_sub, pairR0_24_scale, hinv i]
      rw [hrel, (pairR0_24_sq_and_normSq _).2, hns80]
      suffices hlt40 : normSqInt24 y40 < normSqInt24 (fun i => y40 i - 2 * u i) by
        rw [hy40_ns] at hlt40; omega
      by_cases hu_gt32 : 48 ≤ normSqInt24 u
      · have hns_2u : normSqInt24 (fun i => 2 * u i) = 4 * normSqInt24 u := by
          unfold normSqInt24 dotInt24
          have hpt : ∀ i : Fin 24, (2 * u i) * (2 * u i) = 4 * (u i * u i) := by intro i; ac_rfl
          rw [sum24_congr hpt, sum24_scale]
        exact cs_strict_voronoi_step (by omega) (by omega) (by omega)
      · -- Exact minimal shell normSqInt24 u = 32: prove dotInt24 y40 u ≤ 30 < 32 by parity!
        have hu_eq32 : normSqInt24 u = 32 := by omega
        have hns_2u : normSqInt24 (fun i => 2 * u i) = 128 := by
          unfold normSqInt24 dotInt24 at hu_eq32 ⊢
          have hpt : ∀ i : Fin 24, (2 * u i) * (2 * u i) = 4 * (u i * u i) := by intro i; ac_rfl
          rw [sum24_congr hpt, sum24_scale, hu_eq32]
          decide
        have hd_2u : dotInt24 y40 (fun i => 2 * u i) = 2 * dotInt24 y40 u := by
          unfold dotInt24
          have hpt : ∀ i : Fin 24, y40 i * (2 * u i) = 2 * (y40 i * u i) := by intro i; ac_rfl
          rw [sum24_congr hpt, sum24_scale]
        rw [normSqInt24_sub, hy40_ns, hd_2u, hns_2u]
        -- Show 2 * dotInt24 y40 u ≤ 60 (< 64 => dotInt24 y40 u ≤ 30 < 32)!
        suffices h2dot : 2 * dotInt24 y40 u ≤ 60 by omega
        have hy40_vals : ∀ i : Fin 24, i ≠ ⟨3, by decide⟩ →
            y40 i = 1 ∨ y40 i = -1 ∨ y40 i = 0 := by
          intro i hi; revert i hi; decide
        have hy40_zero_count :
            sum24 (fun i => if i = ⟨3, by decide⟩ then 0 else if y40 i = 0 then -1 else 1) = 7 := by
          decide
        rcases leech24_coord_same_parity hu with heven | hodd
        · -- Even u: for all i ≠ 3, 2 * (y40 i * u i) ≤ u i * u i, and |u 3| ≤ 4!
          have hpt_even : ∀ i : Fin 24,
              2 * (y40 i * u i) ≤ u i * u i + (if i = ⟨3, by decide⟩ then 10 * u ⟨3, by decide⟩ - u ⟨3, by decide⟩ * u ⟨3, by decide⟩ else 0) := by
            intro i
            by_cases hi3 : i = ⟨3, by decide⟩
            · rw [hi3, hy40_3]; simp; omega
            · simp only [hi3, ↓reduceIte, Int.add_zero]
              have hui_ev := heven i
              have h2abs : ∀ a : Int, a % 2 = 0 → 2 * a ≤ a * a ∧ -2 * a ≤ a * a := by
                intro a ha
                constructor
                · by_cases ha2 : 2 ≤ a
                  · exact Int.mul_le_mul ha2 (Int.le_refl a) (by omega) (by omega)
                  · have ha0 : a ≤ 0 := by omega
                    have hnn := sq_nonneg_int a
                    omega
                · by_cases ha_n2 : a ≤ -2
                  · have hp : 2 ≤ -a := by omega
                    have hm := Int.mul_le_mul hp (Int.le_refl (-a)) (by omega) (by omega)
                    rw [Int.neg_mul_neg, Int.mul_neg] at hm
                    omega
                  · have ha0 : 0 ≤ a := by omega
                    have hnn := sq_nonneg_int a
                    omega
              have habs := h2abs (u i) hui_ev
              rcases hy40_vals i hi3 with hy1 | hyn1 | hy0
              · rw [hy1]; omega
              · rw [hyn1]; omega
              · rw [hy0]; simp; exact sq_nonneg_int (u i)
          have hsum_le := sum24_le_sum24 hpt_even
          rw [sum24_scale, sum24_add] at hsum_le
          have hs3 : sum24 (fun i => if i = ⟨3, by decide⟩ then
              10 * u ⟨3, by decide⟩ - u ⟨3, by decide⟩ * u ⟨3, by decide⟩ else 0) =
              10 * u ⟨3, by decide⟩ - u ⟨3, by decide⟩ * u ⟨3, by decide⟩ := by
            unfold sum24; simp
          have hu3_sq_le : u ⟨3, by decide⟩ * u ⟨3, by decide⟩ ≤ 32 := by
            have hle := sum24_single_le (fun j => sq_nonneg_int (u j)) ⟨3, by decide⟩
            unfold normSqInt24 dotInt24 at hu_eq32; omega
          have hu3_cases : u ⟨3, by decide⟩ ≤ 5 := by
            by_cases h6 : 6 ≤ u ⟨3, by decide⟩
            · have hm := Int.mul_le_mul h6 h6 (by omega) (by omega); omega
            · omega
          have hquad_le24 : 10 * u ⟨3, by decide⟩ - u ⟨3, by decide⟩ * u ⟨3, by decide⟩ ≤ 25 := by
            have hsq5 := sq_nonneg_int (u ⟨3, by decide⟩ - 5)
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at hsq5
            omega
          unfold dotInt24; unfold normSqInt24 dotInt24 at hu_eq32
          rw [hu_eq32, hs3] at hsum_le
          omega
        · -- Odd u: u_i^2 ≥ 1 everywhere; on the 8 zero coords of y40, 0 ≤ u_i^2 - 1,
          -- and on the 15 ±1 coords, 2 * y40_i * u_i ≤ u_i^2 + 1!
          have hpt_odd : ∀ i : Fin 24,
              2 * (y40 i * u i) ≤
                u i * u i +
                (if i = ⟨3, by decide⟩ then 0 else if y40 i = 0 then -1 else 1) +
                (if i = ⟨3, by decide⟩ then 10 * u ⟨3, by decide⟩ - u ⟨3, by decide⟩ * u ⟨3, by decide⟩ else 0) := by
            intro i
            by_cases hi3 : i = ⟨3, by decide⟩
            · rw [hi3, hy40_3]; simp; omega
            · simp only [hi3, ↓reduceIte, Int.add_zero]
              rcases hy40_vals i hi3 with hy1 | hyn1 | hy0
              · have h10 : (1 : Int) ≠ 0 := by decide
                simp only [hy1, h10, ↓reduceIte, Int.one_mul]
                have hsq1 := sq_nonneg_int (u i - 1)
                rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at hsq1; omega
              · have hn10 : (-1 : Int) ≠ 0 := by decide
                simp only [hyn1, hn10, ↓reduceIte]
                have hsq1 := sq_nonneg_int (u i + 1)
                rw [Int.add_mul, Int.mul_add, Int.mul_add] at hsq1; omega
              · simp only [hy0, ↓reduceIte, Int.zero_mul, Int.mul_zero]
                have hui_odd := hodd i
                by_cases hp : 1 ≤ u i
                · have hm := Int.mul_le_mul hp hp (by omega) (by omega); omega
                · have hn : 1 ≤ -u i := by omega
                  have hm := Int.mul_le_mul hn hn (by omega) (by omega)
                  rw [Int.neg_mul_neg] at hm; omega
          have hsum_le := sum24_le_sum24 hpt_odd
          rw [sum24_scale, sum24_add, sum24_add, hy40_zero_count] at hsum_le
          have hs3 : sum24 (fun i => if i = ⟨3, by decide⟩ then
              10 * u ⟨3, by decide⟩ - u ⟨3, by decide⟩ * u ⟨3, by decide⟩ else 0) =
              10 * u ⟨3, by decide⟩ - u ⟨3, by decide⟩ * u ⟨3, by decide⟩ := by
            unfold sum24; simp
          -- Since all 23 other odd coordinates satisfy u_j^2 ≥ 1, u_3^2 ≤ 32 - 23 = 9, so u_3 ≤ 3!
          have hu3_le3 : u ⟨3, by decide⟩ ≤ 3 := by
            have hpt1 : ∀ j : Fin 24,
                (if j = ⟨3, by decide⟩ then u ⟨3, by decide⟩ * u ⟨3, by decide⟩ else 1) ≤ u j * u j := by
              intro j
              by_cases hj3 : j = ⟨3, by decide⟩
              · subst hj3; simp
              · simp only [hj3, ↓reduceIte]
                have huj_odd := hodd j
                by_cases hp : 1 ≤ u j
                · exact Int.mul_le_mul hp hp (by omega) (by omega)
                · have hn : 1 ≤ -u j := by omega
                  have hm := Int.mul_le_mul hn hn (by omega) (by omega)
                  rw [Int.neg_mul_neg] at hm; exact hm
            have hs23 : sum24 (fun j => if j = ⟨3, by decide⟩ then
                u ⟨3, by decide⟩ * u ⟨3, by decide⟩ else 1) =
                23 + u ⟨3, by decide⟩ * u ⟨3, by decide⟩ := by
              unfold sum24; simp; omega
            have hle32 := sum24_le_sum24 hpt1
            unfold normSqInt24 dotInt24 at hu_eq32
            rw [hs23, hu_eq32] at hle32
            by_cases hgt3 : 4 ≤ u ⟨3, by decide⟩
            · have hm := Int.mul_le_mul hgt3 hgt3 (by omega) (by omega); omega
            · omega
          have hquad_le21 : 10 * u ⟨3, by decide⟩ - u ⟨3, by decide⟩ * u ⟨3, by decide⟩ ≤ 21 := by
            -- (u_3 - 3) * (7 - u_3) ... or since u_3 ≤ 3:
            -- 21 - (10*a - a^2) = (3 - a) * (7 - a) ≥ 0 because 3 - a ≥ 0 and 7 - a ≥ 4 ≥ 0!
            have hf1 : 0 ≤ 3 - u ⟨3, by decide⟩ := by omega
            have hf2 : 0 ≤ 7 - u ⟨3, by decide⟩ := by omega
            have hm := Int.mul_nonneg hf1 hf2
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at hm
            omega
          unfold dotInt24; unfold normSqInt24 dotInt24 at hu_eq32
          rw [hu_eq32, hs3] at hsum_le
          omega
    · -- 2.0 bpw: normSqInt24 (4 * u) = 16 * normSqInt24 u ≥ 512 > 4 * 80 = 320!
      have hns_4u : normSqInt24 (fun i => 4 * u i) = 16 * normSqInt24 u := by
        unfold normSqInt24 dotInt24
        have hpt : ∀ i : Fin 24, (4 * u i) * (4 * u i) = 16 * (u i * u i) := by intro i; ac_rfl
        rw [sum24_congr hpt, sum24_scale]
      exact cs_strict_voronoi_step (by omega) (by omega) (by omega)

end Leech24AndMoETier
