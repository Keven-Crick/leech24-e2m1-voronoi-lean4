/-
Copyright (c) 2026 Keven Crick.
Licensed under the Apache-2.0 License.
-/
import Init

/-!
Exact Zipf Mixed-Tier Mixture-of-Experts (`MoE`) Frobenius, `L1`, and Euclidean `L2`
error bounds in pure-`Init` exact integer and signed rational (`SRat`, zero floating-point)
arithmetic:
1. Exact Frobenius matrix-vector squared norm bound `‖(W_hat - W) x‖_2^2 ≤ ‖W_hat - W‖_F^2 ‖x‖_2^2`,
2. Exact Top-`k` / weighted expert mixture `y = ∑_e w_e (W_e x)` hot/cold tier decomposition
   (`moe_mixed_tier_error_bound`) in both `L1` norm and squared Euclidean `L2` norm:
   `‖y_hat - y‖ ≤ (∑_{e ∈ H} w_e) * eps_hot + (∑_{e ∉ H} w_e) * eps_cold`,
3. Exact hot-mass monotonicity and `rho_H ≥ 3/4` (`0.75`) error-envelope dominance, plus
   an explicit 16-expert harmonic Zipf(`s = 1`) Top-7 hot-tier witness (`rho_H = 1868724 / 2436559 > 3/4`).
-/

namespace Leech24AndMoETier

/-! ### Exact Signed Rational Arithmetic (`SRat`, Zero Floating-Point) -/

/-- Exact signed rational fraction `num / den` with `0 < den`. -/
structure SRat where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving Repr, DecidableEq

namespace SRat

def ofInt (z : Int) : SRat := ⟨z, 1, by decide⟩

def equiv (a b : SRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def le (a b : SRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : SRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def add (a b : SRat) : SRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : SRat) : SRat :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : SRat) : SRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def divByPosNat (a : SRat) (k : Nat) (hk : 0 < k) : SRat :=
  ⟨a.num, a.den * k, Nat.mul_pos a.den_pos hk⟩

end SRat

/-! ### Exact Finite-Sum Linear Algebra Over `Fin n → Int` -/

/-- Exact recursive sum `∑_{i=0}^{n-1} f(i)` over `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f ⟨i.val, by omega⟩) + f ⟨n, by omega⟩

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i : Fin n, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h ⟨i.val, by omega⟩), h ⟨k, by omega⟩]

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, Int.add_mul]

theorem sumFin_le {n : Nat} {f g : Fin n → Int} (h : ∀ i : Fin n, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h ⟨i.val, by omega⟩)
    have h2 := h ⟨k, by omega⟩
    omega

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i : Fin n, 0 ≤ f i) :
    0 ≤ sumFin f := by
  rw [← sumFin_zero n]
  exact sumFin_le h

theorem sumFin_single_le {n : Nat} {f : Fin n → Int}
    (h : ∀ j : Fin n, 0 ≤ f j) (i : Fin n) :
    f i ≤ sumFin f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [sumFin]
    by_cases hik : i.val < k
    · have h1 := ih (fun j => h ⟨j.val, by omega⟩) ⟨i.val, hik⟩
      have h2 := h ⟨k, by omega⟩
      have hi_eq : (⟨i.val, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
      rw [hi_eq] at h1
      omega
    · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext (by dsimp only; have := i.isLt; omega)
      rw [hi_eq]
      have h1 := sumFin_nonneg (fun j : Fin k => h ⟨j.val, by omega⟩)
      omega

theorem sumFin_swap {m n : Nat} (F : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => F i j)) =
    sumFin (fun j => sumFin (fun i => F i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    rw [sumFin_zero]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have hn : 0 ≤ -a := by omega
    have hm := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hm
    exact hm

/-- Integer absolute value `|a|`. -/
def intAbs (a : Int) : Int :=
  if 0 ≤ a then a else -a

theorem intAbs_nonneg (a : Int) : 0 ≤ intAbs a := by
  unfold intAbs; split <;> omega

theorem intAbs_add_le (a b : Int) : intAbs (a + b) ≤ intAbs a + intAbs b := by
  unfold intAbs; split <;> split <;> split <;> omega

theorem intAbs_mul_nonneg_left {w : Int} (hw : 0 ≤ w) (a : Int) :
    intAbs (w * a) = w * intAbs a := by
  unfold intAbs
  by_cases ha : 0 ≤ a
  · have hwa : 0 ≤ w * a := Int.mul_nonneg hw ha
    simp [ha, hwa]
  · have hna : 0 ≤ -a := by omega
    have hwna : 0 ≤ w * (-a) := Int.mul_nonneg hw hna
    by_cases hwz : w = 0
    · subst hwz; simp
    · have hwa_neg : ¬ (0 ≤ w * a) := by
        have hwpos : 0 < w := by omega
        have hapos : 0 < -a := by omega
        have hp : 0 < w * (-a) := Int.mul_pos hwpos hapos
        rw [Int.mul_neg] at hp; omega
      simp [ha, hwa_neg, Int.mul_neg]

theorem sumFin_abs_le : ∀ {n : Nat} (f : Fin n → Int),
    intAbs (sumFin f) ≤ sumFin (fun i => intAbs (f i))
  | 0, _ => by simp [sumFin, intAbs]
  | k + 1, f => by
    simp only [sumFin]
    have ih := sumFin_abs_le (fun i : Fin k => f ⟨i.val, by omega⟩)
    have htri := intAbs_add_le (sumFin (fun i : Fin k => f ⟨i.val, by omega⟩)) (f ⟨k, by omega⟩)
    omega

/-! ### Vector Norms, Matrix-Vector Product, and Exact Frobenius Inequality -/

/-- `L1` norm `∑_{i=0}^{d-1} |v_i|` of a `d`-dimensional vector. -/
def vecL1 {d : Nat} (v : Fin d → Int) : Int :=
  sumFin (fun i => intAbs (v i))

/-- Dot product `∑_{i=0}^{d-1} u_i * v_i` of two `d`-dimensional vectors. -/
def vecDot {d : Nat} (u v : Fin d → Int) : Int :=
  sumFin (fun i => u i * v i)

/-- Squared Euclidean `L2` norm `∑_{i=0}^{d-1} v_i^2`. -/
def vecNormSq {d : Nat} (v : Fin d → Int) : Int :=
  vecDot v v

/-- Exact matrix-vector product `(W x)_i = ∑_{j=0}^{n-1} W_{i,j} * x_j`. -/
def matVec {d n : Nat} (W : Fin d → Fin n → Int) (x : Fin n → Int) (i : Fin d) : Int :=
  vecDot (W i) x

/-- Squared Frobenius norm `∑_{i=0}^{d-1} ∑_{j=0}^{n-1} M_{i,j}^2`. -/
def matFrobSq {d n : Nat} (M : Fin d → Fin n → Int) : Int :=
  sumFin (fun i => vecNormSq (M i))

theorem vecNormSq_nonneg {d : Nat} (v : Fin d → Int) : 0 ≤ vecNormSq v :=
  sumFin_nonneg (fun i => int_sq_nonneg (v i))

/-- Exact `d`-dimensional integer Cauchy-Schwarz inequality `(u · v)^2 ≤ ‖u‖_2^2 ‖v‖_2^2`. -/
theorem vecDot_sq_le_normSq {d : Nat} (u v : Fin d → Int) :
    vecDot u v * vecDot u v ≤ vecNormSq u * vecNormSq v := by
  by_cases hu : vecNormSq u = 0
  · have huz : ∀ i : Fin d, u i = 0 := by
      intro i
      have hle := sumFin_single_le (fun j => int_sq_nonneg (u j)) i
      unfold vecNormSq vecDot at hu
      have h0 : u i * u i = 0 := by have hnn := int_sq_nonneg (u i); omega
      rcases Int.mul_eq_zero.mp h0 with h | h <;> exact h
    have hdot : vecDot u v = 0 := by
      unfold vecDot
      have hpt : ∀ i : Fin d, u i * v i = 0 := by intro i; rw [huz i]; simp
      rw [sumFin_congr hpt, sumFin_zero]
    rw [hdot, hu]; simp
  · have hupos : 0 < vecNormSq u := by have := vecNormSq_nonneg u; omega
    let A := vecNormSq u
    let D := vecDot u v
    have hnn : 0 ≤ sumFin (fun i => (A * v i - D * u i) * (A * v i - D * u i)) :=
      sumFin_nonneg (fun i => int_sq_nonneg _)
    have hexp : ∀ i : Fin d,
        (A * v i - D * u i) * (A * v i - D * u i) =
          (A * A) * (v i * v i) - (2 * A * D) * (u i * v i) + (D * D) * (u i * u i) := by
      intro i
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h1 : (A * v i) * (A * v i) = (A * A) * (v i * v i) := by ac_rfl
      have h2 : (A * v i) * (D * u i) = (A * D) * (u i * v i) := by ac_rfl
      have h3 : (D * u i) * (A * v i) = (A * D) * (u i * v i) := by ac_rfl
      have h4 : (D * u i) * (D * u i) = (D * D) * (u i * u i) := by ac_rfl
      have h5 : (2 * A * D) * (u i * v i) = (A * D) * (u i * v i) + (A * D) * (u i * v i) := by
        calc (2 * A * D) * (u i * v i) = 2 * ((A * D) * (u i * v i)) := by ac_rfl
          _ = (A * D) * (u i * v i) + (A * D) * (u i * v i) := by omega
      rw [h1, h2, h3, h4, h5]; omega
    rw [sumFin_congr hexp, sumFin_add, sumFin_sub,
        sumFin_mul_left, sumFin_mul_left, sumFin_mul_left] at hnn
    have hA : sumFin (fun i => u i * u i) = A := rfl
    have hD : sumFin (fun i => u i * v i) = D := rfl
    have hB : sumFin (fun i => v i * v i) = vecNormSq v := rfl
    rw [hA, hD, hB] at hnn
    have hfactor : (A * A) * vecNormSq v - (2 * A * D) * D + (D * D) * A =
        A * (A * vecNormSq v - D * D) := by
      rw [Int.mul_sub]
      have e1 : (A * A) * vecNormSq v = A * (A * vecNormSq v) := by ac_rfl
      have e2 : (2 * A * D) * D = A * (D * D) + A * (D * D) := by
        calc (2 * A * D) * D = 2 * (A * (D * D)) := by ac_rfl
          _ = A * (D * D) + A * (D * D) := by omega
      have e3 : (D * D) * A = A * (D * D) := by ac_rfl
      rw [e1, e2, e3]; omega
    rw [hfactor] at hnn
    by_cases hgoal : D * D ≤ A * vecNormSq v
    · exact hgoal
    · exfalso
      have hneg : 0 < D * D - A * vecNormSq v := by omega
      have hpos : 0 < A * (D * D - A * vecNormSq v) := Int.mul_pos hupos hneg
      have hneg_eq : A * (A * vecNormSq v - D * D) = -(A * (D * D - A * vecNormSq v)) := by
        rw [Int.mul_sub, Int.mul_sub]; omega
      omega

/-- **Exact Frobenius Matrix-Vector Squared Error Bound:**
    `‖(W_hat - W) x‖_2^2 ≤ ‖W_hat - W‖_F^2 * ‖x‖_2^2` for all `d × n` matrices and inputs `x`. -/
theorem moe_frobenius_expert_sq_bound {d n : Nat}
    (WHat W : Fin d → Fin n → Int) (x : Fin n → Int) :
    vecNormSq (fun i => matVec WHat x i - matVec W x i) ≤
      matFrobSq (fun i j => WHat i j - W i j) * vecNormSq x := by
  let diffM : Fin d → Fin n → Int := fun i j => WHat i j - W i j
  have hrow : ∀ i : Fin d,
      (matVec WHat x i - matVec W x i) * (matVec WHat x i - matVec W x i) ≤
        vecNormSq (diffM i) * vecNormSq x := by
    intro i
    have hlin : matVec WHat x i - matVec W x i = vecDot (diffM i) x := by
      unfold matVec vecDot diffM
      rw [← sumFin_sub]
      apply sumFin_congr; intro j; rw [Int.sub_mul]
    rw [hlin]
    exact vecDot_sq_le_normSq (diffM i) x
  unfold vecNormSq vecDot matFrobSq
  rw [← sumFin_mul_right]
  exact sumFin_le hrow

/-! ### Exact Mixed-Tier MoE Mixture Error Bound (`moe_mixed_tier_error_bound`) -/

/-- Exact weighted expert mixture `y_i = ∑_{e=0}^{E-1} w_e * (W_e x)_i`. -/
def moeMixture {E d n : Nat}
    (w : Fin E → Int) (W : Fin E → Fin d → Fin n → Int) (x : Fin n → Int) (i : Fin d) : Int :=
  sumFin (fun e => w e * matVec (W e) x i)

/-- Sum of routing weights over hot-tier experts (`isHot e = true`). -/
def hotWeightSum {E : Nat} (w : Fin E → Int) (isHot : Fin E → Bool) : Int :=
  sumFin (fun e => if isHot e then w e else 0)

/-- Sum of routing weights over cold-tier experts (`isHot e = false`). -/
def coldWeightSum {E : Nat} (w : Fin E → Int) (isHot : Fin E → Bool) : Int :=
  sumFin (fun e => if isHot e then 0 else w e)

/-- Total routing weight `∑_{e=0}^{E-1} w_e = hotWeightSum + coldWeightSum`. -/
theorem hot_plus_cold_eq_totalWeight {E : Nat} (w : Fin E → Int) (isHot : Fin E → Bool) :
    hotWeightSum w isHot + coldWeightSum w isHot = sumFin w := by
  unfold hotWeightSum coldWeightSum
  rw [← sumFin_add]
  apply sumFin_congr
  intro e
  cases isHot e <;> simp

private theorem tier_bound_linear_decomp {E : Nat}
    (w : Fin E → Int) (isHot : Fin E → Bool) (epsHot epsCold : Int) :
    sumFin (fun e => w e * (if isHot e then epsHot else epsCold)) =
      hotWeightSum w isHot * epsHot + coldWeightSum w isHot * epsCold := by
  unfold hotWeightSum coldWeightSum
  rw [← sumFin_mul_right, ← sumFin_mul_right, ← sumFin_add]
  apply sumFin_congr
  intro e
  cases isHot e <;> simp

private theorem int_le_of_sq_le_sq {a b : Int} (hb : 0 ≤ b) (hsq : a * a ≤ b * b) :
    a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b + 1 ≤ a := by omega
    have hm := Int.mul_le_mul hgt hgt (by omega) (by omega)
    rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one] at hm
    omega

/-- **Exact Mixed-Tier MoE Mixture Error Theorem (`moe_mixed_tier_error_bound`):**
    For any `E`-expert weighted / Top-`k` mixture `y = ∑_e w_e (W_e x)` (`w_e ≥ 0`)
    partitioned into hot experts `isHot e = true` (error bound `epsHot ≥ 0`) and cold
    experts `isHot e = false` (error bound `epsCold ≥ 0`):
    1. **Exact `L1` mixture bound:** If `‖(W_hat_e - W_e) x‖_1 ≤ epsHot` on hot experts and
       `≤ epsCold` on cold experts, then
       `‖y_hat - y‖_1 ≤ (∑_{e ∈ H} w_e) * epsHot + (∑_{e ∉ H} w_e) * epsCold`.
    2. **Exact Euclidean `L2` / Frobenius mixture bound:** If `‖(W_hat_e - W_e) x‖_2^2 ≤ epsHot^2`
       on hot experts and `≤ epsCold^2` on cold experts (implied in particular by Frobenius bounds
       `‖W_hat_e - W_e‖_F^2 ‖x‖_2^2 ≤ eps^2`), then without square roots:
       `‖y_hat - y‖_2^2 ≤ ((∑_{e ∈ H} w_e) * epsHot + (∑_{e ∉ H} w_e) * epsCold)^2`. -/
theorem moe_mixed_tier_error_bound {E d n : Nat}
    (w : Fin E → Int) (hw : ∀ e : Fin E, 0 ≤ w e)
    (isHot : Fin E → Bool)
    (W WHat : Fin E → Fin d → Fin n → Int)
    (x : Fin n → Int)
    (epsHot epsCold : Int) (hHot0 : 0 ≤ epsHot) (hCold0 : 0 ≤ epsCold) :
    let errVec : Fin d → Int := fun i => moeMixture w WHat x i - moeMixture w W x i;
    let mixBound : Int := hotWeightSum w isHot * epsHot + coldWeightSum w isHot * epsCold;
    -- (1) L1 norm mixture bound:
    (((∀ e : Fin E,
        vecL1 (fun i => matVec (WHat e) x i - matVec (W e) x i) ≤
          if isHot e then epsHot else epsCold) →
      vecL1 errVec ≤ mixBound)) ∧
    -- (2) Squared Euclidean L2 norm mixture bound:
    (((∀ e : Fin E,
        vecNormSq (fun i => matVec (WHat e) x i - matVec (W e) x i) ≤
          (if isHot e then epsHot else epsCold) * (if isHot e then epsHot else epsCold)) →
      vecNormSq errVec ≤ mixBound * mixBound)) := by
  dsimp only
  let dExp : Fin E → Fin d → Int := fun e i => matVec (WHat e) x i - matVec (W e) x i
  let bExp : Fin E → Int := fun e => if isHot e then epsHot else epsCold
  have hb_nonneg : ∀ e : Fin E, 0 ≤ bExp e := by
    intro e; dsimp [bExp]; cases isHot e <;> assumption
  have herr_eq : ∀ i : Fin d,
      moeMixture w WHat x i - moeMixture w W x i = sumFin (fun e => w e * dExp e i) := by
    intro i; unfold moeMixture; rw [← sumFin_sub]
    apply sumFin_congr; intro e; dsimp [dExp]; rw [Int.mul_sub]
  constructor
  · intro hL1
    have hstep1 : vecL1 (fun i => moeMixture w WHat x i - moeMixture w W x i) ≤
        sumFin (fun i => sumFin (fun e => w e * intAbs (dExp e i))) := by
      unfold vecL1
      apply sumFin_le
      intro i
      dsimp only
      rw [herr_eq i]
      have htri := sumFin_abs_le (fun e => w e * dExp e i)
      have habs_w : sumFin (fun e => intAbs (w e * dExp e i)) =
          sumFin (fun e => w e * intAbs (dExp e i)) := by
        apply sumFin_congr; intro e; exact intAbs_mul_nonneg_left (hw e) (dExp e i)
      rw [← habs_w]; exact htri
    rw [sumFin_swap] at hstep1
    have hstep2 : sumFin (fun e => sumFin (fun i => w e * intAbs (dExp e i))) ≤
        sumFin (fun e => w e * bExp e) := by
      apply sumFin_le
      intro e
      rw [sumFin_mul_left]
      exact Int.mul_le_mul_of_nonneg_left (hL1 e) (hw e)
    rw [tier_bound_linear_decomp] at hstep2
    omega
  · intro hL2
    -- Pairwise dot bound: vecDot (dExp e1) (dExp e2) ≤ bExp e1 * bExp e2 via Cauchy-Schwarz!
    have hpair_dot : ∀ e1 e2 : Fin E,
        vecDot (dExp e1) (dExp e2) ≤ bExp e1 * bExp e2 := by
      intro e1 e2
      have hcs := vecDot_sq_le_normSq (dExp e1) (dExp e2)
      have hb1 := hL2 e1; have hb2 := hL2 e2
      have hprod_sq : vecNormSq (dExp e1) * vecNormSq (dExp e2) ≤
          (bExp e1 * bExp e2) * (bExp e1 * bExp e2) := by
        have hm := Int.mul_le_mul hb1 hb2 (vecNormSq_nonneg _) (int_sq_nonneg _)
        have hre : (bExp e1 * bExp e1) * (bExp e2 * bExp e2) =
            (bExp e1 * bExp e2) * (bExp e1 * bExp e2) := by ac_rfl
        rw [hre] at hm; exact hm
      exact int_le_of_sq_le_sq (Int.mul_nonneg (hb_nonneg e1) (hb_nonneg e2)) (by omega)
    -- Expand vecNormSq errVec as double sum over e1, e2!
    have hexpand : vecNormSq (fun i => moeMixture w WHat x i - moeMixture w W x i) =
        sumFin (fun e1 => sumFin (fun e2 => (w e1 * w e2) * vecDot (dExp e1) (dExp e2))) := by
      unfold vecNormSq vecDot
      have hpt_i : ∀ i : Fin d,
          (moeMixture w WHat x i - moeMixture w W x i) * (moeMixture w WHat x i - moeMixture w W x i) =
          sumFin (fun e1 => sumFin (fun e2 => (w e1 * w e2) * (dExp e1 i * dExp e2 i))) := by
        intro i
        rw [herr_eq i, ← sumFin_mul_right]
        apply sumFin_congr; intro e1
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro e2
        ac_rfl
      rw [sumFin_congr hpt_i, sumFin_swap]
      apply sumFin_congr; intro e1
      rw [sumFin_swap]
      apply sumFin_congr; intro e2
      rw [sumFin_mul_left]
    rw [hexpand]
    have hle_double :
        sumFin (fun e1 => sumFin (fun e2 => (w e1 * w e2) * vecDot (dExp e1) (dExp e2))) ≤
        sumFin (fun e1 => sumFin (fun e2 => (w e1 * bExp e1) * (w e2 * bExp e2))) := by
      apply sumFin_le; intro e1
      apply sumFin_le; intro e2
      have hww : 0 ≤ w e1 * w e2 := Int.mul_nonneg (hw e1) (hw e2)
      have hm := Int.mul_le_mul_of_nonneg_left (hpair_dot e1 e2) hww
      have hre : (w e1 * w e2) * (bExp e1 * bExp e2) = (w e1 * bExp e1) * (w e2 * bExp e2) := by ac_rfl
      rw [← hre]; exact hm
    have hfact :
        sumFin (fun e1 => sumFin (fun e2 => (w e1 * bExp e1) * (w e2 * bExp e2))) =
        (sumFin (fun e => w e * bExp e)) * (sumFin (fun e => w e * bExp e)) := by
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro e1
      rw [← sumFin_mul_left]
    rw [hfact, tier_bound_linear_decomp] at hle_double
    exact hle_double

/-! ### Exact Rational Hot-Mass Monotonicity and `rho_H ≥ 3/4` (`0.75`) Bound -/

/-- Exact rational mixed-tier error formula `rho * epsHot + (1 - rho) * epsCold`. -/
def mixTierErrRat (rho epsHot epsCold : SRat) : SRat :=
  SRat.add (SRat.mul rho epsHot) (SRat.mul (SRat.sub (SRat.ofInt 1) rho) epsCold)

/-- **Exact Hot-Mass Monotonicity & `rho_H ≥ 3/4` (`0.75`) Dominance Theorem:**
    1. **Monotonicity over `SRat`:** Whenever `epsHot ≤ epsCold` and `rho1 ≤ rho2`,
       `mixTierErrRat rho2 epsHot epsCold ≤ mixTierErrRat rho1 epsHot epsCold`
       (and strictly `<` whenever `rho1 < rho2` and `epsHot < epsCold`).
    2. **Exact `rho_H ≥ 3/4` (`0.75`) bound over `SRat`:** Whenever `3/4 ≤ rho` and
       `epsHot ≤ epsCold`, `mixTierErrRat rho epsHot epsCold ≤ (3 * epsHot + epsCold) / 4`.
    3. **Integer-weight `rho_H ≥ 3/4` bound:** Whenever `hotMass + coldMass = totalMass`
       with `3 * totalMass ≤ 4 * hotMass` and `epsHot ≤ epsCold`,
       `4 * (hotMass * epsHot + coldMass * epsCold) ≤ totalMass * (3 * epsHot + epsCold)`. -/
theorem moe_hot_mass_monotonicity_and_0p75_bound :
    (∀ (rho1 rho2 epsHot epsCold : SRat),
      SRat.le epsHot epsCold → SRat.le rho1 rho2 →
      SRat.le (mixTierErrRat rho2 epsHot epsCold) (mixTierErrRat rho1 epsHot epsCold)) ∧
    (∀ (rho1 rho2 epsHot epsCold : SRat),
      SRat.lt epsHot epsCold → SRat.lt rho1 rho2 →
      SRat.lt (mixTierErrRat rho2 epsHot epsCold) (mixTierErrRat rho1 epsHot epsCold)) ∧
    (∀ (rho epsHot epsCold : SRat),
      SRat.le epsHot epsCold → SRat.le ⟨3, 4, by decide⟩ rho →
      SRat.le (mixTierErrRat rho epsHot epsCold)
        (SRat.divByPosNat (SRat.add (SRat.mul (SRat.ofInt 3) epsHot) epsCold) 4 (by decide))) ∧
    (∀ (hotMass coldMass totalMass epsHot epsCold : Int),
      hotMass + coldMass = totalMass →
      3 * totalMass ≤ 4 * hotMass →
      epsHot ≤ epsCold →
      4 * (hotMass * epsHot + coldMass * epsCold) ≤ totalMass * (3 * epsHot + epsCold)) := by
  have mixTier_diff_id : ∀ (r1 r2 eh ec : SRat),
      (mixTierErrRat r1 eh ec).num * ((mixTierErrRat r2 eh ec).den : Int) -
      (mixTierErrRat r2 eh ec).num * ((mixTierErrRat r1 eh ec).den : Int) =
      ((r1.den : Int) * (r2.den : Int) * (eh.den : Int) * (ec.den : Int)) *
        ((r2.num * (r1.den : Int) - r1.num * (r2.den : Int)) *
         (ec.num * (eh.den : Int) - eh.num * (ec.den : Int))) := by
    intro r1 r2 eh ec
    unfold mixTierErrRat SRat.add SRat.mul SRat.sub SRat.ofInt
    dsimp only
    simp only [Nat.one_mul, Int.natCast_one, Int.natCast_mul, Int.one_mul, Int.mul_one,
               Int.sub_mul, Int.mul_sub, Int.add_mul]
    have t1 : r1.num * eh.num * ((r1.den : Int) * (ec.den : Int)) * ((r2.den : Int) * (eh.den : Int) * ((r2.den : Int) * (ec.den : Int))) =
        (r1.den : Int) * (r2.den : Int) * (eh.den : Int) * (ec.den : Int) * (r1.num * (r2.den : Int) * (eh.num * (ec.den : Int))) := by ac_rfl
    have t2 : (r1.den : Int) * ec.num * ((r1.den : Int) * (eh.den : Int)) * ((r2.den : Int) * (eh.den : Int) * ((r2.den : Int) * (ec.den : Int))) =
        (r2.den : Int) * ec.num * ((r2.den : Int) * (eh.den : Int)) * ((r1.den : Int) * (eh.den : Int) * ((r1.den : Int) * (ec.den : Int))) := by ac_rfl
    have t3 : r1.num * ec.num * ((r1.den : Int) * (eh.den : Int)) * ((r2.den : Int) * (eh.den : Int) * ((r2.den : Int) * (ec.den : Int))) =
        (r1.den : Int) * (r2.den : Int) * (eh.den : Int) * (ec.den : Int) * (r1.num * (r2.den : Int) * (ec.num * (eh.den : Int))) := by ac_rfl
    have t4 : r2.num * eh.num * ((r2.den : Int) * (ec.den : Int)) * ((r1.den : Int) * (eh.den : Int) * ((r1.den : Int) * (ec.den : Int))) =
        (r1.den : Int) * (r2.den : Int) * (eh.den : Int) * (ec.den : Int) * (r2.num * (r1.den : Int) * (eh.num * (ec.den : Int))) := by ac_rfl
    have t5 : r2.num * ec.num * ((r2.den : Int) * (eh.den : Int)) * ((r1.den : Int) * (eh.den : Int) * ((r1.den : Int) * (ec.den : Int))) =
        (r1.den : Int) * (r2.den : Int) * (eh.den : Int) * (ec.den : Int) * (r2.num * (r1.den : Int) * (ec.num * (eh.den : Int))) := by ac_rfl
    rw [t1, t2, t3, t4, t5]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r1 r2 eh ec heps hrho
    unfold SRat.le at heps hrho ⊢
    have hid := mixTier_diff_id r1 r2 eh ec
    have hprod : 0 ≤ ((r1.den : Int) * (r2.den : Int) * (eh.den : Int) * (ec.den : Int)) *
        ((r2.num * (r1.den : Int) - r1.num * (r2.den : Int)) *
         (ec.num * (eh.den : Int) - eh.num * (ec.den : Int))) :=
      Int.mul_nonneg
        (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega))
        (Int.mul_nonneg (by omega) (by omega))
    omega
  · intro r1 r2 eh ec heps hrho
    unfold SRat.lt at heps hrho ⊢
    have hid := mixTier_diff_id r1 r2 eh ec
    have hd1 : 0 < (r1.den : Int) := by have := r1.den_pos; omega
    have hd2 : 0 < (r2.den : Int) := by have := r2.den_pos; omega
    have hdeh : 0 < (eh.den : Int) := by have := eh.den_pos; omega
    have hdec : 0 < (ec.den : Int) := by have := ec.den_pos; omega
    have hprod : 0 < ((r1.den : Int) * (r2.den : Int) * (eh.den : Int) * (ec.den : Int)) *
        ((r2.num * (r1.den : Int) - r1.num * (r2.den : Int)) *
         (ec.num * (eh.den : Int) - eh.num * (ec.den : Int))) :=
      Int.mul_pos
        (Int.mul_pos (Int.mul_pos (Int.mul_pos hd1 hd2) hdeh) hdec)
        (Int.mul_pos (by omega) (by omega))
    omega
  · intro r eh ec heps hrho34
    unfold SRat.le at heps hrho34 ⊢
    dsimp only at hrho34
    have h4c : ((4 : Nat) : Int) = 4 := rfl
    rw [h4c] at hrho34
    have hid :
        (SRat.divByPosNat (SRat.add (SRat.mul (SRat.ofInt 3) eh) ec) 4 (by decide)).num *
          ((mixTierErrRat r eh ec).den : Int) -
        (mixTierErrRat r eh ec).num *
          ((SRat.divByPosNat (SRat.add (SRat.mul (SRat.ofInt 3) eh) ec) 4 (by decide)).den : Int) =
        ((r.den : Int) * (eh.den : Int) * (ec.den : Int)) *
          ((4 * r.num - 3 * (r.den : Int)) * (ec.num * (eh.den : Int) - eh.num * (ec.den : Int))) := by
      unfold mixTierErrRat SRat.divByPosNat SRat.add SRat.mul SRat.sub SRat.ofInt
      dsimp only
      have h4 : ((4 : Nat) : Int) = 4 := rfl
      simp only [Nat.one_mul, Int.natCast_one, Int.natCast_mul, h4, Int.one_mul, Int.mul_one,
                 Int.sub_mul, Int.mul_sub, Int.add_mul]
      have s1 : 3 * eh.num * (ec.den : Int) * ((r.den : Int) * (eh.den : Int) * ((r.den : Int) * (ec.den : Int))) =
          (r.den : Int) * (eh.den : Int) * (ec.den : Int) * (3 * (r.den : Int) * (eh.num * (ec.den : Int))) := by ac_rfl
      have s2 : ec.num * (eh.den : Int) * ((r.den : Int) * (eh.den : Int) * ((r.den : Int) * (ec.den : Int))) =
          (r.den : Int) * (eh.den : Int) * (ec.den : Int) * ((r.den : Int) * (ec.num * (eh.den : Int))) := by ac_rfl
      have s3 : r.num * eh.num * ((r.den : Int) * (ec.den : Int)) * ((eh.den : Int) * (ec.den : Int) * 4) =
          (r.den : Int) * (eh.den : Int) * (ec.den : Int) * (4 * r.num * (eh.num * (ec.den : Int))) := by ac_rfl
      have s4 : (r.den : Int) * ec.num * ((r.den : Int) * (eh.den : Int)) * ((eh.den : Int) * (ec.den : Int) * 4) =
          4 * ((r.den : Int) * (eh.den : Int) * (ec.den : Int) * ((r.den : Int) * (ec.num * (eh.den : Int)))) := by ac_rfl
      have s5 : r.num * ec.num * ((r.den : Int) * (eh.den : Int)) * ((eh.den : Int) * (ec.den : Int) * 4) =
          (r.den : Int) * (eh.den : Int) * (ec.den : Int) * (4 * r.num * (ec.num * (eh.den : Int))) := by ac_rfl
      have s7 : (r.den : Int) * (eh.den : Int) * (ec.den : Int) * (3 * (r.den : Int) * (ec.num * (eh.den : Int))) =
          3 * ((r.den : Int) * (eh.den : Int) * (ec.den : Int) * ((r.den : Int) * (ec.num * (eh.den : Int)))) := by ac_rfl
      rw [s1, s2, s3, s4, s5, s7]
      omega
    have hprod : 0 ≤ ((r.den : Int) * (eh.den : Int) * (ec.den : Int)) *
        ((4 * r.num - 3 * (r.den : Int)) * (ec.num * (eh.den : Int) - eh.num * (ec.den : Int))) :=
      Int.mul_nonneg
        (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
        (Int.mul_nonneg (by omega) (by omega))
    omega
  · intro hotM coldM totM eh ec htot hrho heps
    have hgap : 0 ≤ (4 * hotM - 3 * totM) * (ec - eh) :=
      Int.mul_nonneg (by omega) (by omega)
    have hid : totM * (3 * eh + ec) - 4 * (hotM * eh + coldM * ec) =
        (4 * hotM - 3 * totM) * (ec - eh) := by
      have hc : coldM = totM - hotM := by omega
      rw [hc]
      simp only [Int.mul_add, Int.sub_mul, Int.mul_sub]
      have a1 : totM * (3 * eh) = 3 * totM * eh := by ac_rfl
      have a2 : 4 * (hotM * eh) = 4 * hotM * eh := by ac_rfl
      have a3 : 4 * (totM * ec) = 4 * totM * ec := by ac_rfl
      have a4 : 4 * (hotM * ec) = 4 * hotM * ec := by ac_rfl
      have a5 : 3 * totM * ec = 3 * (totM * ec) := by ac_rfl
      rw [a1, a2, a3, a4, a5]
      omega
    omega

/-! ### Constructive 16-Expert Harmonic Zipf(`s = 1`) Hot-Tier Witness -/

/-- Exact integer-scaled harmonic Zipf(`s = 1`) expert routing weights on `16` experts:
    `w_e = 720720 / (e + 1)` (`720720 = lcm(1, 2, ..., 16)`). -/
def zipf16Weight (e : Fin 16) : Int :=
  720720 / ((e.val : Int) + 1)

/-- Top-7 hot-tier membership `e < 7` on `16` experts. -/
def zipf16Top7Hot (e : Fin 16) : Bool :=
  decide (e.val < 7)

/-- Constructive verification that under harmonic Zipf(`s = 1`) routing across `16`
    experts, the Top-7 hot tier captures `1868724 / 2436559 > 3/4` (`76.70% ≥ 75%`)
    of total routing mass and satisfies the `rho_H ≥ 0.75` error dominance bound. -/
theorem zipf16_top7_exceeds_0p75 :
    (∀ e : Fin 16, 0 < zipf16Weight e ∧ ((e.val : Int) + 1) * zipf16Weight e = 720720) ∧
    sumFin zipf16Weight = 2436559 ∧
    hotWeightSum zipf16Weight zipf16Top7Hot = 1868724 ∧
    coldWeightSum zipf16Weight zipf16Top7Hot = 567835 ∧
    3 * sumFin zipf16Weight < 4 * hotWeightSum zipf16Weight zipf16Top7Hot ∧
    (∀ (epsHot epsCold : Int), epsHot ≤ epsCold →
      4 * (hotWeightSum zipf16Weight zipf16Top7Hot * epsHot +
           coldWeightSum zipf16Weight zipf16Top7Hot * epsCold) ≤
      sumFin zipf16Weight * (3 * epsHot + epsCold)) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, ?_⟩
  · intro e; revert e; decide
  · intro epsHot epsCold heps
    exact moe_hot_mass_monotonicity_and_0p75_bound.2.2.2
      (hotWeightSum zipf16Weight zipf16Top7Hot)
      (coldWeightSum zipf16Weight zipf16Top7Hot)
      (sumFin zipf16Weight)
      epsHot epsCold
      (hot_plus_cold_eq_totalWeight zipf16Weight zipf16Top7Hot)
      (by decide)
      heps

end Leech24AndMoETier
