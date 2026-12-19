/-
Copyright (c) 2026 Keven Crick.
Licensed under the Apache-2.0 License.
-/
import Leech24AndMoETier

/-!
# Self-duality (unimodularity) of the scaled Leech lattice `L_24 = √8 · Λ_24`

Stage A1 of the Leech24 index/coset companion. Imports `Leech24AndMoETier` unmodified.

* `leech24_dot_div8`: integrality, `⟨u, v⟩ ≡ 0 (mod 8)` for all `u v ∈ L_24`.
* `leech24_dual_subset`: every integer vector `y` with `⟨y, v⟩ ≡ 0 (mod 8)` for all `v ∈ L_24`
  lies in `L_24`.

Since `8 Z^24 ⊆ L_24` (`axisEightVec_inLeech24`), the dual of `L_24` with respect to `⟨·,·⟩ / 8`
lies in `Z^24`; the two theorems together therefore say that `Λ_24` is self-dual, i.e. unimodular.
That last equivalence is standard lattice theory and is not itself formalized here.

Related work: unimodularity of `Λ_24` was previously checked in Lean in basis form by J. D. Endres
(lattice-simd, doi:10.5281/zenodo.25025978, 9 Dec 2026: an explicit basis of determinant `2^36` with
Gram matrix divisible by 8). The present module proves self-duality directly for the predicate-defined
lattice (integrality and dual containment), without a basis.
-/

namespace Leech24AndMoETier

/-! ### Small helpers -/

theorem re1083_sum24_single_mul (p : Fin 24) (c : Int) (y : Vec24) :
    sum24 (fun k => if k = p then c * y k else 0) = c * y p := by
  unfold sum24
  rcases p with ⟨pv, hpv⟩
  match pv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11
  | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => simp
  | _ + 24 => omega

theorem re1083_sum24_mod2_congr {f g : Fin 24 → Int} (h : ∀ i : Fin 24, f i % 2 = g i % 2) :
    sum24 f % 2 = sum24 g % 2 := by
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

theorem re1083_dot_pairFour_pm (y : Vec24) (i j : Fin 24) :
    dotInt24 y (pairFourVec i j 1 (-1)) = 4 * y i - 4 * y j := by
  unfold dotInt24 pairFourVec
  have hpt : ∀ k : Fin 24,
      y k * ((if k = i then 4 * 1 else 0) + (if k = j then 4 * (-1) else 0)) =
        (if k = i then 4 * y k else 0) - (if k = j then 4 * y k else 0) := by
    intro k
    have e1 : y k * (if k = i then 4 * 1 else 0) = (if k = i then 4 * y k else 0) := by
      by_cases h : k = i
      · rw [ite_eq_left h, ite_eq_left h]; omega
      · rw [ite_eq_right h, ite_eq_right h]; omega
    have e2 : y k * (if k = j then 4 * (-1) else 0) = -(if k = j then 4 * y k else 0) := by
      by_cases h : k = j
      · rw [ite_eq_left h, ite_eq_left h]; omega
      · rw [ite_eq_right h, ite_eq_right h]; omega
    rw [Int.mul_add, e1, e2]
    omega
  rw [sum24_congr hpt, sum24_sub, re1083_sum24_single_mul, re1083_sum24_single_mul]

theorem re1083_dot_minVecOdd (y : Vec24) :
    dotInt24 y minVecOdd = sum24 y - 4 * y ⟨0, by decide⟩ := by
  unfold dotInt24 minVecOdd sum24
  simp <;> omega

theorem re1083_two_codeword_inLeech24 (c : Fin 4096) :
    inLeech24 (fun i => 2 * golayInt c i) := by
  left
  refine ⟨c, fun _ => 0, ?_, ?_⟩
  · intro i; simp
  · have hs : sum24 (fun i => 2 * golayInt c i) = 2 * sum24 (golayInt c) := sum24_scale 2 (golayInt c)
    have hw := golayInt_sum_eq_weight c
    have hd := golay24_doubly_even c
    rw [hs, hw]
    omega

/-! ### A1 (i): integrality -/

/-- **Integrality of `L_24`:** `⟨u, v⟩ ≡ 0 (mod 8)` for all `u v ∈ L_24` (polarization of
    `‖x‖² ≡ 0 (mod 16)`). -/
theorem leech24_dot_div8 {u v : Vec24} (hu : inLeech24 u) (hv : inLeech24 v) :
    dotInt24 u v % 8 = 0 := by
  have h1 := (leech24_normSq_div16 hu).1
  have h2 := (leech24_normSq_div16 hv).1
  have h3 := (leech24_normSq_div16 (leech24_closed_sub hu hv)).1
  rw [normSqInt24_sub] at h3
  omega

/-! ### A1 (ii): the dual lies in `L_24` -/

/-- **Dual containment:** every `y ∈ Z^24` with `⟨y, v⟩ ≡ 0 (mod 8)` for all `v ∈ L_24`
    lies in `L_24`. -/
theorem leech24_dual_subset (y : Vec24)
    (hy : ∀ v : Vec24, inLeech24 v → dotInt24 y v % 8 = 0) :
    inLeech24 y := by
  -- (a) all coordinates share the parity of `y 0`
  have hpar : ∀ i : Fin 24, y i % 2 = y ⟨0, by decide⟩ % 2 := by
    intro i
    by_cases h0 : i = ⟨0, by decide⟩
    · rw [h0]
    · have hne : (⟨0, by decide⟩ : Fin 24) ≠ i := fun e => h0 e.symm
      have hd := hy _ (pairFourVec_inLeech24 ⟨0, by decide⟩ i hne 1 (-1) (Or.inl rfl) (Or.inr rfl))
      rw [re1083_dot_pairFour_pm] at hd
      omega
  obtain ⟨m, hmdef⟩ : ∃ m : Int, m = y ⟨0, by decide⟩ % 2 := ⟨_, rfl⟩
  have hm01 : m = 0 ∨ m = 1 := by omega
  obtain ⟨q, hqdef⟩ : ∃ q : Fin 24 → Int, ∀ i, q i = (y i - m) / 2 := ⟨fun i => (y i - m) / 2, fun _ => rfl⟩
  have hq : ∀ i : Fin 24, y i = m + 2 * q i := by
    intro i
    have h1 := hpar i
    have h2 := hqdef i
    omega
  -- (b) the second bits `q mod 2` are orthogonal to every Golay codeword, hence a codeword
  obtain ⟨w, hwdef⟩ : ∃ w : Fin 24 → Bool, ∀ i, w i = decide (q i % 2 = 1) :=
    ⟨fun i => decide (q i % 2 = 1), fun _ => rfl⟩
  have horth : ∀ c : Fin 4096, boolOverlap24 w (golayBit c) % 2 = 0 := by
    intro c
    have hd := hy _ (re1083_two_codeword_inLeech24 c)
    -- dot y (2c) = 2 m wt(c) + 4 Σ_{i ∈ c} q i
    have hpt : ∀ i : Fin 24, y i * (2 * golayInt c i) =
        2 * m * golayInt c i + 4 * (golayInt c i * q i) := by
      intro i
      have hqi := hq i
      unfold golayInt
      cases golayBit c i
      · simp
      · simp <;> omega
    have hdot : dotInt24 y (fun i => 2 * golayInt c i) =
        2 * m * sum24 (golayInt c) + 4 * sum24 (fun i => golayInt c i * q i) := by
      unfold dotInt24
      dsimp only
      rw [sum24_congr hpt, sum24_add, sum24_scale (2 * m), sum24_scale 4]
    rw [hdot] at hd
    have hw := golayInt_sum_eq_weight c
    have hdbl := golay24_doubly_even c
    rw [hw] at hd
    have hS : sum24 (fun i => golayInt c i * q i) % 2 = 0 := by
      rcases hm01 with h | h <;> rw [h] at hd <;> omega
    -- Σ_{i ∈ c} q i ≡ overlap(w, c) (mod 2)
    have hcong : ∀ i : Fin 24, (golayInt c i * q i) % 2 =
        (if w i && golayBit c i then (1 : Int) else 0) % 2 := by
      intro i
      unfold golayInt
      by_cases hb : golayBit c i
      · by_cases hw' : q i % 2 = 1
        · have : w i = true := by rw [hwdef i]; simp [hw']
          simp [hb, this, hw']
        · have : w i = false := by rw [hwdef i]; simp [hw']
          simp [hb, this] <;> omega
      · simp [hb]
    have h2 := re1083_sum24_mod2_congr hcong
    have hcast : (boolOverlap24 w (golayBit c) : Int) =
        sum24 (fun i => if w i && golayBit c i then (1 : Int) else 0) := by
      have hc : ∀ i : Fin 24, (if w i && golayBit c i then (1 : Int) else 0) =
          ((if w i && golayBit c i then 1 else 0 : Nat) : Int) := by
        intro i; cases (w i && golayBit c i) <;> rfl
      rw [sum24_congr hc]
      unfold boolOverlap24 sum24Nat sum24
      simp only [Int.natCast_add]
    omega
  obtain ⟨c0, hc0⟩ := (golay24_self_dual.2 w).mp horth
  -- (c) y = m 1 + 2 c0 + 4 z
  obtain ⟨z, hzdef⟩ : ∃ z : Vec24, ∀ i, z i = (q i - golayInt c0 i) / 2 :=
    ⟨fun i => (q i - golayInt c0 i) / 2, fun _ => rfl⟩
  have hqz : ∀ i : Fin 24, q i = golayInt c0 i + 2 * z i := by
    intro i
    have hwi := hc0 i
    have hzi := hzdef i
    have hwq := hwdef i
    unfold golayInt at hzi ⊢
    by_cases hb : golayBit c0 i
    · have hw1 : w i = true := by rw [hwi]; exact hb
      rw [hw1] at hwq
      have h1 : q i % 2 = 1 := of_decide_eq_true hwq.symm
      simp [hb] at hzi ⊢; omega
    · have hw0 : w i = false := by rw [hwi]; simpa using hb
      rw [hw0] at hwq
      have h0 : ¬ q i % 2 = 1 := of_decide_eq_false hwq.symm
      simp [hb] at hzi ⊢; omega
  have hy_eq : ∀ i : Fin 24, y i = m + 2 * golayInt c0 i + 4 * z i := by
    intro i; have h1 := hq i; have h2 := hqz i; omega
  -- (d) the sum rule from the odd minimal vector (-3, 1^23)
  have hodd := leech24_min_norm_sq_32.2.2.2.1
  have hd := hy _ hodd
  rw [re1083_dot_minVecOdd] at hd
  have hy0 := hy_eq ⟨0, by decide⟩
  rcases hm01 with hm | hm
  · left
    refine ⟨c0, z, ?_, ?_⟩
    · intro i; have := hy_eq i; rw [hm] at this; omega
    · rw [hm] at hy0; omega
  · right
    refine ⟨c0, z, ?_, ?_⟩
    · intro i; have := hy_eq i; rw [hm] at this; omega
    · rw [hm] at hy0; omega

/-- **Self-duality of `L_24`** (both directions): for `y ∈ Z^24`,
    `y ∈ L_24 ↔ ∀ v ∈ L_24, ⟨y, v⟩ ≡ 0 (mod 8)`. -/
theorem leech24_self_dual (y : Vec24) :
    inLeech24 y ↔ ∀ v : Vec24, inLeech24 v → dotInt24 y v % 8 = 0 :=
  ⟨fun hy _ hv => leech24_dot_div8 hy hv, leech24_dual_subset y⟩

end Leech24AndMoETier
