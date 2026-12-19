/-
Copyright (c) 2026 Keven Crick.
Licensed under the Apache-2.0 License.
-/
import Leech24Cosets

/-!
# The `2^12` classes of `L_24` modulo `R_0 L_24`

Stage C2 of the Leech24 index/coset companion. Imports `Leech24Cosets` (stage B), which imports
`Leech24SelfDual` (stage A1) and `Leech24AndMoETier` unmodified. `R_0` is the package's `pairR0_24`
(`R_0^2 = 2`, `R_0 L_24 ⊆ L_24`), and `R_0 L_24` is the package's `inR0Leech24`.

* `leech24_R0L_iff_tests12`: for `x ∈ L_24`, `x ∈ R_0 L_24` iff `⟨x, q_k⟩ ≡ 0 (mod 16)` for 12 explicit
  vectors `q_k = R_0 t_(s k)` (images of 12 of stage B's test vectors).
* `leech24_modR0L_classes`: the class map `clsR0 x k = (⟨x, q_k⟩ / 8) mod 2` satisfies
  `clsR0 u = clsR0 v ↔ u - v ∈ R_0 L_24` on `L_24`, and every `k : Fin 12 → Bool` is attained.
  Hence `L_24 / R_0 L_24` is in bijection with the `2^12` Boolean vectors of length 12. This is a
  bijection statement, not a cardinality statement.

Related work: a determinant `2^12` for an image of the Leech lattice under a norm-2 similarity was
checked in basis form by J. D. Endres (lattice-simd, doi:10.5281/zenodo.25025978, 9 Dec 2026). The
class bijection here is stated for the predicate-defined lattice, without a basis.
-/

namespace Leech24AndMoETier

/-! ### Linear-algebra helpers -/

theorem c2_dot_congr (x : Vec24) {f g : Vec24} (h : ∀ i : Fin 24, f i = g i) :
    dotInt24 x f = dotInt24 x g :=
  congrArg (dotInt24 x) (funext h)

theorem c2_dot_add_right (x f g : Vec24) :
    dotInt24 x (fun i => f i + g i) = dotInt24 x f + dotInt24 x g := by
  unfold dotInt24
  rw [← sum24_add]
  apply sum24_congr
  intro i
  exact Int.mul_add (x i) (f i) (g i)

theorem c2_dot_scale_right (x f : Vec24) (c : Int) :
    dotInt24 x (fun i => c * f i) = c * dotInt24 x f := by
  unfold dotInt24
  rw [← sum24_scale]
  apply sum24_congr
  intro i
  exact Int.mul_left_comm (x i) c (f i)

theorem c2_dot_zero_right (x : Vec24) : dotInt24 x (fun _ => 0) = 0 := by
  unfold dotInt24 sum24
  simp only [Int.mul_zero, Int.add_zero]

/-- `R_0` is symmetric for the standard inner product. -/
theorem c2_R0_symm (a b : Vec24) : dotInt24 (pairR0_24 a) b = dotInt24 a (pairR0_24 b) := by
  unfold dotInt24 sum24
  simp [pairR0_24, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg] <;> omega

theorem c2_R0R0_dot (a b : Vec24) : dotInt24 (pairR0_24 a) (pairR0_24 b) = 2 * dotInt24 a b := by
  rw [c2_R0_symm, c2_dot_congr a (pairR0_24_sq_and_normSq b).1, c2_dot_scale_right]

/-! ### Explicit tables -/

/-- The 12 selected stage-B test indices. -/
def c2SelTbl : List Nat := [0, 1, 2, 3, 4, 5, 11, 12, 13, 14, 15, 23]

def c2s (k : Fin 12) : Fin 24 := ⟨c2SelTbl.getD k.val 0 % 24, Nat.mod_lt _ (by decide)⟩

/-- `R_0 t_l` for all 24 stage-B test vectors (row-major 24 × 24). -/
def c2RTTbl : List Int := [-4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 2, 4, 0, 2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 0, -2, 0, 0, 0, -2, -2, -2, 0, -2, 2, 0, 4, 0, 0, 0, 2, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0, 0, -2, -2, -2, 0, -2, -2, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 2, 0, 2, -2, 0, 2, 0, -2, -2, -2, 0, -2, -2, 0, 2, 0, 0, 0, 4, 2, 2, 0, 2, 2, 0, 2, 2, 0, 0, 0, 0, -2, -2, 0, -2, -2, 0, -2, 2, 0, 0, 2, 2, 4, 0, 2, 2, 0, 2, 0, 2, 0, 0, -2, -2, 0, 0, -2, -2, 0, -2, 0, 2, 0, 2, 2, 2, 0, 4, 2, 0, 2, 0, 0, 2, 0, -2, -2, -2, 0, 0, -2, 0, -2, 0, 0, 2, 2, 2, 2, 0, 2, 2, 2, 2, 0, 0, 0, 2, -2, -2, -2, 0, -2, -2, 2, -2, 0, 0, 0, 2, 2, 2, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, -2, -2, 0, -2, -2, 0, -2, 2, 0, 0, -2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 2, 2, 2, 2, -2, 0, -2, -2, 0, -2, 0, 0, 2, -2, -2, 2, 0, 2, 2, 0, 2, 0, 0, 0, 2, 4, 2, 2, 0, -2, -2, 0, -2, 0, 0, 0, -2, 0, -2, 2, 2, 2, 0, 2, 0, 0, 0, 2, 2, 2, 2, 2, -2, -2, 0, -2, 0, 0, 0, -2, -2, -2, 2, -4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def c2rt (l : Fin 24) : Vec24 := fun i => c2RTTbl.getD (24 * l.val + i.val) 0

theorem c2_rt_eq : ∀ l i : Fin 24, pairR0_24 (testVec l) i = c2rt l i := by
  decide +kernel

/-- The 12 C2 test vectors `q_k = R_0 t_(s k)`. -/
def qv (k : Fin 12) : Vec24 := c2rt (c2s k)

theorem qv_eq (k : Fin 12) : qv k = pairR0_24 (testVec (c2s k)) :=
  funext fun i => (c2_rt_eq (c2s k) i).symm

theorem qv_mem (k : Fin 12) : inLeech24 (qv k) := by
  rw [qv_eq]
  exact pairR0_24_inLeech24 (re1083_testVec_mem _)

/-- Sum of a list of the `q_k`. -/
def c2combo : List (Fin 12) → Vec24
  | [] => fun _ => 0
  | k :: ks => fun i => qv k i + c2combo ks i

def c2CombTbl : List (List Nat) := [[0], [1], [2], [3], [4], [5], [2, 4, 5], [1, 2, 5], [0, 1, 2, 3, 4], [0, 1, 3, 4, 5], [2, 3, 5], [6], [7], [8], [9], [10], [6, 8], [6, 10], [6, 7], [6, 7, 8, 9, 10], [7, 8, 9, 10], [6, 9], [0], [11]]

def c2comb (l : Fin 24) : List (Fin 12) :=
  (c2CombTbl.getD l.val []).map fun n => ⟨n % 12, Nat.mod_lt _ (by decide)⟩

def c2UTbl : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 2, -2, 0, 0, 0, 0, -4, 0, 0, 2, 0, 2, 2, -2, 0, 0, 0, 0, 4, 0, 2, 2, 0, 0, 2, 0, -2, 0, 0, 0, -4, 0, 2, 2, 0, 0, 2, 0, -2, 0, 0, 0, 8, 2, 2, 2, 2, 2, 0, 0, 0, -2, 0, 0, -8, 2, 2, 2, 2, 2, 0, 0, 0, -2, 0, 0, 8, 2, 2, 0, 2, 2, 2, 0, 0, 0, -2, 0, -8, 2, 2, 0, 2, 2, 2, 0, 0, 0, -2, 0, 4, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, -2, -4, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -3, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 3, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 3, 1, 1, 1, -4, -2, -2, -2, -2, -4, -2, -4, -4, -2, -2, -2, -4, 0, 0, 0, 0, 2, 2, 4, 4, 4, 2, 2, -3, -1, -1, -1, -3, -3, -3, -3, -3, -1, -1, -1, -3, 1, -1, -1, 1, 1, 3, 3, 3, 1, 3, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def c2UmTbl : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0]

def c2UcTbl : List Nat := [0, 0, 0, 0, 0, 0, 232, 332, 574, 1142, 2136, 0, 0, 0, 0, 0, 4009, 4027, 4047, 3678, 3598, 3067, 0, 0]

def c2u (l : Fin 24) : Vec24 := fun i => c2UTbl.getD (24 * l.val + i.val) 0

def c2um (l : Fin 24) : Int := c2UmTbl.getD l.val 0

def c2uc (l : Fin 24) : Fin 4096 := ⟨c2UcTbl.getD l.val 0 % 4096, Nat.mod_lt _ (by decide)⟩

/-- Every `R_0 t_l` is a sum of some `q_k` plus an element of `2 L_24`. -/
theorem c2_rel : ∀ l i : Fin 24, c2rt l i = c2combo (c2comb l) i + 2 * c2u l i := by
  decide +kernel

theorem c2_u_wit : ∀ l : Fin 24,
    (∀ i : Fin 24, (c2u l i - c2um l - 2 * golayInt (c2uc l) i) % 4 = 0) ∧
    sum24 (c2u l) % 8 = 4 * c2um l := by
  decide +kernel

theorem c2_um01 : ∀ l : Fin 24, c2um l = 0 ∨ c2um l = 1 := by
  decide

theorem c2_u_mem (l : Fin 24) : inLeech24 (c2u l) := by
  obtain ⟨h1, h2⟩ := c2_u_wit l
  rcases c2_um01 l with h | h
  · left
    refine ⟨c2uc l, fun i => (c2u l i - 2 * golayInt (c2uc l) i) / 4, fun i => ?_, by omega⟩
    show c2u l i = 2 * golayInt (c2uc l) i + 4 * ((c2u l i - 2 * golayInt (c2uc l) i) / 4)
    have := h1 i
    omega
  · right
    refine ⟨c2uc l, fun i => (c2u l i - 1 - 2 * golayInt (c2uc l) i) / 4, fun i => ?_, by omega⟩
    show c2u l i = 1 + 2 * golayInt (c2uc l) i + 4 * ((c2u l i - 1 - 2 * golayInt (c2uc l) i) / 4)
    have := h1 i
    omega

theorem c2_combo_mod16 (x : Vec24) :
    ∀ ks : List (Fin 12), (∀ k ∈ ks, dotInt24 x (qv k) % 16 = 0) → dotInt24 x (c2combo ks) % 16 = 0
  | [], _ => by
    show dotInt24 x (fun _ => 0) % 16 = 0
    have h0 := c2_dot_zero_right x
    omega
  | k :: ks, h => by
    show dotInt24 x (fun i => qv k i + c2combo ks i) % 16 = 0
    rw [c2_dot_add_right]
    have h1 := h k (List.mem_cons_self ..)
    have h2 := c2_combo_mod16 x ks (fun k' hk' => h k' (List.mem_cons_of_mem _ hk'))
    omega

/-! ### The test characterization of `R_0 L_24` -/

/-- For `x ∈ L_24`: passing the 12 tests implies `x ∈ R_0 L_24`. -/
theorem leech24_R0L_of_tests12 {x : Vec24} (hx : inLeech24 x)
    (ht : ∀ k : Fin 12, dotInt24 x (qv k) % 16 = 0) : inR0Leech24 x := by
  have hall : ∀ l : Fin 24, dotInt24 (pairR0_24 x) (testVec l) % 16 = 0 := by
    intro l
    rw [c2_R0_symm]
    have e1 : dotInt24 x (pairR0_24 (testVec l)) =
        dotInt24 x (fun i => c2combo (c2comb l) i + 2 * c2u l i) :=
      c2_dot_congr x (fun i => (c2_rt_eq l i).trans (c2_rel l i))
    rw [e1, c2_dot_add_right, c2_dot_scale_right]
    have h1 := c2_combo_mod16 x (c2comb l) (fun k _ => ht k)
    have h2 := leech24_dot_div8 hx (c2_u_mem l)
    omega
  obtain ⟨w, hw, hxw⟩ := leech24_twoL_of_tests (pairR0_24_inLeech24 hx) hall
  refine ⟨w, hw, funext fun i => ?_⟩
  have h1 := (pairR0_24_sq_and_normSq x).1 i
  have h2 : pairR0_24 (pairR0_24 x) i = 2 * pairR0_24 w i := by
    have hf : pairR0_24 x = fun j => 2 * w j := funext hxw
    rw [hf, pairR0_24_scale]
  omega

theorem c2_tests_of_R0L {x : Vec24} (h : inR0Leech24 x) (k : Fin 12) :
    dotInt24 x (qv k) % 16 = 0 := by
  obtain ⟨u, hu, rfl⟩ := h
  rw [qv_eq, c2_R0R0_dot]
  have := leech24_dot_div8 hu (re1083_testVec_mem (c2s k))
  omega

/-- **Test characterization of `R_0 L_24`** inside `L_24`. -/
theorem leech24_R0L_iff_tests12 {x : Vec24} (hx : inLeech24 x) :
    inR0Leech24 x ↔ ∀ k : Fin 12, dotInt24 x (qv k) % 16 = 0 :=
  ⟨fun h k => c2_tests_of_R0L h k, leech24_R0L_of_tests12 hx⟩

/-! ### The class map -/

/-- The class map `L_24 → (Fin 12 → Bool)`. -/
def clsR0 (x : Vec24) (k : Fin 12) : Bool :=
  decide ((dotInt24 x (qv k) / 8) % 2 = 1)

theorem leech24_clsR0_eq_iff {u v : Vec24} (hu : inLeech24 u) (hv : inLeech24 v) :
    clsR0 u = clsR0 v ↔ inR0Leech24 (fun i => u i - v i) := by
  have hsub := leech24_closed_sub hu hv
  constructor
  · intro h
    apply leech24_R0L_of_tests12 hsub
    intro k
    have hl := congrFun h k
    unfold clsR0 at hl
    have h1 := leech24_dot_div8 hu (qv_mem k)
    have h2 := leech24_dot_div8 hv (qv_mem k)
    rw [re1083_dot_sub_left]
    generalize dotInt24 u (qv k) = A at hl h1 ⊢
    generalize dotInt24 v (qv k) = B at hl h2 ⊢
    have hiff := decide_eq_decide.mp hl
    by_cases hp : (A / 8) % 2 = 1
    · have hq := hiff.mp hp
      omega
    · have hq : ¬ ((B / 8) % 2 = 1) := fun hq => hp (hiff.mpr hq)
      omega
  · intro h
    funext k
    have hd := c2_tests_of_R0L h k
    rw [re1083_dot_sub_left] at hd
    have h1 := leech24_dot_div8 hu (qv_mem k)
    have h2 := leech24_dot_div8 hv (qv_mem k)
    unfold clsR0
    generalize dotInt24 u (qv k) = A at hd h1 ⊢
    generalize dotInt24 v (qv k) = B at hd h2 ⊢
    exact decide_eq_decide.mpr ⟨fun _ => by omega, fun _ => by omega⟩

theorem c2_clsR0_add {u v : Vec24} (hu : inLeech24 u) (hv : inLeech24 v) (k : Fin 12) :
    clsR0 (fun i => u i + v i) k = xor (clsR0 u k) (clsR0 v k) := by
  unfold clsR0
  rw [re1083_dot_add_left]
  have h1 := leech24_dot_div8 hu (qv_mem k)
  have h2 := leech24_dot_div8 hv (qv_mem k)
  generalize dotInt24 u (qv k) = A at h1 ⊢
  generalize dotInt24 v (qv k) = B at h2 ⊢
  by_cases ha : (A / 8) % 2 = 1 <;> by_cases hb : (B / 8) % 2 = 1 <;> simp [ha, hb] <;> omega

/-! ### Explicit dual family -/

def c2ETbl : List Int := [9, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 7, 5, 1, 3, 3, 5, 5, 5, 5, 7, 3, 5, 8, 0, 0, 0, 0, -2, -2, 0, 0, 0, 0, 0, 4, 0, 2, 4, 4, 2, 2, 4, 2, 2, 2, 0, 1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 1, 3, 8, -4, 0, 2, 0, -2, 2, 0, 0, 0, 0, 0, 6, 2, 2, 4, 4, 4, 4, 6, 2, 4, 4, 0, 8, 0, -2, 0, -2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 2, 2, 4, 2, 4, 2, 2, 4, 1, 3, -1, 3, 1, 1, 3, 1, 1, 1, 1, 1, 9, 5, 5, 5, 3, 3, 7, 9, 5, 7, 5, 5, 16, -4, -4, -4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, -4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, -4, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, -4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, -4, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, -4, 0, -4, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def c2EmTbl : List Int := [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0]

def c2EcTbl : List Nat := [26, 96, 2, 104, 20, 78, 0, 0, 0, 0, 0, 0]

def evec (j : Fin 12) : Vec24 := fun i => c2ETbl.getD (24 * j.val + i.val) 0

def c2em (j : Fin 12) : Int := c2EmTbl.getD j.val 0

def c2ec (j : Fin 12) : Fin 4096 := ⟨c2EcTbl.getD j.val 0 % 4096, Nat.mod_lt _ (by decide)⟩

theorem c2_e_wit : ∀ j : Fin 12,
    (∀ i : Fin 24, (evec j i - c2em j - 2 * golayInt (c2ec j) i) % 4 = 0) ∧
    sum24 (evec j) % 8 = 4 * c2em j := by
  decide +kernel

theorem c2_em01 : ∀ j : Fin 12, c2em j = 0 ∨ c2em j = 1 := by
  decide

theorem evec_mem (j : Fin 12) : inLeech24 (evec j) := by
  obtain ⟨h1, h2⟩ := c2_e_wit j
  rcases c2_em01 j with h | h
  · left
    refine ⟨c2ec j, fun i => (evec j i - 2 * golayInt (c2ec j) i) / 4, fun i => ?_, by omega⟩
    show evec j i = 2 * golayInt (c2ec j) i + 4 * ((evec j i - 2 * golayInt (c2ec j) i) / 4)
    have := h1 i
    omega
  · right
    refine ⟨c2ec j, fun i => (evec j i - 1 - 2 * golayInt (c2ec j) i) / 4, fun i => ?_, by omega⟩
    show evec j i = 1 + 2 * golayInt (c2ec j) i + 4 * ((evec j i - 1 - 2 * golayInt (c2ec j) i) / 4)
    have := h1 i
    omega

theorem evec_cls : ∀ j k : Fin 12, clsR0 (evec j) k = decide (j = k) := by
  decide +kernel

theorem c2_clsR0_surj_aux (k : Fin 12 → Bool) :
    ∀ n : Nat, ∃ v : Vec24, inLeech24 v ∧ ∀ l : Fin 12, clsR0 v l = (k l && decide (l.val < n))
  | 0 => ⟨fun _ => 0, leech24_zero, fun l => by
      unfold clsR0
      rw [re1083_dot_zero_left]
      simp⟩
  | n + 1 => by
    obtain ⟨v, hv, hc⟩ := c2_clsR0_surj_aux k n
    by_cases hn : n < 12
    · by_cases hk : k ⟨n, hn⟩ = true
      · refine ⟨fun i => v i + evec ⟨n, hn⟩ i, leech24_closed_add hv (evec_mem _), fun l => ?_⟩
        rw [c2_clsR0_add hv (evec_mem _), hc l, evec_cls]
        by_cases hl : l.val < n
        · have hne : (⟨n, hn⟩ : Fin 12) ≠ l := fun h => by rw [← h] at hl; exact Nat.lt_irrefl _ hl
          simp [hl, hne, show l.val < n + 1 by omega]
        · by_cases hle : l.val = n
          · have he : l = ⟨n, hn⟩ := Fin.ext hle
            subst he
            simp [hk]
          · have hne : (⟨n, hn⟩ : Fin 12) ≠ l := fun h => hle (by rw [← h])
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

theorem leech24_clsR0_surj (k : Fin 12 → Bool) : ∃ v : Vec24, inLeech24 v ∧ clsR0 v = k := by
  obtain ⟨v, hv, hc⟩ := c2_clsR0_surj_aux k 12
  refine ⟨v, hv, funext fun l => ?_⟩
  rw [hc l]
  simp [l.isLt]

/-- **`L_24 / R_0 L_24` is in bijection with `Fin 12 → Bool`:** on `L_24` the class map `clsR0`
    identifies exactly the pairs differing by an element of `R_0 L_24`, and it attains every
    `k : Fin 12 → Bool`. -/
theorem leech24_modR0L_classes :
    (∀ u v : Vec24, inLeech24 u → inLeech24 v → (clsR0 u = clsR0 v ↔ inR0Leech24 (fun i => u i - v i))) ∧
    (∀ k : Fin 12 → Bool, ∃ v : Vec24, inLeech24 v ∧ clsR0 v = k) :=
  ⟨fun _ _ hu hv => leech24_clsR0_eq_iff hu hv, leech24_clsR0_surj⟩

end Leech24AndMoETier
