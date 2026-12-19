/-
Copyright (c) 2026 Keven Crick.
Licensed under the Apache-2.0 License.
-/
import Leech24Cosets

/-!
# An E2M1 codebook for the `2^24` classes of `L_24 / 2 L_24`

Stage C3 of the Leech24 index/coset companion. Imports `Leech24Cosets` (stage B), which imports
`Leech24SelfDual` (stage A1) and `Leech24AndMoETier` unmodified.

It combines stage B's class map `clsL` with the package's rotated `1.0 bpw` E2M1 theorem
`leech24_voronoi_2L_rot_exact_e2m1`:

* `leech24_every_class_e2m1_rep`: every `x ∈ L_24` is congruent mod `2 L_24` to a Voronoi vector `r`
  of `2 L_24` whose rotated image `rotHalf24 r` lies in `[-4, 4]^24`, encodes exactly in OCP E2M1 with
  no magnitude nibble 7, and decodes back to `r` via `pairR0_24`.
* `leech24_e2m1_rep_codes_injective`: two such representatives with the same 24 E2M1 codes are equal.
* `leech24_mod2L_e2m1_codebook`: hence every one of the `2^24` classes `k : Fin 24 → Bool` has such a
  representative, and representatives of different classes never share their E2M1 codes.

The representative of a class need not be unique (Voronoi ties); the statements are existential and do
not define a computable encoder.
-/

namespace Leech24AndMoETier

theorem re1083_twoL_bridge {v : Vec24} : inTwoLeech24 v ↔ inTwoL24 v := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, fun _ => rfl⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w, hw, funext h⟩

theorem re1083_e2m1_negExp : ∀ c : Fin 16, (e2m1FP c).negExp = 0 ∨ (e2m1FP c).negExp = 1 := by
  decide

theorem re1083_dyadic_int_inj {c : Fin 16} {y y' : Int}
    (h : Dyadic.equiv (e2m1FP c) ⟨y, 0⟩) (h' : Dyadic.equiv (e2m1FP c) ⟨y', 0⟩) : y = y' := by
  have h1 : (e2m1FP c).num * ((2 ^ 0 : Nat) : Int) = y * ((2 ^ (e2m1FP c).negExp : Nat) : Int) := h
  have h2 : (e2m1FP c).num * ((2 ^ 0 : Nat) : Int) = y' * ((2 ^ (e2m1FP c).negExp : Nat) : Int) := h'
  generalize (e2m1FP c).num = N at h1 h2
  rcases re1083_e2m1_negExp c with he | he
  · rw [he] at h1 h2
    have e1 : ((2 ^ 0 : Nat) : Int) = 1 := rfl
    rw [e1] at h1 h2
    omega
  · rw [he] at h1 h2
    have e1 : ((2 ^ 0 : Nat) : Int) = 1 := rfl
    have e2 : ((2 ^ 1 : Nat) : Int) = 2 := rfl
    rw [e1, e2] at h1 h2
    omega

/-- `r` is an E2M1-exact Voronoi representative of its class. -/
def re1083_isE2M1Rep (r : Vec24) : Prop :=
  inLeech24 r ∧ isVoronoiSub24 inTwoLeech24 r ∧
  ∀ i : Fin 24,
    pairR0_24 (rotHalf24 r) i = r i ∧
    -4 ≤ rotHalf24 r i ∧ rotHalf24 r i ≤ 4 ∧
    Dyadic.equiv (e2m1FP (encodeE2M1 (rotHalf24 r i))) ⟨rotHalf24 r i, 0⟩ ∧
    ¬ isNibble7 (encodeE2M1 (rotHalf24 r i))

/-- Every lattice vector is congruent mod `2 L_24` to an E2M1-exact Voronoi representative. -/
theorem leech24_every_class_e2m1_rep (x : Vec24) (hx : inLeech24 x) :
    ∃ r : Vec24, re1083_isE2M1Rep r ∧ clsL r = clsL x ∧ inTwoL24 (fun i => x i - r i) := by
  obtain ⟨u, hu, hr⟩ := leech24_voronoi_2L_rot_exact_e2m1.2 x hx
  have hr' : isVoronoiSub24 inTwoLeech24 (fun i => x i - 2 * u i) ∧
      ∀ i : Fin 24,
        -4 ≤ rotHalf24 (fun i => x i - 2 * u i) i ∧ rotHalf24 (fun i => x i - 2 * u i) i ≤ 4 ∧
        Dyadic.equiv (e2m1FP (encodeE2M1 (rotHalf24 (fun i => x i - 2 * u i) i)))
          ⟨rotHalf24 (fun i => x i - 2 * u i) i, 0⟩ ∧
        ¬ isNibble7 (encodeE2M1 (rotHalf24 (fun i => x i - 2 * u i) i)) := hr
  obtain ⟨hvor, hb⟩ := hr'
  have hp1 := (leech24_voronoi_2L_rot_exact_e2m1.1 _ hvor).2
  have hrL : inLeech24 (fun i => x i - 2 * u i) := hvor.1
  have hdiff : inTwoL24 (fun i => (fun i => x i - 2 * u i) i - x i) :=
    ⟨fun i => -u i, leech24_closed_neg hu, fun i => by
      show x i - 2 * u i - x i = 2 * -u i
      omega⟩
  refine ⟨fun i => x i - 2 * u i,
    ⟨hrL, hvor, fun i => ⟨(hp1 i).2.1, (hb i).1, (hb i).2.1, (hb i).2.2.1, (hb i).2.2.2⟩⟩,
    (leech24_cls_eq_iff hrL hx).mpr hdiff, ⟨u, hu, fun i => ?_⟩⟩
  show x i - (x i - 2 * u i) = 2 * u i
  omega

/-- Two E2M1-exact representatives with the same 24 E2M1 codes are equal. -/
theorem leech24_e2m1_rep_codes_injective {r r' : Vec24}
    (hr : re1083_isE2M1Rep r) (hr' : re1083_isE2M1Rep r')
    (hc : ∀ i : Fin 24, encodeE2M1 (rotHalf24 r i) = encodeE2M1 (rotHalf24 r' i)) : r = r' := by
  have hy : ∀ i : Fin 24, rotHalf24 r i = rotHalf24 r' i := by
    intro i
    have h1 := (hr.2.2 i).2.2.2.1
    have h2 := (hr'.2.2 i).2.2.2.1
    rw [hc i] at h1
    exact re1083_dyadic_int_inj h1 h2
  have hyf : rotHalf24 r = rotHalf24 r' := funext hy
  funext i
  calc r i = pairR0_24 (rotHalf24 r) i := ((hr.2.2 i).1).symm
    _ = pairR0_24 (rotHalf24 r') i := by rw [hyf]
    _ = r' i := (hr'.2.2 i).1

/-- **E2M1 codebook for `L_24 / 2 L_24`:**
    1. every class `k : Fin 24 → Bool` has an E2M1-exact Voronoi representative;
    2. representatives with equal E2M1 codes lie in the same class (so different classes get different
       codes);
    3. every lattice vector is congruent mod `2 L_24` to such a representative of its own class. -/
theorem leech24_mod2L_e2m1_codebook :
    (∀ k : Fin 24 → Bool, ∃ r : Vec24, re1083_isE2M1Rep r ∧ clsL r = k) ∧
    (∀ r r' : Vec24, re1083_isE2M1Rep r → re1083_isE2M1Rep r' →
      (∀ i : Fin 24, encodeE2M1 (rotHalf24 r i) = encodeE2M1 (rotHalf24 r' i)) → clsL r = clsL r') ∧
    (∀ x : Vec24, inLeech24 x →
      ∃ r : Vec24, re1083_isE2M1Rep r ∧ clsL r = clsL x ∧ inTwoL24 (fun i => x i - r i)) := by
  refine ⟨fun k => ?_, fun r r' hr hr' hc => ?_, leech24_every_class_e2m1_rep⟩
  · obtain ⟨v, hv, hk⟩ := leech24_cls_surj k
    obtain ⟨r, hrr, hcl, _⟩ := leech24_every_class_e2m1_rep v hv
    exact ⟨r, hrr, hcl.trans hk⟩
  · rw [leech24_e2m1_rep_codes_injective hr hr' hc]

end Leech24AndMoETier
