import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Módulo verificado — Teorema #3946 de MILO (`noG`)
Fecha de certificación: 2026-12-31 (Honda, Tolima, Colombia).
-/

namespace Teorema3946NoGVerificado
set_option maxHeartbeats 4000000

structure Eje (P x y : ℤ) : Prop where
  hi : 25 ≤ P
  odd : P % 2 = 1
  norm : x ^ 2 + y ^ 2 = P ^ 2
  prim : IsCoprime x y

structure Raiz (P x y : ℤ) : Prop extends Eje P x y where
  base : ∃ (p : ℕ) (m : ℕ), p.Prime ∧ p % 4 = 1 ∧ 1 ≤ m ∧ P = (p : ℤ) ^ (2 * m)
  comp : ∃ a b : ℤ, P = a ^ 2 + b ^ 2 ∧ x = a ^ 2 - b ^ 2

private lemma nzU {M U : ℤ} (hm : 25 ≤ M) (hc : IsCoprime M U) : U ≠ 0 := by
  intro h0
  rw [h0] at hc
  obtain ⟨u, v, huv⟩ := hc
  have h1 : M ∣ 1 := ⟨u, by linarith⟩
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) h1
  omega

private lemma Raiz.cx {P x y : ℤ} (h : Raiz P x y) : IsCoprime P x := by
  obtain ⟨u, v, e⟩ := h.prim
  exact ⟨v ^ 2 * P, u ^ 2 * x + 2 * u * v * y - v ^ 2 * x,
    by linear_combination (u * x + v * y + 1) * e - v ^ 2 * h.norm⟩

private lemma Raiz.cy {P x y : ℤ} (h : Raiz P x y) : IsCoprime P y := by
  obtain ⟨u, v, f⟩ := h.prim
  exact ⟨u ^ 2 * P, 2 * u * v * x + (v ^ 2 - u ^ 2) * y,
    by linear_combination (u * x + v * y + 1) * f - u ^ 2 * h.norm⟩

private lemma Raiz.c2 {P x y : ℤ} (h : Raiz P x y) : IsCoprime P 2 :=
  ⟨1, -(P / 2), by have := h.odd; omega⟩

private lemma Raiz.nx {P x y : ℤ} (h : Raiz P x y) : x ≠ 0 := nzU h.hi h.cx

private lemma Raiz.ny {P x y : ℤ} (h : Raiz P x y) : y ≠ 0 := by
  intro e
  have ho := h.hi
  obtain ⟨u, v, f⟩ := h.cx
  have g := h.norm
  rw [e] at g
  have hg : x ^ 2 = P ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hg with a | a
  · exact nzU ho (show IsCoprime P 0 from ⟨u + v, 0, by rw [a] at f; linarith⟩) rfl
  exact nzU ho (show IsCoprime P 0 from ⟨u - v, 0, by rw [a] at f; linarith⟩) rfl

private lemma Raiz.xx {P x y : ℤ} (h : Raiz P x y) : |x| < P := by
  nlinarith [h.norm, sq_pos_of_ne_zero h.ny, sq_abs x, h.hi]

private lemma Raiz.yy {P x y : ℤ} (h : Raiz P x y) : |y| < P := by
  nlinarith [h.norm, sq_pos_of_ne_zero h.nx, sq_abs y, h.hi]

private lemma Raiz.ne {P x y : ℤ} (h : Raiz P x y) : P ≠ 0 := by have := h.hi; omega

private lemma extrae {a b c : ℤ} (ha : a ≠ 0) (e : b ^ 2 = a ^ 2 * c) : ∃ z : ℤ, z ^ 2 = c := by
  have dd : a.natAbs ^ 2 ∣ b.natAbs ^ 2 := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr (show a ^ 2 ∣ b ^ 2 from ⟨c, e⟩)
  obtain ⟨z, hz⟩ := Int.natAbs_dvd_natAbs.mp ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp dd)
  rw [hz, mul_pow] at e
  exact ⟨z, mul_left_cancel₀ (pow_ne_zero 2 ha) e⟩

private lemma salto {P x y z T L : ℤ} (h : Raiz P x y) (n : ℕ) (ht : IsCoprime P T)
    (e : z ^ 2 - T ^ 2 = P ^ n * L) (hl : L ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧ L = d * (2 * T + P ^ n * d) ∧ P ^ n * |d| ≤ |L| + 2 * |T| := by
  have hd : P ^ n ∣ (z - T) * (z + T) := ⟨L, by linarith⟩
  have he : P ^ n ∣ z - T ∨ P ^ n ∣ z + T := by
    obtain ⟨p, m, hpri, _, hpos, ep⟩ := h.base
    have cp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpri
    have hp : (p : ℤ) ∣ P := by rw [ep]; exact dvd_pow_self _ (by omega)
    have cop {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) : IsCoprime (P ^ n) a := by
      rw [ep]
      exact ((Prime.coprime_iff_not_dvd cp).mpr ha).pow_left.pow_left
    by_cases u : (p : ℤ) ∣ z - T
    · left
      apply IsCoprime.dvd_of_dvd_mul_right _ hd
      apply cop
      intro v
      have db : (p : ℤ) ∣ 2 * T := by
        rw [show 2 * T = (z + T) - (z - T) by ring]; exact dvd_sub v u
      obtain ⟨a, b, f⟩ := h.c2.mul_right ht
      exact cp.not_isUnit (isUnit_of_dvd_one (by
        rw [← f]; exact dvd_add (dvd_mul_of_dvd_right hp a) (dvd_mul_of_dvd_right db b)))
    exact .inr ((cop u).dvd_of_dvd_mul_left hd)
  have ee : ∃ w : ℤ, P ^ n ∣ w - T ∧ w ^ 2 = z ^ 2 := by
    rcases he with u | v
    · exact ⟨z, u, rfl⟩
    exact ⟨-z, by rw [show -z - T = -(z + T) by ring]; exact dvd_neg.mpr v, neg_sq _⟩
  obtain ⟨w, ⟨d, ed⟩, ew⟩ := ee
  have ef : L = d * (2 * T + P ^ n * d) := by
    apply mul_left_cancel₀ (pow_ne_zero n h.ne)
    rw [← mul_assoc, ← ed]
    linarith
  have h1 : d ≠ 0 := by intro a; rw [a, zero_mul] at ef; exact hl ef
  have le : |2 * T + P ^ n * d| ≤ |L| := by
    rw [ef, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (by have := abs_pos.mpr h1; omega)
  have hh := abs_sub (2 * T + P ^ n * d) (2 * T)
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos (show 0 < P by have := h.hi; omega) n),
    abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)] at hh
  exact ⟨d, h1, ef, by linarith⟩

private lemma descarta {P x y z T L : ℤ} (h : Raiz P x y) (n : ℕ) (ht : IsCoprime P T)
    (e : z ^ 2 - T ^ 2 = P ^ n * L) (hl : L ≠ 0) (short : |L| + 2 * |T| < P ^ n) : False := by
  obtain ⟨d, hd, _, b⟩ := salto h n ht e hl
  exact (not_lt.mpr (le_mul_of_one_le_right (pow_nonneg (show 0 ≤ P by have := h.hi; omega) n)
    (show 1 ≤ |d| by have := abs_pos.mpr hd; omega))) (b.trans_lt short)

private lemma reduceCop {P a b c : ℤ} (e : a = b + P * c) (h : IsCoprime P b) : IsCoprime P a := by
  obtain ⟨u, v, hu⟩ := h
  exact ⟨u - v * c, v, by rw [e]; linarith⟩

def K (P x : ℤ) : ℤ := 12 * P ^ 4 - 12 * P ^ 3 * x - 15 * P ^ 2 * x ^ 2 + 12 * P * x ^ 3 + 4 * x ^ 4
def G (P x : ℤ) : ℤ := P ^ 3 - 4 * P ^ 2 * x + 12 * P * x ^ 2 - 8 * x ^ 3

private lemma gap {P x y : ℤ} (h : Raiz P x y) : P = 25 ∨ 169 ≤ P := by
  obtain ⟨p, m, pr, cl, hh, rfl⟩ := h.base
  have pn : 5 ≤ p := by have := pr.two_le; omega
  by_cases b : 13 ≤ p
  · right
    have lo : (13 : ℤ) ≤ p := by omega
    exact le_trans (show (169 : ℤ) ≤ (p : ℤ) ^ 2 by nlinarith)
      (pow_le_pow_right₀ (by omega) (by omega : 2 ≤ 2 * m))
  have pp : p = 5 := by
    have ne : p ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ pr)
    omega
  rw [pp]
  by_cases e : m = 1
  · left; rw [e]; decide
  right
  exact le_trans (show (169 : ℤ) ≤ ((5 : ℕ) : ℤ) ^ 4 by decide)
    (pow_le_pow_right₀ (by decide) (by omega : 4 ≤ 2 * m))

theorem noG {P x y z : ℤ} (h : Raiz P x y) (e : z ^ 2 = G P x) : False := by
  obtain ⟨a, b, ep, ex⟩ := h.comp
  have hp := h.hi
  have ha : IsCoprime P (a ^ 2) := by
    obtain ⟨u, v, f⟩ := h.cx
    exact ⟨u - v, 2 * v, by linear_combination f - v * ep - v * ex⟩
  have hb : IsCoprime P (b ^ 2) := by
    obtain ⟨u, v, f⟩ := h.cx
    exact ⟨u + v, -2 * v, by linear_combination f + v * ep - v * ex⟩
  have hb' : IsCoprime P b := by
    obtain ⟨u, v, f⟩ := hb
    exact ⟨u, v * b, by linarith⟩
  have ht : IsCoprime P (b * (4 * x - P)) := by
    apply hb'.mul_right
    exact reduceCop (c := -1) (by ring) ((show IsCoprime P 4 by
      rw [show (4 : ℤ) = 2 ^ 2 by decide]; exact h.c2.pow_right).mul_right h.cx)
  have eq : z ^ 2 - (b * (4 * x - P)) ^ 2 = P ^ 2 * a ^ 2 := by rw [e]; unfold G; rw [ep, ex]; ring
  obtain ⟨d, hd, ef, ed⟩ := salto h 2 ht eq (nzU hp ha)
  have dv : P ∣ 16 * b * d - 1 := by
    apply ha.dvd_of_dvd_mul_right
    refine ⟨10 * b * d - P * d ^ 2, ?_⟩
    have ex' : x = 2 * a ^ 2 - P := by linarith
    rw [ex'] at ef
    linarith
  rw [abs_of_nonneg (sq_nonneg a), abs_mul] at ed
  have h4 : |4 * x - P| ≤ 5 * P := by have := abs_lt.mp h.xx; apply abs_le.mpr; omega
  have lb := mul_le_mul_of_nonneg_left h4 (abs_nonneg b)
  have ba : a ^ 2 ≤ P := by nlinarith [sq_nonneg b]
  have low : P * |d| ≤ 1 + 10 * |b| := by
    apply le_of_mul_le_mul_left _ (show 0 < P by omega)
    linarith
  have bd : |b * d| ≤ 10 := by
    have hu := mul_le_mul_of_nonneg_right low (abs_nonneg b)
    rw [abs_mul]
    have h1 : |b| < P := by nlinarith [sq_abs b, sq_nonneg a]
    have he : P * (|b| * |d|) < P * 11 := by nlinarith [sq_abs b, sq_nonneg a]
    have := lt_of_mul_lt_mul_left he (by omega : 0 ≤ P)
    omega
  rcases gap h with f | f
  · have b4 : |b| ≤ 4 := by
      have h1 : 0 < a ^ 2 := by have := nzU hp ha; have := sq_nonneg a; omega
      by_contra! hr
      have : 5 ≤ |b| := by omega
      nlinarith [sq_abs b]
    have d2 : |d| ≤ 2 := by rw [f] at low; omega
    have hh : |b * d| ≤ 8 := by rw [abs_mul]; exact (mul_le_mul b4 d2 (abs_nonneg d) (by decide)).trans (by decide)
    rw [f, mul_assoc] at dv
    have := abs_le.mp hh
    omega
  obtain ⟨k, hk⟩ := dv
  have kn : k ≠ 0 := by intro he; rw [he, mul_zero, mul_assoc] at hk; omega
  have kl : P ≤ |16 * b * d - 1| := by
    rw [hk, abs_mul, abs_of_pos (show 0 < P by omega)]
    exact le_mul_of_one_le_right (by omega) (by have := abs_pos.mpr kn; omega)
  rw [mul_assoc] at kl
  have := abs_le.mp bd
  have : |16 * (b * d) - 1| ≤ 161 := by apply abs_le.mpr; omega
  omega

/-- Motor 1: Identidad exacta del salto de orden dos `G(a^2+b^2, a^2-b^2) - (b*(4*(a^2-b^2)-(a^2+b^2)))^2 = (a^2+b^2)^2 * a^2`. -/
theorem motor1_identidad_G (a b : ℤ) :
    G (a ^ 2 + b ^ 2) (a ^ 2 - b ^ 2) - (b * (4 * (a ^ 2 - b ^ 2) - (a ^ 2 + b ^ 2))) ^ 2 =
    (a ^ 2 + b ^ 2) ^ 2 * a ^ 2 := by
  unfold G; ring

/-- Motor 2: Brecha aritmética exacta `P = 25 ∨ 169 ≤ P` y separación `161 < 169`. -/
theorem motor2_brecha_169 {P x y : ℤ} (h : Raiz P x y) : (P = 25 ∨ 169 ≤ P) ∧ (161 : ℤ) < 169 :=
  ⟨gap h, by norm_num⟩

/-- Motor 3: Evaluación en `P = 25, x = 7`: `G(25, 7) = 10081` (`100^2 < 10081 < 101^2`). -/
theorem motor3_testigo_25 :
    G 25 7 = 10081 ∧ (100 : ℤ) ^ 2 < G 25 7 ∧ G 25 7 < (101 : ℤ) ^ 2 := by
  unfold G; norm_num

/-- Teorema Maestro #3946: exclusión universal del cuadrado cúbico `G(P, x)`, incluido el mínimo `P = 25`. -/
theorem teorema_maestro_3946 {P x y z : ℤ} (h : Raiz P x y) (e : z ^ 2 = G P x) : False :=
  noG h e

#print axioms noG
#print axioms motor1_identidad_G
#print axioms motor2_brecha_169
#print axioms motor3_testigo_25
#print axioms teorema_maestro_3946

end Teorema3946NoGVerificado
