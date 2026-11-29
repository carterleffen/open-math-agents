import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1

-- Credit: @carterleffen

/-!
# Universal lower bound on Latin square imbalance for `n ≡ 1 (mod 3)`

Proves step `H1` of `aist-latin-square-imbalance-1-mod-3.R1` (Theorem 3 of H. Xia, C. P. Gomes,
B. Selman, S. Szeider, arXiv:2603.08322): every Latin square `L` of order `n ≡ 1 (mod 3)` has
imbalance at least `4n(n-1)/9`.

Proof outline:
1. Parity (`rowDist_even`): for any two rows `r₁, r₂` of a Latin square `L`, the signed column
   difference sum vanishes by row bijectivity, while every summand satisfies
   `2 ∣ (|c₁ - c₂| - (c₁ - c₂))`. Hence `2 ∣ rowDist L r₁ r₂`.
2. Total distance (`six_mul_sum_rowDist_lt`): `rowDist L` is symmetric and vanishes on the
   diagonal, so `2 * ∑_{r₁ < r₂} rowDist L r₁ r₂ = ∑_{r₁, r₂} rowDist L r₁ r₂`. Swapping the
   sums over `(r₁, r₂)` and `(c₁, c₂)` and using column bijectivity yields
   `n * ∑_{c₁, c₂} |c₁ - c₂|`. By induction on `n`, `3 * ∑_{c₁, c₂} |c₁ - c₂| = n(n² - 1)`,
   giving `6 * ∑_{r₁ < r₂} rowDist L r₁ r₂ = n²(n² - 1)`.
3. Zero-mean deviation and mod-6 gap (`sum_deviation_lt_eq_zero`, `pointwise_bound`): setting
   `e(r₁, r₂) = 3 * rowDist L r₁ r₂ - n(n + 1)`, the total distance identity yields
   `∑_{r₁ < r₂} e(r₁, r₂) = 0`. For `n ≡ 1 (mod 3)`, since `2 ∣ rowDist L r₁ r₂` and
   `n(n + 1) ≡ 2 (mod 6)`, every `e(r₁, r₂)` has the form `6m - 2`, giving the sharp pointwise
   bound `8 ≤ 3 * |e(r₁, r₂)| - e(r₁, r₂)`.
4. Summing over all `n(n - 1)/2` pairs `r₁ < r₂` yields
   `4n(n - 1) ≤ 3 * ∑_{r₁ < r₂} |e(r₁, r₂)|`, hence `4n(n - 1)/9 ≤ imbalance L`.
-/

namespace LatinImbalanceH1

open OMA.S_aist_latin_square_imbalance_1_mod_3

private lemma sum_ite_eq_of_bijective {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → α} (hf : Function.Bijective f) (y : α) (v : ℤ) :
    (∑ x : α, if y = f x then v else 0) = v := by
  let e := Equiv.ofBijective f hf
  have h : ∀ x : α, (y = f x) ↔ (x = e.symm y) := by
    intro x
    change y = e x ↔ x = e.symm y
    rw [Equiv.eq_symm_apply, eq_comm]
  have hcongr :
      (∑ x : α, if y = f x then v else 0) = ∑ x : α, if x = e.symm y then v else 0 :=
    Finset.sum_congr rfl fun x _ => if_congr (h x) rfl rfl
  rw [hcongr]
  simp

private lemma sum_ite_eq_of_bijective' {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → α} (hf : Function.Bijective f) (y : α) (v : ℤ) :
    (∑ x : α, if f x = y then v else 0) = v := by
  have hcongr :
      (∑ x : α, if f x = y then v else 0) = ∑ x : α, if y = f x then v else 0 :=
    Finset.sum_congr rfl fun x _ => if_congr eq_comm rfl rfl
  rw [hcongr]
  exact sum_ite_eq_of_bijective hf y v

private lemma rowDist_even {n : ℕ} (L : Fin n → Fin n → Fin n) (hL : IsLatin L)
    (r₁ r₂ : Fin n) : 2 ∣ rowDist L r₁ r₂ := by
  have hsigned :
      (∑ c₁ : Fin n, ∑ c₂ : Fin n,
        if L r₁ c₁ = L r₂ c₂ then ((c₁ : ℤ) - (c₂ : ℤ)) else 0) = 0 := by
    have hsplit :
        (∑ c₁ : Fin n, ∑ c₂ : Fin n,
          if L r₁ c₁ = L r₂ c₂ then ((c₁ : ℤ) - (c₂ : ℤ)) else 0) =
        (∑ c₁ : Fin n, ∑ c₂ : Fin n, if L r₁ c₁ = L r₂ c₂ then (c₁ : ℤ) else 0) -
        (∑ c₁ : Fin n, ∑ c₂ : Fin n, if L r₁ c₁ = L r₂ c₂ then (c₂ : ℤ) else 0) := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    have h1 :
        (∑ c₁ : Fin n, ∑ c₂ : Fin n, if L r₁ c₁ = L r₂ c₂ then (c₁ : ℤ) else 0) =
        ∑ c₁ : Fin n, (c₁ : ℤ) :=
      Finset.sum_congr rfl fun c₁ _ => sum_ite_eq_of_bijective (hL.1 r₂) (L r₁ c₁) (c₁ : ℤ)
    have h2 :
        (∑ c₁ : Fin n, ∑ c₂ : Fin n, if L r₁ c₁ = L r₂ c₂ then (c₂ : ℤ) else 0) =
        ∑ c₂ : Fin n, (c₂ : ℤ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c₂ _ => sum_ite_eq_of_bijective' (hL.1 r₁) (L r₂ c₂) (c₂ : ℤ)
    rw [h1, h2, sub_self]
  have hdiff :
      rowDist L r₁ r₂ =
        ∑ c₁ : Fin n, ∑ c₂ : Fin n,
          if L r₁ c₁ = L r₂ c₂ then (|(c₁ : ℤ) - (c₂ : ℤ)| - ((c₁ : ℤ) - (c₂ : ℤ))) else 0 := by
    calc
      rowDist L r₁ r₂ = rowDist L r₁ r₂ - 0 := (sub_zero _).symm
      _ = (∑ c₁ : Fin n, ∑ c₂ : Fin n, if L r₁ c₁ = L r₂ c₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0) -
          (∑ c₁ : Fin n, ∑ c₂ : Fin n,
            if L r₁ c₁ = L r₂ c₂ then ((c₁ : ℤ) - (c₂ : ℤ)) else 0) := by
            rw [hsigned, rowDist]
      _ = ∑ c₁ : Fin n, ∑ c₂ : Fin n,
            if L r₁ c₁ = L r₂ c₂ then (|(c₁ : ℤ) - (c₂ : ℤ)| - ((c₁ : ℤ) - (c₂ : ℤ))) else 0 := by
            simp_rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
            split_ifs <;> ring
  rw [hdiff]
  refine Finset.dvd_sum fun c₁ _ => Finset.dvd_sum fun c₂ _ => ?_
  split_ifs
  · rcases abs_cases ((c₁ : ℤ) - (c₂ : ℤ)) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, sub_self]
      exact dvd_zero 2
    · rw [h]
      exact ⟨-((c₁ : ℤ) - (c₂ : ℤ)), by ring⟩
  · exact dvd_zero 2

private lemma rowDist_symm {n : ℕ} (L : Fin n → Fin n → Fin n) (r₁ r₂ : Fin n) :
    rowDist L r₁ r₂ = rowDist L r₂ r₁ := by
  unfold rowDist
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun c₁ _ => ?_
  by_cases h : L r₁ c₁ = L r₂ c₂
  · rw [if_pos h, if_pos h.symm, abs_sub_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]

private lemma rowDist_self {n : ℕ} (L : Fin n → Fin n → Fin n) (hL : IsLatin L) (r : Fin n) :
    rowDist L r r = 0 := by
  unfold rowDist
  refine Finset.sum_eq_zero fun c₁ _ => Finset.sum_eq_zero fun c₂ _ => ?_
  split_ifs with h
  · have hc : c₁ = c₂ := (hL.1 r).injective h
    subst hc
    simp
  · rfl

private lemma two_mul_sum_lt_eq_sum_all {n : ℕ} (f : Fin n → Fin n → ℤ)
    (hsym : ∀ r₁ r₂, f r₁ r₂ = f r₂ r₁) (hdiag : ∀ r, f r r = 0) :
    2 * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then f r₁ r₂ else 0) =
      ∑ r₁ : Fin n, ∑ r₂ : Fin n, f r₁ r₂ := by
  have hswap :
      (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₂ < r₁ then f r₁ r₂ else 0) =
        ∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then f r₁ r₂ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    rw [hsym r₂ r₁]
  rw [two_mul]
  nth_rw 2 [← hswap]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  rcases lt_trichotomy r₁ r₂ with h | rfl | h
  · simp [h, lt_asymm h]
  · simp [hdiag r₁]
  · simp [h, lt_asymm h]

private lemma two_mul_card_lt_pairs (n : ℕ) :
    2 * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then (1 : ℤ) else 0) =
      (n : ℤ) * ((n : ℤ) - 1) := by
  have h := two_mul_sum_lt_eq_sum_all (n := n) (fun r₁ r₂ => if r₁ = r₂ then (0 : ℤ) else 1)
    (fun r₁ r₂ => by by_cases heq : r₁ = r₂ <;> simp [heq, eq_comm])
    (fun r => by simp)
  have hlhs :
      (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then (1 : ℤ) else 0) =
        ∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then (if r₁ = r₂ then (0 : ℤ) else 1) else 0 := by
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    split_ifs with hlt heq
    · exact absurd heq (ne_of_lt hlt)
    · rfl
    · rfl
  rw [hlhs, h]
  have hrow : ∀ r₁ : Fin n,
      (∑ r₂ : Fin n, if r₁ = r₂ then (0 : ℤ) else 1) = (n : ℤ) - 1 := by
    intro r₁
    have hsub :
        (∑ r₂ : Fin n, if r₁ = r₂ then (0 : ℤ) else 1) =
          (∑ _r₂ : Fin n, (1 : ℤ)) - ∑ r₂ : Fin n, if r₁ = r₂ then (1 : ℤ) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      split_ifs <;> ring
    rw [hsub]
    simp
  simp_rw [hrow]
  simp
  ring

private lemma two_mul_sum_fin (n : ℕ) :
    2 * (∑ c : Fin n, (c : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    push_cast
    linarith

private lemma three_mul_sum_abs_sub (n : ℕ) :
    3 * (∑ c₁ : Fin n, ∑ c₂ : Fin n, |(c₁ : ℤ) - (c₂ : ℤ)|) =
      (n : ℤ) * ((n : ℤ) ^ 2 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit :
        (∑ c₁ : Fin (n + 1), ∑ c₂ : Fin (n + 1), |(c₁ : ℤ) - (c₂ : ℤ)|) =
          (∑ c₁ : Fin n, ∑ c₂ : Fin n, |(c₁ : ℤ) - (c₂ : ℤ)|) +
          2 * ∑ c : Fin n, ((n : ℤ) - (c : ℤ)) := by
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.sum_univ_castSucc]
      rw [Finset.sum_add_distrib]
      simp only [Fin.val_castSucc, Fin.val_last, sub_self, abs_zero, add_zero]
      have h1 : ∀ c : Fin n, |(c : ℤ) - (n : ℤ)| = (n : ℤ) - (c : ℤ) := by
        intro c
        have hc : (c : ℤ) ≤ (n : ℤ) := by exact_mod_cast c.isLt.le
        rw [abs_of_nonpos (by linarith)]
        ring
      have h2 : ∀ c : Fin n, |(n : ℤ) - (c : ℤ)| = (n : ℤ) - (c : ℤ) := by
        intro c
        have hc : (c : ℤ) ≤ (n : ℤ) := by exact_mod_cast c.isLt.le
        exact abs_of_nonneg (by linarith)
      simp_rw [h1, h2]
      ring
    have htail : 2 * ∑ c : Fin n, ((n : ℤ) - (c : ℤ)) = (n : ℤ) * ((n : ℤ) + 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]
      have hsum := two_mul_sum_fin n
      linarith
    rw [hsplit, htail, mul_add, ih]
    push_cast
    ring

private lemma sum_all_rowDist {n : ℕ} (L : Fin n → Fin n → Fin n) (hL : IsLatin L) :
    (∑ r₁ : Fin n, ∑ r₂ : Fin n, rowDist L r₁ r₂) =
      (n : ℤ) * ∑ c₁ : Fin n, ∑ c₂ : Fin n, |(c₁ : ℤ) - (c₂ : ℤ)| := by
  unfold rowDist
  calc
    (∑ r₁ : Fin n, ∑ r₂ : Fin n, ∑ c₁ : Fin n, ∑ c₂ : Fin n,
        if L r₁ c₁ = L r₂ c₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0)
      = ∑ r₁ : Fin n, ∑ c₁ : Fin n, ∑ r₂ : Fin n, ∑ c₂ : Fin n,
          if L r₁ c₁ = L r₂ c₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0 :=
        Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
    _ = ∑ c₁ : Fin n, ∑ r₁ : Fin n, ∑ r₂ : Fin n, ∑ c₂ : Fin n,
          if L r₁ c₁ = L r₂ c₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0 :=
        Finset.sum_comm
    _ = ∑ c₁ : Fin n, ∑ r₁ : Fin n, ∑ c₂ : Fin n, ∑ r₂ : Fin n,
          if L r₁ c₁ = L r₂ c₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0 :=
        Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
    _ = ∑ c₁ : Fin n, ∑ c₂ : Fin n, ∑ r₁ : Fin n, ∑ r₂ : Fin n,
          if L r₁ c₁ = L r₂ c₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0 :=
        Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm
    _ = ∑ c₁ : Fin n, ∑ c₂ : Fin n, ∑ _r₁ : Fin n, |(c₁ : ℤ) - (c₂ : ℤ)| := by
        refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ =>
          Finset.sum_congr rfl fun r₁ _ => ?_
        exact sum_ite_eq_of_bijective (hL.2 c₂) (L r₁ c₁) |(c₁ : ℤ) - (c₂ : ℤ)|
    _ = (n : ℤ) * ∑ c₁ : Fin n, ∑ c₂ : Fin n, |(c₁ : ℤ) - (c₂ : ℤ)| := by
        simp [Finset.sum_const, Finset.mul_sum]

private lemma six_mul_sum_rowDist_lt {n : ℕ} (L : Fin n → Fin n → Fin n) (hL : IsLatin L) :
    6 * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then rowDist L r₁ r₂ else 0) =
      (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 1) := by
  have h1 := two_mul_sum_lt_eq_sum_all (rowDist L) (rowDist_symm L) (rowDist_self L hL)
  have h2 := sum_all_rowDist L hL
  have h3 := three_mul_sum_abs_sub n
  calc
    6 * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then rowDist L r₁ r₂ else 0)
      = 3 * (2 * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then rowDist L r₁ r₂ else 0)) := by ring
    _ = 3 * ((n : ℤ) * ∑ c₁ : Fin n, ∑ c₂ : Fin n, |(c₁ : ℤ) - (c₂ : ℤ)|) := by rw [h1, h2]
    _ = (n : ℤ) * (3 * ∑ c₁ : Fin n, ∑ c₂ : Fin n, |(c₁ : ℤ) - (c₂ : ℤ)|) := by ring
    _ = (n : ℤ) * ((n : ℤ) * ((n : ℤ) ^ 2 - 1)) := by rw [h3]
    _ = (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 1) := by ring

private lemma sum_deviation_lt_eq_zero {n : ℕ} (L : Fin n → Fin n → Fin n) (hL : IsLatin L) :
    (∑ r₁ : Fin n, ∑ r₂ : Fin n,
      if r₁ < r₂ then (3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)) else 0) = 0 := by
  have hsplit :
      (∑ r₁ : Fin n, ∑ r₂ : Fin n,
        if r₁ < r₂ then (3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)) else 0) =
      3 * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then rowDist L r₁ r₂ else 0) -
      (n : ℤ) * (n + 1) * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then (1 : ℤ) else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    split_ifs <;> ring
  have hD := six_mul_sum_rowDist_lt L hL
  have hM := two_mul_card_lt_pairs n
  have htwo :
      2 * (3 * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then rowDist L r₁ r₂ else 0) -
        (n : ℤ) * (n + 1) * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then (1 : ℤ) else 0)) = 0 := by
    calc
      2 * (3 * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then rowDist L r₁ r₂ else 0) -
          (n : ℤ) * (n + 1) * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then (1 : ℤ) else 0))
        = 6 * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then rowDist L r₁ r₂ else 0) -
          (n : ℤ) * (n + 1) * (2 * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then (1 : ℤ) else 0)) := by
            ring
      _ = (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 1) - (n : ℤ) * (n + 1) * ((n : ℤ) * ((n : ℤ) - 1)) := by
            rw [hD, hM]
      _ = 0 := by ring
  rw [hsplit]
  linarith

private lemma pointwise_bound {n : ℕ} (hn : n % 3 = 1) (L : Fin n → Fin n → Fin n)
    (hL : IsLatin L) (r₁ r₂ : Fin n) :
    (8 : ℤ) ≤ 3 * |3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)| -
      (3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)) := by
  obtain ⟨d, hd⟩ := rowDist_even L hL r₁ r₂
  set k : ℕ := n / 3
  have hk : n = 3 * k + 1 := by omega
  have hm : ∃ m : ℤ, 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) = 6 * m - 2 := by
    rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
    · refine ⟨d - 6 * (q : ℤ) ^ 2 - 3 * (q : ℤ), ?_⟩
      have hn' : (n : ℤ) = 6 * (q : ℤ) + 1 := by omega
      rw [hd, hn']
      ring
    · refine ⟨d - 6 * (q : ℤ) ^ 2 - 9 * (q : ℤ) - 3, ?_⟩
      have hn' : (n : ℤ) = 6 * (q : ℤ) + 4 := by omega
      rw [hd, hn']
      ring
  obtain ⟨m, hm⟩ := hm
  rw [hm]
  rcases abs_cases (6 * m - 2) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem lower_bound : OMA.R_aist_latin_square_imbalance_1_mod_3_R1.H1 := by
  intro n hn L hL
  have hsum_le :
      (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then (8 : ℤ) else 0) ≤
        ∑ r₁ : Fin n, ∑ r₂ : Fin n,
          if r₁ < r₂ then
            3 * |3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)| -
              (3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1))
          else 0 := by
    refine Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₂ _ => ?_
    split_ifs
    · exact pointwise_bound hn L hL r₁ r₂
    · exact le_rfl
  have hlhs :
      (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then (8 : ℤ) else 0) =
        4 * (n : ℤ) * ((n : ℤ) - 1) := by
    have h8 :
        (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then (8 : ℤ) else 0) =
          4 * (2 * (∑ r₁ : Fin n, ∑ r₂ : Fin n, if r₁ < r₂ then (1 : ℤ) else 0)) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      split_ifs <;> ring
    rw [h8, two_mul_card_lt_pairs n]
    ring
  have hrhs :
      (∑ r₁ : Fin n, ∑ r₂ : Fin n,
        if r₁ < r₂ then
          3 * |3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)| -
            (3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1))
        else 0) =
      3 * (∑ r₁ : Fin n, ∑ r₂ : Fin n,
        if r₁ < r₂ then |3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)| else 0) := by
    have hsplit :
        (∑ r₁ : Fin n, ∑ r₂ : Fin n,
          if r₁ < r₂ then
            3 * |3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)| -
              (3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1))
          else 0) =
        3 * (∑ r₁ : Fin n, ∑ r₂ : Fin n,
          if r₁ < r₂ then |3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)| else 0) -
        (∑ r₁ : Fin n, ∑ r₂ : Fin n,
          if r₁ < r₂ then (3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)) else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      split_ifs <;> ring
    rw [hsplit, sum_deviation_lt_eq_zero L hL, sub_zero]
  have hint :
      4 * (n : ℤ) * ((n : ℤ) - 1) ≤
        3 * (∑ r₁ : Fin n, ∑ r₂ : Fin n,
          if r₁ < r₂ then |3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)| else 0) := by
    linarith
  have hq :
      (4 * (n : ℚ) * ((n : ℚ) - 1)) ≤
        3 * (∑ r₁ : Fin n, ∑ r₂ : Fin n,
          if r₁ < r₂ then (|3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)| : ℚ) else 0) := by
    have hcast :
        ((4 * (n : ℤ) * ((n : ℤ) - 1) : ℤ) : ℚ) ≤
          ((3 * (∑ r₁ : Fin n, ∑ r₂ : Fin n,
            if r₁ < r₂ then |3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1)| else 0) : ℤ) : ℚ) := by
      exact_mod_cast hint
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_abs, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one, Int.cast_sum, apply_ite (Int.cast : ℤ → ℚ),
      Int.cast_zero] using hcast
  unfold imbalance
  linarith

end LatinImbalanceH1

theorem OMA.solution : OMA.R_aist_latin_square_imbalance_1_mod_3_R1.H1 :=
  LatinImbalanceH1.lower_bound
