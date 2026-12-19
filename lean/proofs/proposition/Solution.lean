import Target

def repInt (a b n : ℤ) : Prop :=
  ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ x.natAbs.Coprime y.natAbs ∧ a * x + b * y = n

lemma not_coprime_of_dvd {x y d : ℕ} (hd : 2 ≤ d) (hx : d ∣ x) (hy : d ∣ y) :
    ¬ Nat.Coprime x y := by
  intro hcop
  have h1 : d ∣ Nat.gcd x y := Nat.dvd_gcd hx hy
  rw [hcop.gcd_eq_one] at h1
  have hle := Nat.le_of_dvd (by norm_num) h1
  omega

lemma not_repInt_of_seed {a b x0 y0 : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hx0 : x0 < b)
    (hkill : ∀ k : ℕ, k * a ≤ y0 → ¬ Nat.Coprime (x0 + k * b) (y0 - k * a)) :
    ¬ repInt (a : ℤ) (b : ℤ) ((a * x0 + b * y0 : ℕ) : ℤ) := by
  rintro ⟨x, y, hx, hy, hxy, heq⟩
  lift x to ℕ using hx
  lift y to ℕ using hy
  simp only [Int.natAbs_natCast] at hxy
  have hnat : a * x + b * y = a * x0 + b * y0 := by
    exact_mod_cast heq
  have hxle : x0 ≤ x := by
    by_contra hlt
    have hlt' : x < x0 := Nat.lt_of_not_ge hlt
    have hylt : y0 ≤ y := by nlinarith
    have hdiff : a * (x0 - x) = b * (y - y0) := by zify [Nat.le_of_lt hlt', hylt] at hnat ⊢; linarith
    have hdvd : b ∣ a * (x0 - x) := ⟨y - y0, hdiff⟩
    have hdvd2 : b ∣ (x0 - x) := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hpos : 0 < x0 - x := by omega
    have hle := Nat.le_of_dvd hpos hdvd2
    omega
  have hyle : y ≤ y0 := by nlinarith
  have hdiff : a * (x - x0) = b * (y0 - y) := by zify [hxle, hyle] at hnat ⊢; linarith
  have hdvd : b ∣ a * (x - x0) := ⟨y0 - y, hdiff⟩
  have hdvd2 : b ∣ (x - x0) := hcop.symm.dvd_of_dvd_mul_left hdvd
  rcases hdvd2 with ⟨k, hk⟩
  have hx_eq : x = x0 + k * b := by rw [Nat.mul_comm] at hk; omega
  have hy_eq_aux : b * (y0 - y) = b * (k * a) := by
    calc b * (y0 - y) = a * (x - x0) := hdiff.symm
      _ = a * (b * k) := by rw [hk]
      _ = b * (k * a) := by ring
  have hy_diff : y0 - y = k * a := Nat.eq_of_mul_eq_mul_left (by omega) hy_eq_aux
  have hka : k * a ≤ y0 := by omega
  have hy_eq : y = y0 - k * a := by omega
  rw [hx_eq, hy_eq] at hxy
  exact hkill k hka hxy

lemma exists_missing_of_primes {a b y0 p1 p3 : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hp1 : 2 ≤ p1) (hp3 : 2 ≤ p3)
    (h21 : Nat.Coprime 2 p1) (h23 : Nat.Coprime 2 p3) (h13 : Nat.Coprime p1 p3)
    (hlo : 4 * a ≤ y0) (hhi : y0 < 5 * a)
    (hd0 : 2 ∣ y0) (hd1 : p1 ∣ (y0 - a)) (hd3 : p3 ∣ (y0 - 3 * a))
    (hbmod : 2 * p1 * p3 ≤ b) :
    ∃ n : ℤ, 4 * ((a : ℤ) * b - a - b) ≤ n ∧ ¬ repInt (a : ℤ) (b : ℤ) n := by
  have h2p1_p3 : Nat.Coprime (2 * p1) p3 := h23.mul_left h13
  let r1 : ℕ := (p1 - b % p1) % p1
  let r3 : ℕ := (p3 - (3 * b) % p3) % p3
  let c1 := Nat.chineseRemainder h21 0 r1
  let c2 := Nat.chineseRemainder h2p1_p3 c1.1 r3
  let M : ℕ := 2 * p1 * p3
  have hMpos : 0 < M := by positivity
  let x0 : ℕ := c2.1 % M
  have hx0lt : x0 < b := lt_of_lt_of_le (Nat.mod_lt _ hMpos) hbmod
  have hx0_mod2 : x0 % 2 = 0 := by
    have h1 : x0 ≡ c2.1 [MOD 2] := (Nat.mod_modEq c2.1 M).of_dvd (dvd_mul_of_dvd_left (dvd_mul_right 2 p1) p3)
    have h2 : c2.1 ≡ c1.1 [MOD 2] := c2.2.1.of_dvd (dvd_mul_right 2 p1)
    have h3 : c1.1 ≡ 0 [MOD 2] := c1.2.1
    exact h1.trans (h2.trans h3)
  have hx0_modp1 : x0 ≡ r1 [MOD p1] := by
    have h1 : x0 ≡ c2.1 [MOD p1] := (Nat.mod_modEq c2.1 M).of_dvd (dvd_mul_of_dvd_left (dvd_mul_left p1 2) p3)
    have h2 : c2.1 ≡ c1.1 [MOD p1] := c2.2.1.of_dvd (dvd_mul_left p1 2)
    exact h1.trans (h2.trans c1.2.2)
  have hx0_modp3 : x0 ≡ r3 [MOD p3] := by
    have h1 : x0 ≡ c2.1 [MOD p3] := (Nat.mod_modEq c2.1 M).of_dvd (dvd_mul_left p3 (2 * p1))
    exact h1.trans c2.2.2
  have hdvd_x0_2 : 2 ∣ x0 := Nat.dvd_of_mod_eq_zero hx0_mod2
  have hdvd_x0_p1 : p1 ∣ (x0 + b) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hx0_modp1]
    dsimp only [r1]
    rw [Nat.mod_mod]
    have hlt : b % p1 < p1 := Nat.mod_lt b (by omega)
    by_cases h0 : b % p1 = 0
    · simp [h0]
    · have hlt2 : p1 - b % p1 < p1 := by omega
      rw [Nat.mod_eq_of_lt hlt2, Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hdvd_x0_p3 : p3 ∣ (x0 + 3 * b) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hx0_modp3]
    dsimp only [r3]
    rw [Nat.mod_mod]
    have hlt : (3 * b) % p3 < p3 := Nat.mod_lt (3 * b) (by omega)
    by_cases h0 : (3 * b) % p3 = 0
    · simp [h0]
    · have hlt2 : p3 - (3 * b) % p3 < p3 := by omega
      rw [Nat.mod_eq_of_lt hlt2, Nat.sub_add_cancel (by omega), Nat.mod_self]
  refine ⟨((a * x0 + b * y0 : ℕ) : ℤ), ?_, not_repInt_of_seed ha hb hcop hx0lt ?_⟩
  · have h4 : 4 * (a * b) ≤ b * y0 := by nlinarith
    push_cast
    nlinarith
  · intro k hka
    have hklt : k < 5 := by nlinarith
    interval_cases k
    · simp only [zero_mul, add_zero, Nat.sub_zero]
      exact not_coprime_of_dvd (by norm_num) hdvd_x0_2 hd0
    · simp only [one_mul]
      exact not_coprime_of_dvd hp1 hdvd_x0_p1 hd1
    · have hx2 : 2 ∣ (x0 + 2 * b) := dvd_add hdvd_x0_2 (dvd_mul_right 2 b)
      have hy2 : 2 ∣ (y0 - 2 * a) := by
        have h2a : 2 ∣ 2 * a := dvd_mul_right 2 a
        exact Nat.dvd_sub hd0 h2a
      exact not_coprime_of_dvd (by norm_num) hx2 hy2
    · exact not_coprime_of_dvd hp3 hdvd_x0_p3 hd3
    · have hx4 : 2 ∣ (x0 + 4 * b) := dvd_add hdvd_x0_2 (by use 2 * b; ring)
      have hy4 : 2 ∣ (y0 - 4 * a) := by
        have h4a : 2 ∣ 4 * a := by use 2 * a; ring
        exact Nat.dvd_sub hd0 h4a
      exact not_coprime_of_dvd (by norm_num) hx4 hy4

lemma exists_missing_large {a b : ℕ} (ha : 30 ≤ a) (hb : 30 ≤ b) (hcop : Nat.Coprime a b) :
    ∃ n : ℤ, 4 * ((a : ℤ) * b - a - b) ≤ n ∧ ¬ repInt (a : ℤ) (b : ℤ) n := by
  have h23 : Nat.Coprime 2 3 := by decide
  have h65 : Nat.Coprime (2 * 3) 5 := by decide
  let c1 := Nat.chineseRemainder h23 0 (a % 3)
  let c2 := Nat.chineseRemainder h65 c1.1 ((3 * a) % 5)
  let r : ℕ := (c2.1 + 30 - (4 * a) % 30) % 30
  let y0 : ℕ := 4 * a + r
  have hrlt : r < 30 := Nat.mod_lt _ (by norm_num)
  have hy0_mod30 : y0 ≡ c2.1 [MOD 30] := by
    change (4 * a + (c2.1 + 30 - (4 * a) % 30) % 30) % 30 = c2.1 % 30
    omega
  have hd0 : 2 ∣ y0 := by
    apply Nat.dvd_of_mod_eq_zero
    have h1 : y0 ≡ c2.1 [MOD 2] := hy0_mod30.of_dvd (by norm_num)
    have h2 : c2.1 ≡ c1.1 [MOD 2] := c2.2.1.of_dvd (by norm_num)
    exact h1.trans (h2.trans c1.2.1)
  have hd1 : 3 ∣ (y0 - a) := by
    have h1 : y0 ≡ c2.1 [MOD 3] := hy0_mod30.of_dvd (by norm_num)
    have h2 : c2.1 ≡ c1.1 [MOD 3] := c2.2.1.of_dvd (by norm_num)
    have h3 : y0 % 3 = a % 3 := by
      have := h1.trans (h2.trans c1.2.2)
      simpa [Nat.ModEq] using this
    omega
  have hd3 : 5 ∣ (y0 - 3 * a) := by
    have h1 : y0 ≡ c2.1 [MOD 5] := hy0_mod30.of_dvd (by norm_num)
    have h3 : y0 % 5 = (3 * a) % 5 := by
      have := h1.trans c2.2.2
      simpa [Nat.ModEq] using this
    omega
  exact exists_missing_of_primes (by omega) (by omega) hcop (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by omega) (by omega) hd0 hd1 hd3 (by omega)

lemma exists_missing_a2 {b : ℕ} (hb : 3 ≤ b) (hcop : Nat.Coprime 2 b) :
    ∃ n : ℤ, 4 * ((2 : ℤ) * b - 2 - b) ≤ n ∧ ¬ repInt (2 : ℤ) (b : ℤ) n := by
  refine ⟨((2 * (b - 1) + b * 2 : ℕ) : ℤ), ?_, not_repInt_of_seed (by norm_num) (by omega) hcop (by omega) ?_⟩
  · push_cast; omega
  · intro k hka
    have hklt : k < 2 := by nlinarith
    interval_cases k
    · simp only [zero_mul, add_zero, Nat.sub_zero]
      have hodd : b % 2 = 1 := by
        have hndvd : ¬ (2 ∣ b) := by
          intro h; have := Nat.dvd_gcd (dvd_refl 2) h; rw [hcop.gcd_eq_one] at this; omega
        omega
      exact not_coprime_of_dvd (by norm_num) (by omega) (dvd_refl 2)
    · simp only [one_mul, Nat.sub_self]
      intro h
      rw [Nat.coprime_zero_right] at h
      omega

def checkSeed (a b x0 y0 d0 d1 d2 d3 : ℕ) : Bool :=
  (x0 < b) &&
  (y0 < 4 * a) &&
  (4 * (a * b) ≤ a * x0 + b * y0 + 4 * a + 4 * b) &&
  (2 ≤ d0 && (x0 % d0 == 0) && (y0 % d0 == 0)) &&
  (if a ≤ y0 then (2 ≤ d1 && ((x0 + b) % d1 == 0) && ((y0 - a) % d1 == 0)) else true) &&
  (if 2 * a ≤ y0 then (2 ≤ d2 && ((x0 + 2 * b) % d2 == 0) && ((y0 - 2 * a) % d2 == 0)) else true) &&
  (if 3 * a ≤ y0 then (2 ≤ d3 && ((x0 + 3 * b) % d3 == 0) && ((y0 - 3 * a) % d3 == 0)) else true)

lemma exists_missing_of_checkSeed {a b x0 y0 d0 d1 d2 d3 : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hchk : checkSeed a b x0 y0 d0 d1 d2 d3 = true) :
    ∃ n : ℤ, 4 * ((a : ℤ) * b - a - b) ≤ n ∧ ¬ repInt (a : ℤ) (b : ℤ) n := by
  simp only [checkSeed, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hx0, hy0⟩, hge⟩, ⟨⟨hd0, hx0d0⟩, hy0d0⟩⟩, hc1⟩, hc2⟩, hc3⟩
  refine ⟨((a * x0 + b * y0 : ℕ) : ℤ), ?_, not_repInt_of_seed ha hb hcop hx0 ?_⟩
  · push_cast; omega
  · intro k hka
    have hklt : k < 4 := by nlinarith
    interval_cases k
    · simp only [zero_mul, add_zero, Nat.sub_zero]
      exact not_coprime_of_dvd hd0 (Nat.dvd_of_mod_eq_zero hx0d0) (Nat.dvd_of_mod_eq_zero hy0d0)
    · simp only [one_mul] at hka ⊢
      simp only [hka, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc1
      exact not_coprime_of_dvd hc1.1.1 (Nat.dvd_of_mod_eq_zero hc1.1.2) (Nat.dvd_of_mod_eq_zero hc1.2)
    · simp only [hka, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc2
      exact not_coprime_of_dvd hc2.1.1 (Nat.dvd_of_mod_eq_zero hc2.1.2) (Nat.dvd_of_mod_eq_zero hc2.2)
    · simp only [hka, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc3
      exact not_coprime_of_dvd hc3.1.1 (Nat.dvd_of_mod_eq_zero hc3.1.2) (Nat.dvd_of_mod_eq_zero hc3.2)

def seed_3 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 4 => (3, 3, 3, 7, 2, 2)
  | 5 => (4, 6, 2, 3, 14, 2)
  | 7 => (5, 5, 5, 2, 2, 2)
  | 8 => (4, 6, 2, 3, 20, 2)
  | 10 => (8, 6, 2, 3, 28, 2)
  | 11 => (4, 6, 2, 3, 26, 2)
  | 13 => (8, 6, 2, 3, 34, 2)
  | 14 => (10, 5, 5, 2, 2, 2)
  | 16 => (8, 6, 2, 3, 40, 2)
  | 17 => (15, 5, 5, 2, 2, 2)
  | 19 => (15, 5, 5, 2, 2, 2)
  | 20 => (10, 6, 2, 3, 50, 2)
  | 22 => (20, 5, 5, 2, 2, 2)
  | 23 => (16, 6, 2, 3, 62, 2)
  | 25 => (14, 6, 2, 3, 64, 2)
  | 26 => (16, 6, 2, 3, 68, 2)
  | 28 => (20, 6, 2, 3, 76, 2)
  | 29 => (25, 5, 5, 2, 2, 2)
  | 31 => (20, 6, 2, 3, 82, 2)
  | 32 => (30, 5, 5, 2, 2, 2)
  | 34 => (30, 5, 5, 2, 2, 2)
  | 35 => (22, 6, 2, 3, 92, 2)
  | 37 => (35, 5, 5, 2, 2, 2)
  | 38 => (22, 6, 2, 3, 98, 2)
  | 40 => (26, 6, 2, 3, 106, 2)
  | 41 => (28, 6, 2, 3, 110, 2)
  | 43 => (26, 6, 2, 3, 112, 2)
  | 44 => (40, 5, 5, 2, 2, 2)
  | 46 => (32, 6, 2, 3, 124, 2)
  | 47 => (45, 5, 5, 2, 2, 2)
  | 49 => (45, 5, 5, 2, 2, 2)
  | 50 => (34, 6, 2, 3, 134, 2)
  | 52 => (50, 5, 5, 2, 2, 2)
  | 53 => (34, 6, 2, 3, 140, 2)
  | 55 => (38, 6, 2, 3, 148, 2)
  | 56 => (34, 6, 2, 3, 146, 2)
  | 58 => (38, 6, 2, 3, 154, 2)
  | 59 => (55, 5, 5, 2, 2, 2)
  | 61 => (38, 6, 2, 3, 160, 2)
  | 62 => (60, 5, 5, 2, 2, 2)
  | 64 => (60, 5, 5, 2, 2, 2)
  | 65 => (40, 6, 2, 3, 170, 2)
  | 67 => (65, 5, 5, 2, 2, 2)
  | 68 => (46, 6, 2, 3, 182, 2)
  | 70 => (44, 6, 2, 3, 184, 2)
  | 71 => (46, 6, 2, 3, 188, 2)
  | 73 => (50, 6, 2, 3, 196, 2)
  | 74 => (70, 5, 5, 2, 2, 2)
  | 76 => (50, 6, 2, 3, 202, 2)
  | 77 => (75, 5, 5, 2, 2, 2)
  | 79 => (75, 5, 5, 2, 2, 2)
  | 80 => (52, 6, 2, 3, 212, 2)
  | 82 => (80, 5, 5, 2, 2, 2)
  | 83 => (52, 6, 2, 3, 218, 2)
  | 85 => (56, 6, 2, 3, 226, 2)
  | 86 => (58, 6, 2, 3, 230, 2)
  | 88 => (56, 6, 2, 3, 232, 2)
  | 89 => (85, 5, 5, 2, 2, 2)
  | 91 => (62, 6, 2, 3, 244, 2)
  | 92 => (90, 5, 5, 2, 2, 2)
  | 94 => (90, 5, 5, 2, 2, 2)
  | 95 => (64, 6, 2, 3, 254, 2)
  | 97 => (95, 5, 5, 2, 2, 2)
  | 98 => (64, 6, 2, 3, 260, 2)
  | 100 => (68, 6, 2, 3, 268, 2)
  | 101 => (64, 6, 2, 3, 266, 2)
  | 103 => (68, 6, 2, 3, 274, 2)
  | 104 => (100, 5, 5, 2, 2, 2)
  | 106 => (68, 6, 2, 3, 280, 2)
  | 107 => (105, 5, 5, 2, 2, 2)
  | 109 => (105, 5, 5, 2, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_3 : ∀ b : Fin 110, 3 < b.val → Nat.Coprime 3 b.val →
    let s := seed_3 b.val
    checkSeed 3 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a3 {b : ℕ} (hb : 3 < b) (hcop : Nat.Coprime 3 b) :
    ∃ n : ℤ, 4 * ((3 : ℤ) * b - 3 - b) ≤ n ∧ ¬ repInt (3 : ℤ) (b : ℤ) n := by
  by_cases hbig : 110 ≤ b
  · exact exists_missing_of_primes (y0 := 14) (p1 := 11) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 110 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_3 ⟨b, hlt⟩ hb hcop)

def seed_4 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 5 => (4, 10, 2, 3, 2, 2)
  | 7 => (2, 10, 2, 3, 2, 2)
  | 9 => (6, 10, 2, 3, 2, 2)
  | 11 => (4, 10, 2, 3, 2, 2)
  | 13 => (8, 10, 2, 3, 2, 2)
  | 15 => (6, 10, 2, 3, 2, 2)
  | 17 => (10, 10, 10, 3, 2, 2)
  | 19 => (8, 10, 2, 3, 2, 2)
  | 21 => (12, 10, 2, 3, 2, 2)
  | 23 => (10, 10, 10, 3, 2, 2)
  | 25 => (14, 10, 2, 3, 2, 2)
  | 27 => (12, 10, 2, 3, 2, 2)
  | 29 => (16, 10, 2, 3, 2, 2)
  | 31 => (14, 10, 2, 3, 2, 2)
  | 33 => (18, 10, 2, 3, 2, 2)
  | 35 => (16, 10, 2, 3, 2, 2)
  | 37 => (20, 10, 10, 3, 2, 2)
  | 39 => (18, 10, 2, 3, 2, 2)
  | 41 => (22, 10, 2, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_4 : ∀ b : Fin 42, 4 < b.val → Nat.Coprime 4 b.val →
    let s := seed_4 b.val
    checkSeed 4 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a4 {b : ℕ} (hb : 4 < b) (hcop : Nat.Coprime 4 b) :
    ∃ n : ℤ, 4 * ((4 : ℤ) * b - 4 - b) ≤ n ∧ ¬ repInt (4 : ℤ) (b : ℤ) n := by
  by_cases hbig : 42 ≤ b
  · exact exists_missing_of_primes (y0 := 18) (p1 := 7) (p3 := 3)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 42 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_4 ⟨b, hlt⟩ hb hcop)

def seed_5 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 6 => (4, 10, 2, 5, 16, 2)
  | 7 => (2, 14, 2, 9, 4, 2)
  | 8 => (6, 12, 6, 7, 2, 2)
  | 9 => (0, 14, 14, 9, 2, 2)
  | 11 => (10, 12, 2, 7, 2, 2)
  | 12 => (6, 14, 2, 9, 2, 2)
  | 13 => (12, 10, 2, 5, 38, 2)
  | 14 => (4, 14, 2, 9, 4, 2)
  | 16 => (12, 12, 12, 7, 2, 2)
  | 17 => (4, 14, 2, 3, 2, 2)
  | 18 => (6, 14, 2, 3, 2, 2)
  | 19 => (16, 12, 4, 7, 2, 2)
  | 21 => (14, 12, 2, 7, 2, 2)
  | 22 => (20, 12, 4, 7, 2, 2)
  | 23 => (10, 14, 2, 3, 4, 2)
  | 24 => (18, 12, 6, 7, 2, 2)
  | 26 => (10, 14, 2, 9, 2, 2)
  | 27 => (22, 12, 2, 7, 2, 2)
  | 28 => (8, 14, 2, 9, 4, 2)
  | 29 => (20, 12, 4, 7, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_5 : ∀ b : Fin 30, 5 < b.val → Nat.Coprime 5 b.val →
    let s := seed_5 b.val
    checkSeed 5 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a5 {b : ℕ} (hb : 5 < b) (hcop : Nat.Coprime 5 b) :
    ∃ n : ℤ, 4 * ((5 : ℤ) * b - 5 - b) ≤ n ∧ ¬ repInt (5 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 20) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_5 ⟨b, hlt⟩ hb hcop)

def seed_6 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 7 => (2, 18, 2, 3, 2, 23)
  | 11 => (4, 16, 4, 5, 2, 2)
  | 13 => (12, 16, 4, 5, 2, 2)
  | 17 => (8, 16, 8, 5, 2, 2)
  | 19 => (16, 16, 16, 5, 2, 2)
  | 23 => (12, 16, 4, 5, 2, 2)
  | 25 => (20, 16, 4, 5, 2, 2)
  | 29 => (16, 16, 16, 5, 2, 2)
  | 31 => (24, 16, 8, 5, 2, 2)
  | 35 => (20, 16, 4, 5, 2, 2)
  | 37 => (28, 16, 4, 5, 2, 2)
  | 41 => (24, 16, 8, 5, 2, 2)
  | 43 => (32, 16, 16, 5, 2, 2)
  | 47 => (28, 16, 4, 5, 2, 2)
  | 49 => (36, 16, 4, 5, 2, 2)
  | 53 => (32, 16, 16, 5, 2, 2)
  | 55 => (40, 16, 8, 5, 2, 2)
  | 59 => (36, 16, 4, 5, 2, 2)
  | 61 => (44, 16, 4, 5, 2, 2)
  | 65 => (40, 16, 8, 5, 2, 2)
  | 67 => (48, 16, 16, 5, 2, 2)
  | 71 => (44, 16, 4, 5, 2, 2)
  | 73 => (52, 16, 4, 5, 2, 2)
  | 77 => (48, 16, 16, 5, 2, 2)
  | 79 => (56, 16, 8, 5, 2, 2)
  | 83 => (52, 16, 4, 5, 2, 2)
  | 85 => (60, 16, 4, 5, 2, 2)
  | 89 => (56, 16, 8, 5, 2, 2)
  | 91 => (64, 16, 16, 5, 2, 2)
  | 95 => (60, 16, 4, 5, 2, 2)
  | 97 => (68, 16, 4, 5, 2, 2)
  | 101 => (64, 16, 16, 5, 2, 2)
  | 103 => (72, 16, 8, 5, 2, 2)
  | 107 => (68, 16, 4, 5, 2, 2)
  | 109 => (76, 16, 4, 5, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_6 : ∀ b : Fin 110, 6 < b.val → Nat.Coprime 6 b.val →
    let s := seed_6 b.val
    checkSeed 6 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a6 {b : ℕ} (hb : 6 < b) (hcop : Nat.Coprime 6 b) :
    ∃ n : ℤ, 4 * ((6 : ℤ) * b - 6 - b) ≤ n ∧ ¬ repInt (6 : ℤ) (b : ℤ) n := by
  by_cases hbig : 110 ≤ b
  · exact exists_missing_of_primes (y0 := 28) (p1 := 11) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 110 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_6 ⟨b, hlt⟩ hb hcop)

def seed_7 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 8 => (5, 20, 5, 13, 3, 2)
  | 9 => (4, 20, 4, 13, 2, 2)
  | 10 => (8, 16, 8, 9, 2, 2)
  | 11 => (10, 16, 2, 3, 2, 2)
  | 12 => (10, 18, 2, 11, 2, 2)
  | 13 => (9, 21, 3, 2, 7, 48)
  | 15 => (9, 27, 9, 4, 13, 6)
  | 16 => (10, 20, 10, 13, 6, 2)
  | 17 => (16, 16, 16, 3, 2, 2)
  | 18 => (8, 20, 4, 13, 2, 2)
  | 19 => (14, 18, 2, 11, 4, 2)
  | 20 => (12, 27, 3, 4, 13, 6)
  | 22 => (12, 21, 3, 2, 7, 78)
  | 23 => (19, 19, 19, 6, 5, 2)
  | 24 => (20, 18, 2, 11, 4, 2)
  | 25 => (14, 20, 2, 13, 2, 2)
  | 26 => (18, 21, 3, 2, 7, 96)
  | 27 => (12, 20, 4, 13, 6, 2)
  | 29 => (26, 18, 2, 11, 4, 2)
  | 30 => (22, 20, 2, 13, 2, 2)
  | 31 => (24, 18, 6, 11, 2, 2)
  | 32 => (20, 20, 20, 13, 6, 2)
  | 33 => (32, 20, 4, 13, 2, 2)
  | 34 => (32, 18, 2, 11, 4, 2)
  | 36 => (30, 18, 6, 11, 2, 2)
  | 37 => (28, 20, 4, 13, 6, 2)
  | 38 => (36, 21, 3, 2, 7, 150)
  | 39 => (38, 18, 2, 11, 4, 2)
  | 40 => (25, 20, 5, 13, 3, 2)
  | 41 => (36, 18, 18, 11, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_7 : ∀ b : Fin 42, 7 < b.val → Nat.Coprime 7 b.val →
    let s := seed_7 b.val
    checkSeed 7 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a7 {b : ℕ} (hb : 7 < b) (hcop : Nat.Coprime 7 b) :
    ∃ n : ℤ, 4 * ((7 : ℤ) * b - 7 - b) ≤ n ∧ ¬ repInt (7 : ℤ) (b : ℤ) n := by
  by_cases hbig : 42 ≤ b
  · exact exists_missing_of_primes (y0 := 28) (p1 := 3) (p3 := 7)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 42 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_7 ⟨b, hlt⟩ hb hcop)

def seed_8 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 9 => (6, 20, 2, 3, 4, 2)
  | 11 => (10, 20, 10, 3, 4, 2)
  | 13 => (8, 22, 2, 7, 2, 2)
  | 15 => (12, 20, 4, 3, 2, 2)
  | 17 => (16, 20, 4, 3, 2, 2)
  | 19 => (16, 22, 2, 7, 6, 2)
  | 21 => (18, 20, 2, 3, 4, 2)
  | 23 => (22, 20, 2, 3, 4, 2)
  | 25 => (24, 22, 2, 7, 2, 2)
  | 27 => (24, 20, 4, 3, 2, 2)
  | 29 => (28, 20, 4, 3, 2, 2)
  | 31 => (13, 26, 13, 2, 5, 2)
  | 33 => (30, 20, 10, 3, 4, 2)
  | 35 => (34, 20, 2, 3, 4, 2)
  | 37 => (26, 22, 2, 7, 2, 2)
  | 39 => (36, 20, 4, 3, 2, 2)
  | 41 => (40, 20, 20, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_8 : ∀ b : Fin 42, 8 < b.val → Nat.Coprime 8 b.val →
    let s := seed_8 b.val
    checkSeed 8 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a8 {b : ℕ} (hb : 8 < b) (hcop : Nat.Coprime 8 b) :
    ∃ n : ℤ, 4 * ((8 : ℤ) * b - 8 - b) ≤ n ∧ ¬ repInt (8 : ℤ) (b : ℤ) n := by
  by_cases hbig : 42 ≤ b
  · exact exists_missing_of_primes (y0 := 36) (p1 := 7) (p3 := 3)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 42 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_8 ⟨b, hlt⟩ hb hcop)

def seed_9 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 10 => (8, 24, 8, 3, 2, 2)
  | 11 => (10, 24, 2, 3, 2, 2)
  | 13 => (8, 24, 8, 3, 2, 2)
  | 14 => (12, 22, 2, 13, 4, 2)
  | 16 => (14, 24, 2, 15, 2, 2)
  | 17 => (16, 24, 8, 3, 2, 2)
  | 19 => (14, 24, 2, 3, 2, 2)
  | 20 => (16, 24, 8, 3, 2, 2)
  | 22 => (18, 24, 6, 5, 2, 2)
  | 23 => (22, 24, 2, 15, 2, 2)
  | 25 => (20, 24, 4, 15, 2, 2)
  | 26 => (23, 23, 23, 7, 5, 2)
  | 28 => (22, 24, 2, 5, 6, 2)
  | 29 => (22, 24, 2, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_9 : ∀ b : Fin 30, 9 < b.val → Nat.Coprime 9 b.val →
    let s := seed_9 b.val
    checkSeed 9 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a9 {b : ℕ} (hb : 9 < b) (hcop : Nat.Coprime 9 b) :
    ∃ n : ℤ, 4 * ((9 : ℤ) * b - 9 - b) ≤ n ∧ ¬ repInt (9 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 42) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_9 ⟨b, hlt⟩ hb hcop)

def seed_10 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 11 => (10, 24, 2, 7, 4, 2)
  | 13 => (8, 28, 4, 3, 2, 2)
  | 17 => (10, 28, 2, 9, 4, 2)
  | 19 => (14, 28, 14, 3, 4, 2)
  | 21 => (18, 28, 2, 3, 4, 2)
  | 23 => (16, 28, 4, 3, 2, 2)
  | 27 => (18, 28, 2, 9, 8, 2)
  | 29 => (22, 28, 2, 3, 8, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_10 : ∀ b : Fin 30, 10 < b.val → Nat.Coprime 10 b.val →
    let s := seed_10 b.val
    checkSeed 10 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a10 {b : ℕ} (hb : 10 < b) (hcop : Nat.Coprime 10 b) :
    ∃ n : ℤ, 4 * ((10 : ℤ) * b - 10 - b) ≤ n ∧ ¬ repInt (10 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 40) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_10 ⟨b, hlt⟩ hb hcop)

def seed_11 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 12 => (6, 32, 2, 3, 10, 2)
  | 13 => (8, 32, 8, 21, 2, 2)
  | 14 => (10, 32, 2, 3, 2, 2)
  | 15 => (12, 32, 4, 3, 2, 2)
  | 16 => (8, 32, 8, 3, 10, 2)
  | 17 => (10, 32, 2, 3, 2, 2)
  | 18 => (16, 28, 4, 17, 2, 2)
  | 19 => (14, 32, 2, 3, 2, 2)
  | 20 => (18, 30, 6, 19, 2, 2)
  | 21 => (12, 32, 4, 3, 2, 2)
  | 23 => (16, 32, 16, 3, 2, 2)
  | 24 => (18, 32, 2, 21, 2, 2)
  | 25 => (20, 32, 4, 3, 10, 2)
  | 26 => (16, 32, 16, 21, 2, 2)
  | 27 => (18, 32, 2, 3, 2, 2)
  | 28 => (20, 32, 4, 3, 2, 2)
  | 29 => (28, 30, 2, 19, 2, 2)
  | 30 => (18, 32, 2, 3, 2, 2)
  | 31 => (29, 29, 29, 6, 7, 2)
  | 32 => (22, 32, 2, 3, 2, 2)
  | 34 => (31, 31, 31, 5, 9, 2)
  | 35 => (22, 32, 2, 3, 2, 2)
  | 36 => (24, 32, 8, 3, 2, 2)
  | 37 => (31, 31, 31, 4, 3, 2)
  | 38 => (28, 32, 4, 3, 2, 2)
  | 39 => (30, 32, 2, 3, 2, 2)
  | 40 => (36, 30, 6, 19, 4, 2)
  | 41 => (28, 32, 4, 3, 10, 2)
  | 42 => (28, 32, 4, 7, 2, 2)
  | 43 => (32, 32, 32, 3, 2, 2)
  | 45 => (30, 32, 2, 3, 10, 2)
  | 46 => (32, 32, 32, 3, 2, 2)
  | 47 => (34, 32, 2, 3, 2, 2)
  | 48 => (36, 32, 4, 21, 2, 2)
  | 49 => (46, 30, 2, 19, 8, 2)
  | 50 => (34, 32, 2, 21, 2, 2)
  | 51 => (44, 30, 2, 19, 2, 2)
  | 52 => (38, 32, 2, 3, 2, 2)
  | 53 => (38, 32, 2, 7, 2, 2)
  | 54 => (36, 32, 4, 3, 2, 2)
  | 56 => (40, 32, 8, 3, 2, 2)
  | 57 => (42, 32, 2, 3, 2, 2)
  | 58 => (56, 30, 2, 19, 4, 2)
  | 59 => (40, 32, 8, 3, 2, 2)
  | 60 => (54, 30, 6, 19, 2, 2)
  | 61 => (44, 32, 4, 21, 2, 2)
  | 62 => (58, 29, 29, 6, 7, 2)
  | 63 => (42, 32, 2, 21, 2, 2)
  | 64 => (44, 32, 4, 3, 2, 2)
  | 65 => (46, 32, 2, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_11 : ∀ b : Fin 66, 11 < b.val → Nat.Coprime 11 b.val →
    let s := seed_11 b.val
    checkSeed 11 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a11 {b : ℕ} (hb : 11 < b) (hcop : Nat.Coprime 11 b) :
    ∃ n : ℤ, 4 * ((11 : ℤ) * b - 11 - b) ≤ n ∧ ¬ repInt (11 : ℤ) (b : ℤ) n := by
  by_cases hbig : 66 ≤ b
  · exact exists_missing_of_primes (y0 := 44) (p1 := 3) (p3 := 11)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 66 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_11 ⟨b, hlt⟩ hb hcop)

def seed_12 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 13 => (12, 32, 4, 5, 2, 2)
  | 17 => (16, 30, 2, 3, 2, 2)
  | 19 => (16, 32, 16, 5, 2, 2)
  | 23 => (22, 32, 2, 5, 4, 2)
  | 25 => (14, 36, 2, 3, 4, 89)
  | 29 => (26, 32, 2, 5, 4, 2)
  | 31 => (24, 34, 2, 11, 2, 2)
  | 35 => (22, 36, 2, 3, 4, 127)
  | 37 => (26, 36, 2, 3, 4, 137)
  | 41 => (36, 34, 2, 11, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_12 : ∀ b : Fin 42, 12 < b.val → Nat.Coprime 12 b.val →
    let s := seed_12 b.val
    checkSeed 12 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a12 {b : ℕ} (hb : 12 < b) (hcop : Nat.Coprime 12 b) :
    ∃ n : ℤ, 4 * ((12 : ℤ) * b - 12 - b) ≤ n ∧ ¬ repInt (12 : ℤ) (b : ℤ) n := by
  by_cases hbig : 42 ≤ b
  · exact exists_missing_of_primes (y0 := 54) (p1 := 7) (p3 := 3)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 42 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_12 ⟨b, hlt⟩ hb hcop)

def seed_13 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 14 => (10, 45, 5, 8, 19, 2)
  | 15 => (10, 38, 2, 25, 4, 2)
  | 16 => (14, 34, 2, 3, 2, 2)
  | 17 => (16, 34, 2, 3, 2, 2)
  | 18 => (15, 35, 5, 11, 3, 2)
  | 19 => (16, 38, 2, 5, 6, 2)
  | 20 => (12, 39, 3, 2, 13, 72)
  | 21 => (14, 38, 2, 5, 4, 2)
  | 22 => (20, 34, 2, 21, 8, 2)
  | 23 => (22, 34, 2, 3, 4, 2)
  | 24 => (22, 36, 2, 23, 10, 2)
  | 25 => (24, 34, 2, 7, 2, 2)
  | 27 => (18, 38, 2, 5, 12, 2)
  | 28 => (22, 38, 2, 25, 6, 2)
  | 29 => (28, 34, 2, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_13 : ∀ b : Fin 30, 13 < b.val → Nat.Coprime 13 b.val →
    let s := seed_13 b.val
    checkSeed 13 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a13 {b : ℕ} (hb : 13 < b) (hcop : Nat.Coprime 13 b) :
    ∃ n : ℤ, 4 * ((13 : ℤ) * b - 13 - b) ≤ n ∧ ¬ repInt (13 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 64) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_13 ⟨b, hlt⟩ hb hcop)

def seed_14 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 15 => (12, 38, 2, 3, 2, 2)
  | 17 => (16, 36, 4, 11, 2, 2)
  | 19 => (16, 42, 2, 7, 2, 73)
  | 23 => (19, 38, 19, 6, 5, 2)
  | 25 => (24, 42, 6, 7, 2, 99)
  | 27 => (24, 38, 2, 3, 2, 2)
  | 29 => (28, 38, 2, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_14 : ∀ b : Fin 30, 14 < b.val → Nat.Coprime 14 b.val →
    let s := seed_14 b.val
    checkSeed 14 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a14 {b : ℕ} (hb : 14 < b) (hcop : Nat.Coprime 14 b) :
    ∃ n : ℤ, 4 * ((14 : ℤ) * b - 14 - b) ≤ n ∧ ¬ repInt (14 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 62) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_14 ⟨b, hlt⟩ hb hcop)

def seed_15 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 16 => (14, 40, 2, 5, 2, 2)
  | 17 => (16, 42, 2, 3, 2, 2)
  | 19 => (14, 42, 14, 3, 4, 2)
  | 22 => (20, 42, 2, 3, 4, 2)
  | 23 => (22, 40, 2, 5, 2, 2)
  | 26 => (24, 40, 8, 25, 2, 2)
  | 28 => (26, 42, 2, 27, 2, 2)
  | 29 => (28, 42, 14, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_15 : ∀ b : Fin 30, 15 < b.val → Nat.Coprime 15 b.val →
    let s := seed_15 b.val
    checkSeed 15 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a15 {b : ℕ} (hb : 15 < b) (hcop : Nat.Coprime 15 b) :
    ∃ n : ℤ, 4 * ((15 : ℤ) * b - 15 - b) ≤ n ∧ ¬ repInt (15 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 60) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_15 ⟨b, hlt⟩ hb hcop)

def seed_16 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 17 => (16, 46, 2, 3, 2, 2)
  | 19 => (16, 44, 4, 7, 6, 2)
  | 21 => (18, 46, 2, 3, 2, 2)
  | 23 => (22, 46, 2, 15, 2, 2)
  | 25 => (24, 44, 4, 7, 2, 2)
  | 27 => (23, 46, 23, 10, 7, 2)
  | 29 => (22, 46, 2, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_16 : ∀ b : Fin 30, 16 < b.val → Nat.Coprime 16 b.val →
    let s := seed_16 b.val
    checkSeed 16 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a16 {b : ℕ} (hb : 16 < b) (hcop : Nat.Coprime 16 b) :
    ∃ n : ℤ, 4 * ((16 : ℤ) * b - 16 - b) ≤ n ∧ ¬ repInt (16 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 66) (p1 := 5) (p3 := 3)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_16 ⟨b, hlt⟩ hb hcop)

def seed_17 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 18 => (14, 49, 7, 32, 5, 2)
  | 19 => (14, 50, 2, 33, 4, 2)
  | 20 => (14, 49, 7, 2, 3, 2)
  | 21 => (18, 50, 2, 3, 4, 2)
  | 22 => (20, 50, 10, 3, 16, 2)
  | 23 => (16, 50, 2, 3, 2, 2)
  | 24 => (18, 50, 2, 3, 2, 2)
  | 25 => (20, 50, 10, 3, 2, 2)
  | 26 => (18, 50, 2, 11, 2, 2)
  | 27 => (21, 49, 7, 16, 15, 2)
  | 28 => (20, 50, 10, 3, 4, 2)
  | 29 => (22, 50, 2, 3, 16, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_17 : ∀ b : Fin 30, 17 < b.val → Nat.Coprime 17 b.val →
    let s := seed_17 b.val
    checkSeed 17 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a17 {b : ℕ} (hb : 17 < b) (hcop : Nat.Coprime 17 b) :
    ∃ n : ℤ, 4 * ((17 : ℤ) * b - 17 - b) ≤ n ∧ ¬ repInt (17 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 72) (p1 := 5) (p3 := 3)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_17 ⟨b, hlt⟩ hb hcop)

def seed_18 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 19 => (17, 51, 17, 3, 5, 2)
  | 23 => (22, 48, 2, 15, 4, 2)
  | 25 => (20, 54, 2, 9, 2, 95)
  | 29 => (22, 52, 2, 17, 16, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_18 : ∀ b : Fin 30, 18 < b.val → Nat.Coprime 18 b.val →
    let s := seed_18 b.val
    checkSeed 18 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a18 {b : ℕ} (hb : 18 < b) (hcop : Nat.Coprime 18 b) :
    ∃ n : ℤ, 4 * ((18 : ℤ) * b - 18 - b) ≤ n ∧ ¬ repInt (18 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 78) (p1 := 5) (p3 := 3)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_18 ⟨b, hlt⟩ hb hcop)

def seed_19 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 20 => (10, 64, 2, 15, 2, 7)
  | 21 => (16, 56, 8, 37, 2, 2)
  | 22 => (20, 52, 4, 3, 2, 2)
  | 23 => (22, 52, 2, 3, 2, 2)
  | 24 => (20, 55, 5, 4, 17, 2)
  | 25 => (20, 54, 2, 5, 2, 2)
  | 26 => (24, 54, 6, 5, 4, 2)
  | 27 => (22, 54, 2, 7, 4, 2)
  | 28 => (26, 52, 26, 3, 2, 2)
  | 29 => (28, 52, 4, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_19 : ∀ b : Fin 30, 19 < b.val → Nat.Coprime 19 b.val →
    let s := seed_19 b.val
    checkSeed 19 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a19 {b : ℕ} (hb : 19 < b) (hcop : Nat.Coprime 19 b) :
    ∃ n : ℤ, 4 * ((19 : ℤ) * b - 19 - b) ≤ n ∧ ¬ repInt (19 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 82) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_19 ⟨b, hlt⟩ hb hcop)

def seed_20 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 21 => (18, 56, 2, 3, 4, 2)
  | 23 => (22, 56, 2, 9, 4, 2)
  | 27 => (24, 56, 8, 3, 2, 2)
  | 29 => (28, 56, 28, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_20 : ∀ b : Fin 30, 20 < b.val → Nat.Coprime 20 b.val →
    let s := seed_20 b.val
    checkSeed 20 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a20 {b : ℕ} (hb : 20 < b) (hcop : Nat.Coprime 20 b) :
    ∃ n : ℤ, 4 * ((20 : ℤ) * b - 20 - b) ≤ n ∧ ¬ repInt (20 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 80) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_20 ⟨b, hlt⟩ hb hcop)

def seed_21 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 22 => (20, 60, 20, 3, 2, 2)
  | 23 => (22, 60, 2, 3, 2, 2)
  | 25 => (20, 60, 20, 3, 2, 2)
  | 26 => (22, 60, 2, 3, 2, 2)
  | 29 => (28, 60, 4, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_21 : ∀ b : Fin 30, 21 < b.val → Nat.Coprime 21 b.val →
    let s := seed_21 b.val
    checkSeed 21 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a21 {b : ℕ} (hb : 21 < b) (hcop : Nat.Coprime 21 b) :
    ∃ n : ℤ, 4 * ((21 : ℤ) * b - 21 - b) ≤ n ∧ ¬ repInt (21 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 96) (p1 := 5) (p3 := 3)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_21 ⟨b, hlt⟩ hb hcop)

def seed_22 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 23 => (22, 62, 2, 5, 2, 2)
  | 25 => (20, 64, 4, 3, 10, 2)
  | 27 => (22, 64, 2, 7, 4, 2)
  | 29 => (28, 60, 4, 19, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_22 : ∀ b : Fin 30, 22 < b.val → Nat.Coprime 22 b.val →
    let s := seed_22 b.val
    checkSeed 22 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a22 {b : ℕ} (hb : 22 < b) (hcop : Nat.Coprime 22 b) :
    ∃ n : ℤ, 4 * ((22 : ℤ) * b - 22 - b) ≤ n ∧ ¬ repInt (22 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 102) (p1 := 5) (p3 := 3)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_22 ⟨b, hlt⟩ hb hcop)

def seed_23 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 24 => (18, 68, 2, 3, 22, 2)
  | 25 => (20, 68, 4, 45, 2, 2)
  | 26 => (22, 68, 2, 3, 2, 2)
  | 27 => (24, 68, 4, 3, 2, 2)
  | 28 => (22, 68, 2, 5, 2, 2)
  | 29 => (22, 68, 2, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_23 : ∀ b : Fin 30, 23 < b.val → Nat.Coprime 23 b.val →
    let s := seed_23 b.val
    checkSeed 23 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a23 {b : ℕ} (hb : 23 < b) (hcop : Nat.Coprime 23 b) :
    ∃ n : ℤ, 4 * ((23 : ℤ) * b - 23 - b) ≤ n ∧ ¬ repInt (23 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 104) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_23 ⟨b, hlt⟩ hb hcop)

def seed_24 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 25 => (24, 66, 6, 7, 2, 2)
  | 29 => (28, 66, 2, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_24 : ∀ b : Fin 30, 24 < b.val → Nat.Coprime 24 b.val →
    let s := seed_24 b.val
    checkSeed 24 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a24 {b : ℕ} (hb : 24 < b) (hcop : Nat.Coprime 24 b) :
    ∃ n : ℤ, 4 * ((24 : ℤ) * b - 24 - b) ≤ n ∧ ¬ repInt (24 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 102) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_24 ⟨b, hlt⟩ hb hcop)

def seed_25 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 26 => (24, 70, 2, 5, 4, 2)
  | 27 => (22, 74, 2, 49, 4, 2)
  | 28 => (26, 70, 2, 9, 2, 2)
  | 29 => (28, 70, 14, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_25 : ∀ b : Fin 30, 25 < b.val → Nat.Coprime 25 b.val →
    let s := seed_25 b.val
    checkSeed 25 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a25 {b : ℕ} (hb : 25 < b) (hcop : Nat.Coprime 25 b) :
    ∃ n : ℤ, 4 * ((25 : ℤ) * b - 25 - b) ≤ n ∧ ¬ repInt (25 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 100) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_25 ⟨b, hlt⟩ hb hcop)

def seed_26 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 27 => (24, 74, 2, 3, 2, 2)
  | 29 => (28, 74, 2, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_26 : ∀ b : Fin 30, 26 < b.val → Nat.Coprime 26 b.val →
    let s := seed_26 b.val
    checkSeed 26 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a26 {b : ℕ} (hb : 26 < b) (hcop : Nat.Coprime 26 b) :
    ∃ n : ℤ, 4 * ((26 : ℤ) * b - 26 - b) ≤ n ∧ ¬ repInt (26 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 126) (p1 := 5) (p3 := 3)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_26 ⟨b, hlt⟩ hb hcop)

def seed_27 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 28 => (26, 78, 26, 3, 2, 2)
  | 29 => (28, 78, 2, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_27 : ∀ b : Fin 30, 27 < b.val → Nat.Coprime 27 b.val →
    let s := seed_27 b.val
    checkSeed 27 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a27 {b : ℕ} (hb : 27 < b) (hcop : Nat.Coprime 27 b) :
    ∃ n : ℤ, 4 * ((27 : ℤ) * b - 27 - b) ≤ n ∧ ¬ repInt (27 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 126) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_27 ⟨b, hlt⟩ hb hcop)

def seed_28 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | 29 => (28, 82, 2, 3, 2, 2)
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_28 : ∀ b : Fin 30, 28 < b.val → Nat.Coprime 28 b.val →
    let s := seed_28 b.val
    checkSeed 28 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a28 {b : ℕ} (hb : 28 < b) (hcop : Nat.Coprime 28 b) :
    ∃ n : ℤ, 4 * ((28 : ℤ) * b - 28 - b) ≤ n ∧ ¬ repInt (28 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 124) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_28 ⟨b, hlt⟩ hb hcop)

def seed_29 (b : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match b with
  | _ => (0, 0, 2, 2, 2, 2)

lemma check_small_29 : ∀ b : Fin 30, 29 < b.val → Nat.Coprime 29 b.val →
    let s := seed_29 b.val
    checkSeed 29 b.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 = true := by
  decide

lemma exists_missing_a29 {b : ℕ} (hb : 29 < b) (hcop : Nat.Coprime 29 b) :
    ∃ n : ℤ, 4 * ((29 : ℤ) * b - 29 - b) ≤ n ∧ ¬ repInt (29 : ℤ) (b : ℤ) n := by
  by_cases hbig : 30 ≤ b
  · exact exists_missing_of_primes (y0 := 122) (p1 := 3) (p3 := 5)
      (by norm_num) (by omega) hcop (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hbig
  · have hlt : b < 30 := by omega
    exact exists_missing_of_checkSeed (by norm_num) (by omega) hcop (check_small_29 ⟨b, hlt⟩ hb hcop)

lemma exists_missing_le {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b) :
    ∃ n : ℤ, 4 * ((a : ℤ) * b - a - b) ≤ n ∧ ¬ repInt (a : ℤ) (b : ℤ) n := by
  by_cases h30 : 30 ≤ a
  · exact exists_missing_large h30 (by omega) hcop
  · interval_cases a
    · exact exists_missing_a2 (by omega) hcop
    · exact exists_missing_a3 hab hcop
    · exact exists_missing_a4 hab hcop
    · exact exists_missing_a5 hab hcop
    · exact exists_missing_a6 hab hcop
    · exact exists_missing_a7 hab hcop
    · exact exists_missing_a8 hab hcop
    · exact exists_missing_a9 hab hcop
    · exact exists_missing_a10 hab hcop
    · exact exists_missing_a11 hab hcop
    · exact exists_missing_a12 hab hcop
    · exact exists_missing_a13 hab hcop
    · exact exists_missing_a14 hab hcop
    · exact exists_missing_a15 hab hcop
    · exact exists_missing_a16 hab hcop
    · exact exists_missing_a17 hab hcop
    · exact exists_missing_a18 hab hcop
    · exact exists_missing_a19 hab hcop
    · exact exists_missing_a20 hab hcop
    · exact exists_missing_a21 hab hcop
    · exact exists_missing_a22 hab hcop
    · exact exists_missing_a23 hab hcop
    · exact exists_missing_a24 hab hcop
    · exact exists_missing_a25 hab hcop
    · exact exists_missing_a26 hab hcop
    · exact exists_missing_a27 hab hcop
    · exact exists_missing_a28 hab hcop
    · exact exists_missing_a29 hab hcop

lemma repInt_symm (a b n : ℤ) : repInt a b n ↔ repInt b a n := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy, heq⟩
    exact ⟨y, x, hy, hx, hxy.symm, by linarith⟩
  · rintro ⟨x, y, hx, hy, hxy, heq⟩
    exact ⟨y, x, hy, hx, hxy.symm, by linarith⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro a b ha hb hcop
  have hne : a ≠ b := by
    intro heq; subst heq
    rw [Nat.coprime_self] at hcop
    omega
  have hex : ∃ n : ℤ, 4 * (a * b - a - b) ≤ n ∧ ¬ repInt a b n := by
    lift a to ℕ using (by omega)
    lift b to ℕ using (by omega)
    simp only [Int.natAbs_natCast] at hcop
    rcases lt_or_gt_of_ne (show a ≠ b by omega) with hlt | hgt
    · exact exists_missing_le (by omega) hlt hcop
    · rcases exists_missing_le (by omega) hgt hcop.symm with ⟨n, hn1, hn2⟩
      refine ⟨n, by linarith, fun h => hn2 ((repInt_symm (a : ℤ) (b : ℤ) n).mp h)⟩
  rcases hex with ⟨n, hn1, hn2⟩
  dsimp only
  split_ifs with h
  · have hle : n ≤ h.choose := h.choose_spec.2 hn2
    have hle' : (4 * (a * b - a - b) : ℤ) ≤ h.choose := le_trans hn1 hle
    exact_mod_cast hle'
  · exact le_top
