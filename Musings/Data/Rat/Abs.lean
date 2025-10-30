def Rat.abs (a : Rat) := if a > 0 then a else -a

notation "‖" x "‖" => Rat.abs x

@[grind =]
theorem abs_scalar : a > 0 -> ‖a * b‖ = a * ‖b‖ := by
  intro a_pos
  simp [Rat.abs]
  by_cases h : 0 < a * b
  . simp_all
    have b_pos : 0 < b := by
      apply Rat.lt_of_mul_lt_mul_left (c := a) (hc := Rat.le_of_lt a_pos)
      simp
      exact h
    grind
  . simp_all
    have h' := Rat.not_lt.mp h
    have b_le_0 : b ≤ 0 := by
      apply Rat.le_of_mul_le_mul_left (c := a) (hc := a_pos)
      simp
      exact h'
    grind

theorem abs_pos : a > 0 -> ‖a‖ = a := by
  simp [Rat.abs]
  grind

theorem abs_non_neg : a ≥ 0 -> ‖a‖ = a := by
  simp [Rat.abs]
  grind

theorem Rat.neg_flip_lt : { a : Rat } -> a < 0 -> -a > 0 := by grind

theorem Rat.neg_flip_lt' : { a : Rat } -> -a < 0 -> a > 0 := by grind

theorem Rat.neg_neg : { a : Rat } -> -(-a) = a := by grind

@[grind ->, grind <-]
theorem Rat.split_pos_mul : { a b : Rat } -> a * b > 0 -> (a > 0 ∧ b > 0) ∨ (a < 0 ∧ b < 0) := by
  intro a b ab_pos
  by_cases a_pos : a > 0
  . constructor
    constructor
    . exact a_pos
    . simp_all
      apply (Rat.mul_lt_mul_left a_pos).mp
      grind
  . by_cases a_zero : a = 0
    . rw [a_zero] at ab_pos
      simp_all
    . have a_neg : a < 0 := by grind
      right
      apply And.intro a_neg
      false_or_by_contra
      rename_i b_non_neg
      have b_gt := Rat.not_lt.mp b_non_neg
      by_cases b_z : b = 0
      . simp_all
      . have b_pos : b > 0 := by grind
        have ab_neg := (Rat.mul_lt_mul_left b_pos).mpr a_neg
        simp_all
        rw [Rat.mul_comm] at ab_neg
        grind

@[grind ->]
theorem Rat.double_neg : { a b : Rat } -> a < 0 -> a * b > 0 -> b < 0 := by grind

@[grind ->]
theorem Rat.mul_pos_of_neg_of_neg : { a b : Rat } -> a < 0 -> b < 0 -> a * b > 0 := by
  intro a b a_neg b_neg
  simp_all
  have ha := Rat.neg_flip_lt a_neg
  have hb := Rat.neg_flip_lt b_neg
  have pos := (Rat.mul_lt_mul_left ha).mpr hb
  have eq : a * b = (-a) * (-b) := by
    simp_all
    grind
  simp_all

@[grind =]
theorem abs_neg_scalar : a < 0 -> ‖a * b‖ = (-a) * ‖b‖ := by
  intro a_pos
  simp [Rat.abs]
  by_cases h : 0 < a * b
  . simp_all
    have b_neg : b < 0 := Rat.double_neg a_pos h
    grind
  . simp_all
    have ab_le_0 := Rat.not_lt.mp h
    by_cases b_z : b = 0
    . simp_all
      grind
    . have z_le_b : 0 ≤ b := by
        false_or_by_contra
        rename_i b_not_non_pos
        have b_neg := Rat.not_le.mp b_not_non_pos
        grind
      have z_lt_b : 0 < b := by grind
      grind


theorem z_eq_z : (0 : Rat) = -0 := by grind

-- lemma: |u+v| ≤ |u| + |v|

 theorem abs_add_le : ∀ (u v : Rat), ‖u + v‖ ≤ ‖u‖ + ‖v‖ := by
  intro u v
  simp [Rat.abs]
  by_cases h : 0 < u + v
  . simp [h]
    by_cases hu : 0 < u
    . simp [hu]
      by_cases hv : 0 < v
      . simp [hv]; grind
      . simp [hv]; grind
    . by_cases hu0 : u = 0
      . rw [hu0]; simp; grind
      . have uneg : u < 0 := by grind
        by_cases hv : 0 < v
        . simp_all []; grind
        . by_cases hv0 : v = 0
          . rw [hv0]; simp; grind
          . have vneg : v < 0 := by grind
            simp []; grind
  . simp [h]
    by_cases hu : 0 < u
    . simp [hu]
      by_cases hv : 0 < v
      . simp [hv]; grind
      . simp [hv]; grind
    . by_cases hu0 : u = 0
      . rw [hu0]
        simp []
        rw [Rat.add_comm 0 v, Rat.add_zero]
        rw [Rat.add_comm]
        rw [<- z_eq_z, Rat.add_zero]
        by_cases hv : 0 < v
        . simp [hv]; grind
        . simp [hv]; grind
      . have uneg : u < 0 := by grind
        by_cases hv : 0 < v
        . simp [hv, hu];
          grind
        . by_cases hv0 : v = 0
          . rw [hv0, Rat.add_zero, <- z_eq_z]; simp_all; grind
          . have vneg : v < 0 := by grind
            simp_all; grind


theorem abs_inv : ‖a⁻¹‖ = ‖a‖ ⁻¹ := by
  simp [Rat.abs]
  by_cases a_pos : a > 0
  . -- a > 0 => a⁻¹ > 0, so both abs simplify to themselves
    have one_pos : (1 : Rat) > 0 := by grind
    have a_ne_zero : a ≠ 0 := by
      intro h
      rw [h] at a_pos
      simp at a_pos
    have prod_eq : a * a⁻¹ = 1 := by grind
    -- turn 1 > 0 into a * a⁻¹ > 0 and conclude a⁻¹ > 0
    rw [← prod_eq] at one_pos
    have ainv_pos : a⁻¹ > 0 := by grind
    simp_all
  . -- not (a > 0)
    by_cases a_zero : a = 0
    . -- a = 0 then a⁻¹ = 0 (by definition in this development) and equality holds
      simp [a_zero]
      grind
    . -- a ≠ 0 and ¬(a > 0) so a < 0; then a⁻¹ < 0 and abs simplifies
      have a_neg : a < 0 := by grind
      have one_pos : (1 : Rat) > 0 := by grind
      have a_ne_zero : a ≠ 0 := by grind
      have prod_eq : a * a⁻¹ = 1 := by grind
      rw [← prod_eq] at one_pos
      have ainv_neg : a⁻¹ < 0 := Rat.double_neg a_neg one_pos
      have not_ainv_pos : ¬ (a⁻¹ > 0) := by grind
      grind

theorem abs_nat : ‖(n : Nat)‖ = n := by
  by_cases h : n < 0
  . rw [abs_pos]; grind
  . by_cases h₂ : n = 0
    . simp_all [Rat.abs]
      grind
    . have q := Nat.zero_le n
      rw [abs_non_neg]
      apply Rat.natCast_le_natCast.mpr
      exact q

theorem linear_sub_pow : (n : Nat) -> ‖n‖ < ‖(2 ^ n : Nat)‖ := by
  intro n
  have z_lt_1 : (0 : Rat) < 1 := by grind
  induction n with
    | zero =>
      simp_all [Rat.abs]
      grind
    | succ n' =>
      rename_i hypothesis
      rewrite [abs_nat, abs_nat]
      rewrite [abs_nat, abs_nat] at hypothesis
      apply Rat.natCast_lt_natCast.mpr
      have hypothesis := Rat.natCast_lt_natCast.mp hypothesis
      grind
