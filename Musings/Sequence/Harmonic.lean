import Musings.Sequence.Limit

def harmonic : Sequence := fun n => Inv.inv n

theorem inv_flip_gt : {a b : Rat} -> (a_pos : a > 0) -> (b_pos: b > 0) -> a⁻¹ > b⁻¹ -> b > a := by
  intros a b a_pos b_pos h
  -- a>0 and b>0 => a*b > 0
  have ab_pos : (a * b) > a * 0 := (Rat.mul_lt_mul_left a_pos).mpr b_pos
  have ab_pos : (a * b) > 0:= by
    simp [] at ab_pos
    exact ab_pos
  -- multiply the inequality by a*b (positive) to keep direction
  have mul_h := (Rat.mul_lt_mul_left ab_pos).mpr h
  -- simplify (a*b) * a⁻¹ = b and (a*b) * b⁻¹ = a
  have lhs : (a * b) * a⁻¹ = b := by
    simp [Rat.mul_comm a b, Rat.mul_assoc, Rat.mul_inv_cancel a (by grind)]
  have rhs : (a * b) * b⁻¹ = a := by
    simp [Rat.mul_assoc, Rat.mul_inv_cancel b (by grind)]
  rw [lhs, rhs] at mul_h
  exact mul_h

private theorem Int.le_mul_of_pos_left { n : Int } (m) (h₁ : 0 < n) (h₂ : 0 < m) : m ≤ n * m :=
  Int.le_trans (Int.le_of_eq (Int.one_mul _).symm) ((Int.mul_le_mul_right h₂).mpr h₁)

def harmonic_pos : (n : Nat) -> n > 0 -> harmonic n > 0 := by
  intros n n_pos
  simp_all [harmonic]
  induction n with
    | zero => grind
    | succ n' =>
        apply (Rat.mul_lt_mul_left (Rat.natCast_lt_natCast.mpr n_pos)).mp
        simp
        rw [Rat.mul_comm, Rat.inv_mul_cancel (n' + 1) ?q]
        grind
        apply Rat.ne_of_gt (a := (0 : Rat))
        have n_pos := Rat.natCast_lt_natCast.mpr n_pos
        grind

def harmonic_limit : Limit harmonic 0 := by
  intros ε ε_pos
  simp [Rat.sub_def']
  exists ε.den
  intro n n_less_ep_den
  have n_pos : n > 0 := by grind
  have harmonic_n_pos := harmonic_pos n n_pos
  have abs_harmonic_n_pos : ‖harmonic n‖ > 0 := by
    rw [abs_pos harmonic_n_pos]
    exact harmonic_n_pos
  apply inv_flip_gt abs_harmonic_n_pos ε_pos
  simp [GT.gt]
  simp [harmonic]
  rw [abs_inv, Rat.inv_inv]
  have ε_num_pos_r : 0 < (ε.num : Rat) := by
    simp [LT.lt, Rat.blt] at ε_pos
    match ε_pos with
      | Or.inl h =>
         have zltz := h.1
         contradiction
      | Or.inr h =>
        rewrite [Rat.intCast_pos]
        exact h
  have ε_num_pos_i : 0 < (ε.num : Int) := by
    simp [LT.lt, Rat.blt] at ε_pos
    match ε_pos with
      | Or.inl h =>
          have zltz := h.1
          contradiction
      | Or.inr h => exact h
  apply (Rat.mul_lt_mul_left ε_num_pos_r).mp
  simp [Rat.inv_def]
  rw [Rat.divInt_eq_div]
  have ε_num_nz : 0 ≠ (ε.num : Rat) := by grind
  rw [Rat.mul_comm]
  rw [Rat.div_mul_cancel ε_num_nz.symm]
  have n_pos : (n : Int) > 0 := by grind
  have n_rat_pos : (n : Nat) > 0 := by grind
  have n_le_enum_times_n : n ≤ ε.num * n := (Int.le_mul_of_pos_left n ε_num_pos_i n_pos)
  rw [<- Rat.intCast_natCast n]
  rw [abs_pos]
  rewrite [<- Rat.intCast_mul ε.num (n : Int)]
  all_goals
    apply Rat.intCast_lt_intCast.mpr
    grind

def sub_harmonic_limit : (m : Nat) -> (∀ n, n > m -> ‖f n‖ < ‖harmonic n‖) -> Limit f 0 := by
  intros cutoff condition ε ε_pos
  obtain ⟨ N, limit_prf ⟩ := harmonic_limit ε ε_pos
  exists max N cutoff
  intro n n_gt_max
  have n_gt_N : n > N := by grind
  have harmonic_sub := limit_prf n n_gt_N
  simp [Rat.sub_def']
  simp [Rat.sub_def'] at harmonic_sub
  grind
