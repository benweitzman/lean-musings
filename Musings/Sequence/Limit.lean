import Musings.Data.Rat.Abs

def Sequence := Nat -> Rat

def Limit (s : Sequence) (x: Rat) := ∀ ε > (0 : Rat), ∃ (N : Nat), ∀ n > N, ‖s n - x‖ < ε

def limit_const : (n: Rat) -> Limit (Function.const Nat n) n := by
  intros val ε ε_pos
  exists 0
  intro n n_pos
  simp [Rat.abs]
  simp [Rat.sub_def']
  grind

def limit_scalar : Limit f x  -> Limit ((c * .) ∘ f) (c * x) := by
  intros lim ε ε_pos
  by_cases h : c > 0
  . have ε_div_c_pos : ε / c > 0 := by
      simp
      rw [<- Rat.mul_zero ε]
      rw [Rat.mul_comm]
      rw [Rat.div_def]
      have c_inv_pos : c⁻¹ > 0 := by
        apply Rat.lt_of_mul_lt_mul_left (c := c) (hc := Rat.le_of_lt h)
        simp
        rw [Rat.mul_comm, Rat.inv_mul_cancel]
        grind
        grind
      rw [Rat.mul_comm]
      apply (Rat.mul_lt_mul_of_pos_left (hc := ε_pos))
      exact c_inv_pos
    obtain ⟨ N, limit_prf ⟩ := lim (ε / c) ε_div_c_pos
    exists N
    intro n n_pos
    have sub := limit_prf n n_pos
    simp []
    rw [Rat.sub_eq_add_neg]
    rw [Rat.mul_comm c x]
    rw [<- Rat.neg_mul]
    rw [Rat.mul_comm (-x) c]
    rw [<- Rat.mul_add]
    rw [<- Rat.sub_eq_add_neg]
    have sub := Rat.mul_lt_mul_of_pos_left sub h
    rw [Rat.mul_comm c (ε / c), Rat.div_mul_cancel (hb := by grind)] at sub
    rw [abs_scalar h]
    grind
  . have c_lte_0 := Rat.not_lt.mp h
    by_cases c_eq_0 : c = 0
    . exists 0
      intro n n_pos
      rw [c_eq_0]
      simp []
      rw [Rat.sub_def']
      simp_all [Rat.abs]
      grind
    . have ε_div_c_pos : ε / (-c) > 0 := by
        simp
        rw [<- Rat.mul_zero ε]
        rw [Rat.mul_comm]
        rw [Rat.div_def]
        have c_inv_pos : (-c)⁻¹ > 0 := by
          apply Rat.lt_of_mul_lt_mul_left (c := (-c)) (hc := by grind)
          simp
          rw [Rat.mul_comm, Rat.inv_mul_cancel (h := by grind)]
          grind
        rw [Rat.mul_comm]
        apply (Rat.mul_lt_mul_of_pos_left (hc := ε_pos))
        exact c_inv_pos
      obtain ⟨ N, limit_prf ⟩ := lim (ε / -c) ε_div_c_pos
      exists N
      intro n n_pos
      have sub := limit_prf n n_pos
      simp []
      rw [Rat.sub_eq_add_neg]
      rw [Rat.mul_comm c x]
      rw [<- Rat.neg_mul]
      rw [Rat.mul_comm (-x) c]
      rw [<- Rat.mul_add]
      rw [<- Rat.sub_eq_add_neg]
      have sub := Rat.mul_lt_mul_of_pos_left (c := -c) (hc := by grind) sub
      rw [Rat.mul_comm (-c) (ε / -c), Rat.div_mul_cancel (hb := by grind)] at sub
      have c_neg : c < 0 := by grind
      rw [<- Rat.neg_neg (a := c)]
      grind

def limit_sum : Limit f x -> Limit g y -> Limit (fun n => f n + g n) (x + y) := by
  intros f_limit g_limit
  intros ε ε_pos
  have ε_2_pos : ε/2 > 0 := by
    apply (Rat.mul_lt_mul_right (c := 2) (by grind)).mp
    simp
    rw [Rat.div_mul_cancel (by grind)]
    grind
  obtain ⟨ f_limit_n, f_limit_prf ⟩ := f_limit (ε/2) ε_2_pos
  obtain ⟨ g_limit_n, g_limit_prf ⟩ := g_limit (ε/2) ε_2_pos
  exists (max f_limit_n g_limit_n)
  intro n n_gt_max
  simp
  have max_lt_n : max f_limit_n g_limit_n < n := n_gt_max
  have f_le_max := Nat.le_max_left f_limit_n g_limit_n
  have g_le_max := Nat.le_max_right f_limit_n g_limit_n
  have f_lt_n := Nat.lt_of_le_of_lt f_le_max max_lt_n
  have g_lt_n := Nat.lt_of_le_of_lt g_le_max max_lt_n

  -- bounds from the limit hypotheses
  have f_bound := f_limit_prf n f_lt_n
  have g_bound := g_limit_prf n g_lt_n

  have sum_le := abs_add_le (f n - x) (g n - y)

  have sum_lt : ‖(f n - x) + (g n - y)‖ < (ε / 2) + (ε / 2) := by grind
  have add_eq : (ε / 2) + (ε / 2) = ε := by grind
  rw [add_eq] at sum_lt
  grind


example : Limit (Function.const Nat 14) 14 := by
  -- rewrite the numeric goal so it matches a sum of two constants we can build with `limit_sum`
  have sum_eq : (7 : Rat) + 7 = 14 := by grind
  rw [← sum_eq]
  -- now the goal is Limit (Function.const Nat (7 + 7)) (7 + 7),
  -- build it by applying limit_sum to two constant-7 limits
  apply limit_sum
  · apply limit_const 7
  · apply limit_const 7
-- ...existing code...
