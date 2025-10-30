import Musings.Sequence.Harmonic
import Musings.Sequence.Sum

def one_over_two_n : Sequence := fun n => 1 / (2 ^ n)

def limit_one_over_two_n : Limit one_over_two_n 0 := by
  apply sub_harmonic_limit 1
  intro n n_gt_1
  simp_all [one_over_two_n, harmonic]
  rw [Rat.div_def]
  simp
  rw [abs_inv]
  rw [abs_inv]
  have n_pos : ‖n‖⁻¹ > 0 := by
    have one_gt_zero : 1 > 0 := by grind
    have n_pos : n > 0 := by grind
    have n_rat_pos : n > (0: Rat) := Rat.natCast_lt_natCast.mpr n_pos
    rw [abs_pos (a := n) n_rat_pos]
    apply Rat.mul_lt_mul_left n_rat_pos |>.mp
    simp
    rw [Rat.mul_comm, Rat.inv_mul_cancel]
    . grind
    . grind
  have two_n_pos : ‖2^n‖⁻¹ > 0 := by
    match n with
      | .zero => contradiction
      | .succ n' =>
          apply Rat.inv_pos.mpr
          rw [abs_pos]
          all_goals
          . apply Rat.pow_pos
            grind
  apply inv_flip_gt two_n_pos n_pos
  rw [Rat.inv_inv]
  rw [Rat.inv_inv]
  have hmm := linear_sub_pow n
  grind


def partial_sum : ∀ n, sum 1 n one_over_two_n = 1 - 1 / (2 ^ n)
  | .zero => by
    simp [sum]
    grind
  | .succ n => by
    have ind := partial_sum n
    rw [sum_reduce_right]
    rw [ind]
    simp [one_over_two_n]
    grind

def one_over_two_n_sums : Sequence := fun n => sum 1 n one_over_two_n

def one_over_two_n_sums_limit : Limit one_over_two_n_sums 1 := by
  have h : one_over_two_n_sums = fun n => 1 + -(1 / (2 ^ n)) := by
    funext n
    simp [one_over_two_n_sums]
    rw [partial_sum]
    rw [Rat.sub_eq_add_neg]
  rw [h]
  rewrite [<- Rat.add_zero 1]
  apply limit_sum
  . rw [Rat.add_zero]
    exact limit_const 1
  . rw [Rat.add_zero]
    rw [<- Rat.mul_zero (-1)]
    have h' : (fun (n : Nat) => (-((1: Rat) / (2 ^ n)))) = fun n => (-1 * (1 / (2 ^ n))) := by
      funext n
      grind
    rw [h']
    apply limit_scalar
    exact limit_one_over_two_n
