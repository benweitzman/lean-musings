import Musings.Sequence.Limit
import Musings.Sequence.Harmonic

def sum : (startN : Nat) -> (remainingN : Nat) -> (seq : Sequence) -> Rat
  | _, .zero, _ => 0
  | startN, .succ r, seq => seq startN + sum (.succ startN) r seq

example : sum 1 5 harmonic = 1 + 1/2 + 1/3 + 1/4 + 1/5 := by
  simp [sum, harmonic]
  grind

example : sum 3 3 harmonic = 1/3 + 1/4 + 1/5 := by
  simp [sum, harmonic]
  grind

private theorem Rat.add_left_cancel' : (a b c : Rat) -> a = b -> c + a = c + b := by
  intros a b c eq
  grind

theorem sum_reduce_right : (a: Nat) -> (n : Nat) -> (s : Sequence) -> sum a (n + 1) s = sum a n s + s (a + n) := fun a n s => match n with
  | .zero => by
      simp [sum]
      grind

  | .succ m => by
      simp [sum]
      rw [Rat.add_assoc]
      apply (Rat.add_left_cancel' _ _ _)
      have ind := sum_reduce_right (a + 1) m s
      rw [Nat.add_comm m 1]
      rw [<- Nat.add_assoc a 1 m]
      rw [<- ind]
      simp [sum]
