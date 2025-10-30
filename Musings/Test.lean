
inductive MyNat : Type where
  | zero : MyNat
  | succ : MyNat -> MyNat

def zero := MyNat.zero

def one := MyNat.succ zero

def two := MyNat.succ one

def n_equals_n : (n : MyNat) -> n = n := fun n => by
  rfl

def nat_add : (n : MyNat) -> (m : MyNat) -> MyNat
  | .zero, m => m
  | .succ n', m => .succ (nat_add n' m)

def one_plus_one_equals_two : nat_add one one = two := by
  rfl

theorem plus_zero :  (n : MyNat) -> nat_add n zero = n
  | .zero => by
    rfl
  | .succ n' => by
    simp [nat_add]
    simp [plus_zero]

-- a = b, a + 4 => b + 4

def zero_plus : nat_add zero n = n := by
  rfl
