import Musings.Sequence.InversePowersOfTwo

def hello := "world"

def Idempotent (f : A -> A) : Prop := ∀ (a : A), f (f a) = f a

theorem Idempotent_multi : Idempotent f -> f (f (f a)) = f a := by
  intros idempotent
  rewrite [idempotent a]
  exact idempotent a

namespace CollapseSpaces

def collapseSpaces : (str : List Char) -> List Char
  | [] => []
  | [x] => [x]
  | (' ' :: ' ' :: xs) => collapseSpaces (' ' :: xs)
  | (x   :: y   :: xs) => x :: collapseSpaces (y :: xs)

inductive MyMaybe : (a : Type) -> Type where
  | nothing : MyMaybe a
  | just : (val : a) -> MyMaybe a

inductive NoConsecutiveSpaces : (xs : List Char) -> Prop where
  | empty : NoConsecutiveSpaces []
  | single :  NoConsecutiveSpaces [x]
  | consNonSpace : (x ≠ ' ') -> NoConsecutiveSpaces xs -> NoConsecutiveSpaces (x :: xs)
  | consSpace : (y ≠ ' ') -> NoConsecutiveSpaces (y :: xs) -> NoConsecutiveSpaces (' ' :: y :: xs)

theorem collapseSpacesNonSpace :
     (x : Char )
  -> (xs : List Char)
  -> (x ≠ ' ')
  -> collapseSpaces (x :: xs) = x :: collapseSpaces xs
   | x, [], prf => by simp [collapseSpaces]
   | x, (y :: ys), prf => by simp [collapseSpaces, prf]

theorem collapseSpaces_noConsecutive : (xs : List Char) -> NoConsecutiveSpaces (collapseSpaces xs)
  | [] => .empty
  | [x] => by
    simp [collapseSpaces]
    exact .single
  | x :: y :: xs => by
    by_cases hx : x = ' '
    . by_cases hy : y = ' '
      . simp [hx, hy]
        exact collapseSpaces_noConsecutive (' ' :: xs)
      . simp [collapseSpaces, hx, hy]
        have popY := collapseSpacesNonSpace y xs hy
        rw [popY]
        apply NoConsecutiveSpaces.consSpace hy
        rw [<- popY]
        apply collapseSpaces_noConsecutive
    . simp [collapseSpaces, hx]
      apply NoConsecutiveSpaces.consNonSpace hx
      apply collapseSpaces_noConsecutive


theorem collapseSpaces_identity : (xs : List Char) -> NoConsecutiveSpaces xs -> collapseSpaces xs = xs
  | [], .empty => rfl
  | [x], .single => by simp [collapseSpaces]
  | [x], .consNonSpace _ _ => by simp [collapseSpaces]
  | (' ' :: y :: xs), .consSpace prf sub => by
    simp [collapseSpaces, prf]
    exact collapseSpaces_identity (y :: xs) sub
  | (x :: xs), .consNonSpace prf sub => by
    rewrite [collapseSpacesNonSpace x xs prf]
    rewrite [collapseSpaces_identity xs sub]
    rfl

theorem collapseSpacesIdempotent : Idempotent collapseSpaces := fun xs =>
  collapseSpaces_identity (collapseSpaces xs) (collapseSpaces_noConsecutive xs)

end CollapseSpaces

def x : String := "abc"

theorem data_asString (cs : List Char) : (cs.asString).data = cs := by
  simp

theorem asString_data (s : String) : s.data.asString = s := by
  cases s
  simp

structure Iso (α β : Type) where
  to : α → β
  fro : β → α
  left_inv : ∀ a, fro (to a) = a
  right_inv : ∀ b, to (fro b) = b

infix:65 "≃" => Iso

def Iso.symm (iso : a ≃ b) : b ≃ a where
  to := iso.fro
  fro := iso.to
  left_inv := iso.right_inv
  right_inv := iso.left_inv

def stringListCharIso : String ≃ (List Char) where
  to := String.data
  fro := List.asString
  left_inv := asString_data
  right_inv := data_asString

theorem iso_preserves_idempotent {α β : Type} (e : α ≃ β) (f : β → β)
    (hf : Idempotent f) : Idempotent (e.fro ∘ f ∘ e.to) := by
  intro b
  simp [Function.comp]
  rw [e.right_inv, hf]


theorem str_collapseSpaces_idempotent : Idempotent (List.asString ∘ CollapseSpaces.collapseSpaces ∘ String.data) :=
  iso_preserves_idempotent stringListCharIso CollapseSpaces.collapseSpaces CollapseSpaces.collapseSpacesIdempotent

public def String.collapseSpaces : String -> String := List.asString ∘ CollapseSpaces.collapseSpaces ∘ String.data

def String.collapseSpaces_idempotent : Idempotent String.collapseSpaces := str_collapseSpaces_idempotent

example : "abc def".collapseSpaces = "abc def" := rfl

example : "abc  def".collapseSpaces = "abc def" := rfl

example : "abc        def".collapseSpaces = "abc def" := rfl

-- export String.collapseSpaces_idempotent
