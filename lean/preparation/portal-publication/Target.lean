import Mathlib.Data.List.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Set.Basic

/-- A nonempty path is recorded by its interior vertices and edge weights.
The endpoints are supplied separately. -/
structure ExchangePiece (V : Type) where
  interior : List V
  weights : List ℤ

def exchangeVertices {V : Type} (a b : V) (p : ExchangePiece V) : List V :=
  a :: (p.interior ++ [b])

def exchangeEdgeChain {V : Type} (G : V → V → ℤ → Prop) (vs : List V)
    (weights : List ℤ) : Prop :=
  weights.length + 1 = vs.length ∧
    ∀ e ∈ (vs.zip (vs.drop 1)).zip weights, G e.1.1 e.1.2 e.2

def exchangePath {V : Type} (G : V → V → ℤ → Prop) (a b : V)
    (p : ExchangePiece V) : Prop :=
  (exchangeVertices a b p).Nodup ∧
    exchangeEdgeChain G (exchangeVertices a b p) p.weights

def exchangeCycle {V : Type} (G : V → V → ℤ → Prop) (vs : List V)
    (weights : List ℤ) : Prop :=
  3 ≤ weights.length ∧ vs.head? = vs.getLast? ∧
    vs.dropLast.Nodup ∧ exchangeEdgeChain G vs weights

def exchangeMeetOnly {V : Type} (p q : List V) (a : V) : Prop :=
  ∀ x, x ∈ p → x ∈ q → x = a

def wishpool_target_prop : Prop :=
  ∀ (V : Type) (G : V → V → ℤ → Prop),
    (∀ a b w, G a b w → G b a w) →
    ∀ (s x y : V) (A B R S Q : ExchangePiece V) (c : ℤ),
      exchangePath G s x A → exchangePath G s y B →
      exchangePath G x s R → exchangePath G y s S → exchangePath G x y Q →
      A.weights.sum + R.weights.sum = c → B.weights.sum + S.weights.sum = c →
      exchangeMeetOnly (exchangeVertices s x A) (exchangeVertices y s S) s →
      exchangeMeetOnly (exchangeVertices s y B) (exchangeVertices x s R) s →
      exchangeMeetOnly (exchangeVertices s x A) (exchangeVertices x y Q) x →
      exchangeMeetOnly (exchangeVertices s y B) (exchangeVertices x y Q) y →
      exchangeMeetOnly (exchangeVertices x s R) (exchangeVertices x y Q) x →
      exchangeMeetOnly (exchangeVertices y s S) (exchangeVertices x y Q) y →
      (∀ w ∈ Q.weights, w = 1) →
      let v₁ := s :: (B.interior ++ [y] ++ Q.interior.reverse ++ [x] ++ R.interior ++ [s])
      let v₂ := s :: (A.interior ++ [x] ++ Q.interior ++ [y] ++ S.interior ++ [s])
      let w₁ := B.weights ++ Q.weights.reverse ++ R.weights
      let w₂ := A.weights ++ Q.weights ++ S.weights
      exchangeCycle G v₁ w₁ ∧ exchangeCycle G v₂ w₂ ∧
        w₁.sum + w₂.sum = 2 * c + 2 * (Q.weights.length : ℤ) ∧
        (c < w₁.sum ∨ c < w₂.sum)
