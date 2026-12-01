open import Level using (Level) renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; Reveal_·_is_)
open import Relation.Binary using (Rel)
open import Data.Nat using (ℕ; _*_)
open import Data.Fin using (zero)
open import Data.Product using (Σ)


module Plasmaduck.Number.Divisibility where

private variable
    α β γ : Level

-- Note this is \|
_∣_ : Rel ℕ lzero
m ∣ n = Σ ℕ λ o → m * o ≡ n
