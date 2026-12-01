open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)


module Plasmaduck.Data.Nullary where

private variable
    α : Level
    A : Set α


dec-agree : (x y : Dec A) → Dec.does x ≡ Dec.does y
dec-agree (no _) (no _) = refl
dec-agree (no ¬a) (yes a) = ⊥-elim (¬a a)
dec-agree (yes a) (no ¬a) = ⊥-elim (¬a a)
dec-agree (yes _) (yes _) = refl
