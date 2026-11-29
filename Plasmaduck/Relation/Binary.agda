open import Level using (Level)
open import Relation.Binary using (REL; Rel; _⇒_)



module Plasmaduck.Relation.Binary where

private
    variable
        α β γ ℓ ℓ₁ ℓ₂ ℓ₃ : Level
        A : Set α
        B : Set β
        C : Set γ

_⇒'_ : REL A B ℓ₁ → REL A B ℓ₂ → Set _
P ⇒' Q = ∀ x y → P x y → Q x y
