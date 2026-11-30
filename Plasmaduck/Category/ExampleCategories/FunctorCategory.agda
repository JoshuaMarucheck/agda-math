open import Level using (Level; _⊔_)
open import Relation.Binary using (Setoid; Rel)
open import Function using (Congruent)
open import Data.Bool using (Bool)

open import Plasmaduck.Category.Category using (Category; Functor)
open import Plasmaduck.Category.ExampleCategories.SimpleCategories using (discrete-category)
open import Plasmaduck.Category.Functor.SimpleFunctors using (constant-functor)
open import Plasmaduck.Category.Functor.NaturalTransformation using (NaturalTransformation; NaturalTransformationSetoid) renaming (id to id-NaturalTransformation; compose-func to NaturalTransformation-compose-func; ∘-assoc to ∘-NaturalTransformation-assoc; ∘-left-id to ∘-NaturalTransformation-left-id; ∘-right-id to ∘-NaturalTransformation-right-id)



module Plasmaduck.Category.ExampleCategories.FunctorCategory where

variable
    a b c α β γ ℓ₁ ℓ₂ ℓ₃ : Level

open Functor using (mapₒ; mapₘ)

-- Functors from 𝔸 to 𝔹
FunctorCategory : (𝔸 : Category a b c) (𝔹 : Category α β γ) → Category (a ⊔ b ⊔ c ⊔ α ⊔ β ⊔ γ) (a ⊔ b ⊔ β ⊔ γ) (a ⊔ γ)
FunctorCategory 𝔸 𝔹 = record {
    rawCategory = record {
        Object = Functor 𝔸 𝔹;
        Morphism' = NaturalTransformationSetoid;
        id = id-NaturalTransformation;
        compose = NaturalTransformation-compose-func
        };
    isCategory = record {
        assoc = λ {w} {x} {y} {z} h g f X → Category.~-sym 𝔹 (∘-NaturalTransformation-assoc h g f X);
        id-is-left-id = λ {x} {y} {f} X → ∘-NaturalTransformation-left-id f X;
        id-is-right-id = λ {x} {y} {f} X → ∘-NaturalTransformation-right-id f X
        }
    }

_^_ : Category a b c → Category α β γ → Category _ _ _
_^_ = Function.flip FunctorCategory
infixr 45 _^_

-- Diagonal functor
Δ : (𝔸 : Category a b c) (𝔹 : Category α β γ) → Functor 𝔹 (𝔹 ^ 𝔸)
Δ 𝔸 𝔹 = record {
    rawFunctor = record {
        mapₒ = λ X → constant-functor 𝔸 𝔹 X;
        mapₘ-func = record {
            func = λ f → record {
                rawNaturalTransformation = record { η = λ X → f };
                isNaturalTransformation = record { commutes = λ _ → Category.~-trans 𝔹 (Category.id-is-right-id 𝔹) (Category.~-sym 𝔹 (Category.id-is-left-id 𝔹)) }
                };
            respects = λ z X → z
            }
        };
    isFunctor = record {
        consistent-on-id = λ _ → Category.~-refl 𝔹;
        consistent-on-∘ = λ g f X → Category.~-refl 𝔹
        }
    }

-------------------------------
--- Some Example Categories ---
-------------------------------

product-category : (ℂ : Category a b c) → Category (a ⊔ b ⊔ c) (b ⊔ c) c
product-category ℂ = FunctorCategory (discrete-category Bool) ℂ

