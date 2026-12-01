open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; Reveal_·_is_; refl)
open import Relation.Binary using (Rel; IsEquivalence; _Respects₂_; _Respectsˡ_; _Respectsʳ_)



module Plasmaduck.Relation.Equivalence where

open import Plasmaduck.Util.TypeChange public using (cong₂-dependent)
open import Plasmaduck.Data.PropositionalEquality public using (≡-isEquivalence)

private variable
    ℓ α β a b : Level
    A : Set ℓ
    B : Set α
    C : Set β


record Equivalence (A : Set α) (ℓ : Level) : Set (α ⊔ lsuc ℓ) where
    field
        _~_ : Rel A ℓ
        isEquivalence : IsEquivalence _~_

all-respectsˡ-≡ : (_#_ : Rel A α) → _#_ Respectsˡ _≡_
all-respectsˡ-≡ _#_ {x} {y} {z} y≡z y#x with y≡z
all-respectsˡ-≡ _#_ {x} {y} {z} y≡z y#x | refl = y#x

all-respectsʳ-≡ : (_#_ : Rel A α) → _#_ Respectsʳ _≡_
all-respectsʳ-≡ _#_ {x} {y} {z} y≡z x#y with y≡z
all-respectsʳ-≡ _#_ {x} {y} {z} y≡z x#y | refl = x#y

all-respects-≡ : (_#_ : Rel A α) → _#_ Respects₂ _≡_
all-respects-≡ _#_ = record {
    fst = all-respectsʳ-≡ _#_;
    snd = all-respectsˡ-≡ _#_
    }

-- Normally, Agda will know that two irrelevant arguments are propositionally equal.
-- However, if their type is dependent on a previous argument, then Agda may struggle.
irrelevant-cong : {c : Level} (s : A → Set c) (f : (x : A) → .(s x) → B) → ∀ {w x} .{y z} → w ≡ x → f w y ≡ f x z
irrelevant-cong s f refl = refl

irrelevant-cong₂ : {c d : Level} (s₁ : A → Set c) (s₂ : A → Set d) (f : (x : A) → .(s₁ x) → .(s₂ x) → B) → ∀ {u v} .{w x y z} → u ≡ v → f u w y ≡ f v x z
irrelevant-cong₂ s₁ s₂ f refl = refl
