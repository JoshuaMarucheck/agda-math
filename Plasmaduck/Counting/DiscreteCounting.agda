open import Level using (Level; _⊔_)
open import Relation.Binary.PropositionalEquality using (Reveal_·_is_)
open import Function using (Bijection; Injection)
open import Relation.Binary using (Decidable)
open import Relation.Nullary.Decidable using (no)
open import Data.Product using (Σ)
open import Data.Nat using (ℕ)

open import Plasmaduck.SetoidExperiment.SetoidMachinery using (discrete-setoid; property-subset-setoid)
open import Plasmaduck.Function.Surjectionish using (Surjectionish)
open import Plasmaduck.Counting.Counting using (fin-setoid) renaming (HasSize to SetoidHasSize)


-- Copying some definitions over from Plasmaduck/Counting/Counting.agda, but assuming all setoids are discrete setoids.
module Plasmaduck.Counting.DiscreteCounting where


private variable
    a b c d ℓ ℓ₁ ℓ₂ : Level

HasSize : (A : Set a) (n : ℕ) → Set a
HasSize A n = Bijection (fin-setoid n) (discrete-setoid A)

AtLeastSize : (A : Set a) (n : ℕ) → Set a
AtLeastSize A n = Injection (fin-setoid n) (discrete-setoid A)

-- Defined like this since if the target set is empty, no surjection exists since no functions exist. oops.
-- Of course, such a definition means the target set is decidable.
AtMostSize : (A : Set a) (n : ℕ) → Set a
AtMostSize A n = Surjectionish (fin-setoid n) (discrete-setoid A)

IsWeaklyFinite : (A : Set a) → Set a
IsWeaklyFinite A = Σ ℕ λ n → AtMostSize A n

IsFinite : (A : Set a) → Set a
IsFinite A = Σ ℕ λ n → HasSize A n


SubsetHasSize : {A : Set a} → (A → Set ℓ₂) → ℕ → Set (a ⊔ ℓ₂)
SubsetHasSize {A = A} P n = SetoidHasSize (property-subset-setoid (discrete-setoid A) P) n
