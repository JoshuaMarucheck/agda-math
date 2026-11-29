open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Function using (_∘_)
open import Relation.Nullary using (¬_)
open import Relation.Binary using (Setoid; Rel)

open import Plasmaduck.Relation.Defs using (CongruentRel; CongruentProperty; CongruentProperty')



module Plasmaduck.SetoidExperiment.Pointed {c ℓ : Level} (setoid : Setoid c ℓ) (e : setoid .Setoid.Carrier) where

open Setoid setoid using (Carrier; _≈_; refl; sym; trans)


_≉_ : Rel Carrier ℓ
x ≉ y = ¬ (x ≈ y)

IsZero : Carrier → Set ℓ
IsZero = _≈ e

NonZero : Carrier → Set ℓ
NonZero = ¬_ ∘ IsZero

NonZero-cong : CongruentProperty setoid NonZero
NonZero-cong x≈y x-nonZero = λ y≈0 → x-nonZero (trans x≈y y≈0)
