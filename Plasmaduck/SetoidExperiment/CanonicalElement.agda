open import Level using (Level)
open import Relation.Binary using (Setoid)
open import Function using (Congruent)

open import Plasmaduck.SetoidExperiment.SetoidMachinery using (SetoidFunction; IdempotentFunc)



{-
    Defining a setoid via a canonical element function.
    Two elements are equal if they map to the same thing under the function.
-}
module Plasmaduck.SetoidExperiment.CanonicalElement
    {a ℓ : Level}
    (A-setoid : Setoid a ℓ)
    (canonical-element : SetoidFunction A-setoid A-setoid)
    (idempotent : IdempotentFunc canonical-element)
    where

open Setoid using (Carrier; _≈_)

private variable
    b c d e f ℓ₁ ℓ₂ ℓ₃ : Level



{-
    What makes a canonical-element function work?
    The idea is, for every element, pick an element. two elements are equal if they choose the same canonical element.
    This requires:
    - the selection function is idempotent
-}
private
    A = A-setoid .Carrier
    _~~_ = A-setoid ._≈_

    canonize : A → A
    canonize = canonical-element .SetoidFunction.func

    canonize-cong' : Congruent _~~_ _~~_ canonize
    canonize-cong' = canonical-element .SetoidFunction.respects

    open import Relation.Binary.Reasoning.Setoid A-setoid


open import Plasmaduck.SetoidExperiment.On A-setoid canonize public using (_~_; on-bijection) renaming (setoid-on to coarse-setoid; is-in-image to IsCanonicalElement)

canonize-cong : Congruent _~~_ _~_ canonize
canonize-cong {x = x} {y} x~~y = begin
    canonize (canonize x)   ≈⟨ canonize-cong' (canonize-cong' x~~y) ⟩
    canonize (canonize y)   ∎

canonize-cong₂ : Congruent _~_ _~~_ canonize
canonize-cong₂ {x = x} {y} x~~y = begin
    canonize x  ≈⟨ x~~y ⟩
    canonize y  ∎
