open import Level using (Level)

open import Function using (_∘_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary using (IsEquivalence)
open import Relation.Nullary.Negation using (¬_)
open import Relation.Nullary using (yes; no)

open import Plasmaduck.Property.Defs using (DecidableProperty; CongruentProperty)
open import Plasmaduck.Util.Negation using (¬¬-lift)



module Plasmaduck.Property.Negation where

private variable
    a ℓ ℓ₁ : Level


module _
    (setoid : Setoid a ℓ)
    (P : setoid .Setoid.Carrier → Set ℓ₁)
    where

    open IsEquivalence (setoid .Setoid.isEquivalence) using (sym)

    negate-property : setoid .Setoid.Carrier → Set ℓ₁
    negate-property = ¬_ ∘ P

    negation-dec : DecidableProperty P → DecidableProperty negate-property
    negation-dec dec x with dec x
    ... | yes pf = no (¬¬-lift pf)
    ... | no pf = yes pf

    negation-cong : CongruentProperty setoid P → CongruentProperty setoid negate-property
    negation-cong cong x≈y ¬P[x] P[y] = ¬P[x] (cong (sym x≈y) P[y])
