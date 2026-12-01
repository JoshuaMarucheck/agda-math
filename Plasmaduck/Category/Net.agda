open import Level using (Level; _⊔_) renaming (suc to lsuc; zero to lzero)
open import Relation.Binary using (Setoid)

open import Plasmaduck.Category.Category using (Category; IsSidedInverse; IsCommutative)
open import Plasmaduck.Category.Diagram using (setoid-category)



-- This is definitely not what this concept is called normally, but idk what to call it.
module Plasmaduck.Category.Net where

private variable
    a b c : Level

module _ (category : Category a b c) where
    open Category category

    record AllMorphismsHaveInverses : Set (a ⊔ b ⊔ c) where
        field
            invert : {x y : Object} → Morphism x y → Morphism y x
            invert-is-left-inverse : {x y : Object} → (f : Morphism x y) → IsSidedInverse category (invert f) f
            invert-is-right-inverse : {x y : Object} → (f : Morphism x y) → IsSidedInverse category f (invert f)

    record IsNet : Set (a ⊔ b ⊔ c) where
        field
            isCommutative : IsCommutative category
            allInverses : AllMorphismsHaveInverses

        open AllMorphismsHaveInverses allInverses public

record Net (a b c : Level) : Set (lsuc a ⊔ lsuc b ⊔ lsuc c) where
    field
        category : Category a b c
        isNet : IsNet category

    open Category category public
    open IsNet isNet public


make-net : Setoid a b → Net a b lzero
make-net setoid = record {
    category = setoid-category setoid;
    isNet = record {
        allInverses = record {
            invert = Setoid.sym setoid
            }
        }
    }
