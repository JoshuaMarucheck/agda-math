open import Level using (Level; _⊔_)
open import Relation.Binary.PropositionalEquality using (subst; inspect; [_]; _≡_; module ≡-Reasoning) renaming (cong to ≡-cong; refl to ≡-refl; sym to ≡-sym)
open import Relation.Binary using (tri<; tri≈; tri>; Setoid; Rel; Decidable; IsEquivalence; Reflexive; Symmetric; Transitive; Trans)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec; yes; no) renaming (map to map-dec)
open import Function using (_∘_; Congruent)
open import Data.Empty using (⊥)
open import Data.Bool using (Bool; true; false; not; if_then_else_)
open import Data.Product using (Σ; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Nat using (ℕ; _>_; _<_; _≤_; _≥_; _≤ᵇ_; _≡ᵇ_; z≤n; s≤s) renaming (zero to zeroℕ; suc to sucℕ; pred to predℕ; _+_ to _+ℕ_; _≟_ to _≟ℕ_; NonZero to NonZeroℕ; >-nonZero to >-nonZeroℕ)
open import Data.Nat.Properties using (≤-refl; ≤-reflexive; ≤-trans; ≮⇒≥; ≰⇒>; <-cmp; module ≤-Reasoning)

open import Plasmaduck.SetoidExperiment.SetoidMachinery using (discrete-setoid)
open import Plasmaduck.Function.Properties using (ExplicitlyCongruent; Commutative)
open import Plasmaduck.Relation.Binary using (_⇒'_)
open import Plasmaduck.Data.Squash using (squash; squash-function)
open import Plasmaduck.Data.Nat using (≤-recompute; ≤-cmp; ≤-antisym; <-≤-trans; ≤-<-trans; n≤sn; m<n⇒m≤pn; ≤⇒<≡; n<sn; n=spn)
open import Plasmaduck.Data.FakeFin using (FakeFin)
open import Plasmaduck.Fold.Nat.Merge using (module Reindex)
open import Plasmaduck.Property.Defs using (any-type)
open import Plasmaduck.Counting.Counting using (any; all; module Range; FakeFin-finite)
open import Plasmaduck.Counting.GeneralizedMinimum using (IsMinimum; NoValueBelow)
open import Plasmaduck.Util.Case using (case_of_; inspect-case_of_)
open import Plasmaduck.Util.Negation using (dec⇒¬¬-flatten; dec-¬-lift)



module Plasmaduck.Data.PointedSequence.Terminating {c ℓ : Level} (setoid : Setoid c ℓ) (zeroS : setoid .Setoid.Carrier) where

open IsEquivalence (setoid .Setoid.isEquivalence)
open Setoid setoid using (Carrier) renaming (_≈_ to _≈S_)
open import Plasmaduck.SetoidExperiment.Pointed setoid zeroS renaming (_≉_ to _≉S_)
open import Plasmaduck.Data.PointedSequence.Formal setoid zeroS renaming (zero to zero'; _≈_ to _≈'_) hiding (≈-refl; ≈-sym; ≈-trans)

TerminatingSequence : Set (c ⊔ ℓ)
TerminatingSequence = Σ FormalSequence IsBoundedDegree

StrictSequence : Set (c ⊔ ℓ)
StrictSequence = Σ FormalSequence HasKnownDegree

infix 4 _≈_
_≈_ : Rel TerminatingSequence ℓ
(p , _) ≈ (q , _) = p ≈' q

≈-refl : Reflexive _≈_
≈-refl n = refl

-- mm, these have trouble inferring the non FormalSequence parts of their inputs
≈-sym : Symmetric _≈_
≈-sym z n = sym (z n)

≈-trans : Transitive _≈_
≈-trans z z₁ n = trans (z n) (z₁ n)

≈-eq : IsEquivalence _≈_
≈-eq = record {
    refl = λ {x} → ≈-refl {x};
    sym = λ {x} {y} → ≈-sym {x} {y};
    trans = λ {x} {y} {z} → ≈-trans {x} {y} {z}
    }

TerminatingSequenceSetoid : Setoid (c ⊔ ℓ) ℓ
TerminatingSequenceSetoid = record { isEquivalence = ≈-eq }

zero : TerminatingSequence
zero = zero' , zeroℕ , λ _ → refl


module FunkyBit {oneS : Carrier} (0≠1 : NonZero oneS) where
    ones : FormalSequence
    ones _ = oneS

    alt-helper : ℕ → Bool → Bool
    alt-helper zeroℕ b = b
    alt-helper (sucℕ n) b = alt-helper n (not b)

    alt-helper-lemma : ∀ n b → alt-helper n (not b) ≡ not (alt-helper n b)
    alt-helper-lemma zeroℕ b = ≡-refl
    alt-helper-lemma (sucℕ n) b = alt-helper-lemma n (not b)

    is-even : ℕ → Bool
    is-even n = alt-helper n true

    alt : FormalSequence
    alt n = if is-even n then zeroS else oneS

    alt->-n : ∀ n → ZeroTailAt> alt n
    alt->-n n with is-even n | inspect is-even n
    ... | false | [ eq ] = n , squash ≤-refl , subst (λ q → NonZero (if q then zeroS else oneS)) (≡-sym eq) 0≠1
    ... | true | [ eq ] = sucℕ n , squash n≤sn , subst (λ q → NonZero (if q then zeroS else oneS)) (
        false                       ≡⟨ ≡-cong not (≡-sym eq) ⟩
        not (alt-helper n true)     ≡⟨ ≡-sym (alt-helper-lemma n true) ⟩
        alt-helper n false          ∎) 0≠1
        where open ≡-Reasoning

    ones->-n : ∀ n → ZeroTailAt> ones n
    ones->-n n = n , squash ≤-refl , 0≠1

    <deg-max-ones : ∀ (p : TerminatingSequence) → p .proj₁ <deg ones
    <deg-max-ones p@(p' , m , ztail[p']≤m) = m , ztail[p']≤m , ones->-n m

    <deg-max-alt : ∀ (p : TerminatingSequence) → p .proj₁ <deg alt
    <deg-max-alt p@(p' , m , ztail[p']≤m) = m , ztail[p']≤m , alt->-n m

KnownDegree⇒BoundedDegree : ∀ p → HasKnownDegree p → IsBoundedDegree p
KnownDegree⇒BoundedDegree p (n , ztail[p]=n) = n , ZeroTailAt⇒ZeroTailAt≤ p ztail[p]=n

unstrict : StrictSequence → TerminatingSequence
unstrict (p , deg-p-known) = p , KnownDegree⇒BoundedDegree p deg-p-known


--------------------------
--- Decidability stuff ---
--------------------------

module Decidability (_≈S?_ : Decidable _≈S_) where
    {-
        If equality is decidable then:
        - there is a function determining degree
        - terminating sequence equality is decidable
        note that if you can tell the difference between two specific elements, then you can tell the difference between any two elements, I think.
    -}

    module FindDegree (p : TerminatingSequence) where
        open Range using (InRange; RangeFinite)

        private
            p' : FormalSequence
            p' = p .proj₁

            deg-bound = p .proj₂ .proj₁

            ¬¬-zero-cancel : ∀ m → ¬ ¬ IsZero m → IsZero m
            ¬¬-zero-cancel m = dec⇒¬¬-flatten (m ≈S? zeroS)

            prop : ∀ m → (InRange m deg-bound) .Setoid.Carrier → Set ℓ
            prop m (k , _) = NonZero (p' k)

            dec-any⇒dec-degree : ∀ m →
                Dec (any-type (prop m)) →
                HasDegree< p' m ⊎ HasDegree≥ p' m
            dec-any⇒dec-degree m (no ¬p-nonZero) = inj₁ λ {k} m≤k → ¬¬-zero-cancel (p' k) λ p[k]-nonZero → ¬p-nonZero ((k , ≤-recompute m≤k , ≰⇒> λ deg-bound≤k → p[k]-nonZero (p .proj₂ .proj₂ deg-bound≤k)) , p[k]-nonZero)
            dec-any⇒dec-degree m (yes ((k , m≤k , k<deg-bound) , p[k]-nonZero)) = inj₂ (k , squash m≤k , p[k]-nonZero)

        open import Plasmaduck.Counting.GeneralizedMinimum (HasDegree< p') (HasDegree≥ p') using (module FindMinimum; Minimum) renaming (module IsMinimum to mIsMinimum)
        open FindMinimum (λ m → dec-any⇒dec-degree m (any (RangeFinite m deg-bound) (λ (k , _) → NonZero (p' k)) (λ { {(k , _)} {(k , _)} ≡-refl → Function.id }) (λ (k , _) → dec-¬-lift (p' k ≈S? zeroS)))) using (find-minimum)
        open mIsMinimum (HasDegree<≥-contradict p') public using (minimum-is-minimum; minimum-unique)

        min-thing : Minimum
        min-thing = find-minimum (p .proj₂)

        sdeg : ℕ
        sdeg = min-thing .proj₁

        has-degree-<-sdeg : HasDegree< p' sdeg
        has-degree-<-sdeg = min-thing .proj₂ .proj₁

        has-degree-≥-anything-<-sdeg : ∀ ((k , _) : Σ ℕ (_< sdeg)) → HasDegree≥ p' k
        has-degree-≥-anything-<-sdeg = min-thing .proj₂ .proj₂

        zero-tail-at-sdeg : ZeroTailAt p' sdeg
        zero-tail-at-sdeg = p'[n]-nonZero , has-degree-<-sdeg
            where
                module _ {n : ℕ} (sdeg=sn : sdeg ≡ sucℕ n) where
                    deg[p']≥n : HasDegree≥ p' n
                    deg[p']≥n = has-degree-≥-anything-<-sdeg (n , <-≤-trans n<sn (≤-reflexive (≡-sym sdeg=sn)))

                    m = deg[p']≥n .proj₁
                    m≥n = deg[p']≥n .proj₂ .proj₁
                    p'[m]-nonZero = deg[p']≥n .proj₂ .proj₂

                    m=n : m ≡ n
                    m=n = squash-function (≤-antisym (≮⇒≥ λ n<m → p'[m]-nonZero (has-degree-<-sdeg (≤-trans (≤-reflexive sdeg=sn) n<m)))) m≥n

                    p'[n]-nonZero : NonZero (p' n)
                    p'[n]-nonZero = subst (NonZero ∘ p') m=n p'[m]-nonZero

        deg : ℕ
        deg = predℕ sdeg

        at-deg-nonZero : .{{_ : NonZeroℕ sdeg}} → NonZero (p' deg)
        at-deg-nonZero = zero-tail-at-sdeg .proj₁ n=spn

    open FindDegree public using (sdeg; deg; zero-tail-at-sdeg; has-degree-<-sdeg; has-degree-≥-anything-<-sdeg; at-deg-nonZero)

    -- Using ExplicitlyCongruent since Agda struggles to infer everything that isn't the formal sequence when using these functions.
    sdeg≡⇒≈deg : (_≡_ Function.on sdeg) ⇒' (_≈deg_ Function.on proj₁)
    sdeg≡⇒≈deg p@(p' , _) q@(q' , _) sdeg= = sdeg q , subst (ZeroTailAt p') sdeg= (zero-tail-at-sdeg p) , zero-tail-at-sdeg q

    sdeg≡-reflexive : _≈_ ⇒' (_≡_ Function.on sdeg)
    sdeg≡-reflexive p q p≈q = ZeroTailAt-fixed (q .proj₁) (ZeroTailAt-cong (sdeg p) p≈q (zero-tail-at-sdeg p)) (zero-tail-at-sdeg q)

    ≈deg-reflexive : _≈_ ⇒' (_≈deg_ Function.on proj₁)
    ≈deg-reflexive p q p≈q = sdeg≡⇒≈deg p q (sdeg≡-reflexive p q p≈q)

    sdeg-cong : ExplicitlyCongruent (_≈deg_ Function.on proj₁) _≡_ sdeg
    sdeg-cong p@(p' , _) q@(q' , _) p≈q = FindDegree.minimum-unique p (sdeg p) (sdeg q) (FindDegree.min-thing p .proj₂) (HasDegree<-deg≈-cong (sdeg q) (≈deg-sym p≈q) (q-min-thing .proj₁) , no-value-below)
        where
            q-min-thing : IsMinimum (HasDegree< q') (HasDegree≥ q') (sdeg q)
            q-min-thing = FindDegree.min-thing q .proj₂

            no-value-below : NoValueBelow (HasDegree< p') (HasDegree≥ p') (sdeg q)
            no-value-below x@(n , n<sdeg[q]) = HasDegree≥-deg≈-cong n (≈deg-sym p≈q) (q-min-thing .proj₂ x)

    _≈deg?_ : ∀ ((p , _) (q , _) : TerminatingSequence) → Dec (p ≈deg q)
    _≈deg?_ p q = map-dec {A = sdeg p ≡ sdeg q} (record {
        to = sdeg≡⇒≈deg p q;
        from = sdeg-cong p q;
        to-cong = λ { ≡-refl → ≡-refl };
        from-cong = λ { ≡-refl → ≡-refl }
        }) (sdeg p ≟ℕ sdeg q)

    sdeg<⇒≉-at-deg : ∀ (p@(p' , _) q@(q' , _) : TerminatingSequence) → .(sdeg p < sdeg q) → p' (deg q) ≉S q' (deg q)
    sdeg<⇒≉-at-deg p@(p' , _) q@(q' , _) sdeg[p]<sdeg[q] p[deg[q]]≈q[deg[q]] = at-deg-nonZero q {{>-nonZeroℕ (≤-<-trans z≤n sdeg[p]<sdeg[q])}} (trans (sym p[deg[q]]≈q[deg[q]]) (zero-tail-at-sdeg p .proj₂ {deg q} (m<n⇒m≤pn sdeg[p]<sdeg[q])))

    -- Apparently this is the one that's easier to use
    decide-≈ : ∀ ((p , _) (q , _) : TerminatingSequence) → (Σ ℕ λ i → ¬ (p i ≈S q i)) ⊎ p ≈' q
    decide-≈ p@(p' , _) q@(q' , _) = case <-cmp (sdeg p) (sdeg q) of λ {
        (tri< sdeg[p]<sdeg[q] _ _) → inj₁ (deg q , sdeg<⇒≉-at-deg p q sdeg[p]<sdeg[q])
        ; (tri> _ _ sdeg[p]>sdeg[q]) → inj₁ (deg p , sdeg<⇒≉-at-deg q p sdeg[p]>sdeg[q] ∘ sym)
        ; (tri≈ _ sdeg[p]=sdeg[q] _) → case (any {A-setoid = discrete-setoid (FakeFin (sdeg p))} (FakeFin-finite (sdeg p)) (λ (k , _) → ¬ (p' k ≈S q' k)) (λ { ≡-refl → Function.id }) (λ (k , _) → dec-¬-lift (p' k ≈S? q' k))) of λ {
            (yes ((k , _) , p[k]≉q[k])) → inj₁ (k , p[k]≉q[k])
            ; (no bounded-p≈q) → inj₂ λ k → case (≤-cmp (sdeg p) k) of λ {
                (inj₁ sdeg[p]≤k) → trans (has-degree-<-sdeg p sdeg[p]≤k) (sym (has-degree-<-sdeg q {k} (≤-trans (≤-reflexive (≡-sym sdeg[p]=sdeg[q])) sdeg[p]≤k)))
                ; (inj₂ sdeg[p]>k) → dec⇒¬¬-flatten (p' k ≈S? q' k) λ p[k]≉q[k] → bounded-p≈q ((k , squash sdeg[p]>k) , p[k]≉q[k])
                }
            }
        }
        where open ≡-Reasoning

    _≈?_ : Decidable _≈_
    _≈?_ p q = case decide-≈ p q of λ {
        (inj₁ (k , p[k]≉q[k])) → no λ p≈q → p[k]≉q[k] (p≈q k)
        ; (inj₂ p≈q) → yes p≈q
        }

    any-pos-not-equal-dec : ∀ ((p , _) (q , _) : TerminatingSequence) → Dec (Σ ℕ λ i → ¬ (p i ≈S q i))
    any-pos-not-equal-dec p q = case decide-≈ p q of λ {
        (inj₁ ≉-at) → yes ≉-at
        ; (inj₂ p≈q) → no λ (k , p[k]≉q[k]) → p[k]≉q[k] (p≈q k)
        }

    any-nonzero-dec : ∀ ((p , _) : TerminatingSequence) → Dec (Σ ℕ (NonZero ∘ p))
    any-nonzero-dec p = any-pos-not-equal-dec p zero

    ≤deg⇒sdeg≤ : ∀ (p@(p' , _) q@(q' , _) : TerminatingSequence) → p' ≤deg q' → sdeg p ≤ sdeg q
    ≤deg⇒sdeg≤ p@(p' , _) q@(q' , _) (n , ztail[p]≤n , ztail[q]≥n) = begin
        sdeg p  ≤⟨ ZeroTailAt≤≥-degree-bind p' ztail[p]≤n (ZeroTailAt⇒ZeroTailAt≥ p' (zero-tail-at-sdeg p)) ⟩
        n       ≤⟨ ZeroTailAt≤≥-degree-bind q' (ZeroTailAt⇒ZeroTailAt≤ q' (zero-tail-at-sdeg q)) ztail[q]≥n ⟩
        sdeg q  ∎
        where open ≤-Reasoning

    sdeg≤⇒≤deg : ∀ (p@(p' , _) q@(q' , _) : TerminatingSequence) → sdeg p ≤ sdeg q → p' ≤deg q'
    sdeg≤⇒≤deg p@(p' , _) q@(q' , _) sdeg[p]≤sdeg[q] = sdeg q , HasDegree<-raise p' (has-degree-<-sdeg p) sdeg[p]≤sdeg[q] , ZeroTailAt⇒ZeroTailAt≥ q' (zero-tail-at-sdeg q)

    <deg⇒sdeg< : ∀ (p@(p' , _) q@(q' , _) : TerminatingSequence) → p' <deg q' → sdeg p < sdeg q
    <deg⇒sdeg< p@(p' , _) q@(q' , _) (n , ztail[p]≤n , ztail[q]>n) = begin
        sucℕ (sdeg p)   ≤⟨ s≤s (ZeroTailAt≤≥-degree-bind p' ztail[p]≤n (ZeroTailAt⇒ZeroTailAt≥ p' (zero-tail-at-sdeg p))) ⟩
        sucℕ n          ≤⟨ ZeroTailAt≤>-degree-bind q' (ZeroTailAt⇒ZeroTailAt≤ q' (zero-tail-at-sdeg q)) ztail[q]>n ⟩
        sdeg q          ∎
        where open ≤-Reasoning

    sdeg<⇒<deg : ∀ (p@(p' , _) q@(q' , _) : TerminatingSequence) → sdeg p < sdeg q → p' <deg q'
    sdeg<⇒<deg p@(p' , _) q@(q' , _) sdeg[p]<sdeg[q] = sdeg p , has-degree-<-sdeg p , ZeroTailAt≥-suc⇒ZeroTailAt> q' (ZeroTailAt≥-lower q' (ZeroTailAt⇒ZeroTailAt≥ q' (zero-tail-at-sdeg q)) sdeg[p]<sdeg[q])

    ≤deg⇒<≈deg : ∀ ((p , _) (q , _) : TerminatingSequence) → p ≤deg q → p <deg q ⊎ p ≈deg q
    ≤deg⇒<≈deg p q p-≤deg-q = case ≤⇒<≡ (≤deg⇒sdeg≤ p q p-≤deg-q) of λ {
        (inj₁ sdeg[p]<sdeg[q]) → inj₁ (sdeg<⇒<deg p q sdeg[p]<sdeg[q])
        ; (inj₂ sdeg[p]=sdeg[q]) → inj₂ (sdeg≡⇒≈deg p q sdeg[p]=sdeg[q])
        }

    BoundedDegree⇒KnownDegree : ∀ p → IsBoundedDegree p → HasKnownDegree p
    BoundedDegree⇒KnownDegree p (k , p-has-degree≤k) = sdeg seq , zero-tail-at-sdeg seq
        where
            seq : TerminatingSequence
            seq = p , k , p-has-degree≤k

    strict : TerminatingSequence → StrictSequence
    strict (p , bounded-degree) = p , BoundedDegree⇒KnownDegree p bounded-degree

open Decidability public using (decide-≈; ≈deg-reflexive; ≤deg⇒<≈deg; sdeg-cong; sdeg; zero-tail-at-sdeg; BoundedDegree⇒KnownDegree; strict)
