open import Level using (Level; _⊔_) renaming (zero to lzero; suc to lsuc)
open import Relation.Binary.PropositionalEquality using (subst; inspect; [_]; _≡_; _≗_; module ≡-Reasoning) renaming (cong to ≡-cong; cong₂ to ≡-cong₂; refl to ≡-refl; sym to ≡-sym; trans to ≡-trans)
open import Relation.Binary using (tri<; tri≈; tri>; Setoid; Rel; Decidable; IsEquivalence; Reflexive; Symmetric; Transitive; Trans; Irreflexive; Asymmetric; Antisymmetric)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec; yes; no) renaming (map to map-dec)
open import Function using (_∘_; Congruent; Bijective)
open import Data.Empty using (⊥; ⊥-elim; ⊥-elim-irr)
open import Data.Bool using (Bool; true; false; not; if_then_else_)
open import Data.Bool.Properties using (T?; not-involutive)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Nat using (ℕ; _>_; _<_; _≤_; _≥_; _≤?_; _<?_; _≤ᵇ_; _<ᵇ_; _≡ᵇ_; z≤n; s≤s; s≤s⁻¹) renaming (zero to zeroℕ; suc to sucℕ; pred to predℕ; _+_ to _+ℕ_; _∸_ to _∸ℕ_; _*_ to _*ℕ_; _/_ to _/ℕ_; _%_ to _%ℕ_; _^_ to _^ℕ_; _⊓_ to _⊓ℕ_; _⊔_ to _⊔ℕ_; _≟_ to _≟ℕ_; NonZero to NonZeroℕ; >-nonZero to >-nonZeroℕ)
open import Data.Nat.Properties using (≤-refl; ≤-reflexive; ≤-trans; m≤n⇒m≤n+o; m≤o∸n⇒m+n≤o; ≮⇒≥; <⇒≤; ≤⇒≤ᵇ; ≤ᵇ⇒≤; ≡⇒≡ᵇ; +-suc; ∸-mono; ∸-+-assoc; +-∸-assoc; m+n∸m≡n; m+n∸n≡m; n∸n≡0; m∸n≤m; ≰⇒>; ∸-monoˡ-≤; m≤m⊔n; m≤n⊔m; <-irrefl; <-cmp; +-mono-≤; *-mono-≤; n<1⇒n≡0; module ≤-Reasoning) renaming (+-comm to +ℕ-comm)
open import Data.Nat.DivMod using (%-congˡ; m%n<n; m<n*o⇒m/o<n; m≡m%n+[m/n]*n; [m+kn]%n≡m%n; m<n⇒m%n≡m; m<n⇒m/n≡0)
open import Relation.Binary.Reasoning.Syntax using (module ≤-syntax; module end-syntax)

open import Plasmaduck.SetoidExperiment.SetoidMachinery using (SetoidFunction₂; SetoidFunction; _which-is-cong_; discrete-setoid; from-discrete-cong; property-subset-setoid)
open import Plasmaduck.Function.Properties using (ExplicitlyCongruent; Congruent₂; Associative; Commutative; LeftIdentity; RightIdentity; Identity; _DistributesOverˡ_; _DistributesOverʳ_; _DistributesOver_)
open import Plasmaduck.Function.InjectionSurjection using (both-inv→bijective)
open import Plasmaduck.Relation.Defs using (CongruentRel; CongruentProperty; CongruentProperty')
open import Plasmaduck.Relation.OrderHelpers using (WeakTri; cmp₁; cmp₂; cmp₃)
open import Plasmaduck.Relation.Binary using (_⇒'_)
open import Plasmaduck.Data.Empty using (⊥-recompute)
open import Plasmaduck.Data.Squash using (Squash; squash; squash-≡; squash-function; squash-elim)
open import Plasmaduck.Data.Bool using (if-force-true; if-force-false)
open import Plasmaduck.Data.Nat using (≤-recompute; ≥-⊔-semilattice; ≤-cmp; ≤-antisym; <-≤-trans; ≤-<-trans; n≤sn; n≤spn; m<n⇒m≤pn; ≤-+-split; <-+-split; <-+-split₃; [m+kn]/n≡k+m/n; m∸n+n≡m; m∸n≤o⇒m≤o+n; ∸-suc; m∸[m∸n]≡n; [n∸m]∸[o∸m]=n∸o; m+[n∸m]≡n; m<n⇒n∸m-nonZero; m∸n+n≡m⊔n; ⊔≥₁; ≤⇒<≡; n<sn; n=spn)
open import Plasmaduck.Data.FakeFin using (FakeFin)
open import Plasmaduck.Fold.Nat.Merge using (merge; merge-pop-first; merge-carrying-lemma; merge-merge; module MergeSubstitute; module MergeOnSetoid; module Reindex)
open import Plasmaduck.Fold.Nat.InfiniteReindexing using (_≺_; all-index-vectors; InfiniteVector; IsNonZero; HasOneTail; LesserInfiniteVector; LesserInfiniteVectorSetoid; module FiniteVectorBijections; module Cube)
open import Plasmaduck.Property.Defs using (any-type; all-type)
open import Plasmaduck.Counting.Permutation.Defs using (swp)
open import Plasmaduck.Counting.Counting using (any; all; IsFinite; module Range; FakeFin-finite)
open import Plasmaduck.Counting.GeneralizedMinimum using (IsMinimum; NoValueBelow)
open import Plasmaduck.Algebra.Ring.Defs using (Ring; RawRing; IsRing; IsCommutativeRing; CommutativeRing; opposite-ring)
open import Plasmaduck.Algebra.Group.Defs using (Group)
open import Plasmaduck.Util.Case using (case_of_; inspect-case_of_)
open import Plasmaduck.Util.Negation using (¬¬-lift; dec⇒¬¬-flatten; dec-¬-lift)



module Plasmaduck.Data.PointedSequence.Formal {c ℓ : Level} (setoid : Setoid c ℓ) (zeroS : setoid .Setoid.Carrier) where

open IsEquivalence (setoid .Setoid.isEquivalence)
open Setoid setoid using (Carrier) renaming (_≈_ to _≈S_)
open import Plasmaduck.SetoidExperiment.Pointed setoid zeroS renaming (_≉_ to _≉S_)

FormalSequence : Set c
FormalSequence = ℕ → Carrier

infix 4 _≈_
_≈_ : Rel FormalSequence ℓ
p ≈ q = ∀ i → p i ≈S q i

≈-refl : Reflexive _≈_
≈-refl n = refl

≈-sym : Symmetric _≈_
≈-sym z n = sym (z n)

≈-trans : Transitive _≈_
≈-trans z z₁ n = trans (z n) (z₁ n)

≈-isEquivalence : IsEquivalence _≈_
≈-isEquivalence = record {
    refl = ≈-refl;
    sym = ≈-sym;
    trans = ≈-trans
    }

FormalSequenceSetoid : Setoid c ℓ
FormalSequenceSetoid = record { isEquivalence = ≈-isEquivalence }

zero : FormalSequence
zero _ = zeroS

{-
    This one is clunkier to use conceptually than HasDegree≤,
    but is capable of expressing that
    a sequence of all zeros has lower degree
    than a sequence where the first item is not zero.
-}
HasDegree< : FormalSequence → ℕ → Set ℓ
HasDegree< p n = ∀ {m} → .(n ≤ m) → IsZero (p m)

HasDegree≤ : FormalSequence → ℕ → Set ℓ
HasDegree≤ p n = HasDegree< p (sucℕ n)

HasDegree≥ : FormalSequence → ℕ → Set ℓ
HasDegree≥ p m = Σ ℕ λ n → Squash (n ≥ m) × NonZero (p n)

HasDegree> : FormalSequence → ℕ → Set ℓ
HasDegree> p m = HasDegree≥ p (sucℕ m)
-- not tight
HasDegree<⇒HasDegree≤ : ∀ p {m} → HasDegree< p m → HasDegree≤ p (predℕ m)
HasDegree<⇒HasDegree≤ p {m} p[≥m]=0 {i} i>pm = p[≥m]=0 {i} (≤-trans (n≤spn m) i>pm)

HasDegree : FormalSequence → ℕ → Set ℓ
HasDegree p n = NonZero (p n) × HasDegree≤ p n

StrongPredNonZero : FormalSequence → ℕ → Set ℓ
StrongPredNonZero p m = ∀ {n} → m ≡ sucℕ n → NonZero (p n)

ZeroTailAt : FormalSequence → ℕ → Set ℓ
ZeroTailAt p m = StrongPredNonZero p m × HasDegree< p m

-- Note that the next two do not guarantee that p has a zero tail at all
ZeroTailAt≥ : FormalSequence → ℕ → Set ℓ
ZeroTailAt≥ p m = StrongPredNonZero p m ⊎ HasDegree≥ p m

ZeroTailAt> : FormalSequence → ℕ → Set ℓ
ZeroTailAt> = HasDegree≥

ZeroTailAt≤ : FormalSequence → ℕ → Set ℓ
ZeroTailAt≤ = HasDegree<

IsBoundedDegree : FormalSequence → Set ℓ
IsBoundedDegree p = Σ ℕ (HasDegree< p)

HasKnownDegree : FormalSequence → Set ℓ
HasKnownDegree p = Σ ℕ (ZeroTailAt p)

HasDegree<-cong : ∀ n → CongruentProperty FormalSequenceSetoid (λ p → HasDegree< p n)
HasDegree<-cong n {p} {q} p≈q p[≥n]=zero {m} n≤m = trans (sym (p≈q m)) (p[≥n]=zero n≤m)

HasDegree-cong : ∀ n → CongruentProperty FormalSequenceSetoid (λ p → HasDegree p n)
HasDegree-cong n {p} {q} p≈q (p[n]-nonZero , p[>n]=zero) = NonZero-cong (p≈q n) p[n]-nonZero , λ {i} n<i → trans (sym (p≈q i)) (p[>n]=zero n<i)

IsBoundedDegree-cong : CongruentProperty FormalSequenceSetoid IsBoundedDegree
IsBoundedDegree-cong {p} {q} p≈q (p-bound , p-high-zero) = p-bound , λ {i} pb≤i → trans (sym (p≈q i)) (p-high-zero pb≤i)

HasDegree≥-cong : ∀ n → CongruentProperty FormalSequenceSetoid (λ p → HasDegree≥ p n)
HasDegree≥-cong n p≈q (k , k≥n , p[k]-nonZero) = k , k≥n , NonZero-cong (p≈q k) p[k]-nonZero

HasDegree<-raise : ∀ p {m} → HasDegree< p m → ∀ {n} → .(m ≤ n) → HasDegree< p n
HasDegree<-raise p {m} p[≥m]=0 {n} m≤n {i} i≥n = p[≥m]=0 {i} (≤-trans m≤n i≥n)

HasDegree≥-lower : ∀ p {m} → HasDegree≥ p m → ∀ {n} → .(m ≥ n) → HasDegree≥ p n
HasDegree≥-lower p {m} (k , squash k≥m , p[k]-nonZero) {n} m≥n = k , squash (≤-trans m≥n k≥m) , p[k]-nonZero

HasDegree-fixed : ∀ p {m n} → .(HasDegree p m) → .(HasDegree p n) → m ≡ n
HasDegree-fixed p {m} {n} deg[p]=m deg[p]=n with <-cmp m n
... | tri< m<n _ _ = ⊥-elim-irr (deg[p]=n .proj₁ (deg[p]=m .proj₂ m<n))
... | tri≈ _ m=n _ = m=n
... | tri> _ _ m>n = ⊥-elim-irr (deg[p]=m .proj₁ (deg[p]=n .proj₂ m>n))

HasDegree⇒HasDegree≤ : ∀ p {n} → HasDegree p n → HasDegree≤ p n
HasDegree⇒HasDegree≤ p deg[p]=n = deg[p]=n .proj₂

HasDegree⇒HasDegree≥ : ∀ p {n} → HasDegree p n → HasDegree≥ p n
HasDegree⇒HasDegree≥ p {n} deg[p]=n = n , squash ≤-refl , deg[p]=n .proj₁

HasDegree≤≥⇒HasDegree : ∀ p {n} → HasDegree≤ p n → HasDegree≥ p n → HasDegree p n
HasDegree≤≥⇒HasDegree p {n} p[>n]=0 (k , squash k≥n , p[k]-nonZero) with ≤⇒<≡ k≥n
... | inj₁ n<k = ⊥-elim (p[k]-nonZero (p[>n]=0 n<k))
... | inj₂ ≡-refl = p[k]-nonZero , p[>n]=0

HasDegree<≥-degree-bind : ∀ p {m n} → HasDegree< p m → HasDegree≥ p n → n < m
HasDegree<≥-degree-bind p {m} {n} p[≥m]=0 (k , squash k≥n , p[k]-nonZero) with ≤-cmp m k
... | inj₁ m≤k = ⊥-elim-irr (p[k]-nonZero (p[≥m]=0 m≤k))
... | inj₂ m>k = ≤-<-trans k≥n m>k

HasDegree≤≥-degree-bind : ∀ p {m n} → HasDegree≤ p m → HasDegree≥ p n → n ≤ m
HasDegree≤≥-degree-bind p {m} {n} deg[p]≤m deg[p]≥n = s≤s⁻¹ (HasDegree<≥-degree-bind p {sucℕ m} {n} deg[p]≤m deg[p]≥n)

HasDegree<≥-contradict : ∀ p {n} → HasDegree< p n → HasDegree≥ p n → ⊥
HasDegree<≥-contradict p {n} p[≥n]=0 (k , squash k≥n , p[k]-nonZero) = p[k]-nonZero (p[≥n]=0 {k} k≥n)

HasDegree≤>-contradict : ∀ p {n} → HasDegree≤ p n → HasDegree> p n → ⊥
HasDegree≤>-contradict p {n} p[>n]=0 (k , squash k>n , p[k]-nonZero) = p[k]-nonZero (p[>n]=0 {k} k>n)

StrongPredNonZero-cong : ∀ n → CongruentProperty FormalSequenceSetoid (λ p → StrongPredNonZero p n)
StrongPredNonZero-cong (sucℕ n) p≈q p[n']-nonZero ≡-refl = NonZero-cong (p≈q n) (p[n']-nonZero ≡-refl)

ZeroTailAt-cong : ∀ n → CongruentProperty FormalSequenceSetoid (λ p → ZeroTailAt p n)
ZeroTailAt-cong n p≈q (p[n']-nonZero , deg[p]<n) = StrongPredNonZero-cong n p≈q p[n']-nonZero , HasDegree<-cong n p≈q deg[p]<n

ZeroTailAt≥-cong : ∀ n → CongruentProperty FormalSequenceSetoid (λ p → ZeroTailAt≥ p n)
ZeroTailAt≥-cong n p≈q (inj₁ x) = inj₁ (StrongPredNonZero-cong n p≈q x)
ZeroTailAt≥-cong n p≈q (inj₂ y) = inj₂ (HasDegree≥-cong n p≈q y)

ZeroTailAt>-cong : ∀ n → CongruentProperty FormalSequenceSetoid (λ p → ZeroTailAt> p n)
ZeroTailAt>-cong = HasDegree≥-cong

ZeroTailAt≤-cong : ∀ n → CongruentProperty FormalSequenceSetoid (λ p → ZeroTailAt≤ p n)
ZeroTailAt≤-cong = HasDegree<-cong

ZeroTailAt≥-lower : ∀ p {m} → ZeroTailAt≥ p m → ∀ {n} → .(m ≥ n) → ZeroTailAt≥ p n
ZeroTailAt≥-lower p {m} (inj₂ deg[p]≥m) {n} m≥n = inj₂ (HasDegree≥-lower p deg[p]≥m m≥n)
ZeroTailAt≥-lower p {zeroℕ} (inj₁ _) {zeroℕ} m≥n = inj₁ λ ()
ZeroTailAt≥-lower p m@{sucℕ m'} (inj₁ p[m']-nonZero) {n} m≥n with ≤⇒<≡ m≥n
... | inj₁ n<m = inj₂ (m' , squash (s≤s⁻¹ n<m) , p[m']-nonZero ≡-refl)
... | inj₂ n=m = inj₁ λ n=sn' → p[m']-nonZero (≡-trans (≡-sym n=m) n=sn')

ZeroTailAt>-lower : ∀ p {m} → ZeroTailAt> p m → ∀ {n} → .(m ≥ n) → ZeroTailAt> p n
ZeroTailAt>-lower = HasDegree≥-lower

ZeroTailAt≤-raise : ∀ p {m} → ZeroTailAt≤ p m → ∀ {n} → .(m ≤ n) → ZeroTailAt≤ p n
ZeroTailAt≤-raise = HasDegree<-raise

ZeroTailAt⇒ZeroTailAt≤ : ∀ p {n} → ZeroTailAt p n → ZeroTailAt≤ p n
ZeroTailAt⇒ZeroTailAt≤ p = proj₂

ZeroTailAt⇒ZeroTailAt≥ : ∀ p {n} → ZeroTailAt p n → ZeroTailAt≥ p n
ZeroTailAt⇒ZeroTailAt≥ p = inj₁ ∘ proj₁

ZeroTailAt≤≥⇒ZeroTailAt : ∀ p {n} → ZeroTailAt≤ p n → ZeroTailAt≥ p n → ZeroTailAt p n
ZeroTailAt≤≥⇒ZeroTailAt p {n} deg[p]<n (inj₁ strong-pred-nonZero) = strong-pred-nonZero , deg[p]<n
ZeroTailAt≤≥⇒ZeroTailAt p {n} deg[p]<n (inj₂ deg[p]≥n) = ⊥-elim (HasDegree<≥-contradict p deg[p]<n deg[p]≥n)

ZeroTailAt>⇒ZeroTailAt≥ : ∀ p {n} → ZeroTailAt> p n → ZeroTailAt≥ p n
ZeroTailAt>⇒ZeroTailAt≥ p = inj₂

ZeroTailAt≤≥-degree-bind : ∀ p {m n} → ZeroTailAt≤ p m → ZeroTailAt≥ p n → n ≤ m
ZeroTailAt≤≥-degree-bind p {m} {n} deg[p]<m (inj₂ deg[p]≥n) = <⇒≤ (HasDegree<≥-degree-bind p deg[p]<m deg[p]≥n)
ZeroTailAt≤≥-degree-bind p {m} {zeroℕ} deg[p]<m (inj₁ _) = z≤n
ZeroTailAt≤≥-degree-bind p {m} n@{sucℕ n'} deg[p]<m (inj₁ p[n']-nonZero) = ≮⇒≥ λ n>m → p[n']-nonZero ≡-refl (deg[p]<m (s≤s⁻¹ n>m))

ZeroTailAt≤>-degree-bind : ∀ p {m n} → ZeroTailAt≤ p m → ZeroTailAt> p n → n < m
ZeroTailAt≤>-degree-bind = HasDegree<≥-degree-bind

ZeroTailAt≥-suc⇒ZeroTailAt> : ∀ p {m} → ZeroTailAt≥ p (sucℕ m) → ZeroTailAt> p m
ZeroTailAt≥-suc⇒ZeroTailAt> p {m} (inj₁ p[m]-nonZero) = m , squash ≤-refl , p[m]-nonZero ≡-refl
ZeroTailAt≥-suc⇒ZeroTailAt> p {m} (inj₂ deg[p]≥m) = HasDegree≥-lower p deg[p]≥m n≤sn

ZeroTailAt>⇒ZeroTailAt≥-suc : ∀ p {m} → ZeroTailAt> p m → ZeroTailAt≥ p (sucℕ m)
ZeroTailAt>⇒ZeroTailAt≥-suc p {m} (n , squash m≤n , p[n]-nonZero) with ≤⇒<≡ m≤n
... | inj₁ m<n = inj₂ (n , squash m<n , p[n]-nonZero)
... | inj₂ m=n = inj₁ λ { ≡-refl → subst (NonZero ∘ p) (≡-sym m=n) p[n]-nonZero }

HasDegree⇒ZeroTailAt-suc : ∀ p {n} → HasDegree p n → ZeroTailAt p (sucℕ n)
HasDegree⇒ZeroTailAt-suc p {n} (p[n]-nonZero , deg[p]≤n) = (λ { ≡-refl → p[n]-nonZero }) , deg[p]≤n

ZeroTailAt-suc⇒HasDegree : ∀ p {n} → ZeroTailAt p (sucℕ n) → HasDegree p n
ZeroTailAt-suc⇒HasDegree p {n} (p[n]=0 , deg[p]≤n) = p[n]=0 ≡-refl , deg[p]≤n

private
    ZeroTailAt-sz-contradict : ∀ p {n} → ZeroTailAt p 0 → ZeroTailAt p (sucℕ n) → ⊥
    ZeroTailAt-sz-contradict p (_ , p[≥0]=0) (p[sn]-nonZero , _) = p[sn]-nonZero ≡-refl (p[≥0]=0 z≤n)

ZeroTailAt-fixed : ∀ p {m n} → .(ZeroTailAt p m) → .(ZeroTailAt p n) → m ≡ n
ZeroTailAt-fixed p {zeroℕ} {zeroℕ} _ _ = ≡-refl
ZeroTailAt-fixed p {zeroℕ} {sucℕ n} first-zero-at-0 first-zero-at-n = ⊥-elim-irr (ZeroTailAt-sz-contradict p first-zero-at-0 first-zero-at-n)
ZeroTailAt-fixed p {sucℕ m} {zeroℕ} first-zero-at-m first-zero-at-0 = ⊥-elim-irr (ZeroTailAt-sz-contradict p first-zero-at-0 first-zero-at-m)
ZeroTailAt-fixed p {sucℕ m} {sucℕ n} first-zero-at-m first-zero-at-n = ≡-cong sucℕ (HasDegree-fixed p (ZeroTailAt-suc⇒HasDegree p first-zero-at-m) (ZeroTailAt-suc⇒HasDegree p first-zero-at-n))

ZeroTailAt-zero⇒¬HasDegree : ∀ p → ZeroTailAt p 0 → ∀ n → ¬ HasDegree p n
ZeroTailAt-zero⇒¬HasDegree p (_ , p[≥0]=0) _ (p[n]-nonZero , _) = p[n]-nonZero (p[≥0]=0 z≤n)

-- ZeroTailAt⇒HasDegree∨HasDegree<0 : ∀ p {n} → ZeroTailAt p n → Σ ℕ (HasDegree p) ⊎ HasDegree< p 0
-- ZeroTailAt⇒HasDegree∨HasDegree<0 p {zeroℕ} (_ , p[≥0]=0) = inj₂ p[≥0]=0
-- ZeroTailAt⇒HasDegree∨HasDegree<0 p {sucℕ n} first-zero-at-sn = inj₁ (n , ZeroTailAt-suc⇒HasDegree p first-zero-at-sn)

-- HasDegree∨HasDegree<0⇒ZeroTailAt : ∀ p → Σ ℕ (HasDegree p) ⊎ HasDegree< p 0 → Σ ℕ (ZeroTailAt p)
-- HasDegree∨HasDegree<0⇒ZeroTailAt p (inj₁ (n , deg[p]=n)) = sucℕ n , HasDegree⇒ZeroTailAt-suc p deg[p]=n
-- HasDegree∨HasDegree<0⇒ZeroTailAt p (inj₂ deg[p]<0) = 0 , (λ ()) , deg[p]<0

_≈deg_ : Rel FormalSequence ℓ
p ≈deg q = Σ ℕ λ n → ZeroTailAt p n × ZeroTailAt q n

_≤deg_ : Rel FormalSequence ℓ
p ≤deg q = Σ ℕ λ n → ZeroTailAt≤ p n × ZeroTailAt≥ q n

_<deg_ : Rel FormalSequence ℓ
p <deg q = Σ ℕ λ n → ZeroTailAt≤ p n × ZeroTailAt> q n

_>deg_ = Function.flip _<deg_
_≥deg_ = Function.flip _≤deg_

infix 2 _≈deg_ _≤deg_ _≥deg_ _<deg_ _>deg_

<deg⇒≤deg : ∀ {p q} → p <deg q → p ≤deg q
<deg⇒≤deg {p} {q} (n , deg[p]<n , deg[q]≥n) = n , deg[p]<n , inj₂ deg[q]≥n

≤>deg-contradict : ∀ {p q} → p ≤deg q → p >deg q → ⊥
≤>deg-contradict {p} {q} (m , deg[p]<m , ztail[q]≥m) (n , deg[q]<n , deg[p]≥n) = <-irrefl ≡-refl (≤-<-trans m≤n m>n)
    where
        m≤n : m ≤ n
        m≤n = ZeroTailAt≤≥-degree-bind q deg[q]<n ztail[q]≥m

        m>n : m > n
        m>n = HasDegree<≥-degree-bind p deg[p]<m deg[p]≥n

-- Oops, _≈deg_ is not reflexive because knowing p ≈deg p amounts to knowing the degree of p, which we can't do.
-- (There are some formal sequences without degrees, even!)
-- We can do a little more if _≈S_ is decidable though; see ≈deg-reflexive below

≈deg-sym : Symmetric _≈deg_
≈deg-sym (n , deg[p]=n , deg[q]=n) = n , deg[q]=n , deg[p]=n

≈deg-trans : Transitive _≈deg_
≈deg-trans {p} {q} {r} (m , deg[p]=m , deg[q]=m) (n , deg[q]=n , deg[r]=n) with ZeroTailAt-fixed q deg[q]=m deg[q]=n
... | ≡-refl = m , deg[p]=m , deg[r]=n

≤deg-reflexive : _≈deg_ Relation.Binary.⇒ _≤deg_
≤deg-reflexive {p} {q} (n , ztail[p]=n , ztail[q]=n) = n , ZeroTailAt⇒ZeroTailAt≤ p ztail[p]=n , ZeroTailAt⇒ZeroTailAt≥ q ztail[q]=n

≤deg-trans : Transitive _≤deg_
≤deg-trans {p} {q} {r} (m , ztail[p]≤m , ztail[q]≥m) (n , ztail[q]≤n , ztail[r]≥n) = m , ztail[p]≤m , ZeroTailAt≥-lower r ztail[r]≥n (ZeroTailAt≤≥-degree-bind q ztail[q]≤n ztail[q]≥m)

<deg-≤deg-trans : Trans _<deg_ _≤deg_ _<deg_
<deg-≤deg-trans {p} {q} {r} (m , ztail[p]≤m , ztail[q]>m) (n , ztail[q]≤n , ztail[r]≥n) = m , ztail[p]≤m , ZeroTailAt≥-suc⇒ZeroTailAt> r (ZeroTailAt≥-lower r ztail[r]≥n m<n)
    where
        m<n : m < n
        m<n = ZeroTailAt≤>-degree-bind q ztail[q]≤n ztail[q]>m

≤deg-<deg-trans : Trans _≤deg_ _<deg_ _<deg_
≤deg-<deg-trans {p} {q} {r} (m , ztail[p]≤m , ztail[q]≥m) (n , ztail[q]≤n , ztail[r]>n) = m , ztail[p]≤m , ZeroTailAt>-lower r ztail[r]>n m≤n
    where
        m≤n : m ≤ n
        m≤n = ZeroTailAt≤≥-degree-bind q ztail[q]≤n ztail[q]≥m

<deg-irrefl : Irreflexive _≈deg_ _<deg_
<deg-irrefl p-≈deg-q p-<deg-q = ≤>deg-contradict (≤deg-reflexive (≈deg-sym p-≈deg-q)) p-<deg-q

<deg-asym : Asymmetric _<deg_
<deg-asym p-<deg-q p->deg-q = ≤>deg-contradict (<deg⇒≤deg p-<deg-q) p->deg-q

<deg-trans : Transitive _<deg_
<deg-trans p-<deg-q = ≤deg-<deg-trans (<deg⇒≤deg p-<deg-q)

<≈deg⇒≤deg : ∀ {p} {q} → p <deg q ⊎ p ≈deg q → p ≤deg q
<≈deg⇒≤deg (inj₁ p<q) = <deg⇒≤deg p<q
<≈deg⇒≤deg (inj₂ p≈q) = ≤deg-reflexive p≈q

HasDegree≥-deg≤-cong : ∀ n → CongruentProperty' _≤deg_ (λ p → HasDegree≥ p n)
HasDegree≥-deg≤-cong n {p} {q} (o , ztail[p]≤o , ztail[q]≥o) ztail[p]>n = ZeroTailAt≥-suc⇒ZeroTailAt> q (ZeroTailAt≥-lower q ztail[q]≥o n<o)
    where
        n<o : n < o
        n<o = ZeroTailAt≤>-degree-bind p ztail[p]≤o ztail[p]>n

HasDegree≥-deg≈-cong : ∀ n → CongruentProperty' _≈deg_ (λ p → HasDegree≥ p n)
HasDegree≥-deg≈-cong n p≈q = HasDegree≥-deg≤-cong n (≤deg-reflexive p≈q)

HasDegree<-deg≥-cong : ∀ n → CongruentProperty' _≥deg_ (λ p → HasDegree< p n)
HasDegree<-deg≥-cong n {p} {q} (m , ztail[q]≤m , ztail[p]≥m) ztail[p]≤n {i} n≤i = ztail[q]≤m {i} (≤-trans (ZeroTailAt≤≥-degree-bind p ztail[p]≤n ztail[p]≥m) n≤i)

HasDegree<-deg≈-cong : ∀ n → CongruentProperty' _≈deg_ (λ p → HasDegree< p n)
HasDegree<-deg≈-cong n p≈q = HasDegree<-deg≥-cong n (≤deg-reflexive (≈deg-sym p≈q))

ZeroTailAt-deg≈-cong : ∀ n → CongruentProperty' _≈deg_ (λ p → ZeroTailAt p n)
ZeroTailAt-deg≈-cong n {p} {q} (m , ztail[p]=m , ztail[q]=m) ztail[p]=n = subst (ZeroTailAt q) (ZeroTailAt-fixed p ztail[p]=m ztail[p]=n) ztail[q]=m

ZeroTailAt≥-deg≤-cong : ∀ n → CongruentProperty' _≤deg_ (λ p → ZeroTailAt≥ p n)
ZeroTailAt≥-deg≤-cong n {p} {q} (m , ztail[p]≤m , ztail[q]≥m) ztail[p]≥n = ZeroTailAt≥-lower q ztail[q]≥m (ZeroTailAt≤≥-degree-bind p ztail[p]≤m ztail[p]≥n)

ZeroTailAt≥-deg≈-cong : ∀ n → CongruentProperty' _≈deg_ (λ p → ZeroTailAt≥ p n)
ZeroTailAt≥-deg≈-cong n p≈q = ZeroTailAt≥-deg≤-cong n (≤deg-reflexive p≈q)

ZeroTailAt>-deg≤-cong : ∀ n → CongruentProperty' _≤deg_ (λ p → ZeroTailAt> p n)
ZeroTailAt>-deg≤-cong = HasDegree≥-deg≤-cong

ZeroTailAt>-deg≈-cong : ∀ n → CongruentProperty' _≈deg_ (λ p → ZeroTailAt> p n)
ZeroTailAt>-deg≈-cong = HasDegree≥-deg≈-cong

ZeroTailAt≤-deg≥-cong : ∀ n → CongruentProperty' _≥deg_ (λ p → ZeroTailAt≤ p n)
ZeroTailAt≤-deg≥-cong = HasDegree<-deg≥-cong

ZeroTailAt≤-deg≈-cong : ∀ n → CongruentProperty' _≈deg_ (λ p → ZeroTailAt≤ p n)
ZeroTailAt≤-deg≈-cong = HasDegree<-deg≈-cong

≤deg-min : ∀ p → zero ≤deg p
≤deg-min p = 0 , (λ {m} .z → refl) , inj₁ λ ()
