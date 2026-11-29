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

open import Plasmaduck.Algebra.Ring.FormalPolynomialRing using (module RawFormalPolynomial; module FormalPolynomial; module CommutativeFormalPolynomial)



module Plasmaduck.Algebra.Ring.PolynomialRing where

variable
    c ℓ : Level

module Polynomial (ring : Ring c ℓ) where
    rawRing = Ring.rawRing ring
    open Ring ring using (IsZero; NonZero; NonZero-cong; Carrier; S; HasSidedInverse) renaming (
        zero to zeroR; one to oneR; _≈_ to _≈R_; _≉_ to _≉R_; _+_ to _+R_; -_ to -R_; _*_ to _*R_; _∣_ to _∣R_; divides to dividesR;
        +-op to +R-op;
        +-cong to +R-cong;
        +-assoc to +R-assoc;
        +-comm to +R-comm;
        +-identity to +R-identity;
        neg-cong to negR-cong;
        *-cong to *R-cong;
        *-assoc to *R-assoc;
        zero-is-*-strong-absorber to zeroR-is-*R-strong-absorber;
        zero-is-*-left-absorber to zeroR-is-*R-left-absorber;
        zero-is-*-right-absorber to zeroR-is-*R-right-absorber;
        one-is-*-left-id to oneR-is-*R-left-id;
        one-is-*-right-id to oneR-is-*R-right-id;
        zero-is-+-left-id to zeroR-is-+R-left-id;
        zero-is-+-right-id to zeroR-is-+R-right-id;
        neg-zero-is-zero to negR-zeroR-is-zeroR;
        *-+-distributive to *R-+R-distributive
        )
    open IsEquivalence (S .Setoid.isEquivalence)
    open RawFormalPolynomial rawRing using () renaming (
        _≈_ to _≈'_; ≈-refl to ≈'-refl; ≈-sym to ≈'-sym; ≈-trans to ≈'-trans;
        _+_ to _+'_; -_ to -'_; _∸_ to _∸'_; _*_ to _*'_; _*-alt_ to _*'-alt_; _⋆_ to _⋆'_; _⋆-alt_ to _⋆'-alt_; _*x^_ to _*x^'_;
        zero to zero'; one to one';
        +-cong to +'-cong; ∸-cong to ∸'-cong; negate-cong to negate'-cong; *-cong to *'-cong;
        constant-polynomial to constant-polynomial'; linear-polynomial to linear-polynomial';
        evalFrom to evalFrom'
        )
    open FormalPolynomial ring using () renaming (
        *-flip to *'-flip;
        *-identity to *-identity';
        *-assoc to *-assoc';
        *-distrib-+ to *-distrib-+'
        )
    open MergeSubstitute S using (merge-local-substitute-generate; merge-substitute-generate; merge-substitute; merge-substitute-start; merge-substitute-op)
    open MergeOnSetoid S using (merge-pop-last; merge-distribute-theorem; merge-zipper-lemma)

    open import Plasmaduck.Data.PointedSequence.Formal S zeroR hiding (_≈_; ≈-refl; ≈-sym; ≈-trans; ≈-isEquivalence; zero) renaming (FormalSequence to FormalPolynomial; FormalSequenceSetoid to FormalPolynomialSetoid)
    open import Plasmaduck.Data.PointedSequence.Terminating S zeroR public using (_≈_; ≈-refl; ≈-sym; ≈-trans; ≈-eq; zero) renaming (TerminatingSequence to Polynomial; StrictSequence to StrictPolynomial; TerminatingSequenceSetoid to PolynomialSetoid)

    one : Polynomial
    one = one' , sucℕ zeroℕ , λ { {sucℕ _} _ → refl }

    infixl 5 _+_ _∸_
    infixl 6 _*_ _*-alt_
    infix 7 -_

    +-degree-bound : (p q : FormalPolynomial) {m n : ℕ} → (HasDegree< p m) → (HasDegree< q n) → HasDegree< (p +' q) (m ⊔ℕ n)
    +-degree-bound p q {m} {n} p[>m]=0 q[>n]=0 {o} m⊔n≤o = begin
        (p +' q) o      ≈⟨ refl ⟩
        p o +R q o      ≈⟨ +R-cong {p o} {zeroR} {q o} {zeroR} (p[>m]=0 (≤-trans (m≤m⊔n m n) m⊔n≤o)) (q[>n]=0 (≤-trans (m≤n⊔m m n) m⊔n≤o)) ⟩
        zeroR +R zeroR  ≈⟨ zeroR-is-+R-left-id zeroR ⟩
        zeroR           ∎
        where open import Relation.Binary.Reasoning.Setoid S

    _+_ : Polynomial → Polynomial → Polynomial
    (p , m , p[>m]=0) + (q , n , q[>n]=0) = p +' q , m ⊔ℕ n , +-degree-bound p q p[>m]=0 q[>n]=0

    neg-preserves-degree-bound : (p : FormalPolynomial) {m : ℕ} → (HasDegree< p m) → HasDegree< (-' p) m
    neg-preserves-degree-bound p p[>m]=0 {i} m≤i = begin
        -R p i      ≈⟨ negR-cong (p[>m]=0 m≤i) ⟩
        -R zeroR    ≈⟨ negR-zeroR-is-zeroR ⟩
        zeroR       ∎
        where open import Relation.Binary.Reasoning.Setoid S

    -_ : Polynomial → Polynomial
    -_ (p , m , p[>m]=0) = (λ i → -R p i) , m , neg-preserves-degree-bound p p[>m]=0

    _∸_ : Polynomial → Polynomial → Polynomial
    p ∸ q = p + - q

    *-degree-bound' : (p q : FormalPolynomial) {m n : ℕ} → (HasDegree≤ p m) → (HasDegree≤ q n) → HasDegree≤ (p *' q) (m +ℕ n)
    *-degree-bound' p q {m} {n} p[>m]=0 q[>n]=0 {i} m+n≤i = merge-carrying-lemma IsZero _+R_ (λ x y x-is-zero y-is-zero → begin
        x +R y          ≈⟨ +R-cong x-is-zero y-is-zero ⟩
        zeroR +R zeroR  ≈⟨ zeroR-is-+R-left-id zeroR ⟩
        zeroR           ∎
        ) zeroR (*-gen i) (sucℕ i) refl carry
        where
            *-gen : ℕ → ℕ → Carrier
            *-gen i j = p j *R q (i ∸ℕ j)

            split : ∀ j → (m < j) ⊎ (n < i ∸ℕ j)
            split j = <-+-split m n j (i ∸ℕ j) (≤-trans m+n≤i (≤-trans (⊔≥₁ i j) (≤-reflexive (≡-trans (≡-sym (m∸n+n≡m⊔n i j)) (+ℕ-comm (i ∸ℕ j) j)))))

            carry : (j : ℕ) → IsZero (*-gen i j)
            carry j = zeroR-is-*R-strong-absorber (case (split j) of λ {
                (inj₁ m<j) → inj₁ (p[>m]=0 m<j);
                (inj₂ n<i∸j) → inj₂ (q[>n]=0 n<i∸j)})

            open import Relation.Binary.Reasoning.Setoid S

    *-degree-bound : (p q : FormalPolynomial) {m n : ℕ} → (HasDegree< p m) → (HasDegree< q n) → HasDegree< (p *' q) (sucℕ (predℕ m +ℕ predℕ n))
    *-degree-bound p q {m} {n} p-bound q-bound = *-degree-bound' p q {predℕ m} {predℕ n} (HasDegree<⇒HasDegree≤ p {m} p-bound) (HasDegree<⇒HasDegree≤ q {n} q-bound)

    _*_ : Polynomial → Polynomial → Polynomial
    (p , m , p[>m]=0) * (q , n , q[>n]=0) = p *' q , sucℕ (predℕ m +ℕ predℕ n) , *-degree-bound p q p[>m]=0 q[>n]=0

    constant-polynomial'-degree-bound : ∀ x → HasDegree< (constant-polynomial' x) 1
    constant-polynomial'-degree-bound x {sucℕ i} 0<i = refl

    linear-polynomial'-degree-bound : ∀ x → HasDegree< (linear-polynomial' x) 2
    linear-polynomial'-degree-bound x {sucℕ zeroℕ} 2≤1 = ⊥-elim-irr (<-irrefl ≡-refl (≤-<-trans 2≤1 (s≤s (s≤s z≤n))))
    linear-polynomial'-degree-bound x {sucℕ (sucℕ i)} _ = refl

    constant-polynomial : Carrier → Polynomial
    constant-polynomial x = constant-polynomial' x , 1 , constant-polynomial'-degree-bound x

    linear-polynomial : Carrier → Polynomial
    linear-polynomial x = linear-polynomial' x , 2 , linear-polynomial'-degree-bound x

    -- linear-polynomial'-strict-degree-bound : ∀ x → ZeroTailAt (linear-polynomial' x) 2
    -- linear-polynomial'-strict-degree-bound x = (λ { ≡-refl → {!   !} }) , linear-polynomial'-degree-bound x

    _*-alt_ : Polynomial → Polynomial → Polynomial
    p@(p' , p-bound , p-high-zero) *-alt q@(q' , q-bound , q-high-zero) = p' *'-alt q' , IsBoundedDegree-cong (*'-flip p' q') ((p * q) .proj₂)

    *x^'-degree-bound : ∀ p {m} → HasDegree< p m → ∀ n → HasDegree< (p *x^' n) (n +ℕ m)
    *x^'-degree-bound p {m} p[≥m]=0 n {o} n+m≤o with o <? n
    ... | yes o<n = refl
    ... | no ¬o<n = p[≥m]=0 (begin
        m               ≡⟨ ≡-sym (m+n∸m≡n n m) ⟩
        n +ℕ m ∸ℕ n   ≤⟨ ∸-mono {n +ℕ m} {o} {n} {n} n+m≤o ≤-refl ⟩
        o ∸ℕ n          ∎)
        where open ≤-Reasoning

    _*x^_ : Polynomial → ℕ → Polynomial
    (p , m , p[>m]=0) *x^ n = p *x^' n , n +ℕ m , *x^'-degree-bound p p[>m]=0 n

    ⋆-preserves-degree-bound : ∀ p {n} → HasDegree< p n → ∀ x → HasDegree< (x ⋆' p) n
    ⋆-preserves-degree-bound p {n} p[≥n]=0 x {i} n≤i = begin
        (x ⋆' p) i  ≈⟨ refl ⟩
        x *R p i    ≈⟨ *R-cong {x} refl (p[≥n]=0 n≤i) ⟩
        x *R zeroR  ≈⟨ zeroR-is-*R-right-absorber x ⟩
        zeroR       ∎
        where open import Relation.Binary.Reasoning.Setoid S

    _⋆_ : Carrier → Polynomial → Polynomial
    x ⋆ p@(p' , m , p[≥m]=0) = x ⋆' p' , m , ⋆-preserves-degree-bound p' p[≥m]=0 x

    ⋆-alt-preserves-degree-bound : ∀ p {n} → HasDegree< p n → ∀ x → HasDegree< (x ⋆'-alt p) n
    ⋆-alt-preserves-degree-bound p {n} p[≥n]=0 x {i} n≤i = begin
        (x ⋆'-alt p) i  ≈⟨ refl ⟩
        p i *R x        ≈⟨ *R-cong (p[≥n]=0 n≤i) refl ⟩
        zeroR *R x      ≈⟨ zeroR-is-*R-left-absorber x ⟩
        zeroR           ∎
        where open import Relation.Binary.Reasoning.Setoid S

    _⋆-alt_ : Carrier → Polynomial → Polynomial
    x ⋆-alt p@(p' , m , p[≥m]=0) = x ⋆'-alt p' , m , ⋆-alt-preserves-degree-bound p' p[≥m]=0 x


    record IsMonic (p : FormalPolynomial) : Set ℓ where
        field
            degree : ℕ
            monic : p degree ≈R oneR
            bounded : HasDegree≤ p degree

        polynomial : Polynomial
        polynomial = p , sucℕ degree , bounded

        has-degree : ¬ (zeroR ≈R oneR) → HasDegree p degree
        has-degree 0≉1 = (λ p[deg]=0 → 0≉1 (trans (sym p[deg]=0) monic)) , bounded

    record MonicPolynomial : Set (c ⊔ ℓ) where
        field
            poly : FormalPolynomial
            isMonic : IsMonic poly
        open IsMonic isMonic public

    strict-leading-coefficient : StrictPolynomial → Carrier
    strict-leading-coefficient (p , k , _) = p (predℕ k)

    strict-to-monic' : (p : StrictPolynomial) → HasSidedInverse (strict-leading-coefficient p) → FormalPolynomial
    strict-to-monic' p@(p' , _) (inj₁ (x , x-is-left-inv)) = x ⋆' p'
    strict-to-monic' p@(p' , _) (inj₂ (y , y-is-right-inv)) = y ⋆'-alt p'

    strict-to-monic'-is-monic : ∀ p eq → IsMonic (strict-to-monic' p eq)
    strict-to-monic'-is-monic p@(p' , m , deg[p]=m) (inj₁ (x , x-is-left-inv)) = record {
        degree = predℕ m;
        monic = x-is-left-inv;
        bounded = λ {k} pm<k → begin
            (x ⋆' p') k     ≈⟨ refl ⟩
            x *R p' k       ≈⟨ *R-cong {x} refl (deg[p]=m .proj₂ (≤-trans (n≤spn m) pm<k)) ⟩
            x *R zeroR      ≈⟨ zeroR-is-*R-right-absorber x ⟩
            zeroR           ∎
        }
        where open import Relation.Binary.Reasoning.Setoid S
    strict-to-monic'-is-monic p@(p' , m , deg[p]=m) (inj₂ (y , y-is-right-inv)) = record {
        degree = predℕ m;
        monic = y-is-right-inv;
        bounded = λ {k} pm<k → begin
            (y ⋆'-alt p') k     ≈⟨ refl ⟩
            p' k *R y           ≈⟨ *R-cong (deg[p]=m .proj₂ (≤-trans (n≤spn m) pm<k)) refl ⟩
            zeroR *R y          ≈⟨ zeroR-is-*R-left-absorber y ⟩
            zeroR               ∎
        }
        where open import Relation.Binary.Reasoning.Setoid S

    strict-to-monic : (p : StrictPolynomial) → HasSidedInverse (strict-leading-coefficient p) → MonicPolynomial
    strict-to-monic p has-inv = record {
        poly = strict-to-monic' p has-inv;
        isMonic = strict-to-monic'-is-monic p has-inv
        }

    eval : Polynomial → Carrier → Carrier
    eval (p , n , _) x = evalFrom' p n x

    ------------------------------------
    --- Proving that it forms a ring ---
    ------------------------------------

    +-cong : Congruent₂ _≈_ _≈_ _≈_ _+_
    +-cong = +'-cong

    +-op : SetoidFunction₂ PolynomialSetoid PolynomialSetoid PolynomialSetoid
    +-op = record {
        func = _+_;
        respects = +'-cong
        }

    negate-cong : Congruent _≈_ _≈_ -_
    negate-cong = negate'-cong

    negate-op : SetoidFunction PolynomialSetoid PolynomialSetoid
    negate-op = record {
        func = -_;
        respects = negate'-cong
        }

    *-cong : Congruent₂ _≈_ _≈_ _≈_ _*_
    *-cong = *'-cong

    *-op : SetoidFunction₂ PolynomialSetoid PolynomialSetoid PolynomialSetoid
    *-op = record {
        func = _*_;
        respects = *'-cong
        }

    *-identity : Identity _≈_ _*_ one
    *-identity = *-identity' .proj₁ ∘ proj₁ , *-identity' .proj₂ ∘ proj₁

    *-assoc : Associative _≈_ _*_
    *-assoc p@(p' , _) q@(q' , _) r@(r' , _) = *-assoc' p' q' r'

    *-distrib-+ : _DistributesOver_ _≈_ _*_ _+_
    *-distrib-+ = (λ p q r → *-distrib-+' .proj₁ (p .proj₁) (q .proj₁) (r .proj₁)) , (λ p q r → *-distrib-+' .proj₂ (p .proj₁) (q .proj₁) (r .proj₁))

    PolynomialRawRing : RawRing (c ⊔ ℓ) ℓ
    PolynomialRawRing = record {
        S = PolynomialSetoid;
        +-op = +-op;
        +-inverse = negate-op;
        zero = zero;
        *-op = *-op;
        one = one
        }

    PolynomialIsRing : IsRing PolynomialRawRing
    PolynomialIsRing = record {
        +-isAbelianGroup = record {
            isGroup = record {
                id-is-left-id = λ x n → zeroR-is-+R-left-id (x .proj₁ n);
                inv-is-left-inv = λ x n → Ring.neg-is-+-left-inv ring (x .proj₁ n);
                assoc = λ x y z n → Ring.+-assoc ring (x .proj₁ n) (y .proj₁ n) (z .proj₁ n)
                };
            abelian = λ x y n → Ring.+-comm ring (x .proj₁ n) (y .proj₁ n)
            };
        one-is-*-id = *-identity;
        *-assoc = *-assoc;
        *-+-distributive = *-distrib-+
        }

    PolynomialRing : Ring (c ⊔ ℓ) ℓ
    PolynomialRing = record {
        rawRing = PolynomialRawRing;
        isRing = PolynomialIsRing
        }

    module _ (p@(p' , p-bound , high-p-zero) q@(q' , q-bound , high-q-zero) r@(r' , r-bound , high-r-zero) : Polynomial) where
        identity-lemma-helper : ∀ m n o → .(p-bound +ℕ q-bound +ℕ r-bound < sucℕ m +ℕ sucℕ n +ℕ sucℕ o) → WeakTri (p' m ≈R zeroR) (q' n ≈R zeroR) (r' o ≈R zeroR)
        identity-lemma-helper m n o bounded with <-+-split₃ p-bound q-bound r-bound (sucℕ m) (sucℕ n) (sucℕ o) bounded
        ... | cmp₁ pb<sm = cmp₁ (high-p-zero (s≤s⁻¹ pb<sm))
        ... | cmp₂ qb<sn = cmp₂ (high-q-zero (s≤s⁻¹ qb<sn))
        ... | cmp₃ rb<so = cmp₃ (high-r-zero (s≤s⁻¹ rb<so))

        identity-lemma : ∀ m n o → .(p-bound +ℕ q-bound +ℕ r-bound < sucℕ m +ℕ sucℕ n +ℕ sucℕ o) → (p' m *R q' n *R r' o) ≈R zeroR
        identity-lemma m n o bounded with identity-lemma-helper m n o bounded
        ... | cmp₁ pm=0 = zeroR-is-*R-strong-absorber (inj₁ (zeroR-is-*R-strong-absorber (inj₁ pm=0)))
        ... | cmp₂ qn=0 = zeroR-is-*R-strong-absorber (inj₁ (zeroR-is-*R-strong-absorber (inj₂ qn=0)))
        ... | cmp₃ ro=0 = zeroR-is-*R-strong-absorber (inj₂ ro=0)


module CommutativePolynomial (ring : CommutativeRing c ℓ) where
    open Polynomial (CommutativeRing.ring ring) public

    open CommutativeFormalPolynomial ring using () renaming (*-comm to *-comm')
    *-comm : Commutative _≈_ _*_
    *-comm (p' , _) (q' , _) = *-comm' p' q'

    PolynomialIsCommutativeRing : IsCommutativeRing PolynomialRawRing
    PolynomialIsCommutativeRing = record {
        +-isAbelianGroup = IsRing.+-isAbelianGroup PolynomialIsRing;
        one-is-*-left-id = *-identity .proj₁;
        *-assoc = *-assoc;
        *-+-left-distributive = *-distrib-+ .proj₁;
        *-comm = *-comm
        }

    PolynomialCommutativeRing : CommutativeRing (c ⊔ ℓ) ℓ
    PolynomialCommutativeRing = record {
        rawRing = PolynomialRawRing;
        isCommutativeRing = PolynomialIsCommutativeRing
        }
