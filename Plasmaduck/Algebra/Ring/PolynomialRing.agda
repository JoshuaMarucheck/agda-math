open import Level using (Level; _⊔_)
open import Relation.Binary.PropositionalEquality using (inspect; [_]; _≡_) renaming (refl to ≡-refl; sym to ≡-sym; trans to ≡-trans)
open import Relation.Binary using (Setoid; Rel; Decidable; IsEquivalence)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Function using (_∘_; Congruent)
open import Data.Empty using (⊥; ⊥-elim; ⊥-elim-irr)
open import Data.Product using (_,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Nat using (ℕ; _>_; _<_; _≤_; _≥_; _<?_; z≤n; s≤s; s≤s⁻¹) renaming (zero to zeroℕ; suc to sucℕ; pred to predℕ; _+_ to _+ℕ_; _∸_ to _∸ℕ_; _⊔_ to _⊔ℕ_)
open import Data.Nat.Properties using (≤-refl; ≤-reflexive; ≤-trans; ∸-mono; m+n∸m≡n; m≤m⊔n; m≤n⊔m; <-irrefl; module ≤-Reasoning) renaming (+-comm to +ℕ-comm)

open import Plasmaduck.SetoidExperiment.SetoidMachinery using (SetoidFunction₂; SetoidFunction)
open import Plasmaduck.Function.Properties using (Congruent₂; Associative; Commutative; Identity; _DistributesOver_)
open import Plasmaduck.Relation.OrderHelpers using (WeakTri; cmp₁; cmp₂; cmp₃)
open import Plasmaduck.Data.Nat using (≤-<-trans; n≤spn; <-+-split; <-+-split₃; m∸n+n≡m; m∸n+n≡m⊔n; ⊔≥₁)
open import Plasmaduck.Fold.Nat.Merge using (merge; merge-carrying-lemma)
open import Plasmaduck.Algebra.Ring.Defs using (Ring; RawRing; IsRing; IsCommutativeRing; CommutativeRing)
open import Plasmaduck.Algebra.Group.Defs using (Group)
open import Plasmaduck.Util.Case using (case_of_; inspect-case_of_)

open import Plasmaduck.Algebra.Ring.FormalPolynomialRing using (module RawFormalPolynomial; module FormalPolynomial; module CommutativeFormalPolynomial)



module Plasmaduck.Algebra.Ring.PolynomialRing where

variable
    c ℓ : Level

module Polynomial (ring : Ring c ℓ) where
    rawRing = Ring.rawRing ring
    open Ring ring using (IsZero; Carrier; S; HasSidedInverse) renaming (
        zero to zeroR; one to oneR; _≈_ to _≈R_; _+_ to _+R_; -_ to -R_; _*_ to _*R_;
        +-cong to +R-cong;
        neg-cong to negR-cong;
        *-cong to *R-cong;
        zero-is-*-strong-absorber to zeroR-is-*R-strong-absorber;
        zero-is-*-left-absorber to zeroR-is-*R-left-absorber;
        zero-is-*-right-absorber to zeroR-is-*R-right-absorber;
        zero-is-+-left-id to zeroR-is-+R-left-id;
        neg-zero-is-zero to negR-zeroR-is-zeroR
        )
    open IsEquivalence (S .Setoid.isEquivalence)
    open RawFormalPolynomial rawRing using () renaming (
        _+_ to _+'_; -_ to -'_; _*_ to _*'_; _*-alt_ to _*'-alt_; _⋆_ to _⋆'_; _⋆-alt_ to _⋆'-alt_; _*x^_ to _*x^'_;
        one to one';
        +-cong to +'-cong; negate-cong to negate'-cong; *-cong to *'-cong;
        constant-polynomial to constant-polynomial'; linear-polynomial to linear-polynomial';
        evalFrom to evalFrom'
        )
    open FormalPolynomial ring using () renaming (
        *-flip to *'-flip;
        *-identity to *-identity';
        *-assoc to *-assoc';
        *-distrib-+ to *-distrib-+'
        )

    open import Plasmaduck.Data.PointedSequence.Formal S zeroR renaming (FormalSequence to FormalPolynomial) hiding (_≈_; ≈-refl; ≈-sym; ≈-trans; ≈-isEquivalence; zero; FormalSequenceSetoid)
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

