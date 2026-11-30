open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; cong-app; refl; sym; trans; [_])
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)
open import Relation.Binary using (Setoid; Rel)
open import Relation.Unary using (Pred)
open import Relation.Nullary using (¬_; Dec; no; Recomputable)
open import Function using (_∘_; id; Bijective; Bijection)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat using (ℕ; zero; suc; pred; _≤_; _<_; _>_; _∸_; _+_)
open import Data.Nat.Properties using (≤-trans; <-≤-trans)
open import Data.List using (List; foldl; _∷_; []; _∷ʳ_; lookup; drop; _++_; reverse; reverseAcc; map)
open import Data.List.Properties using (reverse-++)
open import Data.List.Relation.Unary.All using (All)

open import Plasmaduck.SetoidExperiment.SetoidMachinery using (discrete-setoid; from-discrete-cong)
open import Plasmaduck.Util.Case using (case_of_)
open import Plasmaduck.Data.Squash using (Squash)
open import Plasmaduck.Data.Nat using (≤-recompute)
open import Plasmaduck.Data.List using (All-++)
open import Plasmaduck.Function.Bijection using (_∘-bijective_; id-bijective; bijective-is-functional)
open import Plasmaduck.Function using (_≈_)

open import Plasmaduck.Counting.Permutation.Swap using (swp; swp-involution; swp-nfunc; swp-is-bijective)
open import Plasmaduck.Counting.Permutation.Defs using (NFunc; IsNFunc; _IsNFunc-∘_; id-nfunc)


module Plasmaduck.Counting.Permutation.SwapList where

variable
    a b c : Level
    m n : ℕ


SwapList : Set
SwapList = List (ℕ × ℕ)

IsLowPair< : ℕ → (ℕ × ℕ) → Set
IsLowPair< n (i , j) = i < n × j < n

IsLowPair≤ : ℕ → (ℕ × ℕ) → Set
IsLowPair≤ n (i , j) = i ≤ n × j ≤ n

IsValidSwapList : ℕ → SwapList → Set
IsValidSwapList n l = All (IsLowPair< n) l

_IsValidSwapList-++_ :
    {n : ℕ} → {l l' : SwapList} →
    IsValidSwapList n l →
    IsValidSwapList n l' →
    IsValidSwapList n (l ++ l')
_IsValidSwapList-++_ {n = n} = All-++

IsValidSwapList-reverseAcc :
    {n : ℕ} → {l l' : SwapList} →
    IsValidSwapList n l →
    IsValidSwapList n l' →
    IsValidSwapList n (reverseAcc l l')
IsValidSwapList-reverseAcc {n} {l} {[]} l-valid All.[] = l-valid
IsValidSwapList-reverseAcc {n} {l} {x ∷ l'} l-valid (px All.∷ l'-valid) = IsValidSwapList-reverseAcc (px All.∷ l-valid) l'-valid

IsValidSwapList-reverse :
    {n : ℕ} → {l : SwapList} →
    IsValidSwapList n l →
    IsValidSwapList n (reverse l)
IsValidSwapList-reverse l-valid = IsValidSwapList-reverseAcc All.[] l-valid


IsValidSwapList-recompute : {n : ℕ} → {l : SwapList} → Recomputable (IsValidSwapList n l)
IsValidSwapList-recompute {n} {[]} is-swap-list = All.[]
IsValidSwapList-recompute {n} {(x , y) ∷ l} is-swap-list = All._∷_ (≤-recompute (all-proj₁ is-swap-list .proj₁) , ≤-recompute (all-proj₁ is-swap-list .proj₂)) (IsValidSwapList-recompute (all-proj₂ is-swap-list))
    where
        all-proj₁ : {A : Set a} {P : Pred A a} → {x : A} → {l : List A} → All P (x ∷ l) → P x
        all-proj₁ (All._∷_ px l-all) = px

        all-proj₂ : {A : Set a} {P : Pred A a} → {x : A} → {l : List A} → All P (x ∷ l) → All P l
        all-proj₂ (All._∷_ px l-all) = l-all
        -- you can only do this unpacking for irrelevant args within irrelevant contexts, of course,
        -- but why can't you allow unpacking and just mark the sub arguments as irrelevant?

IsValidSwapList-incr : {m : ℕ} {l : SwapList} → (l-valid : IsValidSwapList m l) → {n : ℕ} (m≤n : m ≤ n) → IsValidSwapList n l
IsValidSwapList-incr {l = []} All.[] m≤n = All.[]
IsValidSwapList-incr {l = (x , y) ∷ l} ((x<m , y<m) All.∷ l-valid) m≤n = (<-≤-trans x<m m≤n , <-≤-trans y<m m≤n) All.∷ IsValidSwapList-incr l-valid m≤n

-- Generally, you should probably cart around a SwapList and an irrelevant IsValidSwapList, rather than using ValidSwapList directly
ValidSwapList : ℕ → Set
ValidSwapList n = Σ SwapList (Squash ∘ IsValidSwapList n)

swap-with-things : (ℕ → ℕ) → SwapList → ℕ → ℕ
swap-with-things = foldl {A = ℕ → ℕ} {B = ℕ × ℕ} (λ acc (i , j) → swp i j ∘ acc)

swap-with-list : SwapList → ℕ → ℕ
swap-with-list l k = swap-with-things id l k

IsSwapDecomposition : (ℕ → ℕ) → SwapList → Set
IsSwapDecomposition p l = ∀ k → swap-with-list l k ≡ p k

SwapDecomposition : (ℕ → ℕ) → Set
SwapDecomposition p = Σ SwapList (IsSwapDecomposition p)

swap-pop-func :
    (start : ℕ → ℕ)
    (l : SwapList) →
    swap-with-things start l ≡ swap-with-things id l ∘ start
swap-pop-func start [] = refl
swap-pop-func start (ij@(i , j) ∷ l) =
    swap-with-things start (ij ∷ l)             ≡⟨⟩
    swap-with-things (swp i j ∘ start) l        ≡⟨ swap-pop-func (swp i j ∘ start) l ⟩
    (swap-with-things id l ∘ swp i j ∘ start)   ≡⟨ cong (_∘ start) (sym (swap-pop-func (swp i j) l)) ⟩
    (swap-with-things id (ij ∷ l) ∘ start)      ∎
    where open ≡-Reasoning

swap-pop-initial :
    (start : ℕ → ℕ)
    (l : SwapList) →
    (i j : ℕ) →
    swap-with-things start ((i , j) ∷ l) ≡ (swap-with-things id l ∘ swp i j ∘ start)
swap-pop-initial start l i j = swap-pop-func (swp i j ∘ start) l

swap-with-things-nfunc :
    (f : ℕ → ℕ) → IsNFunc n f →
    (l : SwapList) → IsValidSwapList n l →
    IsNFunc n (swap-with-things f l)
swap-with-things-nfunc f f-nfunc [] l-valid = f-nfunc
swap-with-things-nfunc {n = n} f f-nfunc ((x , y) ∷ l) ((x<n , y<n) All.∷ l-valid) = swap-with-things-nfunc {n} (swp x y ∘ f) ((swp-nfunc x<n y<n) IsNFunc-∘ f-nfunc) l l-valid

swap-with-list-nfunc :
    (l : SwapList) → IsValidSwapList n l →
    IsNFunc n (swap-with-list l)
swap-with-list-nfunc l l-valid = swap-with-things-nfunc id id-nfunc l l-valid

++-swap-split :
    (start : ℕ → ℕ)
    (l₁ l₂ : SwapList) →
    swap-with-things start (l₁ ++ l₂) ≡ swap-with-list l₂ ∘ swap-with-things start l₁
++-swap-split start [] l₂ = swap-pop-func start l₂
++-swap-split start ((x , y) ∷ l₁) l₂ =
    swap-with-things start (((x , y) ∷ l₁) ++ l₂)               ≡⟨⟩
    swap-with-things (swp x y ∘ start) (l₁ ++ l₂)               ≡⟨ ++-swap-split (swp x y ∘ start) l₁ l₂ ⟩
    swap-with-list l₂ ∘ swap-with-things (swp x y ∘ start) l₁   ≡⟨⟩
    swap-with-list l₂ ∘ swap-with-things start ((x , y) ∷ l₁)   ∎
    where open ≡-Reasoning

swap-with-list-reverse-is-right-inverse : (l : SwapList) (k : ℕ) → (swap-with-list l ∘ swap-with-list (reverse l)) k ≡ k
swap-with-list-reverse-is-right-inverse [] k = refl
swap-with-list-reverse-is-right-inverse (x ∷ l) k =
    (swap-with-list (x ∷ l) ∘ swap-with-list (reverse (x ∷ l))) k                                           ≡⟨⟩
    (swap-with-list ((x ∷ []) ++ l) ∘ swap-with-list (reverse ((x ∷ []) ++ l))) k                           ≡⟨ cong (λ q → (swap-with-list ((x ∷ []) ++ l) ∘ swap-with-list q) k) (reverse-++ (x ∷ []) l) ⟩
    (swap-with-list ((x ∷ []) ++ l) ∘ swap-with-list (reverse l ++ (x ∷ []))) k                             ≡⟨ cong-app (cong (_∘ swap-with-list (reverse l ++ (x ∷ []))) (++-swap-split id (x ∷ []) l)) k ⟩
    (swap-with-list l ∘ swap-with-list (x ∷ []) ∘ swap-with-list (reverse l ++ (x ∷ []))) k                 ≡⟨ cong-app (cong ((swap-with-list l ∘ swap-with-list (x ∷ [])) ∘_) (++-swap-split id (reverse l) (x ∷ []))) k ⟩
    (swap-with-list l ∘ swap-with-list (x ∷ []) ∘ swap-with-list (x ∷ []) ∘ swap-with-list (reverse l)) k   ≡⟨ cong (swap-with-list l) (swp-involution (x .proj₁) (x .proj₂) (swap-with-list (reverse l) k)) ⟩
    (swap-with-list l ∘ swap-with-list (reverse l)) k                                                       ≡⟨ swap-with-list-reverse-is-right-inverse l k ⟩
    k                                                                                                  ∎
    where open ≡-Reasoning

-- this is horrendous
swap-with-list-bijective : (l : SwapList) → Bijective _≡_ _≡_ (swap-with-list l)
swap-with-list-bijective [] = id-bijective
swap-with-list-bijective ((i , j) ∷ l) =
    bijective-is-functional
        {A-setoid = discrete-setoid ℕ}
        {B-setoid = discrete-setoid ℕ}
        {f = record {func = f; respects = from-discrete-cong disc-n f}}
        {g = record {func = g; respects = from-discrete-cong disc-n g}}
        (cong-app (sym (swap-pop-initial id l i j)))
        (_∘-bijective_ {s₁ = disc-n} {s₂ = disc-n} {s₃ = disc-n}
            {g = swap-with-list l} (swap-with-list-bijective l)
            {f = swp i j} (swp-is-bijective i j)
        )
    where
        disc-n = discrete-setoid ℕ
        f = swap-with-list l ∘ swp i j
        g = swap-with-list ((i , j) ∷ l)
