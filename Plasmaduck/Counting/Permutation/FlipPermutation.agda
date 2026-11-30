open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; _≗_; cong; cong-app; refl; sym; trans; [_])
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)
open import Relation.Binary using (Setoid; Rel)
open import Relation.Nullary using (¬_; Dec; no)
open import Function using (_∘_; ∣_⟩-_; id; Bijection)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat using (ℕ; zero; suc; pred; _≤_; _<_; _>_; z≤n; _∸_; _+_)
open import Data.Nat.Properties using (≤-isDecTotalOrder)
open import Data.List using (List; foldl; _∷_; []; _∷ʳ_; lookup; drop; _++_; reverse; map; concat)
open import Data.List.Properties using (foldl-map; foldl-cong; concat-map; map-∘; reverse-map; map-cong; reverse-involutive)
open import Data.List.Relation.Unary.All using (All)

open import Plasmaduck.SetoidExperiment.SetoidMachinery using (discrete-setoid; discrete-function-setoid)
open import Plasmaduck.Util.Case using (case_of_)
open import Plasmaduck.Data.Nat using (n<sn)
open import Plasmaduck.Data.List using (foldl-concat; foldl-reverse'; foldl-reverse; foldl-map-cong; All-concat; All-map)
open import Plasmaduck.Data.Product using (uncurry; curry)
open import Plasmaduck.Function.Properties using (Congruent₂; Identity)

open import Plasmaduck.Counting.Permutation.Swap using (swp)
open import Plasmaduck.Counting.Permutation.SwapPermutation as SwapPermutation using ()
open import Plasmaduck.Counting.Permutation.Defs using (IsNFunc; IsNFuncPermutation)
open import Plasmaduck.Counting.Permutation.SwapList using (SwapList; IsLowPair<; swap-with-list)
open import Plasmaduck.Counting.Permutation.FlipList using (FlipList; IsValidFlipList; flip-swap-list; flip-swap-list-is-valid; flip-swap-using-list; flip; flip-swap-list-is-swap-decomposition)



module Plasmaduck.Counting.Permutation.FlipPermutation where

variable
    a b c α β γ : Level

open import Plasmaduck.Counting.Permutation.SwapSort ≤-isDecTotalOrder using (module SwapDecomposition)
open SwapDecomposition using (partial-decomposition; partial-decomposition-valid)


decompose-permutation : ℕ → (ℕ → ℕ) → FlipList
decompose-permutation n f = concat (map (uncurry flip-swap-list) (SwapPermutation.decompose-inverse n f))

decompose-permutation-valid : (n : ℕ) → (f : ℕ → ℕ) → IsValidFlipList n (decompose-permutation n f)
decompose-permutation-valid zero f = All.[]
decompose-permutation-valid n@(suc n') f = All-concat {l = map (uncurry flip-swap-list) (SwapPermutation.decompose-inverse n f)} (All-map (uncurry flip-swap-list) (IsLowPair< n) (All (λ q → suc q < n)) (λ (x , y) (x<n , y<n) → flip-swap-list-is-valid n x y x<n y<n) {l = partial-decomposition f n' []} (partial-decomposition-valid f n' n<sn [] All.[]))

is-permutation-decomposition :
    (n : ℕ) →
    (f : ℕ → ℕ) →
    IsNFuncPermutation n f →
    f ≗ flip-swap-using-list (decompose-permutation n f)
is-permutation-decomposition zero f f-perm k = f-perm .proj₁ .proj₂ {k} z≤n
is-permutation-decomposition n@(suc n') f f-perm k =
    f k                                                                 ≡⟨ sym (SwapPermutation.is-permutation-decomposition {n} f f-perm k) ⟩
    swap-with-list decompose-f k                                        ≡⟨⟩
    foldl (λ acc (i , j) → swp i j ∘ acc) id decompose-f k              ≡⟨ cong-app ((foldl-cong {f = λ acc (i , j) → swp i j ∘ acc} {∣ Function.flip _∘'_ ⟩- uncurry swp} (λ x y → refl) id) decompose-f) k ⟩
    foldl (∣ Function.flip _∘'_ ⟩- uncurry swp) id decompose-f k        ≡⟨ sym (cong-app (foldl-map (Function.flip _∘'_) (uncurry swp) id decompose-f) k) ⟩
    foldl (Function.flip _∘'_) id (map (uncurry swp) decompose-f) k     ≡⟨ foldl-reverse' f-setoid {_∘'_} ∘-cong ∘-id (λ _ _ _ _ → refl) (map (uncurry swp) decompose-f) k ⟩
    foldl _∘'_ id (reverse (map (uncurry swp) decompose-f)) k           ≡⟨ cong (λ q → foldl _∘'_ id q k) (sym (reverse-map (uncurry swp) decompose-f)) ⟩
    foldl _∘'_ id (map (uncurry swp) (reverse decompose-f)) k           ≡⟨ cong (λ q → foldl _∘'_ id (map (uncurry swp) q) k) (reverse-involutive invert-decompose-f) ⟩
    foldl _∘'_ id (map (uncurry swp) invert-decompose-f) k              ≡⟨ foldl-map-cong f-setoid f-setoid (discrete-setoid (ℕ × ℕ)) {_∘'_} ∘-cong id (uncurry swp) alt-swp (λ { {ij} refl k → swp-via-flip ij k }) invert-decompose-f k ⟩
    foldl _∘'_ id (map (foldl _∘'_ id ∘ map flip ∘ (uncurry flip-swap-list)) invert-decompose-f) k              ≡⟨ cong (λ q → foldl _∘'_ id q k) (map-∘ {g = foldl _∘'_ id ∘ map flip} {uncurry flip-swap-list} invert-decompose-f) ⟩
    foldl _∘'_ id (map (foldl _∘'_ id ∘ map flip) (map (uncurry flip-swap-list) invert-decompose-f)) k          ≡⟨ cong (λ q → foldl _∘'_ id q k) (map-∘ {g = foldl _∘'_ id} {map flip} (map (uncurry flip-swap-list) invert-decompose-f)) ⟩
    foldl _∘'_ id (map (foldl _∘'_ id) (map (map flip) (map (uncurry flip-swap-list) invert-decompose-f))) k    ≡⟨ foldl-concat f-setoid {_∘'_} ∘-cong {Function.id} ∘-id (λ _ _ _ _ → refl) (map (map flip) ((map (uncurry flip-swap-list) invert-decompose-f))) k ⟩
    foldl _∘'_ id (concat (map (map flip) ((map (uncurry flip-swap-list) invert-decompose-f)))) k               ≡⟨ cong (λ q → foldl _∘'_ id q k) (concat-map {f = flip} ((map (uncurry flip-swap-list) invert-decompose-f))) ⟩
    foldl _∘'_ id (map flip (concat (map (uncurry flip-swap-list) invert-decompose-f))) k                       ≡⟨ cong-app (foldl-map _∘'_ flip id (concat (map (uncurry flip-swap-list) invert-decompose-f))) k ⟩
    foldl (∣ _∘'_ ⟩- flip) id (concat (map (uncurry flip-swap-list) invert-decompose-f)) k                      ≡⟨⟩
    flip-swap-using-list (decompose-permutation n f) k                                                          ∎
    where
        open ≡-Reasoning

        invert-decompose-f : SwapList
        invert-decompose-f = SwapPermutation.decompose-inverse n f

        decompose-f = reverse invert-decompose-f

        _∘'_ = λ g f → g ∘ f

        f-setoid = discrete-function-setoid ℕ ℕ
        open Setoid f-setoid using (_≈_)

        ∘-cong : Congruent₂ _≈_ _≈_ _≈_ _∘'_
        ∘-cong {g₁} {g₂} {f₁} {f₂} g₁≈g₂ f₁≈f₂ x = trans (cong g₁ (f₁≈f₂ x)) (g₁≈g₂ (f₂ x))

        ∘-id : Identity _≈_ _∘'_ Function.id
        ∘-id = (λ x x₁ → refl) , (λ x x₁ → refl)

        alt-swp = foldl _∘'_ id ∘ map flip ∘ uncurry flip-swap-list

        swp-via-flip : ∀ ij k → uncurry swp ij k ≡ alt-swp ij k
        swp-via-flip (i , j) k =
            uncurry swp (i , j) k                                                                   ≡⟨⟩
            swp i j k                                                                               ≡⟨ sym (flip-swap-list-is-swap-decomposition i j k) ⟩
            flip-swap-using-list (flip-swap-list i j) k                                             ≡⟨⟩
            foldl (∣ _∘'_ ⟩- flip) id (flip-swap-list i j) k                       ≡⟨ cong-app (sym (foldl-map _∘'_ flip id (flip-swap-list i j))) k ⟩
            foldl _∘'_ id (map flip (flip-swap-list i j)) k                        ≡⟨⟩
            (foldl _∘'_ id ∘ map flip ∘ uncurry flip-swap-list) (i , j) k          ∎
