import Mathlib

/- Public statements for review. The propositions below are definitions.
   Compiling this file checks the wording. It does not certify the propositions. -/
namespace MolsReview
open Equiv Finset

abbrev R := Fin 100
abbrev I := Fin 5
abbrev S := Fin 10
abbrev Table := R → I → S

def Valid (X : Table) : Prop :=
  ∀ i j, i ≠ j → Function.Bijective (fun t => (X t i, X t j))

def relabel (X : Table) (σ : Perm I) (π : I → Perm S) : Table :=
  fun t i => π i (X t (σ i))

def Normal (Y : Table) (b c : Perm S) : Prop :=
  Equiv.Perm.sign b = 1 ∧ Equiv.Perm.sign c = 1 ∧
  (∀ t, Y t 0 = 0 → Y t 2 = Y t 1 ∧ Y t 3 = Y t 1 ∧ Y t 4 = Y t 1) ∧
  (∀ t, Y t 1 = 0 → Y t 2 = Y t 0 ∧ Y t 3 = b (Y t 0) ∧ Y t 4 = c (Y t 0))

def Free (b : Perm S) : Prop := ∀ x, b (b x) = x → b x = x

def Good (X : Table) : Prop :=
  ∃ (σ : Perm I) (π : I → Perm S) (b c : Perm S),
    Normal (relabel X σ π) b c ∧ (Free b ∨ Free c ∨ Free (b.symm.trans c))

/-- Count pairs of row and column permutations. The symbol maps are witnesses. -/
def Symmetry (X : Table) :=
  {g : Perm R × Perm I // ∃ p : I → Perm S, ∀ t i, X (g.1 t) (g.2 i) = p i (X t i)}

/-- A. Only a counterexample is subject to this bound. -/
def SymmetryBound : Prop :=
  ∀ X : Table, Valid X → ¬ Good X → Nat.card (Symmetry X) ≤ 3

/-- B. The five selected columns are distinct. Two are fixed as columns,
    with symbol permutations p and q. The other three rotate. -/
def Rotation (Y : Table) (r : Perm R) (i j k l d : I) (p q : Perm S) : Prop :=
  Valid Y ∧
  (d ≠ i ∧ d ≠ j ∧ d ≠ k ∧ d ≠ l ∧ i ≠ j ∧ i ≠ k ∧ i ≠ l ∧
    j ≠ k ∧ j ≠ l ∧ k ≠ l) ∧
  r ^ 3 = 1 ∧ p ^ 3 = 1 ∧ q ^ 3 = 1 ∧
  (∀ t, Y (r t) i = p (Y t i)) ∧ (∀ t, Y (r t) j = q (Y t j)) ∧
  (∀ t, Y (r t) l = Y t k) ∧ (∀ t, Y (r t) d = Y t l) ∧
  (∀ t, Y (r t) k = Y t d)

def Blocks (f n : ℕ) : Prop :=
  ∀ (Y : Table) (r : Perm R) (i j k l d : I) (p q : Perm S),
    Rotation Y r i j k l d p q →
    (univ.filter (fun x : S => p x = x)).card = 1 →
    (univ.filter (fun x : S => q x = x)).card = f →
    let M := univ.filter fun t => p (Y t i) ≠ Y t i ∧ q (Y t j) ≠ Y t j
    let e := fun t => (Y t k, Y t l)
    let tile := fun t => ({t, r t, r (r t)} : Finset R).image e
    let C := M.image tile
    (M.image e).card = n * 3 ∧ C.card = n ∧ (∀ b ∈ C, b.card = 3) ∧
    (↑C : Set (Finset (S × S))).PairwiseDisjoint id ∧ C.biUnion id = M.image e ∧
    ∀ t ∈ M, tile t = {(Y t k, Y t l), (Y t l, Y t d), (Y t d, Y t k)}

def RotationBlocks : Prop := Blocks 4 18 ∧ Blocks 1 27

/-- C. Prior observation by Relestic in discussion 10561.
    Each symbol may use its own second direction and relabelling. -/
def TenOrigins : Prop :=
  ∀ X : Table, Valid X →
    ∃ (i : I) (t : S → R), Function.Injective t ∧ ∀ a, X (t a) i = a ∧
      ∃ (σ : Perm I) (π : I → Perm S) (b c : Perm S), σ 0 = i ∧
        relabel X σ π (t a) 0 = 0 ∧ relabel X σ π (t a) 1 = 0 ∧
        Normal (relabel X σ π) b c

/-- D. A valid array with exactly three full symmetries satisfies the target. -/
def OrderThree : Prop :=
  ∀ X : Table, Valid X → Nat.card (Symmetry X) = 3 → Good X

/-- E. The full group of a counterexample has order one or two. -/
def CounterexampleOrders : Prop :=
  ∀ X : Table, Valid X → ¬ Good X →
    Nat.card (Symmetry X) = 1 ∨ Nat.card (Symmetry X) = 2

/-- F. A counterexample has trivial kernel on the five columns. -/
def FaithfulOnColumns : Prop :=
  ∀ X : Table, Valid X → ¬ Good X → ∀ r : Perm R,
    (∃ p : I → Perm S, ∀ t i, X (r t) i = p i (X t i)) → r = 1

/-- Only these three coordinates are required to be preserved. -/
def Autotopies (X : Table) (i j k : I) :=
  {a : Perm S × Perm S × Perm S // ∃ u : Perm R, ∀ t,
    X (u t) i = a.1 (X t i) ∧ X (u t) j = a.2.1 (X t j) ∧ X (u t) k = a.2.2 (X t k)}

def Paratopies (X : Table) (i j k : I) :=
  {u : Perm R × Perm (Fin 3) // ∃ a : Fin 3 → Perm S, ∀ t z,
    X (u.1 t) (![i,j,k] (u.2 z)) = a z (X t (![i,j,k] z))}

/-- G. Every three-column projection of a valid five-column array obeys
    the paired bounds. No failure of the target is assumed here. -/
def ProjectionOrders : Prop :=
  ∀ X : Table, Valid X → ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
    let m := Nat.card (Autotopies X i j k)
    let n := Nat.card (Paratopies X i j k)
    (m ∣ 4 ∧ n ∣ 24) ∨ (m = 3 ∧ n ∣ 18)

end MolsReview
