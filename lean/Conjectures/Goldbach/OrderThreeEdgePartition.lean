import Mathlib

/- A finite set with a fixed-point-free cubic action and injective edge labels.
   A loop is permitted. Distinctness is a condition on edges, not vertices. -/
namespace Conjectures.Goldbach.OrderThreeEdgePartition_aux
open Equiv Finset

variable {T S : Type*} [DecidableEq T] [DecidableEq S]

def orbit (r : Perm T) (t : T) : Finset T := {t, r t, r (r t)}

def tile (r : Perm T) (e : T → S × S) (t : T) := (orbit r t).image e

lemma orbit_same {r : Perm T} (hr : r ^ 3 = 1) {t u : T} (hu : u ∈ orbit r t) :
    orbit r u = orbit r t := by
  have hc : r (r (r t)) = t := by
    have h := congrArg (fun a : Perm T => a t) hr
    simpa [pow_succ, pow_zero, Perm.mul_apply] using h
  have hs : orbit r (r t) = orbit r t := by
    ext v
    simp only [orbit, mem_insert, mem_singleton, hc]
    tauto
  simp only [orbit, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · rfl
  · exact hs
  · rw [← hs]
    ext v
    simp only [orbit, mem_insert, mem_singleton, hc]
    tauto

/-- Consecutive edges fit end to start, including the last and first. -/
lemma directed {r : Perm T} {e : T → S × S} (hr : r ^ 3 = 1)
    (h : ∀ t, (e (r t)).2 = (e t).1) (t : T) :
    tile r e t = {((e t).1, (e t).2), ((e t).2, (e (r t)).1), ((e (r t)).1, (e t).1)} := by
  have hc : r (r (r t)) = t := by
    have a := congrArg (fun u : Perm T => u t) hr
    simpa [pow_succ, pow_zero, Perm.mul_apply] using a
  have hx := h (r (r t))
  rw [hc] at hx
  have h1 : e (r t) = ((e (r t)).1, (e t).1) := Prod.ext rfl (h t)
  have h2 : e (r (r t)) = ((e t).2, (e (r t)).1) := Prod.ext hx.symm (h (r t))
  ext p
  simp only [tile, orbit, image_insert, image_singleton, Prod.mk.eta, mem_insert, mem_singleton]
  rw [← h2, ← h1]
  tauto

end Conjectures.Goldbach.OrderThreeEdgePartition_aux

open Equiv Finset Conjectures.Goldbach.OrderThreeEdgePartition_aux

/-- An invariant finite set of moving points gives an exact decomposition of
    its edge labels into directed closed walks of length three. -/
theorem Conjectures.Goldbach.OrderThreeEdgePartition
    {T S : Type*} [DecidableEq T] [DecidableEq S] (M : Finset T) (r : Perm T)
    (e : T → S × S) (hr : r ^ 3 = 1) (hinj : Function.Injective e)
    (stable : ∀ t ∈ M, r t ∈ M) (moves : ∀ t ∈ M, r t ≠ t)
    (link : ∀ t, (e (r t)).2 = (e t).1) :
    let C := M.image (tile r e)
    M.card = C.card * 3 ∧
    (∀ b ∈ C, b.card = 3 ∧ ∃ x y z : S, b = {(x, y), (y, z), (z, x)}) ∧
    (↑C : Set (Finset (S × S))).PairwiseDisjoint id ∧ C.biUnion id = M.image e := by
  intro C
  have hthree : ∀ b ∈ C, b.card = 3 ∧ ∃ x y z : S, b = {(x, y), (y, z), (z, x)} := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
    refine ⟨?_, _, _, _, directed hr link t⟩
    have h1 := moves t ht
    have h2 := moves (r t) (stable t ht)
    have h3 : r (r t) ≠ t := by
      intro h
      have hc := congrArg (fun a : Perm T => a t) hr
      have eq : r (r (r t)) = t := by simpa [pow_succ, pow_zero, Perm.mul_apply] using hc
      rw [h] at eq
      exact h1 eq
    rw [tile, card_image_of_injective _ hinj]
    simp [orbit, h1.symm, h2.symm, h3.symm]
  have hd : (↑C : Set (Finset (S × S))).PairwiseDisjoint id := by
    intro a ha b hb hab
    obtain ⟨t, _, rfl⟩ := mem_image.mp (show a ∈ C from ha)
    obtain ⟨u, _, rfl⟩ := mem_image.mp (show b ∈ C from hb)
    apply disjoint_left.mpr
    intro x xt xu
    obtain ⟨v, hv, ev⟩ := mem_image.mp xt
    obtain ⟨w, hw, ew⟩ := mem_image.mp xu
    have eq : v = w := hinj (ev.trans ew.symm)
    subst w
    apply hab
    rw [tile, tile, ← orbit_same hr hv, ← orbit_same hr hw]
  have hu : C.biUnion id = M.image e := by
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hx
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
      obtain ⟨u, hu, hux⟩ := mem_image.mp hxb
      refine mem_image.mpr ⟨u, ?_, hux⟩
      simp only [orbit, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ht
      · exact stable _ ht
      · exact stable _ (stable _ ht)
    · intro hx
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨tile r e t, mem_image_of_mem _ ht,
        mem_image_of_mem _ (show t ∈ orbit r t by simp [orbit])⟩
  refine ⟨?_, hthree, hd, hu⟩
  calc
    M.card = (M.image e).card := (card_image_of_injective M hinj).symm
    _ = (C.biUnion id).card := congrArg Finset.card hu.symm
    _ = C.card * 3 := by
      rw [card_biUnion hd]
      exact sum_const_nat fun b hb => (hthree b hb).1
