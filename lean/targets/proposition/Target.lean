import Mathlib

abbrev SwitchedSSEPTarget.Configuration (L N : ℕ) := Fin L → Fin N

def SwitchedSSEPTarget.adjacentMove {L N : ℕ} (i : Fin L) (hi : i.1 + 1 < L)
    (x : SwitchedSSEPTarget.Configuration L N) : SwitchedSSEPTarget.Configuration L N :=
  x ∘ Equiv.swap i ⟨i.1 + 1, hi⟩

def SwitchedSSEPTarget.lastSite {L : ℕ} (hL : 1 < L) : Fin L :=
  ⟨L - 1, Nat.sub_lt (Nat.zero_lt_of_lt hL) (by omega)⟩

def SwitchedSSEPTarget.firstSite {L : ℕ} (hL : 1 < L) : Fin L :=
  ⟨0, Nat.zero_lt_of_lt hL⟩

def SwitchedSSEPTarget.boundaryMove {L N : ℕ} (hL : 1 < L) (s : Equiv.Perm (Fin N))
    (x : SwitchedSSEPTarget.Configuration L N) : SwitchedSSEPTarget.Configuration L N := fun i =>
  if i = SwitchedSSEPTarget.firstSite hL then s⁻¹ (x (SwitchedSSEPTarget.lastSite hL))
  else if i = SwitchedSSEPTarget.lastSite hL then s (x (SwitchedSSEPTarget.firstSite hL))
  else x i

def SwitchedSSEPTarget.moveRelation {L N : ℕ} (hL : 1 < L) (s : Equiv.Perm (Fin N))
    (x y : SwitchedSSEPTarget.Configuration L N) : Prop :=
  (∃ i : Fin L, ∃ hi : i.1 + 1 < L, y = SwitchedSSEPTarget.adjacentMove i hi x) ∨
    y = SwitchedSSEPTarget.boundaryMove hL s x

noncomputable def SwitchedSSEPTarget.sector {L N : ℕ} (hL : 1 < L) (s : Equiv.Perm (Fin N))
    (x : SwitchedSSEPTarget.Configuration L N) : Finset (SwitchedSSEPTarget.Configuration L N) :=
  by
    classical
    exact Finset.univ.filter (fun y => Relation.EqvGen (SwitchedSSEPTarget.moveRelation hL s) x y)

def SwitchedSSEPTarget.unionMoveRelation {L N : ℕ} (hL : 1 < L) (f g : Equiv.Perm (Fin N))
    (x y : SwitchedSSEPTarget.Configuration L N) : Prop :=
  SwitchedSSEPTarget.moveRelation hL f x y ∨ SwitchedSSEPTarget.moveRelation hL g x y

def SwitchedSSEPTarget.unionConnected {L N : ℕ} (hL : 1 < L)
    (f g : Equiv.Perm (Fin N)) : Prop :=
  ∀ x y, Relation.EqvGen (SwitchedSSEPTarget.unionMoveRelation hL f g) x y

noncomputable def SwitchedSSEPTarget.sectorsOf {L N : ℕ} (hL : 1 < L) (s : Equiv.Perm (Fin N)) :
    Set (Finset (SwitchedSSEPTarget.Configuration L N)) :=
  Set.range (SwitchedSSEPTarget.sector hL s)

noncomputable def SwitchedSSEPTarget.alternatingSectorReach {L N : ℕ} (hL : 1 < L)
    (f g : Equiv.Perm (Fin N)) (start : Bool)
    (C : Finset (SwitchedSSEPTarget.Configuration L N)) :
    ℕ → Set (Finset (SwitchedSSEPTarget.Configuration L N))
  | 0 => {C}
  | k + 1 =>
      {D | D ∈ SwitchedSSEPTarget.sectorsOf hL (if start = (k % 2 == 0) then g else f) ∧
        ∃ E ∈ SwitchedSSEPTarget.alternatingSectorReach hL f g start C k, (E ∩ D).Nonempty}

noncomputable def SwitchedSSEPTarget.switchSupport {L N : ℕ} (hL : 1 < L)
    (f g : Equiv.Perm (Fin N)) (start : Bool)
    (C : Finset (SwitchedSSEPTarget.Configuration L N)) (k : ℕ) :
    Set (SwitchedSSEPTarget.Configuration L N) :=
  ⋃ D ∈ SwitchedSSEPTarget.alternatingSectorReach hL f g start C k,
    (D : Set (SwitchedSSEPTarget.Configuration L N))

def SwitchedSSEPTarget.twistGroup {N : ℕ} (f g : Equiv.Perm (Fin N)) :
    Subgroup (Equiv.Perm (Fin N)) :=
  Subgroup.closure {f, g}

def SwitchedSSEPTarget.derivedTwistGroup {N : ℕ} (f g : Equiv.Perm (Fin N)) :
    Subgroup (Equiv.Perm (Fin N)) :=
  Subgroup.map (Subgroup.subtype (SwitchedSSEPTarget.twistGroup f g))
    (commutator (SwitchedSSEPTarget.twistGroup f g))

def SwitchedSSEPTarget.pairTwistGroup {N : ℕ} (f g : Equiv.Perm (Fin N)) :
    Subgroup (Equiv.Perm (Fin N) × Equiv.Perm (Fin N)) :=
  Subgroup.closure {(f, f⁻¹), (g, g⁻¹)}

def SwitchedSSEPTarget.pointStabilizer {N : ℕ} (H : Subgroup (Equiv.Perm (Fin N))) (a : Fin N) :
    Subgroup (Equiv.Perm (Fin N)) :=
  H ⊓ MulAction.stabilizer (Equiv.Perm (Fin N)) a

def SwitchedSSEPTarget.pointPairStabilizer {N : ℕ} (H : Subgroup (Equiv.Perm (Fin N))) (a : Fin N) :
    Subgroup (Equiv.Perm (Fin N) × Equiv.Perm (Fin N)) :=
  Subgroup.prod (SwitchedSSEPTarget.pointStabilizer H a) (SwitchedSSEPTarget.pointStabilizer H a)

def SwitchedSSEPTarget.lTwoCriterion {N : ℕ} (f g : Equiv.Perm (Fin N)) : Prop :=
  ∀ a : Fin N,
    Nat.card (SwitchedSSEPTarget.pairTwistGroup f g) =
      N ^ 2 * Nat.card
        ↥(SwitchedSSEPTarget.pairTwistGroup f g ⊓
          SwitchedSSEPTarget.pointPairStabilizer (SwitchedSSEPTarget.twistGroup f g) a)

def SwitchedSSEPTarget.lAtLeastThreeCriterion {N : ℕ} (f g : Equiv.Perm (Fin N)) : Prop :=
  MulAction.IsPretransitive (SwitchedSSEPTarget.derivedTwistGroup f g) (Fin N)

def SwitchedSSEPTarget.fullSwitchingReachability {L N : ℕ} (hL : 1 < L)
    (f g : Equiv.Perm (Fin N)) : Prop :=
  ∀ (start : Bool) (x target : SwitchedSSEPTarget.Configuration L N),
    ∃ k : ℕ,
      target ∈ SwitchedSSEPTarget.switchSupport hL f g start
        (SwitchedSSEPTarget.sector hL (if start then f else g) x) k

def SwitchedSSEPTarget.registeredReachabilityAnswer {L N : ℕ} (hL : 1 < L)
    (f g : Equiv.Perm (Fin N)) : Prop :=
  SwitchedSSEPTarget.fullSwitchingReachability hL f g ↔
    (SwitchedSSEPTarget.unionConnected hL f g ∧
      (if 3 ≤ L then SwitchedSSEPTarget.lAtLeastThreeCriterion f g
       else SwitchedSSEPTarget.lTwoCriterion f g))

open SwitchedSSEPTarget

/-- Full alternating equilibrium support and the twist criterion for each ring size. -/
def wishpool_target_prop : Prop :=
  ∀ (L N : ℕ) (hL : 1 < L), 0 < N → ∀ (f g : Equiv.Perm (Fin N)),
    registeredReachabilityAnswer hL f g ∧
      ((3 ≤ L → (unionConnected hL f g ↔ lAtLeastThreeCriterion f g)) ∧
        (L = 2 → (unionConnected hL f g ↔ lTwoCriterion f g)))
