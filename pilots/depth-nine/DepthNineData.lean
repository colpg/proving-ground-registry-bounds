import Bounds.Statements

namespace NinePrefix

structure Layers where
  partner : Nat → Nat → Nat
  bound : ∀ t i, i < 9 → partner t i < 9
  inverse : ∀ t i, i < 9 → partner t (partner t i) = i

def W (m : Layers) (r : Nat) : Nat → Nat → Prop
  | 0, i => r.testBit i = true
  | t+1, i => if i < m.partner t i then
      W m r t i ∧ W m r t (m.partner t i)
    else W m r t i ∨ W m r t (m.partner t i)

def E (m : Layers) (t i j : Nat) := m.partner t (min i j) = max i j

def cmp (x i j : Nat) := if x.testBit i && !x.testBit j then
    x ^^^ (2^i + 2^j) else x
abbrev outputOne (x i : Nat) := 9 ≤ ((List.range 9).filter (fun j => x.testBit j)).length + i
def first : List (Nat × Nat) := [(0,8),(1,7),(2,6),(3,5)]
def seconds : Array (List (Nat × Nat)) := #[
  [(3,6),(4,7),(5,8)],
  [(1,2),(3,4),(5,6),(7,8)],
  [(1,2),(3,4),(5,8),(6,7)],
  [(1,2),(3,6),(4,5),(7,8)],
  [(1,2),(3,6),(4,7),(5,8)],
  [(1,2),(3,6),(4,8),(5,7)],
  [(1,2),(3,8),(4,5),(6,7)],
  [(1,2),(3,8),(4,6),(5,7)],
  [(1,4),(2,5),(3,6),(7,8)],
  [(1,4),(2,5),(3,7),(6,8)],
  [(1,4),(2,5),(3,8),(6,7)],
  [(1,4),(2,7),(3,8),(5,6)],
  [(1,5),(2,7),(3,6),(4,8)],
  [(1,5),(2,7),(3,8),(4,6)],
  [(1,5),(2,8),(3,7),(4,6)],
  [(0,1),(2,3),(5,6),(7,8)],
  [(0,1),(2,3),(5,7),(6,8)],
  [(0,1),(2,3),(4,5),(7,8)],
  [(0,1),(2,3),(4,5),(6,7)],
  [(0,1),(2,4),(3,6),(7,8)],
  [(0,1),(2,4),(3,6),(5,7)],
  [(0,1),(2,4),(3,7)],
  [(0,1),(2,4),(3,7),(6,8)],
  [(0,1),(2,4),(3,7),(5,6)],
  [(0,1),(2,4),(3,7),(5,8)],
  [(0,1),(2,5),(3,6),(7,8)],
  [(0,1),(2,5),(3,6),(4,7)],
  [(0,1),(2,5),(3,7),(6,8)],
  [(0,1),(2,5),(3,7),(4,6)],
  [(0,1),(2,5),(3,7),(4,8)],
  [(0,1),(2,7),(3,8),(5,6)],
  [(0,1),(2,7),(3,8),(4,5)],
  [(0,4),(1,5),(2,7),(3,6)],
  [(0,4),(1,5),(2,7),(3,8)],
  [(0,4),(1,5),(2,8),(3,7)],
  [(0,5),(1,6),(2,7),(3,8)],
  [(0,5),(1,6),(2,8),(3,7)]]
def startAt (k x : Nat) := (first ++ (seconds[k]?).getD []).foldl (fun r p => cmp r p.1 p.2) x
def CompletesAt (k : Nat) (m : Layers) := ∀ x, x < 512 → ∀ i, i < 9 →
  (W m (startAt k x) 4 i ↔ outputOne x i)
def SixSorted (m : Layers) := ∀ x, x < 512 → ∀ i j, i ≤ j → j < 9 →
  W m x 6 i → W m x 6 j
def ScheduleBridge := ∀ net, LeapsInBounds.SortingNetwork.IsNetwork 9 net →
  LeapsInBounds.SortingNetwork.Sorts 9 net → LeapsInBounds.SortingNetwork.depth 9 net ≤ 6 →
  ∃ m : Layers, SixSorted m
def FilterBridge := ∀ m, SixSorted m → ∃ k, k < 37 ∧ ∃ u, CompletesAt k u
def Batch (b : Nat) := ∀ k, k < 37 → k / 5 = b → ∀ m, ¬ CompletesAt k m
end NinePrefix
