import Mathlib

/-- In Figure 7, vertex 0 is the center and vertices 1 through 6 run clockwise
from the left. The nonadjacent pairs among distinct vertices are the three
opposite pairs of outer vertices. -/
def CorryFigureSeven.part (v : Fin 7) : Fin 4 :=
  if v = 0 then 0
  else if v = 1 ∨ v = 4 then 1
  else if v = 2 ∨ v = 5 then 2
  else 3

def CorryFigureSeven.graph : SimpleGraph (Fin 7) where
  Adj u v := CorryFigureSeven.part u ≠ CorryFigureSeven.part v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- A circuit of the graphic matroid is the edge set of a simple cycle. -/
def CorryFigureSeven.IsCircuit (D : Set (Sym2 (Fin 7))) : Prop :=
  ∃ (v : Fin 7) (p : CorryFigureSeven.graph.Walk v v), p.IsCycle ∧ D = p.edgeSet

/-- A matroid cycle is a union of circuits. -/
def CorryFigureSeven.IsMatroidCycle (A : Set (Sym2 (Fin 7))) : Prop :=
  ∀ e ∈ A, ∃ D, CorryFigureSeven.IsCircuit D ∧ e ∈ D ∧ D ⊆ A

/-- Each edge in the unique union occurs in exactly one member of the family. -/
def CorryFigureSeven.uniqueUnion (S : Set (Set (Sym2 (Fin 7)))) : Set (Sym2 (Fin 7)) :=
  {e | ∃! A, A ∈ S ∧ e ∈ A}

/-- The simple graph drawn in Figure 7 has a cycle system. Its corank is 12. -/
def wishpool_target_prop : Prop :=
  ∃ C : Set (Set (Sym2 (Fin 7))),
    C.ncard = 12 ∧
    (∀ A ∈ C, CorryFigureSeven.IsMatroidCycle A) ∧
    (∀ S ⊆ C, S.Nonempty →
      ∃ D, CorryFigureSeven.IsCircuit D ∧ D ⊆ CorryFigureSeven.uniqueUnion S)
