import Proofs.Discv5SessionPutX86_64FindPublic
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000

def Permissions (authority : Discv5.SessionFind.X86_64.Authority) (e : Access) : Prop :=
  (∀ j < e.length, authority.exec (e.pc + BitVec.ofNat 64 j)) ∧
  (∀ p n, e.read = some (p, n) → ∀ j < n, authority.read (p + BitVec.ofNat 64 j)) ∧
  (∀ p n, e.write = some (p, n) → ∀ j < n, authority.write (p + BitVec.ofNat 64 j))

theorem checked_find_permissions {authority : Discv5.SessionFind.X86_64.Authority}
    {s u : Cpu} {events : List Discv5.SessionFind.X86_64.Access}
    (entry : Discv5.SessionFind.X86_64.Entry authority (findInput s))
    (done : Discv5.SessionFind.X86_64.Completed (findInput s) u events) :
    ∀ e ∈ events, Permissions authority e := by
  have grants := (X86_64.discv5_session_find.equal.memorySafety authority (findInput s) u events entry done).1
  intro e member
  have g := grants e member
  exact ⟨fun j hj => (g.1 j hj).2,
    fun p n read j hj => (g.2.1 p n read j hj).2,
    fun p n write j hj => (g.2.2 p n write j hj).2⟩

theorem checked_copy_permissions {authority : Discv5.SessionFind.X86_64.Authority}
    {g : Discv5.Copy.X86_64.Grants} {initial final : Cpu}
    {events : List Discv5.Copy.X86_64.Observation}
    (sameExec : ∀ p, g.executable p → authority.exec p)
    (sameRead : ∀ p, g.readable p → authority.read p)
    (sameWrite : ∀ p, g.writable p → authority.write p)
    (entry : Discv5.Copy.X86_64.Entry g initial)
    (done : Discv5.Copy.X86_64.Completed initial final events) :
    ∀ e ∈ events.map copyObservation, Permissions authority e := by
  have grants := (X86_64.discv5_copy.equal.memorySafety g initial final events entry done).1
  intro e member
  obtain ⟨original, listed, rfl⟩ := List.mem_map.mp member
  have permitted := grants original listed
  constructor
  · intro j hj
    exact sameExec _ (permitted.1 j hj).2
  constructor
  · intro p n read j hj
    exact sameRead _ (permitted.2.1 p n read j hj).2
  · intro p n write j hj
    simp only [copyObservation] at write
    cases h : original.write with
    | none => simp [h] at write
    | some address =>
      simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at write
      obtain ⟨rfl, rfl⟩ := write
      have : j = 0 := by omega
      subst j
      simpa using sameWrite address (permitted.2.2 address h).2

end Discv5.SessionPut.X86_64
