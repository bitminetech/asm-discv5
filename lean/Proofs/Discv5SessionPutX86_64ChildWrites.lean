import Proofs.Discv5SessionPutX86_64Images
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000

theorem find_stack_private (s : Cpu) (q : Address)
    (inside : (Discv5.SessionFind.X86_64.stack (findInput s)).Contains q) :
    (privateStack s).Contains q := by
  have sameBase : (findInput s).regs.rsp - 64#64 = s.regs.rsp - 128#64 := by
    rw [(find_input_registers s).1]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (s.regs.rsp + ·) (by decide)
  change (s.regs.rsp - 128#64).toNat ≤ q.toNat ∧ q.toNat < (s.regs.rsp - 128#64).toNat + 128
  change ((findInput s).regs.rsp - 64#64).toNat ≤ q.toNat ∧
    q.toNat < ((findInput s).regs.rsp - 64#64).toNat + 64 at inside
  rw [sameBase] at inside
  omega

theorem find_child_writes {authority : Discv5.SessionFind.X86_64.Authority}
    {s u : Cpu} {events : List Discv5.SessionFind.X86_64.Access}
    (entry : Discv5.SessionFind.X86_64.Entry authority (findInput s))
    (done : Discv5.SessionFind.X86_64.Completed (findInput s) u events) :
    ∀ e ∈ events, WriteBound s e := by
  have granted := (X86_64.discv5_session_find.equal.memorySafety authority (findInput s) u events entry done).1
  intro e member p n write j hj
  have child := (granted e member).2.2 p n write j hj
  exact Or.inl (find_stack_private s _ child.1)

theorem copy_child_writes {g : Discv5.Copy.X86_64.Grants}
    {s initial final : Cpu} {events : List Discv5.Copy.X86_64.Observation}
    (entry : Discv5.Copy.X86_64.Entry g initial)
    (done : Discv5.Copy.X86_64.Completed initial final events)
    (subset : ∀ q, (Discv5.Copy.X86_64.destination initial).Contains q → (outputSlot s).Contains q) :
    ∀ e ∈ events.map copyObservation, WriteBound s e := by
  have granted := (X86_64.discv5_copy.equal.memorySafety g initial final events entry done).1
  intro e member p n write j hj
  obtain ⟨original, inTrace, rfl⟩ := List.mem_map.mp member
  simp only [copyObservation] at write
  cases h : original.write with
  | none => simp [h] at write
  | some address =>
    simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at write
    obtain ⟨rfl, rfl⟩ := write
    have jZero : j = 0 := by omega
    subst j
    simpa using Or.inr (subset address ((granted original inTrace).2.2 address h).1)

end Discv5.SessionPut.X86_64
