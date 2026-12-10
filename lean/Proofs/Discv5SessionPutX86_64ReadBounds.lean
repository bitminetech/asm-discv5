import Proofs.Discv5SessionPutX86_64PeerStep
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000

def writeKeyLoan (s : Cpu) : Region := ⟨s.regs.rcx, 16⟩
def readKeyLoan (s : Cpu) : Region := ⟨s.regs.r8, 16⟩
def clockLoan (s : Cpu) : Region := ⟨s.regs.rdi + 24#64, 8⟩

def ReadRegion (s : Cpu) (q : Address) : Prop :=
  Discv5.SessionFind.X86_64.ReadRegion (findInput s) q ∨
  (wholeStack s).Contains q ∨ (writeKeyLoan s).Contains q ∨
  (readKeyLoan s).Contains q ∨ (clockLoan s).Contains q

def ReadBound (s : Cpu) (e : Access) : Prop :=
  ∀ p n, e.read = some (p, n) → ∀ j < n, ReadRegion s (p + BitVec.ofNat 64 j)

theorem find_child_reads {authority : Discv5.SessionFind.X86_64.Authority}
    {s u : Cpu} {events : List Discv5.SessionFind.X86_64.Access}
    (entry : Discv5.SessionFind.X86_64.Entry authority (findInput s))
    (done : Discv5.SessionFind.X86_64.Completed (findInput s) u events) :
    ∀ e ∈ events, ReadBound s e := by
  have grants := (X86_64.discv5_session_find.equal.memorySafety authority (findInput s) u events entry done).1
  intro e member p n read j hj
  exact Or.inl ((grants e member).2.1 p n read j hj).1

theorem copy_child_reads {g : Discv5.Copy.X86_64.Grants}
    {s initial final : Cpu} {events : List Discv5.Copy.X86_64.Observation}
    (entry : Discv5.Copy.X86_64.Entry g initial)
    (done : Discv5.Copy.X86_64.Completed initial final events)
    (source : ∀ q, (Discv5.Copy.X86_64.source initial).Contains q → ReadRegion s q)
    (stack : ∀ q, (Discv5.Copy.X86_64.stack initial).Contains q → ReadRegion s q) :
    ∀ e ∈ events.map copyObservation, ReadBound s e := by
  have grants := (X86_64.discv5_copy.equal.memorySafety g initial final events entry done).1
  intro e member p n read j hj
  obtain ⟨original, listed, rfl⟩ := List.mem_map.mp member
  have allowed := (grants original listed).2.1 p n read j hj
  rcases allowed.1 with input | ret
  · exact source _ input
  · exact stack _ ret

end Discv5.SessionPut.X86_64
