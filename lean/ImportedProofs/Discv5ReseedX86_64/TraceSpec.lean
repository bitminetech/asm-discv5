import ImportedProofs.Discv5ReseedX86_64.Entry

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)

def wrapperAccesses (i : Instr) (s : Cpu) : Option (List DataAccess) :=
  match i.op with
  | .call (.rel _) => some [⟨true,s.regs.get .rsp - 8#64,8⟩]
  | _ => dataAccesses i s

inductive WrapperPath (base : Val) (branch : UInt32) : Cpu → List Event → Cpu → Prop where
  | nil (s) : WrapperPath base branch s [] s
  | cons {s next out : Cpu} {i : Instr} {accesses : List DataAccess} {tail : List Event}
      (live : s.ms = none) (fetched : fetch base branch s = some i)
      (executed : X86.step i s = next) (observed : wrapperAccesses i s = some accesses)
      (rest : WrapperPath base branch next tail out) :
      WrapperPath base branch s ((s.rip,i,accesses) :: tail) out

inductive WrapperSchedule (base : Val) (branch : UInt32) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick s) : WrapperSchedule base branch env tick s [] s
  | cons {tick : Nat} {s next out : Cpu} {i accesses tail}
      (fetched : fetch base branch {s with mem := env.memory tick s} = some i)
      (executed : X86.step i {s with mem := env.memory tick s} = next)
      (observed : wrapperAccesses i {s with mem := env.memory tick s} = some accesses)
      (frame : ∀ p, ¬ObservedByte accesses true p → next.mem.read p = (env.memory tick s).read p)
      (raceFree : ¬DataRace (ReportedAccess s.rip i accesses) (env.event tick s))
      (rest : WrapperSchedule base branch env (tick+1) next tail out) :
      WrapperSchedule base branch env tick s ((s.rip,i,accesses) :: tail) out

def Authorized (authority : Authority) (event : Event) : Prop :=
  (∀ p, DataByte ⟨false, event.1, event.2.1.len⟩ p → canonical p = true ∧ authority.executable p) ∧
  (∀ p, ObservedByte event.2.2 false p → canonical p = true ∧ authority.readable p) ∧
  (∀ p, ObservedByte event.2.2 true p → canonical p = true ∧ authority.writable p)

structure WholeSchedule (base destination : Val) (branch : UInt32) (s start finished : Cpu)
    (env : Environment (scope base destination s)) (tick : Nat)
    (before call sha after : List Event) : Prop where
  projection : ∃ scheduledInit scheduledChild scheduledAfter,
    WrapperSchedule base branch env tick start before scheduledInit ∧
    WrapperSchedule base branch env (tick + before.length) scheduledInit call scheduledChild ∧
    ScheduledExecution destination env (tick + before.length + call.length) scheduledChild sha scheduledAfter ∧
    WrapperSchedule base branch env (tick + before.length + call.length + sha.length) scheduledAfter after finished

end Discv5.Reseed.X86_64
