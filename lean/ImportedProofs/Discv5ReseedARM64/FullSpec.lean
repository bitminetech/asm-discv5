import ImportedProofs.Discv5ReseedARM64.FetchedTrace

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported

def reseedScope (base target : Word) (s : State) : BorrowScope where
  shared p := (entropyRegion s).Contains p ∨ (reseedImage base).Contains p ∨ (callerImage target).Contains p
  exclusive p := (keyRegion s).Contains p ∨ (stackRegion s).Contains p

def ordinary (op : Instr) : Prop := permittedInstruction op = true ∨ ∃ delta, op = .bl delta

def HardwareAccess (p : Program) (s : State) (op : Instr) : Prop :=
  s.mem.canExec s.pc 4 = true ∧
    (∀ a ∈ dataAccesses op s, a.Allowed s.mem) ∧ p.fetchMem s.mem s.pc = some op

inductive AuditedTrace (p : Program) : State → List InstructionObservation → State → Prop where
  | done (s : State) (running : s.status = .Running) : AuditedTrace p s [] s
  | step {s out : State} {op : Instr} {tail : List InstructionObservation}
      (authorized : HardwareAccess p s op)
      (rest : AuditedTrace p (execInstWithSvc noSyscalls op s) tail out) :
      AuditedTrace p s (instructionObservation op s :: tail) out

/-- A scheduler advances at each real instruction, through the BL and both
returns. Every event is authorized against the advanced machine state. -/
inductive ScheduledTrace (p : Program) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → State → List InstructionObservation → State → Prop where
  | done (tick : Nat) (s : State) (running : s.status = .Running) : ScheduledTrace p env tick s [] s
  | step {tick : Nat} {s out : State} {op : Instr} {rest : List InstructionObservation}
      (authorized : HardwareAccess p (env.advance tick s) op)
      (unchanged : GlobalTail (execInstWithSvc noSyscalls op (env.advance tick s)) =
        GlobalTail (env.advance tick s))
      (keepsPeerMemory : ∀ a, ¬scope.exclusive a →
        (execInstWithSvc noSyscalls op (env.advance tick s)).mem.cells a = (env.advance tick s).mem.cells a)
      (noRace : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (later : ScheduledTrace p env (tick + 1) (execInstWithSvc noSyscalls op (env.advance tick s)) rest out) :
      ScheduledTrace p env tick s (instructionObservation op (env.advance tick s) :: rest) out

end Discv5.Reseed.ARM64
