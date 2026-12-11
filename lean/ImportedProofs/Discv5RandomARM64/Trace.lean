import ImportedProofs.Discv5RandomARM64.Serial
import ImportedProofs.Discv5ReseedARM64.FullSchedule

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word FetchedTrace ordinary HardwareAccess)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def Admitted (op : Instr) : Prop := ordinary op ∨ op = selectInstruction

inductive Trace (prog : Program) : State → List InstructionObservation → State → Prop where
  | nil (s : State) (live : s.status = .Running) : Trace prog s [] s
  | step {s out : State} {op : Instr} {events : List InstructionObservation}
      (admitted : Admitted op) (live : s.status = .Running)
      (fetched : prog.fetchMem s.mem s.pc = some op)
      (rest : Trace prog (execInstWithSvc noSyscalls op s) events out) :
      Trace prog s (instructionObservation op s :: events) out

theorem Trace.first_running {prog : Program} {s t : State} {events : List InstructionObservation}
    (run : Trace prog s events t) : s.status = .Running := by
  cases run <;> assumption

theorem Trace.append {prog : Program} {s mid out : State} {left right : List InstructionObservation}
    (prefixPath : Trace prog s left mid) (remainingPath : Trace prog mid right out) :
    Trace prog s (left ++ right) out := by
  induction prefixPath with
  | nil => exact remainingPath
  | step allowed live fetched _ ih => exact .step allowed live fetched (ih remainingPath)

theorem Trace.of_fetched {prog : Program} {s out : State} {events : List InstructionObservation}
    (run : FetchedTrace prog s events out) : Trace prog s events out := by
  induction run with
  | done s live => exact .nil s live
  | step admitted live fetched evaluation _ ih =>
    exact .step (.inl admitted) live fetched (evaluation ▸ ih)

theorem select_projects (s : State) :
    CPUProjection (execInstWithSvc noSyscalls selectInstruction s) =
      execInstWithSvc noSyscalls selectInstruction (CPUProjection s) := by
  cases s
  rfl

theorem select_memory (s : State) :
    (execInstWithSvc noSyscalls selectInstruction s).mem = s.mem := rfl

theorem select_platform (s : State) :
    GlobalTail (execInstWithSvc noSyscalls selectInstruction s) = GlobalTail s := rfl

theorem admitted_accesses {prog : Program} {s : State} {op : Instr} (allow : Admitted op)
    (fetched : prog.fetchMem s.mem s.pc = some op)
    (running : (execInstWithSvc noSyscalls op s).status = .Running) : HardwareAccess prog s op := by
  rcases allow with already | rfl
  · exact Discv5.Reseed.ARM64.ordinary_accesses prog s op already fetched running
  · exact ⟨fetchMem_some_canExec prog s.mem s.pc _ fetched,
      (by simp [selectInstruction,dataAccesses]),fetched⟩

theorem admitted_interleaves {op : Instr} (allow : Admitted op) (footprint : Word → Prop)
    (s t : State) (cpu : CPUProjection s = CPUProjection t)
    (cells : SameCellsOn footprint s.mem t.mem) (access : ProtectedAccesses footprint op s)
    (running : (execInstWithSvc noSyscalls op s).status = .Running) :
    CPUProjection (execInstWithSvc noSyscalls op s) = CPUProjection (execInstWithSvc noSyscalls op t) ∧
      SameCellsOn footprint (execInstWithSvc noSyscalls op s).mem (execInstWithSvc noSyscalls op t).mem ∧
      GlobalTail (execInstWithSvc noSyscalls op t) = GlobalTail t := by
  rcases allow with already | rfl
  · exact Discv5.Reseed.ARM64.ordinary_interleaves already footprint s t cpu cells access running
  · exact ⟨by rw [select_projects,select_projects,cpu],cells,select_platform t⟩

theorem trace_preserves_perm {prog : Program} {s out : State} {events : List InstructionObservation}
    (run : Trace prog s events out) (p : Word) : out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | step admitted _ _ _ ih =>
    rw [ih]
    rcases admitted with (h | ⟨d,rfl⟩) | rfl
    · exact permitted_preserves_permissions _ h _ _
    · rfl
    · rfl

end Discv5.Random.ARM64
