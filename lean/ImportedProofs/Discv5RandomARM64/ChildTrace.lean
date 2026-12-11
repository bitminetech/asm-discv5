import ImportedProofs.Discv5RandomARM64.Child
import ImportedProofs.Discv5ReseedARM64.FetchedTrace

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.ARM64.SHA256 (LinkedCall caller_from_view observed_exec_and_enabled)
open Discv5.Reseed.ARM64 (Word linkState FetchedTrace static_trace codeLoaded_through_cells)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

private theorem read_after_writeSized (m : Memory) (width : MemWidth)
    (a : Word) (value : Word) (p : Word) (read : m.canRead p 1 = true) :
    (m.writeSized width a value).canRead p 1 = true := by
  cases width
  · exact canRead_write8 _ _ _ _ _ read
  · simp only [Memory.writeSized, Memory.write16]
    exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ read)
  · exact canRead_write32 _ _ _ _ _ read
  · exact canRead_write64 _ _ _ _ _ read

private theorem permitted_keeps_read (op : Instr) (permitted : permittedInstruction op = true)
    (s : State) (p : Word) (read : s.mem.canRead p 1 = true) :
    (execInstWithSvc noSyscalls op s).mem.canRead p 1 = true := by
  cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at permitted
  case str =>
    simp only [execInstWithSvc, execStr]
    repeat' split
    all_goals first | exact read | exact read_after_writeSized _ _ _ _ _ read
  case stp =>
    simp only [execInstWithSvc, execStp]
    repeat' split
    all_goals simp only [State.advancePC, State.setMem, State.setStatus, State.writeReg64]
    all_goals first | exact read | exact read_after_writeSized _ _ _ _ _ (read_after_writeSized _ _ _ _ _ read)
  all_goals simp only [execInstWithSvc, execLdr, execLdp, execAddSubImm, execLogicalImm, execMoveWide,
    execBitfield, execLogicalShift, execAddSubShift, execAddSubExt, execDataProc1]
  all_goals repeat' split
  all_goals exact read

theorem fetched_preserves_reads {p : Program} {s after : State} {events : List InstructionObservation}
    (run : FetchedTrace p s events after) (a : Word) (read : s.mem.canRead a 1 = true) :
    after.mem.canRead a 1 = true := by
  induction run with
  | done => exact read
  | step admitted _ _ executed _ ih =>
    apply ih
    rw [executed]
    rcases admitted with h | ⟨disp,rfl⟩
    · exact permitted_keeps_read _ h _ _ read
    · exact read

theorem fetched_preserves_permissions {p : Program} {s after : State} {events : List InstructionObservation}
    (run : FetchedTrace p s events after) (a : Word) :
    after.mem.perm a = s.mem.perm a := by
  induction run with
  | done => rfl
  | step admitted _ _ executed _ ih =>
    rw [ih,executed]
    rcases admitted with h | ⟨disp,rfl⟩
    · exact permitted_preserves_permissions _ h _ _
    · rfl

theorem fetched_preserves_global {p : Program} {s after : State} {events : List InstructionObservation}
    (run : FetchedTrace p s events after) : GlobalTail after = GlobalTail s := by
  induction run with
  | done => rfl
  | step admitted _ _ executed _ ih =>
    rw [ih,executed]
    rcases admitted with h | ⟨disp,rfl⟩
    · exact permitted_global_tail _ h _
    · rfl

theorem stable_of_fields {s t : State} (global : GlobalTail t = GlobalTail s)
    (vectors : t.vregs = s.vregs) (flags : t.fpsr = s.fpsr)
    (thread : t.tpidrEl0 = s.tpidrEl0) (live : t.status = s.status) :
    returnStable t = returnStable s := by
  cases s
  cases t
  simp only [returnStable,nonMemory,controlStable,GlobalTail,CPUOverlay,State.mk.injEq, true_and] at global ⊢
  tauto

theorem child_trace {base target : Word} {calls : BranchWords} {s after : State}
    {fpcr : BitVec 32} {events : List InstructionObservation}
    (key : KeyAccess s) (counter : CounterAccess s) (a : ChildAuthority s target)
    (live : s.status = .Running)
    (loaded : (Crypto.ARM64.Imported.program target).CodeLoaded (linkState (prepared s) target).mem)
    (called : LinkedCall target (linkState (prepared s) target) (message s) 64 fpcr after events) :
    FetchedTrace (Discv5.Random.ARM64.program base calls) (linkState (prepared s) target) events after := by
  let t := linkState (prepared s) target
  let msg := message s
  let code := wholeCallCode (BitVec.ofNat 64 msg.bytes.size)
  have typed := caller_from_view target t msg 64 (child_permissions s target a key counter live loaded) loaded
  have executed := (observed_exec_and_enabled code t after events called.trace).1
  have path := whole_call_staticPath target t msg.bytes (caller_entry_inputs target t msg 64 typed)
    after executed called.running
  exact (static_trace (whole_call_permitted _) loaded path called.trace called.running).translate
    (by intro state; simp only [Program.fetchMem, program_no_hooks, no_hooks]) (fun _ _ => rfl)

end Discv5.Random.ARM64
