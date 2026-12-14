import ImportedProofs.Discv5ENRDecode.ARM64PlatformImage
import ImportedProofs.Discv5ENRDecode.ARM64InstructionBound

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region CallAccess DataRace)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open Discv5.Hash.ARM64 (ScheduledPath CallWords)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem scheduledCells {prog : Program} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s trace t}
    (path : ScheduledPath prog env tick s trace t) (a : BitVec 64)
    (held : scope.protected a) (external : ¬ scope.exclusive a) : t.mem.cells a = s.mem.cells a := by
  induction path with
  | nil => rfl
  | @step tick s out op rest _ _ _ _ keep _ _ ih =>
    exact ih.trans ((keep a external).trans (env.cells tick s trivial a held).symm)

theorem AuthenticationReturn.move {initial final start last : State} {status}
    (result : AuthenticationReturn initial final status) (before : CPUProjection initial = CPUProjection start)
    (after : CPUProjection final = CPUProjection last) : AuthenticationReturn start last status := by
  have read (r : Reg) : final.readReg64 r = last.readReg64 r := congrArg (·.readReg64 r) after
  have orig (r : Reg) : initial.readReg64 r = start.readReg64 r := congrArg (·.readReg64 r) before
  refine ⟨(congrArg State.pc after).symm.trans (result.pc.trans (orig _)),
    (congrArg State.sp after).symm.trans (result.stack.trans (by have eq := congrArg State.sp before; exact eq)),
    (congrArg State.status after).symm.trans result.running, (read _).symm.trans result.status, ?_⟩
  intro i hi
  obtain ⟨first, second⟩ := result.registers i hi
  exact ⟨(read _).symm.trans (first.trans (orig _)), (read _).symm.trans (second.trans (orig _))⟩

theorem movePlatform {initial final start last : State}
    (keep : SystemFrame initial final) (before : CPUProjection initial = CPUProjection start)
    (after : CPUProjection final = CPUProjection last) : SystemFrame start last := by
  obtain ⟨registers, vec, flags, thread⟩ := keep
  have read (r : Reg) : final.readReg64 r = last.readReg64 r := congrArg (·.readReg64 r) after
  have orig (r : Reg) : initial.readReg64 r = start.readReg64 r := congrArg (·.readReg64 r) before
  exact ⟨fun r h => (read _).symm.trans ((registers r h).trans (orig _)),
    (congrArg State.vregs after).symm.trans (vec.trans (by have eq := congrArg State.vregs before; exact eq)),
    (congrArg State.fpsr after).symm.trans (flags.trans (by have eq := congrArg State.fpsr before; exact eq)),
    (congrArg State.tpidrEl0 after).symm.trans (thread.trans (by have eq := congrArg State.tpidrEl0 before; exact eq))⟩

structure ScheduledResult (base : BitVec 64) (target : Image.Callee → BitVec 64)
    (scratch out : Region) (wire : ByteArray) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) (start : State)
    (trace : List InstructionObservation) (last : State) : Prop where
  run : ScheduledPath (Image.program base target) env tick start trace last
  returned : AuthenticationReturn start last (outcomeStatus (reference scratch.bytes wire))
  platform : SystemFrame start last
  first : ∀ e ∈ trace, e.pc ≠ start.readReg64 .lr
  bounded : trace.length ≤ instructionCeiling
  access : ∀ e ∈ trace, CallAccess scope (observedAccessEvent e)
  races : ∀ e ∈ trace, ∀ moment cpu, ¬ DataRace (observedAccessEvent e) (env.event moment cpu)
  value : checkedPublication out last (reference scratch.bytes wire)
  readable : ∀ record, reference scratch.bytes wire = .checked record →
    ∀ a, out.Contains a → last.mem.canRead a 1 = true
  frame : ∀ a, scope.protected a → ¬ scope.exclusive a → last.mem.cells a = start.mem.cells a

/-- A single serial witness supplies the observation list for every allowed
    interleaving and every physical realization of the restricted entry. -/
theorem EntryBuffers.scheduled {base target encoded scratch out stack off wire initial}
    {sha keccak : BitVec 64} {calls : CallWords} {scope : BorrowScope}
    (entry : EntryBuffers base target encoded scratch out stack off wire initial)
    (mapping : 10240 ≤ scratch.bytes → ParserDataMap scratch out initial.mem)
    (parser : ParserCallImages base target scratch out stack initial.mem)
    (images : AuthenticationImages base target sha keccak calls scratch out stack initial)
    (bindings : ParserCalls base target) (auth : AuthenticationCalls base target) (fpcr : BitVec 32)
    (loaded : PlatformImage (Image.program base target) initial.mem)
    (rules : ScopedPermissions scope initial.mem)
    (held : ∀ a, out.Contains a → scope.protected a)
    (outside : ¬ scope.protected (initial.readReg64 .lr)) :
    ∃ trace, ∀ (start : State), CPUProjection initial = CPUProjection start →
      MemoryLoan scope initial.mem start.mem →
      ∀ (env : BorrowEnvironment scope (fun _ => True)) tick,
      ∃ last, ScheduledResult base target scratch out wire env tick start trace last := by
  obtain ⟨final, result⟩ := entry.execute mapping parser images bindings auth fpcr
  obtain ⟨trace, run⟩ := traceOfSteps result.path result.returned.running loaded.scalar
  have first := run.firstReturn rules (by rw [result.returned.pc]; exact outside)
  refine ⟨trace, ?_⟩
  intro start cpu loan env tick
  obtain ⟨last, path, after, finalLoan⟩ := run.schedule rules env tick start cpu loan
  obtain ⟨published, ready⟩ := result.publish loaded.scalar finalLoan entry.result.1 entry.result.2.1 held
  have link : final.pc = start.readReg64 .lr := result.returned.pc.trans (congrArg (·.readReg64 .lr) cpu)
  have bounded := run.bounded rules first
  rw [link] at first
  exact ⟨last, path, result.returned.move cpu after, movePlatform (run.platform loaded) cpu after,
    first, bounded, run.borrowed rules, run.raceFree rules env, published, ready, scheduledCells path⟩

end Discv5.ENRDecode.ARM64
