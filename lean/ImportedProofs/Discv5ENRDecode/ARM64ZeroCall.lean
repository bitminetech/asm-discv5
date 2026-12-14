import ImportedProofs.Discv5ENRDecode.ARM64CallSites
import Equal.Discv5ZeroARM64
import Proofs.Discv5ZeroARM64Replay

namespace Discv5.ENRDecode.ARM64
open Arm64 Image


structure ZeroLink (base : BitVec 64) (target : Callee → BitVec 64) : Prop where
  outside : ¬ Discv5.Zero.ARM64.Within (target .zero) 40 (base + 0x48)
  valid : (target .zero).toNat + 40 ≤ 2 ^ 64
  aligned : (base + 0x48#64).toNat % 4 = 0

private theorem zeroNoHooks (base pc : BitVec 64) : (Discv5.Zero.ARM64.program base).externAt? pc = none := by
  simp [Discv5.Zero.ARM64.program, Program.ofWords, Program.externAt?, Program.hookAtOff?]

private theorem replayZero {base ret : BitVec 64} {s out : State} {trace : List Discv5.Zero.ARM64.Observation}
    (path : Discv5.Zero.ARM64.Replay base ret s trace out) (entry : BitVec 64) (target : Callee → BitVec 64) :
    Steps (program entry target) s out := by
  induction path with
  | done _ => exact .refl _
  | @next start final op trace running separate fetched tail ih =>
    have bound : (program entry target).fetchMem start.mem start.pc = some op := by
      simpa only [Program.fetchMem, zeroNoHooks, noHooks] using fetched
    have one : Step (program entry target) start ((Discv5.Zero.ARM64.program base).evalInst op start) := .exec running bound
    exact .step one ih

/-- Transport the already-proved exact zero routine into ENR's actual
instruction interpreter. Neither the helper's body nor its contract changes. -/
theorem zeroRunsInCaller {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = target .zero)
    (link : s.readReg64 .lr = base + 0x48)
    (entry : Discv5.Zero.ARM64.Cursor (target .zero) (base + 0x48) s 3208)
    (layout : ZeroLink base target) (loaded : (program base target).CodeLoaded s.mem)
    (extent : (s.readReg64 .x0).toNat + 3208 ≤ 2 ^ 64)
    (aligned : s.sp.toNat % 16 = 0) :
    ∃ out, Steps (program base target) s out ∧ out.pc = base + 0x48 ∧
      out.status = .Running ∧ out.sp = s.sp ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.mem = Discv5.Zero.ARM64.fill s.mem (s.readReg64 .x0) 3208 := by
  have full : Discv5.Zero.ARM64.Entry s := by
    refine ⟨?_, ?_, ?_, aligned, ?_, ?_⟩
    · rw [Discv5.Zero.ARM64.size, entry.count, Discv5.Zero.ARM64.continuation, link, pc]
      exact entry
    · rw [pc]; exact layout.valid
    · rw [Discv5.Zero.ARM64.size, entry.count]; exact extent
    · rw [Discv5.Zero.ARM64.continuation, link]; exact layout.aligned
    · rw [Discv5.Zero.ARM64.continuation, link]; exact returnExec loaded 0x48 (by decide)
  obtain ⟨out, path, returned, frame, mem, _, _⟩ := Discv5.Zero.ARM64.wholeCall entry pc
  have live := (Discv5.Zero.ARM64.kept_status frame).trans entry.live.running
  have completed : Discv5.Zero.ARM64.Completed s out
      (Discv5.Zero.ARM64.callTrace (target .zero) (s.readReg64 .x0) 3208) := by
    refine ⟨?_, returned, live⟩
    rw [pc, Discv5.Zero.ARM64.continuation, link]
    exact path
  have kept := (_root_.ARM64.discv5_zero.equal.abi s out _ full completed).2
  have sp := congrArg State.sp kept
  have keep19 : out.readReg64 .x19 = s.readReg64 .x19 := by
    simpa [Discv5.Zero.ARM64.kept, Reg.x19] using congrArg (fun state : State => state.readReg64 .x19) kept
  have keep20 : out.readReg64 .x20 = s.readReg64 .x20 := by
    simpa [Discv5.Zero.ARM64.kept, Reg.x20] using congrArg (fun state : State => state.readReg64 .x20) kept
  have keep21 : out.readReg64 .x21 = s.readReg64 .x21 := by
    simpa [Discv5.Zero.ARM64.kept, Reg.x21] using congrArg (fun state : State => state.readReg64 .x21) kept
  exact ⟨out, replayZero path base target, returned.trans link, live, sp, keep19, keep20, keep21, mem⟩

end Discv5.ENRDecode.ARM64
