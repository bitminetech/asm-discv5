import ImportedProofs.Discv5ENRDecode.ARM64Fetch
import Proofs.Discv5ZeroARM64Replay

namespace Discv5.ENRDecode.ARM64
open Arm64 Image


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
    (entry : Discv5.Zero.ARM64.Cursor (target .zero) (base + 0x48) s 3208) :
    ∃ out, Steps (program base target) s out ∧ out.pc = base + 0x48 ∧
      out.status = .Running ∧ out.sp = s.sp ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧
      out.mem = Discv5.Zero.ARM64.fill s.mem (s.readReg64 .x0) 3208 := by
  obtain ⟨out, path, returned, kept, mem, _, _⟩ := Discv5.Zero.ARM64.wholeCall entry pc
  have live := (Discv5.Zero.ARM64.kept_status kept).trans entry.live.running
  have sp := congrArg State.sp kept
  have keep19 : out.readReg64 .x19 = s.readReg64 .x19 := by
    simpa [Discv5.Zero.ARM64.kept, Reg.x19] using congrArg (fun state : State => state.readReg64 .x19) kept
  have keep20 : out.readReg64 .x20 = s.readReg64 .x20 := by
    simpa [Discv5.Zero.ARM64.kept, Reg.x20] using congrArg (fun state : State => state.readReg64 .x20) kept
  have keep21 : out.readReg64 .x21 = s.readReg64 .x21 := by
    simpa [Discv5.Zero.ARM64.kept, Reg.x21] using congrArg (fun state : State => state.readReg64 .x21) kept
  exact ⟨out, replayZero path base target, returned.trans link, live, sp, keep19, keep20, keep21, mem⟩

end Discv5.ENRDecode.ARM64
