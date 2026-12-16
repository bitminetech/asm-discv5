import Proofs.Discv5PacketEncodeARM64Saved

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (pushed continuation slot)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

theorem preflight_return {initial : State} {calls : CallWords} {targets : Children}
    (entry : SaveEntry targets calls initial) (flag n message cap status : Addr)
    (readable : ∀ k < 12, (spilled initial).canRead (slot (privateSP initial) k) 8 = true)
    (image : ImageLoaded initial.pc calls (spilled initial))
    (next : Cursor initial.pc calls 148
      (preflightState initial.pc (inputs (pushed initial 6) flag) n message cap))
    (errorCode : (preflightState initial.pc (inputs (pushed initial 6) flag) n message cap).readReg64 .x0 =
      status) :
    let u := preflightState initial.pc (inputs (pushed initial 6) flag) n message cap
    ∃ t, Path initial.pc calls u (finishTrace initial u targets) t ∧
      t.pc = continuation initial ∧ t.sp = initial.sp ∧ t.status = .Running ∧
      t.mem = spilled initial ∧ t.readReg64 .x0 = status ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = initial.readReg64 (.gpr r)) ∧
      t.readReg64 (.gpr 18) = u.readReg64 (.gpr 18) ∧
      Discv5.NodeFind.ARM64.keptMachine t = Discv5.NodeFind.ARM64.keptMachine u := by
  let a := inputs (pushed initial 6) flag
  let u := preflightState initial.pc a n message cap
  obtain ⟨saved,sp⟩ := saved_after flag n message cap readable image
  obtain ⟨t,run,pc,rsp,live,mem,code,keep⟩ := finish entry next saved sp
  have first : (pushed initial 6).mem = spilled initial := (setup_cursor initial).2.2.1
  have after : a.mem = (pushed initial 6).mem := (input_abi (pushed initial 6) flag).2.2.2.2.2.2.2.2.2
  have same : u.mem = a.mem := (preflight_frame initial.pc a n message cap).1
  exact ⟨t,run,pc,rsp,live,mem.trans (same.trans (after.trans first)),code.trans errorCode,keep⟩

end Discv5.PacketEncode.ARM64
