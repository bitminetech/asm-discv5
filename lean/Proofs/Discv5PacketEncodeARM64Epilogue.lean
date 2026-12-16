import Proofs.Discv5PacketEncodeARM64Restore
import Proofs.Discv5PacketEncodeARM64Verdict

namespace Discv5.PacketEncode.ARM64
open Arm64
open Discv5.Bucket.ARM64 (slot continuation)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {targets : Children} {calls : CallWords} {initial s : State}

def success (s : State) := (s.writeReg64 .x0 0#64).advancePC

theorem success_path (entry : SaveEntry targets calls initial)
    (cursor : Cursor initial.pc calls 147 s) :
    Path initial.pc calls s [(s,.moveWide .W64 .MOVZ .x0 0 0)] (success s) ∧
    Cursor initial.pc calls 148 (success s) ∧ (success s).readReg64 .x0 = 0#64 ∧
    (success s).mem = s.mem ∧ (success s).sp = s.sp := by
  refine ⟨cursor.more entry.relocations rfl rfl (.done _),⟨cursor.live,?_,cursor.image⟩,rfl,rfl,rfl⟩
  change s.pc + 4#64 = _
  rw [cursor.pc,sitePC,BitVec.add_assoc]; rfl

theorem saved_frame (cursor : Cursor initial.pc calls 148 s)
    (readable : ∀ k < 12, s.mem.canRead (slot (privateSP initial) k) 8 = true)
    (words : ∀ k < 12, s.mem.read64 (slot (privateSP initial) k) =
      (spilled initial).read64 (slot (privateSP initial) k)) :
    SavedFrame calls initial s.mem := ⟨cursor.image,words,readable⟩

theorem success_return (entry : SaveEntry targets calls initial)
    (cursor : Cursor initial.pc calls 147 s)
    (saved : SavedFrame calls initial s.mem)
    (sp : s.sp = initial.sp - 2448#64) :
    ∃ t, Path initial.pc calls s ((s,.moveWide .W64 .MOVZ .x0 0 0) ::
        finishTrace initial (success s) targets) t ∧
      t.pc = continuation initial ∧ t.sp = initial.sp ∧ t.status = .Running ∧
      t.mem = s.mem ∧ t.readReg64 .x0 = 0#64 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = initial.readReg64 (.gpr r)) ∧
      t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
      Discv5.NodeFind.ARM64.keptMachine t = Discv5.NodeFind.ARM64.keptMachine s := by
  obtain ⟨run,next,zero,_⟩ := success_path entry cursor
  obtain ⟨t,last,pc,stack,live,mem,result,keep⟩ := finish entry next saved sp
  exact ⟨t,run.append last,pc,stack,live,mem,result.trans zero,keep⟩

end Discv5.PacketEncode.ARM64
