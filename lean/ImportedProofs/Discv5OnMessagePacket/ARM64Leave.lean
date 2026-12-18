import ImportedProofs.Discv5OnMessagePacket.Saves
import Proofs.Discv5OnMessagePacketARM64Restore
import Proofs.Discv5OnMessagePacketARM64Prepare

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation stack saveOrder savedBytes slot slot_second
  saved_pair loadPair load_offset sp_aligned)

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (stack pushed)

set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

structure ExitHost (initial s : State) : Prop where
  grants : ∀ k < 12, s.mem.canRead (slot (privateSP initial) k) 8 = true

theorem leave_packet {initial s : State} {l : Layout} {d : SendMessage.Input}
    (_valid : l.Valid d) (arch : l.isa = .arm64) (origin : initial.sp = l.sp)
    (entry : SaveEntry initial)
    (pc : Cursor initial 48 s) (sp : s.sp = resumeSP l)
    (keep : SameBytes (pushed initial 6).mem s.mem (OnMessagePacket.saves l))
    (host : ExitHost initial s) :
    ∃ t, Replay initial.pc (continuation initial) s (finishTrace initial) t ∧
      t.pc = continuation initial ∧ t.sp = initial.sp ∧ t.status = .Running ∧
      t.mem = s.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧ (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = initial.readReg64 (.gpr r)) ∧ t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
      Discv5.NodeFind.ARM64.keptMachine t = Discv5.NodeFind.ARM64.keptMachine s := by
  have top : (stack initial).base = resumeSP l := by
    rw [stack,origin,resumeSP,saveDepth,arch]
  have stored : SavedFrame initial s.mem := by
    refine ⟨pc.image,?_,host.grants⟩
    intro k hk
    have len : (OnMessagePacket.saves l).bytes = 96 := by
      rw [OnMessagePacket.saves,saveDepth,arch,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
      rfl
    have read := keep.word (8*k) (by omega)
    have eq : (OnMessagePacket.saves l).base = privateSP initial := top.symm
    rw [eq,(setup_cursor initial).2.2.1] at read
    exact read
  rw [← top] at sp
  exact finish entry ⟨pc.pc,pc.live,stored,sp⟩

end Discv5.OnMessagePacket.ARM64
