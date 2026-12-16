import ImportedProofs.Discv5PacketEncode.ARM64CipherPublic
import ImportedProofs.Discv5PacketEncode.Segments
import Proofs.Discv5PacketEncodeARM64CryptoArgs
import Proofs.Discv5PacketEncodeARM64Resume

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000



variable {base : Addr} {p : Children} {calls : CallWords} {s : State}
variable {l : Layout} {f : Discv5.PacketEncode.Frame}

theorem ctr_jump (arch : f.isa = .arm64) (rel : Relocations base p calls)
    (start : Cursor base calls 112 s)
    (get_dest : s.readReg64 (.gpr 20) = l.dest)
    (get_head : s.readReg64 (.gpr 19) = l.head)
    (get_sp : s.sp = f.workingSP) :
    let t := ctrArgs s
    let child := dispatchTo t (p.ctr) (sitePC base Transfer.ctr.resume)
    Path base calls s (ctrTrace s) t ∧
    Path base calls t [(t,.bl (Transfer.ctr.disp base p))] child ∧
    MaskSite l f (sitePC base Transfer.ctr.resume) child ∧
    child.pc = p.ctr ∧ child.status = .Running ∧ child.mem = s.mem := by
  obtain ⟨prep,next,a0,a1,a2,a3,same,sp⟩ := ctr_path rel start
  have jump := transfer_path .ctr rel next
  have bias : f.listBias = 0 := by simp [Frame.listBias,arch]
  have full : f.childSP = f.workingSP := by simp [Frame.childSP, Frame.linkSize,arch]
  refine ⟨prep,jump,⟨?_,rfl,?_,?_,?_,?_⟩,rfl,start.live,same⟩
  · rw [full,← get_sp]
    exact sp
  · exact a0.trans get_dest
  · rw [get_head,BitVec.add_zero] at a1
    exact a1
  · rw [f.list_addresses.1,bias,← get_sp]
    exact a2
  · rw [f.list_addresses.2.1,bias,← get_sp]
    exact a3

theorem gcm_jump (arch : f.isa = .arm64) (rel : Relocations base p calls)
    (start : Cursor base calls 136 s)
    (get_key : s.readReg64 (.gpr 21) = l.key)
    (get_head : s.readReg64 (.gpr 19) = l.head)
    (get_msg : s.readReg64 (.gpr 22) = l.message.base)
    (get_sp : s.sp = f.workingSP) :
    let t := gcmArgs s
    let child := dispatchTo t (p.gcm) (sitePC base Transfer.gcm.resume)
    Path base calls s (gcmTrace s) t ∧
    Path base calls t [(t,.bl (Transfer.gcm.disp base p))] child ∧
    SealSite l f (sitePC base Transfer.gcm.resume) child ∧
    child.pc = p.gcm ∧ child.status = .Running ∧ child.mem = s.mem := by
  obtain ⟨prep,next,a0,a1,a2,a3,a4,same,sp⟩ := gcm_path rel start
  have jump := transfer_path .gcm rel next
  have bias : f.listBias = 0 := by simp [Frame.listBias,arch]
  have full : f.childSP = f.workingSP := by simp [Frame.childSP, Frame.linkSize,arch]
  refine ⟨prep,jump,⟨?_,rfl,?_,?_,?_,?_,?_⟩,rfl,start.live,same⟩
  · rw [full,← get_sp]
    exact sp
  · exact a0.trans get_key
  · rw [get_head] at a1
    exact a1
  · exact a2.trans get_msg
  · rw [get_head] at a3
    exact a3
  · rw [f.list_addresses.2.2.1,bias,← get_sp]
    exact a4

end Discv5.PacketEncode.ARM64
