import ImportedProofs.Discv5PacketEncode.X86_64CipherPublic
import ImportedProofs.Discv5PacketEncode.Segments
import Proofs.Discv5PacketEncodeX86_64CryptoArgs
import Proofs.Discv5PacketEncodeX86_64Resume

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

open Discv5.Bucket.X86_64 (read_write_word writeN_outside)

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}
variable {l : Layout} {f : Discv5.PacketEncode.Frame}

theorem ctr_jump (arch : f.isa = .x86_64) (rel : Relocations base p calls)
    (start : Cursor base calls 110 s) (allowed : canonical p.ctr = true)
    (get_dest : s.regs.rbp = l.dest)
    (get_head : s.regs.rbx = l.head)
    (get_sp : s.regs.rsp = f.workingSP) :
    let t := ctrArgs s
    let child := dispatchTo t (p.ctr) (sitePC base Transfer.ctr.resume)
    Path base s (ctrTrace s) t ∧
    Path base t [(t,⟨.call (.rel (Transfer.ctr.disp base p)),5⟩)] child ∧
    MaskSite l f (sitePC base Transfer.ctr.resume) child ∧
    child.rip = p.ctr ∧ child.ms = none ∧
    ∀ q, offLink s q → child.mem.read q = s.mem.read q := by
  obtain ⟨prep,next,a0,a1,a2,a3,same,sp⟩ := ctr_path rel start
  have jump := transfer_path .ctr rel next allowed
  have bias : f.listBias = 0 := by simp [Frame.listBias,arch]
  have full : f.childSP = f.workingSP - 8#64 := by simp [Frame.childSP, Frame.linkSize,arch]
  refine ⟨prep,jump,⟨?_,?_,?_,?_,?_,?_⟩,rfl,start.live,?_⟩
  · rw [full,← get_sp]
    rfl
  · exact read_write_word s.mem (s.regs.rsp-8#64) (sitePC base Transfer.ctr.resume)
  · exact a0.trans get_dest
  · rw [get_head,BitVec.add_zero] at a1
    exact a1
  · rw [f.list_addresses.1,bias,← get_sp]
    exact a2
  · rw [f.list_addresses.2.1,bias,← get_sp]
    exact a3
  · intro q clear
    exact writeN_outside s.mem _ _ (sitePC base Transfer.ctr.resume) 8 clear

theorem gcm_jump (arch : f.isa = .x86_64) (rel : Relocations base p calls)
    (start : Cursor base calls 134 s) (allowed : canonical p.gcm = true)
    (get_key : s.regs.r12 = l.key)
    (get_head : s.regs.rbx = l.head)
    (get_msg : s.regs.r13 = l.message.base)
    (get_sp : s.regs.rsp = f.workingSP) :
    let t := gcmArgs s
    let child := dispatchTo t (p.gcm) (sitePC base Transfer.gcm.resume)
    Path base s (gcmTrace s) t ∧
    Path base t [(t,⟨.call (.rel (Transfer.gcm.disp base p)),5⟩)] child ∧
    SealSite l f (sitePC base Transfer.gcm.resume) child ∧
    child.rip = p.gcm ∧ child.ms = none ∧
    ∀ q, offLink s q → child.mem.read q = s.mem.read q := by
  obtain ⟨prep,next,a0,a1,a2,a3,a4,same,sp⟩ := gcm_path rel start
  have jump := transfer_path .gcm rel next allowed
  have bias : f.listBias = 0 := by simp [Frame.listBias,arch]
  have full : f.childSP = f.workingSP - 8#64 := by simp [Frame.childSP, Frame.linkSize,arch]
  refine ⟨prep,jump,⟨?_,?_,?_,?_,?_,?_,?_⟩,rfl,start.live,?_⟩
  · rw [full,← get_sp]
    rfl
  · exact read_write_word s.mem (s.regs.rsp-8#64) (sitePC base Transfer.gcm.resume)
  · exact a0.trans get_key
  · rw [get_head] at a1
    exact a1
  · exact a2.trans get_msg
  · rw [get_head] at a3
    exact a3
  · rw [f.list_addresses.2.2.1,bias,← get_sp]
    exact a4
  · intro q clear
    exact writeN_outside s.mem _ _ (sitePC base Transfer.gcm.resume) 8 clear

end Discv5.PacketEncode.X86_64
