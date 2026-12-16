import ImportedProofs.Discv5PacketEncode.ARM64KeepTail
import Proofs.Discv5PacketEncodeARM64Fork

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

theorem choose_seal (w : Workspace l f i text)
    (sizes : Buffers l i a) (arch : f.isa = .arm64)
    (rel : Relocations base p calls)
    (start : AtBody base p calls l f i a text 128 s)
    (tail : TailPointer s l f i a) (packet : PacketPrefix s.mem l i a) :
    ∃ ops t, Path base calls s ops t ∧ Ambient s t ∧
      BodyFrame l f text s.mem t.mem ∧
      ((i.flag = 1 ∧ AtBody base p calls l f i a text 147 t ∧ Outputs t.mem l i a) ∨
       (i.flag ≠ 1 ∧ AtBody base p calls l f i a text 136 t ∧ TailPointer t l f i a ∧
        SealReady t.mem l f i a)) := by
  let next : Site := if s.readReg64 (.gpr 24) = 1#64 then 147 else 130
  let t := selected s (s.readReg64 (.gpr 24)) 1 (sitePC base next)
  obtain ⟨branch,pc⟩ := sealChoice_path rel start.pc
  have keep : Ambient s t := ⟨rfl,rfl,.refl _⟩
  have frame : BodyFrame l f text s.mem t.mem := .refl w _
  have regs : Preserved s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have sp : t.sp = s.sp := rfl
  have atNext : AtBody base p calls l f i a text next t := start.advance pc keep frame regs sp
  by_cases who : i.flag = 1
  · have hnext : next = 147 := by
      have bit : i.flag.toBitVec = 1#64 := UInt64.toBitVec_inj.mpr who
      simp only [next,start.regs.flag,if_pos bit]
    rw [hnext] at atNext
    exact ⟨_,t,branch,keep,frame,.inl ⟨who,atNext,packet.challenge sizes who⟩⟩
  · have other : i.flag.toBitVec ≠ 1#64 := fun h => who (UInt64.toBitVec_inj.mp h)
    have hnext : next = 130 := by
      simp only [next,start.regs.flag,if_neg other]
    rw [hnext] at atNext
    let u := cipherListState t
    obtain ⟨path,resume,ambient,preserved,stack,_⟩ :=
      cipher_block w rel atNext.pc atNext.host.site arch atNext.stack
    obtain ⟨same,ready⟩ :=
      prepare_seal t w sizes arch atNext.stack packet
    have ptr : TailPointer u l f i a := tail
    exact ⟨_,u,branch.append path,keep.trans ambient,frame.join same,
      .inr ⟨who,atNext.advance resume ambient same preserved stack,ptr,ready⟩⟩

end Discv5.PacketEncode.ARM64
