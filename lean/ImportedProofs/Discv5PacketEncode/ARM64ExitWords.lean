import ImportedProofs.Discv5PacketEncode.ARM64Operands
import ImportedProofs.Discv5PacketEncode.ARM64PostHost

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

open Discv5.Bucket.ARM64 (slot pushed)

theorem exit_words {t : State} (w : Workspace l f i text)
    (arch : f.isa = .arm64) (ptr : f.sp = s.sp)
    (last : AtBody s.pc p calls l f i a text 147 t)
    (frame : ReturnFrame l f text (checkedState l s i).mem t.mem) :
    SavedFrame calls s t.mem := by
  have loc : f.saved.base = privateSP s := by
    simp only [Frame.saved,Frame.slot,Frame.low,Frame.depth,arch,ptr]
    change s.sp - 3984#64 + 3888#64 = s.sp - 96#64
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  have same : (checkedState l s i).mem = spilled s := by
    obtain ⟨_,_,stored,_⟩ := setup_cursor s
    obtain ⟨_,_,_,_,_,_,_,_,_,before⟩ := input_abi (pushed s 6) i.flag.toBitVec
    exact (preflight_frame s.pc (initialArgs s i) l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes)).1.trans (before.trans stored)
  refine ⟨last.pc.image,?_,?_⟩
  · intro k hk
    have word := frame.saved.word (8*k) (by rw [Frame.saved,arch]; change 8*k+8 ≤ 96; omega)
    rw [loc,same] at word
    exact word
  · intro k hk
    have word : OwnedWord l f (f.workingSP + BitVec.ofNat 64 (2352+8*k)) :=
      .stack w (by rw [Frame.privateSize,arch]; change 2352+8*k+8 ≤ 2448; omega) (by omega)
    have off : f.workingSP + 2352#64 = privateSP s := by
      change f.sp - BitVec.ofNat 64 f.privateSize + 2352#64 = s.sp - 96#64
      rw [Frame.privateSize,arch,ptr,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
    rw [BitVec.ofNat_add,← BitVec.add_assoc,off] at word
    exact protected_word last.host word

end Discv5.PacketEncode.ARM64
