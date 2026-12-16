import ImportedProofs.Discv5PacketEncode.ARM64CallKey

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

def headerKey (base : Address) (p : Children) (l : Layout)
    (f : Discv5.PacketEncode.Frame) (j : HeaderPoint) : ChildKey :=
  let field (k : Field) := copyKey base p f (fieldTransfer k) (k.dst l) (k.src l) k.count
  match j with
  | .iv => field .clearIV
  | .nonce => field .nonce
  | .sender => field .sender
  | .signature => field .signature
  | .ephemeral => field .ephemeral
  | .idNonce => field .idNonce
  | .protocol => copyKey base p f Transfer.copyProtocol (l.head + 568#64) (base + protocolOffset) 6#64
  | .record => copyKey base p f Transfer.copyRecord (l.head + 722#64) l.recordData l.recordCount
  | .sequence => sequenceKey base l f
  | _ => .none

theorem HeaderBlock.child_key {j event} {t : State}
    (rel : Relocations base p calls)
    (run : HeaderBlock base p calls l f i a text j s event t) :
    event.childKey = headerKey base p l f j := by
  obtain ⟨xs,start⟩ := run.start
  have sp := start.sp
  have ptr := start.ptr
  cases run.plan with
  | field edge tr =>
    rename_i k next
    have before : previous l s k := by cases edge <;> exact ptr
    have entry : headerSite j = fieldSite k := by cases edge <;> rfl
    have pc := start.pc
    rw [entry] at pc
    obtain ⟨_,_,d,r,n,_,stack⟩ :=
      field_path k rel pc start.regs.head start.regs.out before
    have result := copy_key base p (k := fieldTransfer k) d r n (stack.trans sp)
    cases edge <;> exact result _ tr
  | protocol tr =>
    obtain ⟨_,_,d,r,n,_,stack⟩ := protocol_path rel start.pc
    exact copy_key base p (k := .copyProtocol) (d.trans ptr) r n (stack.trans sp) _ tr
  | record tr =>
    have addr : l.head + BitVec.ofNat 64 l.recordOffset + 200#64 = l.recordData := by
      change _ = l.head + 200#64 + BitVec.ofNat 64 l.recordOffset
      rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 l.recordOffset)]
    apply copy_key
    · exact ptr
    · exact addr
    · rfl
    · exact sp
  | sequence tr =>
    apply sequence_key
    · exact ptr
    · rfl
    · exact sp
  | _ => rfl

end Discv5.PacketEncode.ARM64
