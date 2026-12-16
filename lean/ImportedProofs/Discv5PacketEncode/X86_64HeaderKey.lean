import ImportedProofs.Discv5PacketEncode.X86_64CallKey

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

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
  | .protocol => copyKey base p f Transfer.copyProtocol (l.head + 568#64) (base + BitVec.ofNat 64 protocolOffset) 6#64
  | .record => copyKey base p f Transfer.copyRecord (l.head + 722#64) l.recordData l.recordCount
  | .sequence => sequenceKey base l f
  | _ => .none

theorem HeaderBlock.child_key {j event} {t : Cpu}
    (rel : Relocations base p calls)
    (run : HeaderBlock base p calls g l f i a text j s event t) :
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

end Discv5.PacketEncode.X86_64
