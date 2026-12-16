import ImportedProofs.Discv5PacketEncode.RISCV64CallKey

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

def headerKey (linked : LinkedImage) (base : Address) (l : Layout)
    (f : Discv5.PacketEncode.Frame) (j : HeaderPoint) : ChildKey :=
  let field (k : Field) := copyKey linked base f (fieldTransfer k) (k.dst l) (k.src l) k.count
  match j with
  | .iv => field .clearIV
  | .nonce => field .nonce
  | .sender => field .sender
  | .signature => field .signature
  | .ephemeral => field .ephemeral
  | .idNonce => field .idNonce
  | .protocol => copyKey linked base f Transfer.copyProtocol (l.head + 568#64) (base + BitVec.ofNat 64 protocolOffset) 6#64
  | .record => copyKey linked base f Transfer.copyRecord (l.head + 722#64) l.recordData l.recordCount
  | .sequence => sequenceKey linked base l f
  | _ => .none

theorem HeaderBlock.child_key {j event} {t : Machine}
    (run : HeaderBlock linked p base stop l f i a text j s event t) :
    event.childKey = headerKey linked base l f j := by
  obtain ⟨xs,start⟩ := run.start
  have sp := start.sp
  have ptr := start.ptr
  cases run.plan with
  | field edge tr =>
    cases edge <;> simp only [headerPointer] at ptr
    · apply copy_key
      all_goals simp [setupField,clearIVArgs,clearIV1,clearIV2,advanceData,read_put_other,read_put,Field.dst,
        Field.outputOffset,Field.src,Field.offset,Field.count,Field.size,sp]
    · apply copy_key
      all_goals simp [setupField,nonceArgs,nonce1,nonce2,advanceData,read_put_other,read_put,Field.dst,
        Field.outputOffset,Field.src,Field.offset,Field.count,Field.size,sp,BitVec.add_assoc]
    · apply copy_key
      all_goals simp [setupField,senderArgs,sender1,advanceData,read_put_other,read_put,Field.dst,
        Field.outputOffset,Field.src,Field.offset,Field.count,Field.size,sp,ptr]
    · apply copy_key
      all_goals simp [setupField,signatureArgs,signature1,signature2,advanceData,read_put_other,read_put,Field.dst,
        Field.outputOffset,Field.src,Field.offset,Field.count,Field.size,sp,BitVec.add_assoc]
    · apply copy_key
      all_goals simp [setupField,ephemeralArgs,ephemeral1,advanceData,read_put_other,read_put,Field.dst,
        Field.outputOffset,Field.src,Field.offset,Field.count,Field.size,sp,ptr]
    · apply copy_key
      all_goals simp [setupField,idNonceArgs,idNonce1,advanceData,read_put_other,read_put,Field.dst,
        Field.outputOffset,Field.src,Field.offset,Field.count,Field.size,sp,ptr]
  | protocol tr =>
    change s.regs.get? .x10 = some (l.head + 568#64) at ptr
    apply copy_key
    all_goals simp [protocolArgs,addressReady,addressStep,advanceData,read_put_other,read_put,
      ptr,sp,protocolOffset]
  | record tr =>
    have addr : l.head + BitVec.ofNat 64 l.recordOffset + 200#64 = l.recordData := by
      change _ = l.head + 200#64 + BitVec.ofNat 64 l.recordOffset
      rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 l.recordOffset)]
    change s.regs.get? .x10 = some (l.head + 722#64) at ptr
    apply copy_key
    all_goals simp [recordArgs,record2,record1,record0,advanceData,read_put_other,read_put,ptr,addr,sp]
  | sequence tr =>
    change s.regs.get? .x10 = some (l.head + 607#64) at ptr
    apply sequence_key
    all_goals simp [sequenceArgs,sequenceRead,advanceData,read_put_other,read_put,ptr,sp]
  | _ => rfl

end Discv5.PacketEncode.RISCV64
