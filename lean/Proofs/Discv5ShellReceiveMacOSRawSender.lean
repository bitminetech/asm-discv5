import Proofs.Discv5ShellReceiveMacOSX86Sender

namespace Discv5.ShellReceive.MacOS.X86_64

open Discv5.ShellEndpoint (Sockaddr reference decoded udpPort ipv4Mapped)
open Discv5.ShellReceive (ReceiveRequest senderCapacity)

structure RawAddress where
  family : BitVec 8
  high : UInt8
  low : UInt8
  address : BitVec 32
  low6 : BitVec 64
  high6 : BitVec 64

/-- libSystem's Darwin sockaddr uses byte 1 for the family. Only the active
address and network-order port are specified, leaving the other bytes free. -/
structure RawAddress.Represents (raw : RawAddress) (addr : Sockaddr) : Prop where
  high : raw.high = addr.portHigh
  low : raw.low = addr.portLow
  inet : raw.family = 2#8 ↔ addr.family = 2#16
  inet6 : raw.family = 30#8 ↔ addr.family = 10#16
  v4 : raw.family = 2#8 → raw.address = addr.ipv4
  v6 : raw.family = 30#8 → raw.low6 = addr.ipv6Low ∧ raw.high6 = addr.ipv6High

def RawAddress.tag (raw : RawAddress) : BitVec 16 :=
  if raw.family = 2#8 then 2#16 else if raw.family = 30#8 then 10#16 else 0#16

def RawAddress.view (raw : RawAddress) : Sockaddr :=
  ⟨raw.tag,raw.high,raw.low,raw.address,raw.low6,raw.high6⟩

theorem RawAddress.agree {raw : RawAddress} {addr : Sockaddr} (ok : raw.Represents addr) :
    reference raw.view = reference addr := by
  have port : udpPort raw.view = udpPort addr := by
    simp only [view, udpPort,ok.high,ok.low]
  have same : decoded raw.view = decoded addr := by
    unfold decoded
    rw [port]
    by_cases h : raw.family = 2#8
    · simp only [view,tag,h,if_true,ok.inet.mp h,ok.v4 h]
    have ne := mt ok.inet.mpr h
    by_cases k : raw.family = 30#8
    · obtain ⟨lo,hi⟩ := ok.v6 k
      simp [view,tag,k,ok.inet6.mp k,ipv4Mapped,lo,hi]
    · simp [view,tag,h,k,ne,mt ok.inet6.mpr k]
  unfold reference
  rw [same,port]

structure SenderCopy {req : ReceiveRequest} (reply : NativeReceive req) (raw : RawAddress) : Prop where
  transferred : ∀ packet, reply.reply = .transferred packet →
    raw.Represents packet.sender ∧ ∃ n, reply.returnedLength = some n ∧
      ∀ byte ∈ reply.senderBytes, byte.1.val < n.toNat

open X86

def rawAddress (m : Mem) (p : Val) : RawAddress :=
  ⟨m.read (p+1), UInt8.ofBitVec (m.read (p+2)), UInt8.ofBitVec (m.read (p+3)),
    (m.readSize .d (p+4)).truncate 32, m.readSize .q (p+8), m.readSize .q (p+16)⟩

theorem raw_view (s : Cpu) (p : Val) : nativeSender s p = (rawAddress s.mem p).view := by
  have tag : ∀ b : BitVec 8,
      (if ((0#64 <<< (8 : Nat)) ||| b.setWidth 64) = 2 then 2#16 else if ((0#64 <<< (8 : Nat)) ||| b.setWidth 64) = 30 then 10 else 0) =
      (if b = 2#8 then 2#16 else if b = 30#8 then 10#16 else 0#16) := by decide +kernel
  exact congrArg (fun f => Sockaddr.mk f (UInt8.ofBitVec (s.mem.read (p+2)))
    (UInt8.ofBitVec (s.mem.read (p+3))) ((s.mem.readSize .d (p+4)).truncate 32)
    (s.mem.readSize .q (p+8)) (s.mem.readSize .q (p+16))) (tag (s.mem.read (p+1)))

theorem sender_receipt {req : ReceiveRequest} (s : Cpu) (reply : NativeReceive req)
    (size : req.addressCapacity = senderCapacity)
    (copy : SenderCopy reply (rawAddress (reply.memory s) s.regs.r8)) : SenderReceipt s reply := by
  refine ⟨fun byte _ => size.symm ▸ byte.1.isLt, fun pkt ok => ?_,
    fun pkt h => (copy.transferred pkt h).2⟩
  rw [raw_view]
  exact RawAddress.agree (copy.transferred pkt ok).1

end Discv5.ShellReceive.MacOS.X86_64
