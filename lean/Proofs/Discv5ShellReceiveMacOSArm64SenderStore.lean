import Proofs.Discv5ShellReceiveMacOSArm64SenderCopy

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity eventCapacity senderCapacity)
open Now (childState savedBase stackBase afterSaves)

open Discv5.ShellReceive.MacOS.X86_64 (RawAddress SenderCopy)

/-- A native reply describes bytes written by recvfrom. The family, port and
relevant address bits cannot rely on the previous contents of the stack. -/
def NativeCopy {req : ReceiveRequest} (reply : NativeReceive req) : Prop :=
  ∀ (m : Memory) (addr : Address),
    SenderCopy reply (rawAddress (partialWrite m addr reply.senderBytes) addr)

theorem raw_length_store (m : Memory) (sp : Address) (length : BitVec 32) :
    rawAddress (m.write32 (sp + 192) length) (sp + 64) = rawAddress m (sp + 64) := by
  let p := sp + 64
  let t := m.write32 (sp + 192) length
  have same (offset width : Nat) (fits : offset + width ≤ 24) :
      ∀ i < width, t.cells (p + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) =
        m.cells (p + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
    intro i hi
    apply word_outside
    intro j hj eq
    unfold p at eq
    simp only [BitVec.add_assoc, BitVec.add_right_inj] at eq
    have sameNat : BitVec.ofNat 64 (192+j) = BitVec.ofNat 64 (64+(offset+i)) := by
      rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_add]; exact eq
    have power := congrArg BitVec.toNat sameNat
    simp only [BitVec.toNat_ofNat] at power
    omega
  have byte (j : Nat) (hj : j < 4) : t.read8 (p + BitVec.ofNat 64 j) =
      m.read8 (p + BitVec.ofNat 64 j) := by
    have h := same j 1 (by omega) 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at h
    simp only [Memory.read8,h]
  change rawAddress t p = rawAddress m p
  unfold rawAddress
  have one : t.read8 (p + 1) = m.read8 (p + 1) := byte 1 (by decide)
  have two : t.read8 (p + 2) = m.read8 (p + 2) := byte 2 (by decide)
  have three : t.read8 (p + 3) = m.read8 (p + 3) := byte 3 (by decide)
  have four : t.read32 (p + 4) = m.read32 (p + 4) :=
    Discv5.ENREndpoint.ARM64.read32_same _ (same 4 4 (by decide))
  have eight : t.read64 (p + 8) = m.read64 (p + 8) :=
    Discv5.Bucket.ARM64.read64_same (same 8 8 (by decide))
  have last : t.read64 (p + 16) = m.read64 (p + 16) :=
    Discv5.Bucket.ARM64.read64_same (same 16 8 (by decide))
  rw [one,two,three,four,eight,last]

theorem sender_copy {req : ReceiveRequest} {reply : NativeReceive req}
    (t : State) (process : ProcessView) (copy : NativeCopy reply) :
    SenderCopy reply (senderResult process t reply) := by
  constructor
  intro packet ok
  let v := datagramState t 8
  let payload := v.mem.writeBytes (v.readReg64 .x1) ((packet.bytes.take req.capacity).map UInt8.toBitVec)
  have native := (copy payload (t.sp + 64)).transferred packet ok
  refine ⟨?_,native.2⟩
  obtain ⟨n,len,_⟩ := native.2
  simp only [senderResult,receiveReturn,ok,ordinaryReturn,len,Option.elim_some]
  change (rawAddress ((partialWrite payload (t.sp + 64) reply.senderBytes).write32
    (t.sp + 192) n.toBitVec) (t.sp + 64)).Represents _
  rw [raw_length_store]
  exact native.1

end Discv5.ShellReceive.MacOS.ARM64
