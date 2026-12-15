import Proofs.Discv5ShellReceiveMacOSX86EndpointGrant
import Proofs.Discv5ShellReceiveMacOSRawSender

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellEndpoint.X86_64 (Entry code inputRegion outputRegion returnSlot)
open Discv5.Zero.X86_64 (Grants)
open Discv5.Baseline (Region)
open Discv5.ShellReceive (ReceiveRequest Datagram senderCapacity)

open Discv5.ShellReceive.X86_64.Linux (writeBytes writePartial)
open Discv5.Bucket.X86_64 (writeN_outside)

def NativeCopy {req : ReceiveRequest} (reply : NativeReceive req) : Prop :=
  ∀ (m : Mem) (addr : Val), SenderCopy reply (rawAddress (writePartial m addr reply.senderBytes) addr)

theorem raw_length_store (m : Mem) (sp value : Val) :
    rawAddress (m.writeSize .d (sp + 144) value) (sp + 16) = rawAddress m (sp + 16) := by
  let p := sp + 16
  let t := m.writeSize .d (sp + 144) value
  have same (j : Nat) (hj : j < 24) :
      t.read (p + BitVec.ofNat 64 j) = m.read (p + BitVec.ofNat 64 j) := by
    apply writeN_outside
    intro i hi eq
    change i < 4 at hi
    unfold p at eq
    simp only [BitVec.add_assoc,BitVec.add_right_inj] at eq
    have rel : BitVec.ofNat 64 (16+j) = BitVec.ofNat 64 (144+i) := by
      rw [BitVec.ofNat_add,BitVec.ofNat_add]; exact eq
    have := congrArg BitVec.toNat rel
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at this
    omega
  have block (off : Nat) (width : Size) (fits : off + width.bytes ≤ 24) :
      t.readSize width (p + BitVec.ofNat 64 off) = m.readSize width (p + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr
    intro k hk
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (by omega)
  change rawAddress t p = rawAddress m p
  have one : t.read (p+1) = m.read (p+1) := same 1 (by decide)
  have two : t.read (p+2) = m.read (p+2) := same 2 (by decide)
  have three : t.read (p+3) = m.read (p+3) := same 3 (by decide)
  have four : t.readSize .d (p+4) = m.readSize .d (p+4) := block 4 .d (by decide)
  have eight : t.readSize .q (p+8) = m.readSize .q (p+8) := block 8 .q (by decide)
  have last : t.readSize .q (p+16) = m.readSize .q (p+16) := block 16 .q (by decide)
  rw [rawAddress,rawAddress,one,two,three,four,eight,last]

theorem sender_copy {req : ReceiveRequest} {reply : NativeReceive req}
    (t : Cpu) (sp : Val) (addr : t.regs.r8 = sp + 16) (size : t.regs.r9 = sp + 144)
    (copy : NativeCopy reply) :
    SenderCopy reply (rawAddress (reply.memory t) t.regs.r8) := by
  constructor
  intro packet ok
  let payload := writeBytes t.mem t.regs.rsi (packet.bytes.take req.capacity)
  have native := (copy payload (sp + 16)).transferred packet ok
  refine ⟨?_,native.2⟩
  obtain ⟨n,len,_⟩ := native.2
  simp only [NativeReceive.memory,ok,len,addr,size]
  rw [raw_length_store]
  exact native.1

end Discv5.ShellReceive.MacOS.X86_64
