import ImportedProofs.Secp256k1Sign.StepPacketHostARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Completed Entry)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.PacketDecode.ARM64 (stackBuffer)
open Crypto.Baseline (Region)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] runDecoded Memory.read8 Memory.read64 dispatch normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : State}
  {xs ys : List Copy.ARM64.Observation}

theorem CopiedPacket.step_frame (a : CopiedPacket l b i s t u xs ys)
    (q : BitVec 64) (away : OutsideCopies b id q)
    (off : 96 ≤ (q - (s.sp - 96)).toNat)
    (access : BlockAccess u .decode) :
    (toDecoder l u).mem.read8 q = s.mem.read8 q := by
  have h := a.start.prepare a.first a.transfer
  obtain ⟨_,pc,_,_,_,_⟩ := h.copied a.start a.first a.second
  obtain ⟨ip,mem,_⟩ := decode_effect u access
  rw [pc,BitVec.add_assoc] at ip
  have last : (toDecoder l u).mem = u.mem := by
    change (runDecoded [branch l .packetDecode] (runDecoded decodeArgs u)).mem = _
    rw [call_effect l .packetDecode s.pc _ ip]
    exact mem
  obtain ⟨_,_,_,_,_,_,_,_,saved,_⟩ := entry_shape l s a.start.frame
  rw [last]
  refine Eq.trans (b := (toEndpoint l s).mem.read8 q) ?_ ?_
  case refine_2 =>
    rw [saved]
    exact read8_of_cell _ (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 12 _ off)
  refine away.keep (n := t.mem) (u := (toPayload l (normalized t)).mem)
    a.start.valid (a.start.first.result a.first).1 ?_ (h.next.result a.second).1
  rw [h.memory]

end Discv5.OnDatagram.ARM64
