import ImportedProofs.Secp256k1Sign.DatagramPrefix
import ImportedProofs.Secp256k1Sign.DatagramTransferARM64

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

structure CopiedPacket (l : LinkLayout) (b : Buffers) (i : Input) (s t u : State)
    (xs ys : List Copy.ARM64.Observation) : Prop where
  start : Start l b i s
  first : Completed (toEndpoint l s) t xs
  transfer : Transfer l i t
  second : Completed (toPayload l (normalized t)) u ys

theorem CopiedPacket.state (p : CopiedPacket l b i s t u xs ys)
    (off : ∀ j < 32, 96 ≤ (b.scratch + BitVec.ofNat 64 j - (s.sp-96)).toNat) :
    ContextSame b s.mem u.mem := by
  have h := p.start.prepare p.first p.transfer
  have keep : ContextSame b (toEndpoint l s).mem u.mem := by
    refine p.start.space.context (n := t.mem) (u := (toPayload l (normalized t)).mem)
      p.start.valid (p.start.first.result p.first).1 ?_ (h.next.result p.second).1
    rw [h.memory]
    exact fun _ _ => rfl
  obtain ⟨_,_,_,_,_,_,_,_,mem,_⟩ := entry_shape l s p.start.frame
  rw [mem] at keep
  exact fun j hj => (keep j hj).trans
    (read8_of_cell _ (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 12 _ (off j hj)))

theorem CopiedPacket.ready (p : CopiedPacket l b i s t u xs ys)
    (off : ∀ j < 32, 96 ≤ (b.scratch + BitVec.ofNat 64 j - (s.sp-96)).toNat)
    (state : s.mem.read64 (b.scratch+8) = b.state) (read : BlockAccess u .decode)
    (g : Decoder)
    (entry : PacketDecode.ARM64.Entry (target l s.pc .packetDecode) g.copy g.ctr g.loadBE g.calls
      (toDecoder l u) i.inbound i.node)
    (copy : (⟨g.copy,48⟩ : Region).Disjoint (PacketDecode.ARM64.imageRegion (target l s.pc .packetDecode)))
    (load : (⟨g.loadBE,32⟩ : Region).Disjoint (PacketDecode.ARM64.imageRegion (target l s.pc .packetDecode))) :
    let v := toDecoder l u
    DecodeEntry g (decodeSite l s.pc b (s.sp-96)) i v ∧
      Stored b i v.mem ∧ v.readReg64 (.gpr 28) = b.scratch := by
  have h := p.start.prepare p.first p.transfer
  obtain ⟨stored,pc,sp,_,ctx,packet⟩ := h.copied p.start p.first p.second
  have ptr : u.mem.read64 (b.scratch+8) = b.state :=
    ((p.state off).word 8 (by decide)).trans state
  have ok := decoder_entry l s.pc b u pc read ctx packet ptr g entry copy load
  rw [sp] at ok
  obtain ⟨_,_,mem,_,_,reg,_⟩ := handoff l s.pc b u pc read ctx packet ptr
  exact ⟨ok,mem.symm ▸ stored,reg⟩

end Discv5.OnDatagram.ARM64
