import ImportedProofs.Secp256k1Sign.DatagramPrefix
import ImportedProofs.Secp256k1Sign.DatagramTransferRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n o z : RegisterMachine} {s t : CPU}
  {xs ys : List Copy.RISCV64.Access}

structure CopiedPacket (layout : TranslatedMemory) (l : LinkLayout) (b : Buffers) (i : Input)
    (p : Placement) (s t : CPU) (m n o z : RegisterMachine)
    (xs ys : List Copy.RISCV64.Access) : Prop where
  start : Start layout l b i p s m
  first : Call (target l s.pc .copyEndpoint) m n xs
  project : t = projection layout n (toEndpoint l s)
  view : VirtualState layout o (toPayload l s.pc (normalized t))
  entry : Entry p (target l s.pc .copyPacket) o
  second : Call (target l s.pc .copyPacket) o z ys

theorem CopiedPacket.state (a : CopiedPacket layout l b i p s t m n o z xs ys)
    (off : ∀ j < 32, RecordChange.RISCV64.Outside s (b.scratch + BitVec.ofNat 64 j)) :
    ContextSame b s.mem (projection layout z (toPayload l s.pc (normalized t))).mem := by
  have h := a.start.prepare a.first a.project a.view a.entry
  have start := (a.start.first.project a.first a.start.view a.start.endpoint).1
  rw [← a.project] at start
  have last := (h.next.project a.second a.view a.start.payload).1
  have keep := a.start.space.context (n := t.mem) (u := (toPayload l s.pc (normalized t)).mem)
    a.start.valid start (by rw [h.memory]; exact fun _ _ => rfl) last
  obtain ⟨_,_,_,_,_,_,_,_,mem⟩ := entry_shape l s
  rw [mem] at keep
  intro j hj
  have old := RecordChange.RISCV64.preserved s _ (off j hj)
  rw [(RecordChange.RISCV64.open_frame s).memory] at old
  exact (keep j hj).trans old

theorem CopiedPacket.ready {u : CPU} {native : RegisterMachine}
    (a : CopiedPacket layout l b i p s t m n o z xs ys)
    (off : ∀ j < 32, RecordChange.RISCV64.Outside s (b.scratch + BitVec.ofNat 64 j))
    (state : s.mem.read64 (b.scratch+8) = b.state)
    (post : u = projection layout z (toPayload l s.pc (normalized t))) (g : Decoder)
    (entry : PacketDecode.RISCV64.Context g.layout g.ordinary g.placement g.image
      (g.borrow i (toDecoder l s.pc u)) i.inbound i.node native) :
    let v := toDecoder l s.pc u
    DecodeEntry g (decodeSite l s.pc b (frameSP s)) i v native ∧
      Stored b i v.mem ∧ v.reg 26 = b.scratch := by
  have h := a.start.prepare a.first a.project a.view a.entry
  have done := h.copied a.start a.first a.project a.second
  dsimp only at done
  rw [← post] at done
  obtain ⟨stored,pc,sp,ctx,packet⟩ := done
  have ptr : u.mem.read64 (b.scratch+8) = b.state := by
    rw [post]
    exact ((a.state off).word 8 (by decide)).trans state
  have ok := decoder_entry (g := g) l s.pc b pc ctx packet ptr entry
  rw [sp] at ok
  obtain ⟨_,_,mem,_,reg,_⟩ := handoff l s.pc b u pc ctx packet ptr
  exact ⟨ok,mem.symm ▸ stored,reg⟩

end Discv5.OnDatagram.RISCV64
