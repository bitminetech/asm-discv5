import ImportedProofs.Secp256k1Sign.DatagramPrefix
import ImportedProofs.Secp256k1Sign.DatagramTransferX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] execute Mem.readSize Mem.writeSize normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : Cpu}
  {xs ys : List Observation} {f g : Grants}

open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Crypto.X86_64 (byteView_write64)

structure CopiedPacket (l : LinkLayout) (b : Buffers) (i : Input) (f g : Grants)
    (s t u : Cpu) (xs ys : List Observation) : Prop where
  start : Start l b i f s
  first : Completed (toEndpoint l s) t xs
  entry : Entry g (toPayload l (normalized t))
  second : Completed (toPayload l (normalized t)) u ys

def HeaderSpace (b : Buffers) (s : Cpu) :=
  ∀ j < 32, let q := b.scratch + BitVec.ofNat 64 j
    48 ≤ (q - savedBase s).toNat ∧ 8 ≤ (q - (s.regs.rsp - 64)).toNat

theorem CopiedPacket.state (p : CopiedPacket l b i f g s t u xs ys)
    (off : HeaderSpace b s) : ContextSame b (byteView s.mem) (byteView u.mem) := by
  have h := p.start.prepare p.first p.entry
  have setup : ContextSame b (packetMemory (normalize (byteView t.mem) b.scratch) b)
      (byteView (toPayload l (normalized t)).mem) := by
    rw [h.memory]
    intro j hj
    apply read8_write64_outside_ne
    intro k eq
    have apart := (off j hj).2
    rw [eq,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at apart
    omega
  have keep : ContextSame b (byteView (toEndpoint l s).mem) (byteView u.mem) := by
    refine p.start.space.context (n := byteView t.mem) p.start.valid ?_ setup ?_
    · rw [byte_reader,byte_reader]
      exact (p.start.first.result p.first).1
    · rw [byte_reader,byte_reader]
      exact (h.next.result p.second).1
  obtain ⟨_,_,_,_,_,_,_,_,mem,_⟩ := entry_shape l s p.start.live p.start.endpoint
  intro j hj
  refine (keep j hj).trans ?_
  rw [RecordBuild.Change.window,RecordBuild.Change.window,byte_reader,byte_reader,mem,
    store64_outside _ _ _ _ (off j hj).2,← frame_saved_memory .entry]
  exact frame_saved_outside .entry s _ (off j hj).1

theorem CopiedPacket.ready (p : CopiedPacket l b i f g s t u xs ys)
    (off : HeaderSpace b s) (state : (byteView s.mem).read64 (b.scratch+8) = b.state)
    (hit : canonical (target l s.rip .packetDecode) = true)
    (prog : PacketDecode.X86_64.Program) (link : prog.wrapper = target l s.rip .packetDecode)
    (auth : Crypto.Baseline.Authority)
    (entry : PacketDecode.X86_64.Entry prog auth (toDecoder l u) i.inbound i.node) :
    let v := toDecoder l u
    (∃ a : DecodeEntry prog (decodeSite l s.rip b (s.regs.rsp-64+8)) i v, a.authority = auth) ∧
      Stored b i (byteView v.mem) ∧ v.regs.r15 = b.scratch := by
  have h := p.start.prepare p.first p.entry
  obtain ⟨stored,pc,sp,ok,ctx,packet⟩ := h.copied p.start p.first p.second
  have ptr : (byteView u.mem).read64 (b.scratch+8) = b.state :=
    ((p.state off).word 8 (by decide)).trans state
  let entered := decoder_entry l s.rip b u pc ok hit ctx packet ptr prog link auth entry
  obtain ⟨_,_,mem,_,_,reg,_⟩ := handoff l s.rip b u pc ok hit ctx packet ptr
  refine ⟨?_,stored.transfer p.start.valid ?_,reg⟩
  · rw [← sp]
    exact ⟨entered,rfl⟩
  intro q hq
  rw [mem,byteView_write64,sp,BitVec.add_sub_cancel]
  exact read8_write64_outside_ne _ _ _ _ (p.start.push q (.inr hq))

end Discv5.OnDatagram.X86_64
