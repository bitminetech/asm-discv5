import ImportedProofs.Secp256k1Sign.DatagramLoaderX86_64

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


open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.PacketDecode.X86_64 (NativeSchedule NativeEvent)

variable {d : PacketDecode.X86_64.Program} {A : Authority} {v : Cpu}

open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Crypto.X86_64 (byteView_write64)

theorem CopiedPacket.decoder (a : CopiedPacket l b i f g s t u xs ys)
    (off : HeaderSpace b s) (state : (byteView s.mem).read64 (b.scratch+8) = b.state)
    (hit : canonical (target l s.rip .packetDecode) = true)
    (link : d.wrapper = target l s.rip .packetDecode)
    (host : PacketDecode.X86_64.DatagramLoader d A (toDecoder l u) i.inbound) :
    PacketDecode.X86_64.Entry d A (toDecoder l u) i.inbound i.node := by
  have h := a.start.prepare a.first a.entry
  obtain ⟨data,pc,sp,live,ctx,packet⟩ := h.copied a.start a.first a.second
  have ptr := ((a.state off).word 8 (by decide)).trans state
  obtain ⟨ip,_,mem,_,ok,_,src,node,_⟩ := handoff l s.rip b u pc live hit ctx packet ptr
  have keep (q : Word) (hit : source b i q ∨ retained b q) :
      (byteView (toDecoder l u).mem).read8 q = (byteView u.mem).read8 q := by
    rw [mem,byteView_write64,sp,BitVec.add_sub_cancel]
    exact read8_write64_outside_ne _ _ _ _ (a.start.push q hit)
  refine host.entry (ip.trans link.symm) ok a.start.valid.wellFormed ?_ ?_
  · rw [src]
    exact (data.transfer a.start.valid (fun q hq => keep q (.inr hq))).packet
  · intro j hj
    have lt : j < 32 := by simpa using hj
    let q := b.state+72+BitVec.ofNat 64 j
    have inside : source b i q := .inr ⟨j,lt,rfl⟩
    have value := a.start.space.node_value (n := byteView t.mem)
      (u := byteView (toPayload l (normalized t)).mem) (t := byteView u.mem)
      a.start.valid a.start.data (by rw [byte_reader,byte_reader]; exact (a.start.first.result a.first).1)
      (by rw [byte_reader,byte_reader]; exact (h.next.result a.second).1) ⟨j,lt⟩ (by
        rw [h.memory]
        exact read8_write64_outside_ne _ _ _ _ (a.start.push q (.inl inside)))
    rw [node,← byte_reader]
    simpa using (keep q (.inl inside)).trans value

end Discv5.OnDatagram.X86_64
