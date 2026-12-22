import ImportedProofs.Secp256k1Sign.DatagramEmptyTransferX86_64

namespace Discv5.OnDatagram.X86_64.Example

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (CtrRoutine literals)
open Crypto.Baseline (Region Authority)
open Discv5.Baseline (Address)

set_option maxHeartbeats 6200000
set_option maxRecDepth 56000

variable {t u : Cpu} {xs ys : List Observation}
  (a : CopiedPacket .linuxNode buffers input grants grants cpu t u xs ys)

attribute [local irreducible] Mem.readSize Mem.writeSize

structure Mounted (v : Cpu) : Prop where
  resident : Resident v.mem
  forward : v.flags.df = false
  top : v.regs.rsp = 0xe0008
  link : v.mem.readSize .q v.regs.rsp = 0x234414
  src : v.regs.rdi = 0x61f90
  node : v.regs.rsi = 0x10048
  out : v.regs.rdx = 0x60088

theorem hit : canonical (target .linuxNode cpu.rip .packetDecode) = true := by decide +kernel

include a in
theorem mounted : Mounted (toDecoder .linuxNode u) := by
  have h := a.start.prepare a.first a.entry
  have post := (transfer a.first).1.copy h.next a.second (by decide +kernel)
  obtain ⟨_,pc,sp,live,ctx,packet⟩ := h.copied a.start a.first a.second
  have ptr := ((a.state header).word 8 (by decide)).trans pointer
  obtain ⟨_,link,mem,top,_,_,src,node,out⟩ :=
    handoff .linuxNode cpu.rip buffers u pc live hit ctx packet ptr
  refine ⟨?_,?_,top.trans (congrArg (· - 8) sp),link,src,node,out⟩
  · rw [mem]
    exact post.store (by rw [sp];decide +kernel) _
  · obtain ⟨ip,ok,df,_⟩ := decode_effect u live
    rw [pc,BitVec.add_assoc] at ip
    have call : toDecoder .linuxNode u = enter .linuxNode .packetDecode cpu.rip (execute decodeArgs u) :=
      call_effect .linuxNode .packetDecode cpu.rip _ ok ip hit
    rw [call]
    exact df.trans (a.second.1.forward a.entry.dfClear)

end Discv5.OnDatagram.X86_64.Example
