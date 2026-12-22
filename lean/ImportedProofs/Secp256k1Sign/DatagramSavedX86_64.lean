import ImportedProofs.Secp256k1Sign.DatagramFinishX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] Mem.readSize Mem.writeSize normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : Cpu}
  {xs ys : List Observation} {f g : Grants}


open Crypto.X86_64 (byteView_write64)
open Crypto.ARM64.Imported (read8_write64_outside_ne)

theorem saved_off (s : Cpu) (j : Nat) (hj : j < 56) :
    8 ≤ (savedBase s + BitVec.ofNat 64 j - (s.regs.rsp-64)).toNat := by
  have eq : savedBase s + BitVec.ofNat 64 j - (s.regs.rsp-64) =
      BitVec.ofNat 64 (16+j) := by
    change s.regs.rsp - 48 + BitVec.ofNat 64 j - (s.regs.rsp-64) = _
    rw [BitVec.ofNat_add]
    bv_omega
  rw [eq,BitVec.toNat_ofNat]
  omega

theorem CopiedPacket.saved (a : CopiedPacket l b i f g s t u xs ys)
    (away : ∀ j < 56, OutsideCopies b id (savedBase s + BitVec.ofNat 64 j))
    (hit : canonical (target l s.rip .packetDecode) = true) :
    RecordBuild.X86_64.Saved s (toDecoder l u) := by
  have h := a.start.prepare a.first a.entry
  obtain ⟨_,pc,sp,live,_,_⟩ := h.copied a.start a.first a.second
  obtain ⟨ip,ok,_,mem,top,_⟩ := decode_effect u live
  rw [pc,BitVec.add_assoc] at ip
  have last : (toDecoder l u).mem = u.mem.writeSize .q (s.regs.rsp-64) (s.rip+132) := by
    have call : toDecoder l u = enter l .packetDecode s.rip (execute decodeArgs u) :=
      call_effect l .packetDecode s.rip _ ok ip hit
    rw [call]
    change (execute decodeArgs u).mem.writeSize .q ((execute decodeArgs u).regs.get .rsp-8) (s.rip+132) = _
    change u.regs.get .rsp = s.regs.rsp-64+8 at sp
    rw [mem,top,sp,BitVec.add_sub_cancel]
  obtain ⟨_,_,_,_,_,_,_,_,first,_⟩ := entry_shape l s a.start.live a.start.endpoint
  intro j hj
  have off := saved_off s j hj
  have kept : (byteView u.mem).read8 (savedBase s + BitVec.ofNat 64 j) =
      (byteView (toEndpoint l s).mem).read8 (savedBase s + BitVec.ofNat 64 j) := by
    refine (away j hj).keep (n := byteView t.mem)
      (u := byteView (toPayload l (normalized t)).mem) a.start.valid ?_ ?_ ?_
    · rw [byte_reader,byte_reader]
      exact (a.start.first.result a.first).1
    · rw [h.memory]
      apply read8_write64_outside_ne
      intro k eq
      rw [eq,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at off
      omega
    · rw [byte_reader,byte_reader]
      exact (h.next.result a.second).1
  rw [byte_reader,byte_reader,first,store64_outside _ _ _ _ off] at kept
  rw [last,store64_outside _ _ _ _ off,kept]

end Discv5.OnDatagram.X86_64
