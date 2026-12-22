import ImportedProofs.Secp256k1Sign.DatagramPrefix
import ImportedProofs.Secp256k1Sign.DatagramReadyX86_64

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


def NextCopy (l : LinkLayout) (g : Grants) (s : Cpu) : Prop :=
  ∀ t xs, Completed (toEndpoint l s) t xs → Entry g (toPayload l (normalized t))

theorem Start.pair {j : Input} {r : Cpu} {f' g' : Grants} (a : Start l b i f s)
    (other : Start l b j f' r) (ip : r.rip = s.rip) (top : r.regs.rsp = s.regs.rsp)
    (size : j.packet.size = i.packet.size)
    (left : NextCopy l g s) (right : NextCopy l g' r) :
    ∃ t u v w xs ys, CopiedPacket l b i f g s t u xs ys ∧
      CopiedPacket l b j f' g' r v w xs ys ∧
      xs.length = 36 ∧ ys.length = i.packet.size + 4 := by
  have first := other.first
  rw [ip,top] at first
  obtain ⟨t,v,xs,h,k,n⟩ := a.first.pair first
  have ht := left t xs h
  have kv := right v xs k
  have next := (other.prepare k kv).next
  rw [ip,top,size] at next
  obtain ⟨u,w,ys,hu,kw,m⟩ := (a.prepare h ht).next.pair next
  exact ⟨t,u,v,w,xs,ys,⟨a,h,ht,hu⟩,⟨other,k,kv,kw⟩,n,m⟩

end Discv5.OnDatagram.X86_64
