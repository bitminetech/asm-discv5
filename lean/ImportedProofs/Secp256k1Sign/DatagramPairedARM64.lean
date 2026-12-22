import ImportedProofs.Secp256k1Sign.DatagramPrefix
import ImportedProofs.Secp256k1Sign.DatagramReadyARM64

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


def NextCopy (l : LinkLayout) (i : Input) (s : State) : Prop :=
  ∀ t xs, Completed (toEndpoint l s) t xs → Transfer l i t

theorem Start.pair {j : Input} {r : State} (a : Start l b i s)
    (other : Start l b j r) (ip : r.pc = s.pc) (top : r.sp = s.sp)
    (size : j.packet.size = i.packet.size)
    (left : NextCopy l i s) (right : NextCopy l j r) :
    ∃ t u v w xs ys, CopiedPacket l b i s t u xs ys ∧
      CopiedPacket l b j r v w xs ys ∧
      xs.length ≤ 164 ∧ ys.length ≤ 5 * i.packet.size + 4 := by
  have first := other.first
  rw [ip,top] at first
  obtain ⟨t,v,xs,h,k,n⟩ := a.first.pair first
  have ht := left t xs h
  have kv := right v xs k
  have next := (other.prepare k kv).next
  rw [ip,top,size] at next
  obtain ⟨u,w,ys,hu,kw,m⟩ := (a.prepare h ht).next.pair next
  exact ⟨t,u,v,w,xs,ys,⟨a,h,ht,hu⟩,⟨other,k,kv,kw⟩,n,m⟩

end Discv5.OnDatagram.ARM64
