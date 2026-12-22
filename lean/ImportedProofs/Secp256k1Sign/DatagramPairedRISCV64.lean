import ImportedProofs.Secp256k1Sign.DatagramPrefix
import ImportedProofs.Secp256k1Sign.DatagramReadyRISCV64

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


def NextCopy (layout : TranslatedMemory) (l : LinkLayout) (p : Placement)
    (s : CPU) (m : RegisterMachine) : Prop :=
  ∀ n xs, Call (target l s.pc .copyEndpoint) m n xs →
    ∃ o, VirtualState layout o (toPayload l s.pc (normalized
        (projection layout n (toEndpoint l s)))) ∧ Entry p (target l s.pc .copyPacket) o

theorem Start.pair {j : Input} {r : CPU} {m' : RegisterMachine}
    (a : Start layout l b i p s m) (other : Start layout l b j p r m')
    (ip : r.pc = s.pc) (top : frameSP r = frameSP s) (size : j.packet.size = i.packet.size)
    (left : NextCopy layout l p s m) (right : NextCopy layout l p r m') :
    ∃ t u n o z n' o' z' xs ys, CopiedPacket layout l b i p s t m n o z xs ys ∧
      CopiedPacket layout l b j p r u m' n' o' z' xs ys ∧
      xs.length = 226 ∧ ys.length = 7 * i.packet.size + 2 := by
  have eq : endpointSite l r b = endpointSite l s b := by unfold endpointSite; rw [ip,top]
  have first := other.first
  rw [eq] at first
  obtain ⟨n,n',xs,h,k,len⟩ := a.first.pair first
  change Call (target l s.pc .copyEndpoint) m' n' xs at k
  rw [← ip] at k
  obtain ⟨o,v,e⟩ := left n xs h
  obtain ⟨o',v',e'⟩ := right n' xs k
  have same : payloadSite l r b j = payloadSite l s b i := by unfold payloadSite; rw [ip,top,size]
  have next := (other.prepare k rfl v' e').next
  rw [same] at next
  obtain ⟨z,z',ys,hu,kw,count⟩ := (a.prepare h rfl v e).next.pair next
  change Call (target l s.pc .copyPacket) o' z' ys at kw
  rw [← ip] at kw
  exact ⟨_,_,n,o,z,n',o',z',xs,ys,⟨a,h,rfl,v,e,hu⟩,⟨other,k,rfl,v',e',kw⟩,len,count⟩

end Discv5.OnDatagram.RISCV64
