import ImportedProofs.Secp256k1Sign.DatagramEmptyRouteX86_64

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

def ticket : Ticket authority .linuxNode decoder buffers input grants grants cpu where
  start := start
  next := next
  off := header
  state := pointer
  hit := hit
  link := by decide +kernel
  decoder := child
  load _ _ _ _ c := loader (mounted c)
  tick := 0
  schedule _ a := schedule a
  route _ _ _ _ c a _ := route c a

def parameters : Parameters := ⟨buffers,.linuxNode,decoder⟩

def invocation : Invocation parameters := ⟨input,cpu,authority,grants,grants,ticket,scope,rights⟩

theorem inhabited : Nonempty (Invocation parameters) := ⟨invocation⟩

theorem comparable : SamePublic invocation invocation := by
  refine ⟨⟨rfl,rfl,Iff.rfl⟩,rfl,rfl,?_⟩
  intro a b d e arrived
  cases empty.symm.trans arrived.selected

theorem witness : (∃ z rest, Ran invocation z rest ∧ Agrees z.through z.child z.final ∧
    Returns invocation z ∧ Safe invocation z rest ∧ Bounded invocation z rest) ∧
    ∃ u v rest, Together invocation invocation u v rest := by
  constructor
  · obtain ⟨z,bounds⟩ := invocation.ticket.complete
    obtain ⟨rest,log⟩ := z.log
    exact ⟨z,rest,log.ran,log.agrees,log.returns,
      ⟨z.through.checks,log.agrees,log.protected invocation.rights⟩,
      ⟨bounds,z.through.checks,z.through.path,path_bound _ _,
        by rw [accesses,List.length_map];exact log.count,log.agrees⟩⟩
  · obtain ⟨u,v,rest,both,left,right,eq⟩ := invocation.ticket.joint invocation.ticket comparable
    exact ⟨u,v,rest,left.ran,right.ran,both,eq,left.agrees,right.agrees⟩

end Discv5.OnDatagram.X86_64.Example
