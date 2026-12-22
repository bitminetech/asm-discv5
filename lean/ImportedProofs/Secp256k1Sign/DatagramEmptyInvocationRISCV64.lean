import ImportedProofs.Secp256k1Sign.DatagramEmptyRouteRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

def parameters : Parameters := ⟨buffers,flat,ordinary,placement,place,decoder⟩

def invocation : Invocation parameters := ⟨input,runtime,ticket⟩

theorem inhabited : Nonempty (Invocation parameters) := ⟨invocation⟩

theorem comparable : SamePublic invocation invocation := by
  refine ⟨⟨rfl,rfl,Iff.rfl⟩,rfl,rfl,rfl,?_⟩
  intro a c d e k x k' x' arrived
  cases empty.symm.trans arrived.selected

theorem witness : (∃ z rest, Ran invocation z rest ∧ Agrees z.through z.child z.final ∧
    Returns invocation z ∧ Safe invocation z rest ∧ Bounded invocation z rest) ∧
    ∃ u v rest, Together invocation invocation u v rest := by
  constructor
  · obtain ⟨z,bounds⟩ := invocation.ticket.complete
    obtain ⟨rest,log⟩ := z.log
    exact ⟨z,rest,log.ran,log.agrees,log.returns,
      ⟨z.through.checks,log.agrees,log.inside⟩,
      ⟨bounds,z.through.checks,z.through.path,path_bound _ _,log,log.agrees⟩⟩
  · obtain ⟨u,v,rest,both,left,right,eq⟩ := invocation.ticket.joint invocation.ticket comparable
    exact ⟨u,v,rest,left.ran,right.ran,both,eq,left.agrees,right.agrees⟩

end Discv5.OnDatagram.RISCV64.Example
