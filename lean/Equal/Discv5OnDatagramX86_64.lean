import Requirements.Discv5OnDatagramX86_64
import Equal.Discv5PacketDecodeX86_64

namespace Discv5.OnDatagram.X86_64

set_option maxRecDepth 54000
set_option maxHeartbeats 6200000

variable {p : Parameters} {a b : Invocation p}

structure Verified (a : Invocation p) (z : Journey a.ticket) (rest : Suffix) : Prop where
  execution : Ran a z rest
  reference : Agrees z.through z.child z.final
  abi : Returns a z
  safe : Safe a z rest
  bounded : Bounded a z rest
  concurrent : Concurrent a z rest
  effects : Effects a z rest

theorem Invocation.run (a : Invocation p) : ∃ z rest, Verified a z rest := by
  obtain ⟨z,bounds⟩ := a.ticket.complete
  obtain ⟨rest,log⟩ := z.log
  have protectedEvents := log.protected a.rights
  exact ⟨z,rest,log.ran,log.agrees,log.returns,
    ⟨z.through.checks,log.agrees,protectedEvents⟩,
    ⟨bounds,z.through.checks,z.through.path,path_bound _ _,by rw [accesses,List.length_map]; exact log.count,log.agrees⟩,
    protectedEvents.races,⟨log.agrees,protectedEvents.effects⟩⟩

theorem SamePublic.paired (h : SamePublic a b) : ∃ u v rest, Together a b u v rest := by
  obtain ⟨u,v,rest,both,left,right,eq⟩ := a.ticket.joint b.ticket h
  exact ⟨u,v,rest,left.ran,right.ran,both,eq,left.agrees,right.agrees⟩

end Discv5.OnDatagram.X86_64

namespace X86_64.discv5_on_datagram

open Discv5.OnDatagram.X86_64

private theorem equal_core : Discv5.Baseline.Equal requirements where
  reference := by
    intro p a
    obtain ⟨z,rest,h⟩ := a.run
    exact ⟨z,rest,h.execution,h.reference⟩
  abi := by
    intro p a
    obtain ⟨z,rest,h⟩ := a.run
    exact ⟨z,rest,h.execution,h.abi⟩
  memorySafety := by
    intro p a
    obtain ⟨z,rest,h⟩ := a.run
    exact ⟨z,rest,h.execution,h.safe⟩
  termination := by
    intro p a
    obtain ⟨z,rest,h⟩ := a.run
    exact ⟨z,rest,h.execution,h.bounded⟩
  concurrency := by
    intro p a
    obtain ⟨z,rest,h⟩ := a.run
    exact ⟨z,rest,h.execution,h.safe,h.concurrent⟩
  publicTrace := fun _ _ _ h => h.paired
  disclosure := by
    intro p a b h
    obtain ⟨u,v,rest,both⟩ := h.paired
    exact ⟨u,v,rest,both,both.2.2.1.destination⟩
  timing := by
    intro p a b cost h
    obtain ⟨u,v,rest,both⟩ := h.paired
    exact ⟨u,v,rest,both,congrArg cost both.2.2.2.1⟩
  effects := by
    intro p a
    obtain ⟨z,rest,h⟩ := a.run
    exact ⟨z,rest,h.execution,h.effects⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  (And.intro equal_core _root_.X86_64.discv5_packet_decode.equal).1

end X86_64.discv5_on_datagram
