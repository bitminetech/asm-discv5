import ImportedProofs.Secp256k1Sign.StepPacketLoanX86_64

namespace Discv5.OnDatagram.X86_64

set_option maxRecDepth 54000
set_option maxHeartbeats 6200000

variable {p : Parameters} {W : BitVec 64 → Prop}

theorem Invocation.step (a : Invocation p) (h : StepLoan a.ticket W) :
    ∃ z rest, Verified a z rest ∧ ∀ q, W q → z.final.mem.read q = a.cpu.mem.read q := by
  obtain ⟨first,bounds⟩ := a.ticket.complete
  obtain ⟨tr,final,done,keep⟩ := h.finish first.through
  let z : Journey a.ticket := ⟨first.t,first.u,first.xs,first.ys,first.front,first.events,
    first.v,first.decode,tr,final,done⟩
  obtain ⟨rest,log⟩ := z.log
  refine ⟨z,rest,?_,keep⟩
  have protectedEvents := log.protected a.rights
  exact ⟨log.ran,log.agrees,log.returns,
    ⟨z.through.checks,log.agrees,protectedEvents⟩,
    ⟨bounds,z.through.checks,z.through.path,path_bound _ _,by rw [accesses,List.length_map]; exact log.count,log.agrees⟩,
    protectedEvents.races,⟨log.agrees,protectedEvents.effects⟩⟩

end Discv5.OnDatagram.X86_64
