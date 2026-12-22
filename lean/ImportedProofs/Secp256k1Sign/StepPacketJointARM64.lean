import ImportedProofs.Secp256k1Sign.StepPacketCoupleARM64

namespace Discv5.OnDatagram.ARM64

set_option maxRecDepth 54000
set_option maxHeartbeats 6200000

variable {p : Parameters} {W : BitVec 64 → Prop}


theorem Invocation.logged (a : Invocation p) (z : Journey a.ticket) (rest : Suffix)
    (bounds : MovesBounded a z) (log : Logged z.through z.child z.final rest) :
    Verified a z rest := by
  have protectedEvents := log.protected a.rights
  exact ⟨log.ran,log.agrees,log.returns,
    ⟨z.through.checks,log.agrees,protectedEvents⟩,
    ⟨bounds,z.through.checks,z.through.path,path_bound _ _,by rw [accesses,List.length_map]; exact log.count,log.agrees⟩,
    protectedEvents.races,⟨log.agrees,protectedEvents.effects⟩⟩

theorem Invocation.loop_pair {V : BitVec 64 → Prop} (a b : Invocation p)
    (pub : LoopPublic a.ticket b.ticket W V) (left : StepLoan a.ticket W) (right : StepLoan b.ticket V) :
    ∃ u v rest, Together a b u v rest ∧ Verified a u rest ∧ Verified b v rest ∧
      (∀ p, W p → u.final.mem.read8 p = a.cpu.mem.read8 p) ∧
      (∀ p, V p → v.final.mem.read8 p = b.cpu.mem.read8 p) := by
  obtain ⟨u,v,pair,kept,kept'⟩ := a.ticket.loop_pair b.ticket pub left right
  obtain ⟨rest,one,two⟩ := pair.after.logs
  have bounded : MovesBounded b v := by
    have xs : u.xs = v.xs := pair.before.endpoint
    have ys : u.ys = v.ys := pair.before.packet
    rw [MovesBounded,← xs,← ys,← pub.packet.public.size]
    exact pair.before.bounded
  exact ⟨u,v,rest,⟨one.ran,two.ran,pair,pair.before.trace rest,one.agrees,two.agrees⟩,
    a.logged u rest pair.before.bounded one,b.logged v rest bounded two,kept,kept'⟩

end Discv5.OnDatagram.ARM64
