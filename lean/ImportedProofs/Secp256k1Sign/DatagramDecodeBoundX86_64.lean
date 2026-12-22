import Equal.Discv5PacketDecodeX86_64

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment)
open EthLibPacket.Networking.Discv5 (NodeId)

open private opening_bound tail_bound linear_length copy_length length_events_bound exit_length
  from ImportedProofs.Discv5PacketDecode.X86_64.Budget

set_option maxHeartbeats 5600000
set_option maxRecDepth 54000

/-- Keep the instruction budget on the very same pair of schedules used
    for the public trace, including the short length-rejection path. -/
theorem Entry.bounded_pair {p : Program} {a b : Authority} {s t : Cpu}
    {packet : ByteList} {node : NodeId} (entryS : Entry p a s packet node)
    (entryT : Entry p b t packet node) (same : SameInput s t)
    (peerS : Environment (p.scope s packet.size)) (peerT : Environment (p.scope t packet.size))
    (tickS tickT : Nat) :
    ∃ outS outT events, NativeSchedule p a peerS tickS s events outS ∧
      NativeSchedule p b peerT tickT t events outT ∧
      DecodeResult p s outS packet (reference node packet.bytes) ∧
      DecodeResult p t outT packet (reference node packet.bytes) ∧ events.length ≤ decodeBudget packet := by
  by_cases size : WellSized packet
  · obtain ⟨ivS, _, _, ivValueS, maskS, readyS, savedS, childS, ctrS, openingS, bound⟩ :=
      entryS.decode_start size peerS tickS
    obtain ⟨ivT, _, _, ivValueT, maskT, readyT, savedT, childT, ctrT, openingT, _⟩ :=
      entryT.decode_start size peerT tickT
    have iv : ivS = ivT := Option.some.inj (ivValueS.symm.trans ivValueT)
    obtain ⟨outS, eventsS, runS, resultS, exactS⟩ :=
      entryS.decode_after_mask peerS tickS size ivValueS maskS readyS savedS
    obtain ⟨outT, eventsT, runT, resultT, exactT⟩ :=
      entryT.decode_after_mask peerT tickT size ivValueT maskT readyT savedT
    have masked := unmask_events_public entryS entryT same ctrS ctrT
    have exactEvents : eventsS = eventsT := by
      rw [exactS, exactT, openingS, openingT, masked, iv, decode_tail_events_public p same]
    refine ⟨outS, outT, eventsS, runS, exactEvents.symm ▸ runT, resultS, resultT, ?_⟩
    have opening := opening_bound p s packet
    have suffix := tail_bound p s packet node ivS
    have args : (ctrArgumentEvents p (privateStack s)).length = 5 := rfl
    simp only [exactS, openingS, unmaskEvents, List.length_append, List.length_map,
      maskedCopyEvents, copy_length, args, decodeBudget]
    omega
  · obtain ⟨outS, evS, runS, resultS, eventsS⟩ := entryS.reject_size_events peerS tickS size
    obtain ⟨outT, evT, runT, resultT, eventsT⟩ := entryT.reject_size_events peerT tickT size
    have sameEvents : evS = evT := by
      rw [eventsS, eventsT, prologue_public same (entryS.pc.trans entryT.pc.symm) entryS.live entryT.live,
        exit_events_public p.wrapper same.stack false]
    refine ⟨outS, outT, evS, runS, sameEvents.symm ▸ runT, resultS, resultT, ?_⟩
    have guard := length_events_bound p.wrapper packet.bytes.size
    have exit := exit_length p.wrapper s false
    simp only [eventsS, List.length_append, List.length_map, linear_length, prologue,
      List.length_cons, List.length_nil, decodeBudget]
    omega

end Discv5.PacketDecode.X86_64
