import ImportedProofs.Discv5PacketDecode.X86_64.DecodeCall

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment)
open EthLibPacket.Networking.Discv5 (NodeId PROTOCOL_ID)
open EthLibPacket.Cryptography.Aes (Block)

def decodeBudget (packet : ByteList) : Nat :=
  1500 + (masked packet.bytes).length + ctrBudget (maskInput packet.bytes).bytes.size

private theorem linear_length (ops : List Instr) (s : Cpu) :
    (linearEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [linearEvents, List.length_cons, ih]

private theorem copy_length (base dst src stack : Val) (n : Nat) :
    (Discv5.Copy.X86_64.callTrace base dst src stack n).length = n + 4 := by
  simp [Discv5.Copy.X86_64.callTrace, Discv5.Copy.X86_64.copyTrace]

private theorem length_events_bound (base : Val) (n : Nat) : (lengthEvents base n).length ≤ 4 := by
  unfold lengthEvents
  split <;> first | exact (by decide : 2 ≤ 4) | exact (by decide : 4 ≤ 4)

private theorem exit_length (base : Val) (s : Cpu) (accepted : Bool) : (exitEvents base s accepted).length ≤ 10 := by
  cases accepted <;> simp [exitEvents, linear_length, resultEvents, restore]

private theorem opening_bound (p : Program) (s : Cpu) (packet : ByteList) :
    (maskOpeningEvents p s packet).length ≤ 64 := by
  have bound := length_events_bound p.wrapper packet.bytes.size
  have count : (countEvents p.wrapper).length = 4 := rfl
  have lists : (maskListEvents p.wrapper (privateStack s)).length = 9 := rfl
  simp only [maskOpeningEvents, List.length_append, linear_length, ivEvents, count, lists,
    prologue, List.length_cons, List.length_nil]
  omega

private theorem handshake_guard_bound (p : Program) (plain : Val) (bytes : List UInt8) :
    (handshakeGuardEvents p plain bytes).length ≤ 9 := by
  unfold handshakeGuardEvents
  repeat' split
  all_goals first | exact (by decide : 2 ≤ 9) | exact (by decide : 4 ≤ 9) |
    exact (by decide : 6 ≤ 9) | exact (by decide : 9 ≤ 9)

private theorem auth_events_bound (p : Program) (s : Cpu) (flag : UInt8) (bytes : List UInt8) :
    (authEvents p s flag bytes).length ≤ 480 := by
  unfold authEvents
  split
  · split
    · simp [messageAuthEvents, authCopyArgEvents, authCopyEvents, copy_length]
    · decide
  · split
    · split
      · simp [challengeAuthEvents, authCopyArgEvents, authCopyEvents, copy_length, sequenceSetupEvents,
          sequenceArgEvents, sequenceLoadEvents, Discv5.LoadBE.X86_64.callTrace_length, sequenceDeliverEvents]
      · decide
    · split
      · have guards := handshake_guard_bound p (plaintextBase s) bytes
        simp only [List.length_append, List.length_map]
        split
        · rename_i fits
          have size := fits.2.2.2
          simp only [handshakeBodyEvents, List.length_append, List.length_map, recordCountEvents,
            authCopyArgEvents, authCopyEvents, copy_length, recordSetupEvents, recordArgEvents,
            List.length_cons, List.length_nil]
          omega
        · simp only [List.length_nil, Nat.add_zero]
          omega
      · decide

private theorem auth_tail_bound (p : Program) (s : Cpu) (packet : ByteList) (node : NodeId) (iv : Block)
    (size : authSize (clearBytes packet node iv) ≤ 473) : (authTailEvents p s packet node iv).length ≤ 1100 := by
  have auth := auth_events_bound p s (clearFlag packet node iv) (authBytes packet node iv)
  have exit := exit_length p.wrapper s (v4Auth (clearFlag packet node iv) (authBytes packet node iv)).isSome
  have dispatch : (authStartEvents p s (clearFlag packet node iv)).length ≤ 13 := by
    unfold authStartEvents authDispatchEvents
    split
    · exact (by decide : 11 ≤ 13)
    · split <;> exact (by decide : 13 ≤ 13)
  simp only [authTailEvents, List.length_append, List.length_map, associatedIvSetupEvents,
    associatedIvEvents, associatedIvCopyEvents, associatedDataSetupEvents, associatedDataEvents,
    associatedDataCopyEvents, copy_length, List.length_cons, List.length_nil]
  omega

private theorem tail_bound (p : Program) (s : Cpu) (packet : ByteList) (node : NodeId) (iv : Block) :
    (decodeTailEvents p s packet node iv).length ≤ 1400 := by
  have proto : (protocolEvents p (plaintextBase s)
      (decide ((clearBytes packet node iv).take 4 ≠ PROTOCOL_ID.take 4))).length ≤ 8 := by
    unfold protocolEvents
    split <;> first | exact (by decide : 5 ≤ 8) | exact (by decide : 8 ≤ 8)
  have exit := exit_length p.wrapper s false
  have envelope : (envelopeEvents p s (clearFlag packet node iv) packet.bytes.size
      (authSize (clearBytes packet node iv))).length ≤ 14 := by
    unfold envelopeEvents envelopeGuardEvents
    repeat' split
    all_goals first | exact (by decide : 8 ≤ 14) | exact (by decide : 10 ≤ 14) |
      exact (by decide : 12 ≤ 14) | exact (by decide : 14 ≤ 14)
  simp only [decodeTailEvents, List.length_append, List.length_map]
  split
  · simp only [List.length_map]
    omega
  · simp only [List.length_append, List.length_map, versionEvents, List.length_cons, List.length_nil]
    split
    · simp only [List.length_map]
      omega
    · simp only [List.length_append, List.length_map, nonceSetupEvents, nonceEvents, nonceCopyEvents,
        copy_length, List.length_cons, List.length_nil]
      split
      · simp only [List.length_map]
        omega
      · rename_i ok
        have size : authSize (clearBytes packet node iv) ≤ 473 := by
          unfold badEnvelope at ok
          omega
        have tail := auth_tail_bound p s packet node iv size
        omega

theorem Entry.decode_bounded {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ out events, NativeSchedule p a peer tick initial events out ∧
      DecodeResult p initial out packet (reference node packet.bytes) ∧ events.length ≤ decodeBudget packet := by
  by_cases size : WellSized packet
  · obtain ⟨iv, _, _, ivValue, maskRun, ready, saved, child, _, exactPrefix, bound⟩ :=
      entry.decode_start size peer tick
    obtain ⟨out, events, run, result, exactEvents⟩ :=
      entry.decode_after_mask peer tick size ivValue maskRun ready saved
    refine ⟨out, events, run, result, ?_⟩
    have opening := opening_bound p initial packet
    have suffix := tail_bound p initial packet node iv
    have args : (ctrArgumentEvents p (privateStack initial)).length = 5 := rfl
    simp only [exactEvents, exactPrefix, unmaskEvents, List.length_append, List.length_map,
      maskedCopyEvents, copy_length, args, decodeBudget]
    omega
  · obtain ⟨out, events, run, result, exactEvents⟩ := entry.reject_size_events peer tick size
    refine ⟨out, events, run, result, ?_⟩
    have guard := length_events_bound p.wrapper packet.bytes.size
    have exit := exit_length p.wrapper initial false
    simp only [exactEvents, List.length_append, List.length_map, linear_length, prologue,
      List.length_cons, List.length_nil, decodeBudget]
    omega

end Discv5.PacketDecode.X86_64
