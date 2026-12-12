import ImportedProofs.Discv5PacketDecode.X86_64.NonceStage

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

private def authLengthPath : List (Nat × Instr) :=
  [291, 296, 301, 304, 306, 314].zip authLengthPrefix

def authLengthEvents (p : Program) (initial : Cpu) : List Event :=
  [(p.wrapper + 291#64, loadHeaderByte .rax 21, [⟨false, plaintextBase initial + 21#64, 1⟩]),
   (p.wrapper + 296#64, loadHeaderByte .rcx 22, [⟨false, plaintextBase initial + 22#64, 1⟩]),
   (p.wrapper + 301#64, loadAuthHigh, []),
   (p.wrapper + 304#64, combineAuth, []),
   (p.wrapper + 306#64, putWord .rsp 1048 (.reg .rax) 8, [⟨true, privateStack initial + 1048#64, 8⟩]),
   (p.wrapper + 314#64, pointer .rcx .r14 (-39) 4, [])]

set_option maxRecDepth 12000 in
theorem Entry.auth_length_replay {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : ClearPrefix p initial s packet node iv) (pc : s.rip = p.wrapper + 291#64) :
    ∃ trace : List Event, Replay p.wrapper p.calls a s trace (runLinear authLengthPrefix s) ∧
      trace = authLengthEvents p initial := by
  have live := ready.live
  let high := step (loadHeaderByte .rax 21) s
  let low := step (loadHeaderByte .rcx 22) high
  let shifted := step loadAuthHigh low
  let combined := step combineAuth shifted
  have highIP : high.rip = p.wrapper + 296#64 := by
    simp [high, header_byte_loaded s live, pc, BitVec.add_assoc]
  have highLive : high.ms = none := by simp [high, header_byte_loaded s live, live]
  have highPlain : high.regs.get .r15 = plaintextBase initial := by
    simp [high, header_byte_loaded s live, Regs.get_set_ne, ready.source]
  have lowIP : low.rip = p.wrapper + 301#64 := by
    simp [low, header_byte_loaded high highLive, highIP, BitVec.add_assoc]
  have lowLive : low.ms = none := by simp [low, header_byte_loaded high highLive, highLive]
  obtain ⟨shiftRegs, shiftIP, _, shiftLive⟩ := auth_high_effect low lowLive
  have shiftedIP : shifted.rip = p.wrapper + 304#64 := by rw [shiftIP, lowIP, BitVec.add_assoc]; rfl
  obtain ⟨joinedRegs, joinIP, _, joinedLive⟩ := auth_or_effect shifted shiftLive
  have joinedIP : combined.rip = p.wrapper + 306#64 := by rw [joinIP, shiftedIP, BitVec.add_assoc]; rfl
  have joinedRunning : combined.ms = none := joinedLive
  have joinedStack : combined.regs.get .rsp = privateStack initial := by
    rw [joinedRegs, shiftRegs]
    simp [low, header_byte_loaded high highLive, high, header_byte_loaded s live, Regs.get_set_ne, ready.stack]
  have path : ReadyPath p initial packet.size authLengthPath s := by
    simp only [authLengthPath, authLengthPrefix, List.zip_cons_cons, List.zip_nil_left, ReadyPath]
    refine ⟨.load_header_byte pc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) live ?_,
      .load_header_byte highIP (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) highLive ?_,
      .empty lowIP (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        lowLive rfl,
      .empty shiftedIP (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        shiftLive rfl,
      .put_word joinedIP (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        joinedLive rfl ?_, ?_, trivial⟩
    · intro x hit
      rw [ready.source] at hit
      exact entry.plaintext_read (offset := 21) (by decide) hit
    · intro x hit
      change DataByte ⟨false, high.regs.get .r15 + 22#64, 1⟩ x at hit
      rw [highPlain] at hit
      exact entry.plaintext_read (offset := 22) (by decide) hit
    · intro x hit
      change DataByte ⟨true, combined.regs.get .rsp + 1048#64, 8⟩ x at hit
      rw [joinedStack, privateStack_base initial 1048] at hit
      exact entry.region_stack (offset := 2480) (by decide) hit
    · change ReadyStep p initial packet.size 314 _ (step (putWord .rsp 1048 (.reg .rax) 8) combined)
      apply ReadyStep.empty <;> first | decide +kernel | rfl |
        simp [step_putRegister combined joinedRunning, joinedRunning, joinedIP, BitVec.add_assoc]
  obtain ⟨trace, ran⟩ := entry.execute_path ready.images path
  refine ⟨trace, ran.replay, ?_⟩
  let written := step (putWord .rsp 1048 (.reg .rax) 8) combined
  have writtenIP : written.rip = p.wrapper + 314#64 := by
    simp [written, step_putRegister combined joinedRunning, joinedIP, BitVec.add_assoc]
  have firstSeen : localAccesses s (loadHeaderByte .rax 21) =
      some [⟨false, plaintextBase initial + 21#64, 1⟩] := by
    simp [localAccesses, loadHeaderByte, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, ready.source]
  have secondSeen : localAccesses high (loadHeaderByte .rcx 22) =
      some [⟨false, plaintextBase initial + 22#64, 1⟩] := by
    simp [localAccesses, loadHeaderByte, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, highPlain]
  have shiftSeen : localAccesses low loadAuthHigh = some [] := rfl
  have combineSeen : localAccesses shifted combineAuth = some [] := rfl
  have writeSeen : localAccesses combined (putWord .rsp 1048 (.reg .rax) 8) =
      some [⟨true, privateStack initial + 1048#64, 8⟩] := by
    simp [localAccesses, putWord, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, joinedStack]
  have nextSeen : localAccesses written (pointer .rcx .r14 (-39) 4) = some [] := rfl
  rw [ran.events_eq]
  change [(s.rip, _, (localAccesses s _).getD []), (high.rip, _, (localAccesses high _).getD []),
    (low.rip, _, (localAccesses low _).getD []), (shifted.rip, _, (localAccesses shifted _).getD []),
    (combined.rip, _, (localAccesses combined _).getD []),
    (written.rip, _, (localAccesses written _).getD [])] = _
  rw [pc, highIP, lowIP, shiftedIP, joinedIP, writtenIP,
    firstSeen, secondSeen, shiftSeen, combineSeen, writeSeen, nextSeen]
  rfl

end Discv5.PacketDecode.X86_64
