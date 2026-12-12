import ImportedProofs.Discv5PacketDecode.X86_64.ProtocolStage

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (Event DataByte)
open EthLibPacket.Networking.Discv5 (NodeId)

theorem ReadyStep.load_header_byte {p : Program} {initial s : Cpu} {size offset : Nat}
    {reg : GPR} {disp : Val} (pc : s.rip = p.wrapper + BitVec.ofNat 64 offset)
    (site : offset ∈ offsets) (notCall : offset ∉ calls) (fit : offset + 5 ≤ extent)
    (decoded : decode archiveTemplate offset = some (loadHeaderByte reg disp)) (live : s.ms = none)
    (held : ∀ x, DataByte ⟨false, s.regs.get .r15 + disp, 1⟩ x → (p.scope initial size).protected x) :
    ReadyStep p initial size offset (loadHeaderByte reg disp) s := by
  have seen : localAccesses s (loadHeaderByte reg disp) =
      some [⟨false, s.regs.get .r15 + disp, 1⟩] := by
    simp [localAccesses, loadHeaderByte, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes]
  exact ⟨pc, site, notCall, fit, decoded, live, one_read seen held⟩

private def versionPath : List (Nat × Instr) :=
  [(233, loadHeaderByte .rcx 6), (238, loadHeaderByte .rdx 7),
    (243, shiftVersionHigh), (246, combineVersion), (248, rejectVersion)]

def versionEvents (p : Program) (plain : Val) : List Event :=
  [(p.wrapper + 233#64, loadHeaderByte .rcx 6, [⟨false, plain + 6#64, 1⟩]),
   (p.wrapper + 238#64, loadHeaderByte .rdx 7, [⟨false, plain + 7#64, 1⟩]),
   (p.wrapper + 243#64, shiftVersionHigh, []),
   (p.wrapper + 246#64, combineVersion, []),
   (p.wrapper + 248#64, rejectVersion, [])]

set_option maxRecDepth 12000 in
theorem Entry.version_replay {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 233#64) (live : s.ms = none)
    (plain : s.regs.get .r15 = plaintextBase initial) (images : Images p s) :
    ∃ trace : List Event, Replay p.wrapper p.calls a s trace (versionGuard s) ∧
      trace = versionEvents p (plaintextBase initial) := by
  let high := step (loadHeaderByte .rcx 6) s
  let low := step (loadHeaderByte .rdx 7) high
  let shifted := step shiftVersionHigh low
  let combined := step combineVersion shifted
  have highIP : high.rip = p.wrapper + 238#64 := by
    simp [high, header_byte_loaded s live, pc, BitVec.add_assoc]
  have highLive : high.ms = none := by simp [high, header_byte_loaded s live, live]
  have highPlain : high.regs.get .r15 = plaintextBase initial := by
    simp [high, header_byte_loaded s live, Regs.get_set_ne, plain]
  have lowIP : low.rip = p.wrapper + 243#64 := by
    simp [low, header_byte_loaded high highLive, highIP, BitVec.add_assoc]
  have lowLive : low.ms = none := by simp [low, header_byte_loaded high highLive, highLive]
  obtain ⟨_, shiftIP, _, shiftLive⟩ := shift_version_state low lowLive
  have shiftedIP : shifted.rip = p.wrapper + 246#64 := by rw [shiftIP, lowIP, BitVec.add_assoc]; rfl
  obtain ⟨_, combineIP, _, combinedLive, _⟩ := combine_version_state shifted shiftLive
  have combinedIP : combined.rip = p.wrapper + 248#64 := by rw [combineIP, shiftedIP, BitVec.add_assoc]; rfl
  have path : ReadyPath p initial packet.size versionPath s := by
    simp only [versionPath, ReadyPath]
    refine ⟨.load_header_byte pc (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) live ?_,
      .load_header_byte highIP (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) highLive ?_,
      .empty lowIP (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        lowLive rfl,
      .empty shiftedIP (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        shiftLive rfl,
      .empty combinedIP (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        combinedLive rfl, trivial⟩
    · intro x hit
      rw [plain] at hit
      exact entry.plaintext_read (offset := 6) (by decide) hit
    · intro x hit
      change DataByte ⟨false, high.regs.get .r15 + 7#64, 1⟩ x at hit
      rw [highPlain] at hit
      exact entry.plaintext_read (offset := 7) (by decide) hit
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  refine ⟨trace, ran.replay, ?_⟩
  have firstSeen : localAccesses s (loadHeaderByte .rcx 6) =
      some [⟨false, plaintextBase initial + 6#64, 1⟩] := by
    simp [localAccesses, loadHeaderByte, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, plain]
  have secondSeen : localAccesses high (loadHeaderByte .rdx 7) =
      some [⟨false, plaintextBase initial + 7#64, 1⟩] := by
    simp [localAccesses, loadHeaderByte, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, highPlain]
  have shiftSeen : localAccesses low shiftVersionHigh = some [] := rfl
  have combineSeen : localAccesses shifted combineVersion = some [] := rfl
  have rejectSeen : localAccesses combined rejectVersion = some [] := rfl
  rw [ran.events_eq]
  change [(s.rip, _, (localAccesses s _).getD []), (high.rip, _, (localAccesses high _).getD []),
    (low.rip, _, (localAccesses low _).getD []), (shifted.rip, _, (localAccesses shifted _).getD []),
    (combined.rip, _, (localAccesses combined _).getD [])] = _
  rw [pc, highIP, lowIP, shiftedIP, combinedIP, firstSeen, secondSeen, shiftSeen, combineSeen, rejectSeen]
  rfl

end Discv5.PacketDecode.X86_64
