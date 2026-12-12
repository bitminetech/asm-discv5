import ImportedProofs.Discv5PacketDecode.X86_64.UnmaskStage
import ImportedProofs.Discv5PacketDecode.X86_64.StaticFields

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (Event DataByte)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

def plaintextBase (initial : Cpu) : Val := privateStack initial + 544#64

theorem Entry.plaintext_read {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) {offset width : Nat} (fit : offset + width ≤ 496)
    {x : Val} (hit : DataByte ⟨false, plaintextBase initial + BitVec.ofNat 64 offset, width⟩ x) :
    (p.scope initial packet.size).protected x := by
  have atStack : plaintextBase initial + BitVec.ofNat 64 offset =
      (stackRegion initial).base + BitVec.ofNat 64 (1976 + offset) := by
    change (privateStack initial + BitVec.ofNat 64 544) + BitVec.ofNat 64 offset = _
    rw [privateStack_base, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [atStack] at hit
  exact .inr (entry.region_stack (by omega) hit)

theorem Entry.protocol_read {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) {offset width : Nat} (fit : offset + width ≤ 6)
    {x : Val} (hit : DataByte ⟨false, p.protocol.base + BitVec.ofNat 64 offset, width⟩ x) :
    (p.scope initial packet.size).protected x :=
  .inl (.inr (.inr (.inr (.inl (dataIn entry.protocolPlaced fit hit)))))

private def protocolSetup : List (Nat × Instr) := [(192, locateHeader), (200, locateProtocol)]

def protocolSetupEvents (p : Program) : List Event :=
  [(p.wrapper + 192#64, locateHeader, []), (p.wrapper + 200#64, locateProtocol, [])]

set_option maxRecDepth 12000 in
theorem Entry.locate_protocol {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : Unmasked p initial s packet node iv) :
    ∃ (trace : List Event) (out : Cpu), Replay p.wrapper p.calls a s trace out ∧ Images p out ∧
      out.rip = p.wrapper + 207#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
      out.regs.get .r15 = plaintextBase initial ∧ out.regs.get .rax = p.protocol.base ∧
      out.regs.get .rsp = privateStack initial ∧ out.regs.get .r12 = initial.regs.get .rdx ∧
      out.regs.get .r14 = BitVec.ofNat 64 packet.bytes.size ∧ trace = protocolSetupEvents p := by
  have live := ready.live
  have pc := ready.pc
  have paths : ReadyPath p initial packet.size protocolSetup s := by
    simp only [protocolSetup, ReadyPath]
    refine ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl,
      .empty ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ rfl, trivial⟩
    · simp [locateHeader, step_pointer, live, pc, BitVec.add_assoc]
    · simp [locateHeader, step_pointer, live]
  obtain ⟨trace, ran⟩ := entry.execute_path ready.images paths
  obtain ⟨nextPC, nextLive, memory, regs⟩ := protocol_addresses p.wrapper s live pc
  let out := runLinear [locateHeader, locateProtocol] s
  change Linear p a [locateHeader, locateProtocol] s trace out at ran
  refine ⟨trace, out, ran.replay, entry.replay_images ready.images ran.replay, nextPC, nextLive, memory, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [regs]
    simp [Regs.get_set_ne, ready.stack, plaintextBase]
  · rw [regs]
    simp [Program.protocol]
  · rw [regs]
    simpa [Regs.get_set_ne] using ready.stack
  · rw [regs]
    simpa [Regs.get_set_ne] using ready.header
  · rw [regs]
    simpa [Regs.get_set_ne] using ready.length


  · rw [ran.events_eq]
    simp only [linearEvents, locateHeader, step_pointer, live, pc]
    simp [protocolSetupEvents, locateHeader, locateProtocol, pointer, localAccesses,
      Crypto.X86_64.dataAccesses, BitVec.add_assoc]

private def protocolLowPath : List (Nat × Instr) := [(207, firstLoad), (210, firstCompare), (212, firstReject)]
private def protocolHighPath : List (Nat × Instr) := [(218, wordLoad), (223, secondCompare), (227, secondReject)]

set_option maxRecDepth 12000 in
private theorem Entry.low_protocol_path {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 207#64) (live : s.ms = none)
    (plain : s.regs.get .r15 = plaintextBase initial) (name : s.regs.get .rax = p.protocol.base) :
    ReadyPath p initial packet.size protocolLowPath s := by
  let loaded := step firstLoad s
  let comparedLow := step firstCompare loaded
  have loadedIP : loaded.rip = p.wrapper + 210#64 := by
    simp [loaded, first_loaded s live, pc, BitVec.add_assoc]
  have loadedLive : loaded.ms = none := by simp [loaded, first_loaded s live, live]
  have loadedName : loaded.regs.get .rax = p.protocol.base := by
    simp [loaded, first_loaded s live, Regs.get_set_ne, name]
  have comparedIP : comparedLow.rip = p.wrapper + 212#64 := by
    simp [comparedLow, firstCompare, compared loaded loadedLive, loadedIP, BitVec.add_assoc]
  have comparedLive : comparedLow.ms = none := by
    simp [comparedLow, firstCompare, compared loaded loadedLive, loadedLive]
  simp only [protocolLowPath, ReadyPath]
  refine ⟨⟨pc, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, live,
      one_read (address := plaintextBase initial) (width := 4) ?_ ?_⟩,
    ⟨loadedIP, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, loadedLive,
      one_read (address := p.protocol.base) (width := 4) ?_ ?_⟩,
    .empty comparedIP (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      comparedLive rfl, trivial⟩
  · simp [localAccesses, firstLoad, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, plain]
  · intro x hit
    exact entry.plaintext_read (offset := 0) (width := 4) (by decide) (by simpa only [BitVec.add_zero] using hit)
  · change localAccesses loaded firstCompare = _
    simp [localAccesses, firstCompare, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, loadedName]
  · intro x hit
    exact entry.protocol_read (offset := 0) (width := 4) (by decide) (by simpa only [BitVec.add_zero] using hit)

set_option maxRecDepth 12000 in
private theorem Entry.high_protocol_path {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 218#64) (live : s.ms = none)
    (plain : s.regs.get .r15 = plaintextBase initial) (name : s.regs.get .rax = p.protocol.base) :
    ReadyPath p initial packet.size protocolHighPath s := by
  let loaded := step wordLoad s
  let comparedHigh := step secondCompare loaded
  have loadedIP : loaded.rip = p.wrapper + 223#64 := by
    simp [loaded, second_loaded s live, pc, BitVec.add_assoc]
  have loadedLive : loaded.ms = none := by simp [loaded, second_loaded s live, live]
  have loadedName : loaded.regs.get .rax = p.protocol.base := by
    simp [loaded, second_loaded s live, Regs.get_set_ne, name]
  have comparedIP : comparedHigh.rip = p.wrapper + 227#64 := by
    simp [comparedHigh, secondCompare, compared loaded loadedLive, loadedIP, BitVec.add_assoc]
  have comparedLive : comparedHigh.ms = none := by
    simp [comparedHigh, secondCompare, compared loaded loadedLive, loadedLive]
  simp only [protocolHighPath, ReadyPath]
  refine ⟨⟨pc, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, live,
      one_read (address := plaintextBase initial + 4#64) (width := 2) ?_ ?_⟩,
    ⟨loadedIP, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, loadedLive,
      one_read (address := p.protocol.base + 4#64) (width := 2) ?_ ?_⟩,
    .empty comparedIP (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      comparedLive rfl, trivial⟩
  · simp [localAccesses, wordLoad, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, plain]
  · exact fun _ => entry.plaintext_read (offset := 4) (by decide)
  · change localAccesses loaded secondCompare = _
    simp [localAccesses, secondCompare, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      Ea.addr, Ea.offset, Size.bytes, loadedName]
  · exact fun _ => entry.protocol_read (offset := 4) (by decide)


def lowProtocolEvents (p : Program) (plain : Val) : List Event :=
  [(p.wrapper + 207#64, firstLoad, [⟨false, plain, 4⟩]),
   (p.wrapper + 210#64, firstCompare, [⟨false, p.protocol.base, 4⟩]),
   (p.wrapper + 212#64, firstReject, [])]

def highProtocolEvents (p : Program) (plain : Val) : List Event :=
  [(p.wrapper + 218#64, wordLoad, [⟨false, plain + 4#64, 2⟩]),
   (p.wrapper + 223#64, secondCompare, [⟨false, p.protocol.base + 4#64, 2⟩]),
   (p.wrapper + 227#64, secondReject, [])]

def protocolEvents (p : Program) (plain : Val) (short : Bool) : List Event :=
  protocolSetupEvents p ++ lowProtocolEvents p plain ++ if short then [] else highProtocolEvents p plain

theorem Entry.protocol_replay {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 207#64) (live : s.ms = none) (images : Images p s)
    (plain : s.regs.get .r15 = plaintextBase initial) (name : s.regs.get .rax = p.protocol.base) :
    ∃ trace, Replay p.wrapper p.calls a s trace (protocolGuard s) ∧
      trace = lowProtocolEvents p (plaintextBase initial) ++
        if Cc.ne.eval (protocolLow s) then [] else highProtocolEvents p (plaintextBase initial) := by
  obtain ⟨first, low⟩ := entry.execute_path images (entry.low_protocol_path pc live plain name)
  let mid := runLinear [firstLoad, firstCompare, firstReject] s
  change Linear p a [firstLoad, firstCompare, firstReject] s first mid at low
  have exactLow : first = lowProtocolEvents p (plaintextBase initial) := by
    let loaded := step firstLoad s
    let result := step firstCompare loaded
    have loadedIP : loaded.rip = p.wrapper + 210#64 := by
      simp [loaded, first_loaded s live, pc, BitVec.add_assoc]
    have loadedLive : loaded.ms = none := by simp [loaded, first_loaded s live, live]
    have loadedName : loaded.regs.get .rax = p.protocol.base := by
      simp [loaded, first_loaded s live, Regs.get_set_ne, name]
    have resultIP : result.rip = p.wrapper + 212#64 := by
      simp [result, firstCompare, compared loaded loadedLive, loadedIP, BitVec.add_assoc]
    have seen1 : localAccesses s firstLoad = some [⟨false, plaintextBase initial, 4⟩] := by
      simp [localAccesses, firstLoad, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        Ea.addr, Ea.offset, Size.bytes, plain]
    have seen2 : localAccesses loaded firstCompare = some [⟨false, p.protocol.base, 4⟩] := by
      simp [localAccesses, firstCompare, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        Ea.addr, Ea.offset, Size.bytes, loadedName]
    have seen3 : localAccesses result firstReject = some [] := rfl
    rw [low.events_eq]
    change [(s.rip, firstLoad, (localAccesses s firstLoad).getD []),
      (loaded.rip, firstCompare, (localAccesses loaded firstCompare).getD []),
      (result.rip, firstReject, (localAccesses result firstReject).getD [])] = _
    rw [pc, loadedIP, resultIP, seen1, seen2, seen3]
    rfl
  by_cases rejects : Cc.ne.eval (protocolLow s) = true
  · exact ⟨first, by simpa only [protocolGuard, if_pos rejects] using low.replay, by simpa only [if_pos rejects, List.append_nil] using exactLow⟩
  · obtain ⟨nextPC, nextLive, _, nextPlain, nextName⟩ :=
      protocol_low_state p.wrapper s live pc (entry.code_at (offset := 736) (by decide)).1
    have continues : mid.rip = p.wrapper + 218#64 := by simpa only [if_neg rejects] using nextPC
    obtain ⟨last, high⟩ := entry.execute_path (entry.replay_images images low.replay)
      (entry.high_protocol_path continues nextLive (nextPlain.trans plain) (nextName.trans name))
    have midLive : mid.ms = none := nextLive
    have midName : mid.regs.get .rax = p.protocol.base := nextName.trans name
    have midPlain : mid.regs.get .r15 = plaintextBase initial := nextPlain.trans plain
    have exactHigh : last = highProtocolEvents p (plaintextBase initial) := by
      let loaded := step wordLoad mid
      let result := step secondCompare loaded
      have loadedIP : loaded.rip = p.wrapper + 223#64 := by
        simp [loaded, second_loaded mid midLive, continues, BitVec.add_assoc]
      have loadedLive : loaded.ms = none := by simp [loaded, second_loaded mid midLive, midLive]
      have loadedName : loaded.regs.get .rax = p.protocol.base := by
        simp [loaded, second_loaded mid midLive, Regs.get_set_ne, midName]
      have resultIP : result.rip = p.wrapper + 227#64 := by
        simp [result, secondCompare, compared loaded loadedLive, loadedIP, BitVec.add_assoc]
      have seen1 : localAccesses mid wordLoad = some [⟨false, plaintextBase initial + 4#64, 2⟩] := by
        simp [localAccesses, wordLoad, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
          Ea.addr, Ea.offset, Size.bytes, midPlain]
      have seen2 : localAccesses loaded secondCompare = some [⟨false, p.protocol.base + 4#64, 2⟩] := by
        simp [localAccesses, secondCompare, adr, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
          Ea.addr, Ea.offset, Size.bytes, loadedName]
      have seen3 : localAccesses result secondReject = some [] := rfl
      rw [high.events_eq]
      change [(mid.rip, wordLoad, (localAccesses mid wordLoad).getD []),
        (loaded.rip, secondCompare, (localAccesses loaded secondCompare).getD []),
        (result.rip, secondReject, (localAccesses result secondReject).getD [])] = _
      rw [continues, loadedIP, resultIP, seen1, seen2, seen3]
      rfl
    exact ⟨first ++ last, by simpa only [protocolGuard, if_neg rejects] using low.replay.append high.replay,
      by rw [if_neg rejects, exactLow, exactHigh]⟩

end Discv5.PacketDecode.X86_64
