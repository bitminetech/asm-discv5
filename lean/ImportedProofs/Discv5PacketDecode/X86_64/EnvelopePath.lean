import ImportedProofs.Discv5PacketDecode.X86_64.AuthLengthData
import ImportedProofs.Discv5PacketDecode.X86_64.Envelope

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (Event)
open EthLibPacket.Networking.Discv5 (NodeId)

private def flagPath : List (Nat × Instr) := [(318, compareFlag), (327, skipLength)]
private def minimumPath : List (Nat × Instr) := [(329, compareMinMessage), (333, rejectShortMessage)]
private def availablePath : List (Nat × Instr) := [(339, compareAvailable), (342, rejectBeyondMessage)]
private def capacityPath : List (Nat × Instr) := [(348, compareCap), (354, rejectOverMask)]

set_option maxRecDepth 12000 in
private theorem Entry.envelope_flag {p : Program} {a : Authority} {initial s : Cpu}
    {packet : ByteList} {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 318#64) (live : s.ms = none) (stack : s.regs.get .rsp = privateStack initial)
    (images : Images p s) :
    ∃ trace,
      Replay p.wrapper p.calls a s trace (runLinear [compareFlag, skipLength] s) ∧
      let out := runLinear [compareFlag, skipLength] s
      out.rip = (if s.mem.readSize .q (s.regs.get .rsp + 1040#64) = 1#64
        then p.wrapper + 339#64 else p.wrapper + 329#64) ∧
      out.ms = none ∧ out.regs = s.regs := by
  let compared := step compareFlag s
  have effect := cmp_flag_state s live
  have comparedPC : compared.rip = p.wrapper + 327#64 := by
    simp [compared, effect, pc, BitVec.add_assoc]
  have comparedLive : compared.ms = none := by simp [compared, effect, live]
  have path : ReadyPath p initial packet.size flagPath s := by
    have seen : localAccesses s compareFlag = some [⟨false, s.regs.get .rsp + 1040#64, 8⟩] := by
      simp [localAccesses, compareFlag, compareWord, adr, Crypto.X86_64.dataAccesses,
        Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]
    simp only [flagPath, ReadyPath]
    refine ⟨⟨pc, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      live, one_read seen ?_⟩,
      .empty comparedPC (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) comparedLive rfl, trivial⟩
    intro x hit
    rw [stack, privateStack_base initial 1040] at hit
    exact .inr (entry.region_stack (offset := 2472) (by decide) hit)
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  have valid : canonical (compared.rip + 2#64 + 10#64) = true := by
    rw [comparedPC]
    simpa only [BitVec.add_assoc] using (entry.code_at (offset := 339) (by decide)).1
  have branch := step_jcc (s := compared) (len := 2) .e 10 comparedLive (fun _ => valid)
  change step skipLength compared = _ at branch
  refine ⟨trace, ran.replay, ?_⟩
  rw [show runLinear [compareFlag, skipLength] s = step skipLength compared from rfl, branch, comparedPC]
  simp [compared, effect, equal_decision, beq_iff_eq, live, pc, BitVec.add_assoc]

set_option maxRecDepth 12000 in
private theorem Entry.envelope_minimum {p : Program} {a : Authority} {initial s : Cpu}
    {packet : ByteList} {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 329#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace,
      Replay p.wrapper p.calls a s trace (runLinear [compareMinMessage, rejectShortMessage] s) ∧
      let out := runLinear [compareMinMessage, rejectShortMessage] s
      out.rip = (if (s.regs.get .rcx).toNat < 48 then p.wrapper + 736#64 else p.wrapper + 339#64) ∧
      out.ms = none ∧ out.regs = s.regs := by
  let compared := step compareMinMessage s
  have effect := cmp_immediate_state s live .rcx 48 4
  change compared = _ at effect
  have comparedPC : compared.rip = p.wrapper + 333#64 := by simp [effect, pc, BitVec.add_assoc]
  have comparedLive : compared.ms = none := by simp [effect, live]
  have path : ReadyPath p initial packet.size minimumPath s := by
    simp only [minimumPath, ReadyPath]
    exact ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl,
      .empty comparedPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        comparedLive rfl, trivial⟩
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  have valid : canonical (compared.rip + 6#64 + 397#64) = true := by
    rw [comparedPC]
    simpa only [BitVec.add_assoc] using (entry.code_at (offset := 736) (by decide)).1
  have branch := step_jcc (s := compared) (len := 6) .b 397 comparedLive (fun _ => valid)
  change step rejectShortMessage compared = _ at branch
  refine ⟨trace, ran.replay, ?_⟩
  rw [show runLinear [compareMinMessage, rejectShortMessage] s = step rejectShortMessage compared from rfl,
    branch, comparedPC, effect]
  simp [Value.uval, Value.trunc_q, live, BitVec.add_assoc]

set_option maxRecDepth 12000 in
private theorem Entry.envelope_available {p : Program} {a : Authority} {initial s : Cpu}
    {packet : ByteList} {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 339#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace,
      Replay p.wrapper p.calls a s trace (runLinear [compareAvailable, rejectBeyondMessage] s) ∧
      let out := runLinear [compareAvailable, rejectBeyondMessage] s
      out.rip = (if (s.regs.get .rcx).toNat < (s.regs.get .rax).toNat
        then p.wrapper + 736#64 else p.wrapper + 348#64) ∧ out.ms = none := by
  let compared := step compareAvailable s
  have effect := cmp_register_state s live .rax .rcx 3
  change compared = _ at effect
  have comparedPC : compared.rip = p.wrapper + 342#64 := by simp [effect, pc, BitVec.add_assoc]
  have comparedLive : compared.ms = none := by simp [effect, live]
  have path : ReadyPath p initial packet.size availablePath s := by
    simp only [availablePath, ReadyPath]
    exact ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl,
      .empty comparedPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        comparedLive rfl, trivial⟩
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  have valid : canonical (compared.rip + 6#64 + 388#64) = true := by
    rw [comparedPC]
    simpa only [BitVec.add_assoc] using (entry.code_at (offset := 736) (by decide)).1
  have branch := step_jcc (s := compared) (len := 6) .a 388 comparedLive (fun _ => valid)
  change step rejectBeyondMessage compared = _ at branch
  refine ⟨trace, ran.replay, ?_⟩
  rw [show runLinear [compareAvailable, rejectBeyondMessage] s = step rejectBeyondMessage compared from rfl,
    branch, comparedPC, effect]
  simp [above64, live, BitVec.add_assoc]

set_option maxRecDepth 12000 in
private theorem Entry.envelope_capacity {p : Program} {a : Authority} {initial s : Cpu}
    {packet : ByteList} {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 348#64) (live : s.ms = none) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (runLinear [compareCap, rejectOverMask] s) := by
  let compared := step compareCap s
  have effect := cmp_immediate_state s live .rax 473 6
  change compared = _ at effect
  have comparedPC : compared.rip = p.wrapper + 354#64 := by simp [effect, pc, BitVec.add_assoc]
  have comparedLive : compared.ms = none := by simp [effect, live]
  have path : ReadyPath p initial packet.size capacityPath s := by
    simp only [capacityPath, ReadyPath]
    exact ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) live rfl,
      .empty comparedPC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        comparedLive rfl, trivial⟩
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  exact ⟨trace, ran.replay⟩

set_option maxRecDepth 12000 in
theorem Entry.envelope_replay {p : Program} {a : Authority} {initial s : Cpu}
    {packet : ByteList} {node : NodeId} (entry : Entry p a initial packet node)
    (pc : s.rip = p.wrapper + 318#64) (live : s.ms = none) (stack : s.regs.get .rsp = privateStack initial)
    (images : Images p s) :
    ∃ trace : List Event, Replay p.wrapper p.calls a s trace (envelopeGuard s) := by
  let flag := s.mem.readSize .q (s.regs.get .rsp + 1040#64)
  let afterFlag := runLinear [compareFlag, skipLength] s
  let afterMin := if flag = 1#64 then afterFlag else runLinear [compareMinMessage, rejectShortMessage] afterFlag
  let short := flag ≠ 1#64 ∧ (s.regs.get .rcx).toNat < 48
  let tooLong := (s.regs.get .rcx).toNat < (s.regs.get .rax).toNat
  obtain ⟨aTrace, aRan, aPC, aLive, aRegs⟩ := entry.envelope_flag pc live stack images
  have aImages := entry.replay_images images aRan
  have minimum :
      ∃ trace, Replay p.wrapper p.calls a s trace afterMin ∧
      afterMin.rip = (if short then p.wrapper + 736#64 else p.wrapper + 339#64) ∧
      afterMin.ms = none ∧ afterMin.regs = s.regs := by
    by_cases challenge : flag = 1#64
    · refine ⟨aTrace, ?_, ?_, ?_, ?_⟩
      · simpa only [afterMin, if_pos challenge] using aRan
      · have pass : ¬short := fun h => h.1 challenge
        simpa only [afterMin, if_pos challenge, if_neg pass, ← show
          flag = s.mem.readSize .q (s.regs.get .rsp + 1040#64) from rfl] using aPC
      · simpa only [afterMin, if_pos challenge] using aLive
      · simpa only [afterMin, if_pos challenge] using aRegs
    · have next : afterFlag.rip = p.wrapper + 329#64 := by
        simpa only [← show flag = s.mem.readSize .q (s.regs.get .rsp + 1040#64) from rfl, if_neg challenge] using aPC
      obtain ⟨bTrace, bRan, bPC, bLive, bRegs⟩ := entry.envelope_minimum next aLive aImages
      refine ⟨aTrace ++ bTrace, ?_, ?_, ?_, ?_⟩
      · simpa only [afterMin, if_neg challenge] using aRan.append bRan
      · change (runLinear [compareMinMessage, rejectShortMessage] afterFlag).rip =
          (if (afterFlag.regs.get .rcx).toNat < 48 then p.wrapper + 736#64 else p.wrapper + 339#64) at bPC
        rw [aRegs] at bPC
        have shortTest : short ↔ (s.regs.get .rcx).toNat < 48 :=
          ⟨fun h => h.2, fun h => ⟨challenge, h⟩⟩
        simp only [afterMin, if_neg challenge, shortTest]
        exact bPC
      · simpa only [afterMin, if_neg challenge] using bLive
      · simpa only [afterMin, if_neg challenge] using bRegs.trans aRegs
  obtain ⟨first, started, startPC, startLive, startRegs⟩ := minimum
  let afterAvailable := runLinear [compareAvailable, rejectBeyondMessage] afterMin
  have guard : envelopeGuard s = if short then afterMin
      else if tooLong then afterAvailable else runLinear [compareCap, rejectOverMask] afterAvailable := rfl
  by_cases notEnough : short
  · exact ⟨first, by simpa only [guard, if_pos notEnough] using started⟩
  · have next : afterMin.rip = p.wrapper + 339#64 := by
      simpa only [if_neg notEnough] using startPC
    have loaded := entry.replay_images images started
    obtain ⟨last, ran, checkedPC, checkedLive⟩ := entry.envelope_available next startLive loaded
    have through := started.append ran
    by_cases over : tooLong
    · exact ⟨first ++ last, by simpa only [guard, if_neg notEnough, if_pos over] using through⟩
    · have accepted : afterAvailable.rip = p.wrapper + 348#64 := by
        change afterAvailable.rip = (if (afterMin.regs.get .rcx).toNat < (afterMin.regs.get .rax).toNat
          then p.wrapper + 736#64 else p.wrapper + 348#64) at checkedPC
        rw [startRegs, if_neg (show ¬(s.regs.get .rcx).toNat < (s.regs.get .rax).toNat from over)] at checkedPC
        exact checkedPC
      obtain ⟨final, caps⟩ := entry.envelope_capacity accepted checkedLive (entry.replay_images images through)
      exact ⟨first ++ last ++ final, by simpa only [guard, if_neg notEnough, if_neg over] using through.append caps⟩

end Discv5.PacketDecode.X86_64
