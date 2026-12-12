import ImportedProofs.Discv5PacketDecode.ARM64.Protocol
import ImportedProofs.Discv5PacketDecode.ARM64.EnterCall
import ImportedProofs.Discv5PacketDecode.ARM64.ReadPermissions

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def wordMatches (m : Memory) (a b : Addr) : Prop := m.read32 a = m.read32 b
private theorem half_eq (a b : BitVec 16) :
    a.setWidth 32 = b.setWidth 32 ↔ a = b := widen_eq (by decide) a b

def halfMatches (m : Memory) (a b : Addr) : Prop := m.read16 (a + 4#64) = m.read16 (b + 4#64)

instance (m : Memory) (a b : Addr) : Decidable (wordMatches m a b) :=
  inferInstanceAs (Decidable (m.read32 a = m.read32 b))
instance (m : Memory) (a b : Addr) : Decidable (halfMatches m a b) :=
  inferInstanceAs (Decidable (m.read16 (a + 4#64) = m.read16 (b + 4#64)))

theorem protocolStart_args (s : State) :
    (protocolStart s).readReg64 .x24 = clearBase s ∧
    (protocolStart s).readReg64 .x16 = s.pc + 1312#64 := by
  simp [protocolStart, State.writeReg64, State.readReg64, State.setPC, RegFile.read, RegFile.write]

def protocolTrace (base sp : Addr) (matchWord matchAll : Bool) : List InstructionObservation :=
  let source := sp + 544#64
  let expected := base + protocolOffset
  firstProtocolTrace (base + 176#64) sp source expected ++
    [⟨base + 200#64, if matchWord then base + 204#64 else base + 612#64, sp, sp, []⟩] ++
    (if matchWord then compareTrace (base + 204#64) sp (source + 4#64) (expected + 4#64) 2 ++
      [⟨base + 216#64, if matchAll then base + 220#64 else base + 612#64, sp, sp, []⟩] else [])

theorem ne_observation (s : State) (delta : Addr) :
    instructionObservation (.bCond .NE delta) s =
      ⟨s.pc, (comparisonFailed s delta).pc, s.sp, s.sp, []⟩ := by
  have effect : Crypto.ChaCha20.ARM64.execute (.bCond .NE delta) s = comparisonFailed s delta := by
    change (if !s.pstate.z then s.setPC (s.pc + delta) else s.advancePC) = _
    unfold comparisonFailed
    cases s.pstate.z <;> rfl
  unfold instructionObservation
  change InstructionObservation.mk s.pc (Crypto.ChaCha20.ARM64.execute (.bCond .NE delta) s).pc s.sp
    (Crypto.ChaCha20.ARM64.execute (.bCond .NE delta) s).sp [] = _
  rw [effect]
  unfold comparisonFailed
  split <;> rfl

theorem protocolPath {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 176#64) (code : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (wordA : s.mem.canRead (clearBase s) 4 = true)
    (wordB : s.mem.canRead (base + protocolOffset) 4 = true)
    (halfA : s.mem.canRead (clearBase s + 4#64) 2 = true)
    (halfB : s.mem.canRead (base + protocolOffset + 4#64) 2 = true) :
    ∃ t events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧
      events.length ≤ 11 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = 6#64 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
      t.readReg64 .x23 = s.readReg64 .x23 ∧ t.readReg64 .x24 = clearBase s ∧
      t.pc = (if wordMatches s.mem (clearBase s) (base + protocolOffset) ∧
        halfMatches s.mem (clearBase s) (base + protocolOffset) then base + 220#64 else base + 612#64) ∧
      events = protocolTrace base s.sp
        (decide (wordMatches s.mem (clearBase s) (base + protocolOffset)))
        (decide (wordMatches s.mem (clearBase s) (base + protocolOffset) ∧
          halfMatches s.mem (clearBase s) (base + protocolOffset))) := by
  let u := protocolStart s
  let w := compareProtocol u .W32 0#64
  have ⟨first, atBranch, wLive, earlyTrace⟩ := protocol_first_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    pc code live wordA wordB
  have regs := protocolStart_args s
  have format : s.pc + 1312#64 = base + protocolOffset := by
    rw [pc, BitVec.add_assoc]
    rfl
  have flag1 : w.pstate.z = decide (wordMatches s.mem (clearBase s) (base + protocolOffset)) := by
    rw [compareProtocol_zero, regs.1, regs.2, format]
    simp [wordMatches, u, protocolStart, State.writeReg64, State.setPC, Memory.readSized]
  have ne1 := branch_ne (copy := copy) (ctr := ctr) (loadBE := loadBE)
    atBranch (by decide) (first.keeps_code code) wLive (first_branch_decoded calls)
  by_cases match1 : wordMatches s.mem (clearBase s) (base + protocolOffset)
  · let x := w.advancePC
    have path1 : comparisonFailed w 412#64 = x := by unfold comparisonFailed; rw [flag1, decide_eq_true match1]; rfl
    rw [path1] at ne1
    have pcX : x.pc = base + 204#64 := by
      change w.pc + 4#64 = _
      rw [atBranch, BitVec.add_assoc]
      rfl
    have xClear : x.readReg64 .x24 = clearBase s := by
      simpa [x, w, compareProtocol, State.advancePC, State.setPC, State.setPState, State.readReg64,
        State.writeReg, State.writeReg64, RegFile.read, RegFile.write] using regs.1
    have xFormat : x.readReg64 .x16 = base + protocolOffset := by
      simpa [x, w, compareProtocol, State.advancePC, State.setPC, State.setPState, State.readReg64,
        State.writeReg, State.writeReg64, RegFile.read, RegFile.write] using regs.2.trans format
    have ⟨last, atBranch2, yLive, lateTrace⟩ := protocol_last_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
      pcX ((first.append ne1).keeps_code code) live (by rw [xClear]; exact halfA) (by rw [xFormat]; exact halfB)
    let y := compareProtocol x .H16 4#64
    have flag2 : y.pstate.z = decide (halfMatches s.mem (clearBase s) (base + protocolOffset)) := by
      rw [compareProtocol_zero, xClear, xFormat]
      simp [halfMatches, x, w, u, protocolStart, compareProtocol, State.writeReg64, State.setPC, State.setPState,
        State.advancePC, Memory.readSized, half_eq]
    let t := comparisonFailed y 396#64
    have ne2 := branch_ne (copy := copy) (ctr := ctr) (loadBE := loadBE)
      atBranch2 (by decide) ((first.append (ne1.append last)).keeps_code code) yLive (last_branch_decoded calls)
    have pcT : t.pc = (if wordMatches s.mem (clearBase s) (base + protocolOffset) ∧
        halfMatches s.mem (clearBase s) (base + protocolOffset) then base + 220#64 else base + 612#64) := by
      simp only [t, comparisonFailed, flag2, decide_eq_true_eq, match1, true_and]
      split <;> change y.pc + _ = _ <;> rw [atBranch2, BitVec.add_assoc] <;> rfl
    refine ⟨t, _, first.append (ne1.append (last.append ne2)), by change 11 ≤ 11; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, pcT, ?_⟩
    rotate_left 7
    ·
      unfold protocolTrace
      have wStack : w.sp = s.sp := rfl
      have xStack : x.sp = s.sp := rfl
      have yStack : y.sp = s.sp := rfl
      rw [earlyTrace, pc, ne_observation, path1, atBranch, pcX, wStack, lateTrace, pcX, xStack,
        xClear, xFormat, ne_observation, atBranch2, yStack]
      simp only [t] at pcT
      rw [pcT]
      simp only [clearBase] at match1
      simp [match1, clearBase, List.append_assoc]
    all_goals unfold t comparisonFailed
    all_goals split <;>
      simp [ y, x, w, u, compareProtocol, protocolStart, State.advancePC, State.setPC,
        State.setPState, State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
        clearBase, live]
  · let t := comparisonFailed w 412#64
    have pcT : t.pc = base + 612#64 := by
      simp only [t, comparisonFailed, flag1, decide_eq_false match1, Bool.false_eq_true, if_false]
      change w.pc + 412#64 = _
      rw [atBranch, BitVec.add_assoc]
      rfl
    refine ⟨t, _, first.append ne1, by change 7 ≤ 11; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [match1, pcT], ?_⟩
    rotate_left 7
    ·
      unfold protocolTrace
      have wStack : w.sp = s.sp := rfl
      rw [earlyTrace, pc, ne_observation, atBranch, wStack]
      simp only [t] at pcT
      rw [pcT]
      simp only [clearBase] at match1
      simp [match1, clearBase]
    all_goals unfold t comparisonFailed
    all_goals split <;>
      simp [ w, u, compareProtocol, protocolStart, State.advancePC, State.setPC,
        State.setPState, State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
        clearBase, live]


end Discv5.PacketDecode.ARM64
