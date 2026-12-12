import Proofs.Discv5ShellReceiveX86_64WindowsEndpoint
import Proofs.Discv5ShellReceiveX86_64WindowsPadding

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_word_unchanged spillAddress writeN_outside)
open Discv5.ShellReceive.X86_64.Linux (zeroBytes zeros_outside)
open Discv5.ShellReceive.WindowsWait (roundedPacket roundedPacket_toNat roundedPacket_fits)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem packet_keeps {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (m : Mem) (n a : Val)
    (size : n.toNat ≤ packetCapacity) (outside : ¬(event owner).Contains a) :
    (zeroBytes (packetMemory m (event owner).base n)
      ((event owner).base + (n + 56)) (tailPadding n.toNat)).read a = m.read a := by
  let target := (event owner).base
  have keep (mem : Mem) (offset : Nat) (value : Val) (fits : offset + 8 ≤ eventCapacity) :
      (mem.writeSize .q (target + BitVec.ofNat 64 offset) value).read a = mem.read a := by
    refine writeN_outside mem _ a value 8 ?_
    intro i hi eq
    exact outside (eq ▸ event_contains entry offset 8 fits hi)
  have last := roundedPacket_fits n size
  rw [roundedPacket_toNat n size] at last
  rw [zeros_outside]
  · let first := m.writeSize .q (target + 48) n
    let second := first.writeSize .q target (roundedPacket n)
    have last := keep second 8 1 (by decide)
    have middle : second.read a = first.read a := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        keep first 0 (roundedPacket n) (by decide)
    have initial := keep m 48 n (by decide)
    exact last.trans (middle.trans initial)
  · intro i hi eq
    have loc : (event owner).base + (n + 56) + BitVec.ofNat 64 i =
        (event owner).base + BitVec.ofNat 64 (n.toNat + 56) + BitVec.ofNat 64 i := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat]
      rfl
    rw [loc] at eq
    exact outside (eq ▸ event_contains entry (n.toNat + 56) (tailPadding n.toNat) (by omega) hi)

private def familyError : Instr := ⟨.mov .d (.reg .r13) (.imm 10047), 6⟩
private def testFamily : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private def rejectFamily : Instr := ⟨.jcc .e 76, 2⟩

theorem finish_endpoint {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (sp : s.regs.rsp = localBase owner) (saved : SavedRegisters owner s)
    (pc : s.rip = owner.rip + 0xc8) (eventPtr : s.regs.r12 = (event owner).base)
    (direction : s.flags.df = false) (size : s.regs.r14.toNat ≤ packetCapacity) :
    ∃ out trace, Replay g api owner socket s none trace [] out none ∧ trace.length ≤ 30 ∧ Returned owner out ∧
      (if s.regs.rax = 0 then
        out.mem = idleMemory s.mem (event owner).base 10047 ∧
        out.mem.readSize .q (event owner).base = 24 ∧ out.mem.readSize .q ((event owner).base + 8) = 8 ∧
        out.mem.readSize .q ((event owner).base + 16) = 10047
      else
        out.mem = zeroBytes (packetMemory s.mem (event owner).base s.regs.r14)
          ((event owner).base + (s.regs.r14 + 56)) (tailPadding s.regs.r14.toNat)) := by
  let a := step familyError s
  let b := step testFamily a
  let c := step rejectFamily b
  have aState : a = {s with regs := {s.regs with r13 := 10047}, rip := s.rip + 6} := by
    simp [a, familyError, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get, Regs.set, Value.writeView,
      Value.trunc, Size.mask]
  have aPC : a.rip = (Site.wrapper ⟨48, by decide⟩).pc owner.rip := by
    rw [aState, pc]
    simp only [Site.pc, BitVec.add_assoc]
    rfl
  have aLive : a.ms = none := by rw [aState]; exact live
  have aMem : a.mem = s.mem := by rw [aState]
  have bState : b = {a with
      flags := Flags.logic .q a.regs.rax (a.oracle.bits a.oracle.cursor) a.flags,
      oracle := {a.oracle with cursor := a.oracle.cursor + 1}, rip := a.rip + 3} := by
    change step testFamily a = _
    rw [testFamily, step_test_reg_reg .q .rax .rax aLive]
    simp [Cpu.getReg, Regs.get, Value.trunc_q, BitVec.and_self]
  have bPC : b.rip = (Site.wrapper ⟨49, by decide⟩).pc owner.rip := by
    rw [bState, aPC]
    simp only [Site.pc, BitVec.add_assoc]
    rfl
  have bLive : b.ms = none := by rw [bState]; exact aLive
  have bMem : b.mem = s.mem := by rw [bState]; exact aMem
  have test : Cc.e.eval b.flags = (s.regs.rax == 0) := by
    rw [bState, aState]
    simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]
  have target : canonical (b.rip + 2 + 76) = true := by
    rw [bPC]
    simp only [Site.pc, BitVec.add_assoc]
    exact poll_target_canonical entry 287 (by decide)
  have cState : c = {b with rip := if s.regs.rax == 0 then b.rip + 2 + 76 else b.rip + 2} := by
    change step rejectFamily b = _
    rw [rejectFamily, step_jcc .e 76 bLive (fun _ => target), test]
    rfl
  have cLive : c.ms = none := by rw [cState]; exact bLive
  have cMem : c.mem = s.mem := by rw [cState]; exact bMem
  have cRegs : c.regs = {s.regs with r13 := 10047} := by rw [cState, bState, aState]
  have cSP : c.regs.rsp = localBase owner := by rw [cRegs]; exact sp
  have cEvent : c.regs.r12 = (event owner).base := by rw [cRegs]; exact eventPtr
  have cSaved : SavedRegisters owner c := by simpa only [SavedRegisters, cMem] using saved
  have first := poll_branch_step entry stable ⟨47, by decide⟩ live pc familyError
    (by decide +kernel) rfl rfl none
  have second := poll_branch_step entry (frame_with_same_mem stable aMem) ⟨48, by decide⟩
    aLive aPC testFamily (by decide +kernel) rfl rfl none
  have third := poll_branch_step entry (frame_with_same_mem stable bMem) ⟨49, by decide⟩
    bLive bPC rejectFamily (by decide +kernel) rfl rfl none
  have tests := (first.append second).append third
  have cFrame := frame_with_same_mem stable cMem
  by_cases reject : s.regs.rax = 0
  · have atIdle : c.rip = owner.rip + 0x11f := by
      rw [cState, bPC]
      simp only [reject, beq_self_eq_true, if_true, Site.pc, BitVec.add_assoc]
      rfl
    obtain ⟨out, _, finish, len, returned, memory, amount, kind, diagnostic⟩ :=
      publish_idle_and_return entry cFrame cLive cEvent atIdle cSaved cSP
    rw [cMem, cEvent, cRegs] at memory
    rw [cEvent] at amount kind diagnostic
    rw [cRegs] at diagnostic
    exact ⟨out, _, tests.append finish, by simp [tests, len], returned,
      by simpa only [if_pos reject] using And.intro memory (And.intro amount (And.intro kind diagnostic))⟩
  · have atPacket : c.rip = owner.rip + 0xd3 := by
      rw [cState, bPC]
      simp only [beq_iff_eq, if_neg reject, Site.pc, BitVec.add_assoc]
      rfl
    have cSize : c.regs.r14 = s.regs.r14 := by rw [cRegs]
    have cDF : c.flags.df = false := by
      rw [cState, bState, aState]
      exact direction
    have fit := size
    rw [← cSize] at fit
    obtain ⟨mid, _, packet, packetLen, tailPC, tailLive, tailSP, tailFrame, image⟩ :=
      publish_packet entry cLive atPacket cFrame cEvent cDF fit
    change mid.mem = zeroBytes (packetMemory c.mem (event owner).base c.regs.r14)
      ((event owner).base + (c.regs.r14 + 56)) (tailPadding c.regs.r14.toNat) at image
    rw [cMem, cSize] at image
    have tailSaved : SavedRegisters owner mid := by
      intro k kf
      apply Eq.trans _ (saved k kf)
      apply read_word_unchanged
      intro i hi
      rw [image]
      exact packet_keeps entry _ _ _ size (entry.separate _ (spill_in_stack entry (by omega) (by omega) hi))
    obtain ⟨out, _, finish, len, kept, returned⟩ :=
      return_from_status entry tailFrame tailLive tailSaved tailPC (tailSP.trans cSP)
    refine ⟨out, _, (tests.append packet).append finish, ?_, returned, ?_⟩
    · simp only [tests, List.length_append, List.length_cons, List.length_nil, len]
      omega
    · rw [if_neg reject, kept, image]

end Discv5.ShellReceive.X86_64.Windows
