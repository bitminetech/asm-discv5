import Proofs.Discv5ShellSendX86_64MacOSCalls
import Proofs.Discv5ShellSendX86_64LinuxPops

namespace Discv5.ShellSend.X86_64.MacOS

open X86
open Discv5.Bucket.X86_64 (spillRegister spillAddress spill_one_less spills push_effect immediate_sub return_effect)
open Discv5.ShellSend.X86_64.Linux
  (popInstruction popState pop_properties pops_register pops_rax pcAt)

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  {s with
    regs := {s.regs with rsp := spillAddress s n}
    mem := spills s n
    rip := s.rip + BitVec.ofNat 64 eagerOffsets[n]!}

theorem first_push_state (s : Cpu) : afterPush s 0 = s := by
  simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
  change {s with regs := s.regs, rip := s.rip + 0#64} = s
  simp only [BitVec.add_zero]

theorem push_slot (n : Nat) (fit : n < 6) :
    siteInstr ⟨n, by change n < 44; omega⟩ =
      ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
    eagerOffsets[n]! + (if n < 2 then 1 else 2) = eagerOffsets[n + 1]! := by
  have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> rfl

theorem push_step (s : Cpu) (live : s.ms = none) (n : Nat) (fit : n < 6) :
    step (siteInstr ⟨n, by change n < 44; omega⟩) (afterPush s n) =
      afterPush s (n + 1) := by
  obtain ⟨insn, offset⟩ := push_slot n fit
  have readReg : (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have nextPC : (afterPush s n).rip + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
      (afterPush s (n + 1)).rip := by
    change s.rip + BitVec.ofNat 64 eagerOffsets[n]! + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
      s.rip + BitVec.ofNat 64 eagerOffsets[n + 1]!
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
  rw [insn, push_effect (afterPush s n) _ _ live, readReg, nextPC]
  change { (afterPush s n) with
    regs := { (afterPush s n).regs with rsp := spillAddress s n - 8#64 },
    mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n)),
    rip := (afterPush s (n + 1)).rip } = _
  rw [spill_one_less]
  rfl

def locals (s : Cpu) : Cpu := step (siteInstr ⟨6, by decide⟩) (afterPush s 6)

theorem locals_geometry (s : Cpu) (live : s.ms = none) :
    (locals s).regs.rsp = s.regs.rsp - 184 ∧ (locals s).rip = s.rip + 17 ∧
    (locals s).mem = spills s 6 := by
  unfold locals
  have opcode : siteInstr ⟨6, by decide⟩ = ⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩ := rfl
  rw [opcode, immediate_sub (afterPush s 6) _ _ _ live]
  simp [afterPush, spillAddress, Regs.get, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Regs.set,
    Value.writeView_q, BitVec.sub_sub, BitVec.add_assoc, eagerOffsets]

theorem wrapper_pop_decoded (n : Fin 6) :
    siteInstr ⟨37 + n.val, by have fit := n.isLt; change 37 + n.val < 44; omega⟩ = popInstruction n.val := by
  revert n
  decide +kernel

theorem wrapper_ret_decoded :
    siteInstr ⟨43, by decide⟩ = ⟨.ret, 1⟩ := by decide +kernel

theorem wrapper_tail_offsets :
    eagerOffsets.drop 37 = [145, 147, 149, 151, 153, 154, 155] := by decide +kernel

/-- The Intel macOS epilogue uses the same ordered six POP instructions as
the Intel Linux implementation. Their PCs differ; the restore relation depends
on the individual instruction lengths and the stack addresses. -/
theorem pop_and_return (initial atPops : Cpu)
    (atFirstPop : atPops.rip = initial.rip + 145)
    (live : atPops.ms = none)
    (sp : atPops.regs.rsp = spillAddress initial 6)
    (saved : ∀ i < 6, atPops.mem.readSize .q (spillAddress initial (i + 1)) =
      initial.regs.get (spillRegister i))
    (returnWord : atPops.mem.readSize .q initial.regs.rsp =
      initial.mem.readSize .q initial.regs.rsp)
    (canonicalReturn : canonical (initial.mem.readSize .q initial.regs.rsp) = true) :
    let beforeRet := popState atPops 6
    let final := step (siteInstr ⟨43, by decide⟩) beforeRet
    beforeRet.rip = initial.rip + 155 ∧
    final.ms = none ∧ final.regs.rsp = initial.regs.rsp + 8 ∧
    final.rip = initial.mem.readSize .q initial.regs.rsp ∧
    final.regs.rax = atPops.regs.rax ∧ final.mem = atPops.mem ∧
    ∀ i < 6, final.regs.get (spillRegister i) = initial.regs.get (spillRegister i) := by
  let anchor := initial.setRip (initial.rip - 4#64)
  have atAnchor : atPops.rip = pcAt anchor.rip ⟨39, by decide⟩ := by
    change atPops.rip = initial.rip - 4#64 + 149#64
    rw [atFirstPop, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have facts := pop_properties anchor atPops atAnchor sp live 6 (by decide)
  have beforeSP : (popState atPops 6).regs.rsp = initial.regs.rsp := by
    simpa [anchor, spillAddress, Cpu.setRip] using facts.2.2.1
  have beforePC : (popState atPops 6).rip = initial.rip + 155 := by
    have eq := facts.2.2.2
    change (popState atPops 6).rip = initial.rip - 4#64 + 159#64 at eq
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at eq
    exact eq
  have pc : Discv5.Bucket.X86_64.continuation (popState atPops 6) =
      initial.mem.readSize .q initial.regs.rsp := by
    change (popState atPops 6).mem.readSize .q (popState atPops 6).regs.rsp = _
    rw [facts.2.1, beforeSP, returnWord]
  have target : canonical (Discv5.Bucket.X86_64.continuation (popState atPops 6)) = true := by
    rw [pc]
    exact canonicalReturn
  dsimp only
  rw [wrapper_ret_decoded, return_effect _ facts.1 target, pc, beforeSP]
  refine ⟨beforePC, facts.1, ?_, rfl, ?_, facts.2.1, ?_⟩
  · simp [Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView_q]
  · simpa [Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView_q] using
      pops_rax anchor atPops atAnchor sp live 6 (by decide)
  · intro i fit
    have reg := pops_register anchor atPops atAnchor sp live 6 i (by decide) fit
    have value : (popState atPops 6).regs.get (spillRegister i) = initial.regs.get (spillRegister i) := by
      rw [if_pos (show 6 - i ≤ 6 by omega)] at reg
      change (popState atPops 6).regs.get (spillRegister i) =
        atPops.mem.readSize .q (spillAddress initial (i + 1)) at reg
      exact reg.trans (saved i fit)
    have which : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView_q, spillRegister] using value

end Discv5.ShellSend.X86_64.MacOS
