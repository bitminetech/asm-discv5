import ImportedProofs.Discv5ENRDecode.RISCV64.Guard

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


variable {linked : LinkedImage} {s : CPU} {offset : Nat}

def callPC (linked : LinkedImage) (offset : Nat) := linkedAddress linked + BitVec.ofNat 64 offset
def resumePC (linked : LinkedImage) (offset : Nat) := callPC linked offset + 4#64

def callState (linked : LinkedImage) (offset : Nat) (s : CPU) : CPU :=
  {s.put 1 (resumePC linked offset) with pc := callDestination linked offset}

theorem call_run (h : Resident linked s) (member : offset ∈ externalCallSites)
    (pc : s.pc = callPC linked offset) :
    LocalRun linked s 1 (fetchGranules (callPC linked offset) 4) (callState linked offset s) ∧
    Resident linked (callState linked offset s) := by
  obtain ⟨site, found, width, imm, ins, dest⟩ := direct_calls linked member
  let op := LocalOp.hmac (.jal 1 (imm.signExtend 64))
  have row : (offset, op) ∈ program linked := by
    refine List.mem_filterMap.mpr ⟨site, siteAt_member found, ?_⟩
    unfold projectSite
    rw [ins, width, siteAt_offset found]
    rfl
  have ready : Enabled linked s [(offset,op)] := by
    refine ⟨pc, trivial, ?_, trivial⟩
    change ∀ a ∈ ([] : List Access), a.permitted s.mem = true
    simp
  have done := ready.replay h (by intro x hx; rw [List.mem_singleton] at hx; exact hx.symm ▸ row)
  have step : op.step s = callState linked offset s := by
    change {s.put 1 (s.pc + 4#64) with pc := s.pc + imm.signExtend 64} = _
    unfold callState resumePC
    rw [pc, show callPC linked offset + imm.signExtend 64 = _ from dest]
  have events : codeEvents s [(offset,op)] = fetchGranules (callPC linked offset) 4 := by
    change (fetchGranules s.pc 4 ++ []) ++ [] = _
    rw [pc, List.append_nil, List.append_nil]
  rw [events, show runCode s [(offset,op)] = _ from step] at done
  exact done

theorem call_state (linked : LinkedImage) (offset : Nat) (s : CPU) :
    let child := callState linked offset s
    child.pc = callDestination linked offset ∧ child.reg 1 = resumePC linked offset ∧
    (∀ r, r ≠ 1 → child.reg r = s.reg r) ∧ child.mem = s.mem := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · change (s.put 1 (resumePC linked offset)).reg 1 = _
    simp [reg_put]
  intro r other
  change (s.put 1 (resumePC linked offset)).reg r = _
  rw [reg_put, if_neg other]
  split
  next h => rw [h]; rfl
  next => rfl


def zeroArgs (linked : LinkedImage) (s : CPU) := Block.at48.out linked s

theorem zero_prepare (h : Resident linked s) (pc : s.pc = linkedAddress linked + 48#64) :
    Executed linked s .at48 (zeroArgs linked s) := by
  apply execute_block _ h
  simp [Enabled, Block.code, scalar_aligned, scalar_data, scalar_step, Op.accesses, Instruction.step,
    pc, BitVec.add_assoc]

theorem zero_args (linked : LinkedImage) (s : CPU) :
    let a := zeroArgs linked s
    a.pc = s.pc + 8#64 ∧ a.reg 10 = s.reg 19 ∧ a.reg 11 = 3208#64 ∧
      a.reg 2 = s.reg 2 ∧ a.reg 9 = s.reg 9 ∧ a.reg 18 = s.reg 18 ∧ a.reg 19 = s.reg 19 ∧
      a.mem = s.mem := by
  simp (config := {decide := true}) [zeroArgs, Block.out, Block.code, runCode, scalar_step,
    Instruction.step, reg_put, BitVec.add_assoc]
  rfl

theorem zero_trace {t : CPU} (linked : LinkedImage) (pc : s.pc = t.pc) :
    Block.at48.trace linked s = Block.at48.trace linked t := by
  simp [Block.trace, Block.code, codeEvents, scalar_data, scalar_step, Instruction.step,
    Op.accesses, pc]


def zeroStart (linked : LinkedImage) (s : CPU) :=
  callState linked 56 (zeroArgs linked (guarded linked s))

def toZeroEvents (linked : LinkedImage) (s : CPU) :=
  (guardEvents linked s ++ Block.at48.trace linked (guarded linked s)) ++
    fetchGranules (callPC linked 56) 4

structure AtZero (linked : LinkedImage) (s child : CPU) : Prop where
  path : LocalRun linked s 26 (toZeroEvents linked s) child
  image : Resident linked child
  pc : child.pc = zeroAddress linked
  link : child.reg 1 = linkedAddress linked + 60#64
  sp : child.reg 2 = frameBase s
  pointer : child.reg 10 = s.reg 12
  count : child.reg 11 = 3208#64
  record : child.reg 9 = s.reg 10
  scratch : child.reg 18 = s.reg 11
  output : child.reg 19 = s.reg 12
  memory : child.mem = saveMemory s

theorem reach_zero (access : GuardAccess linked s) (fits : ¬ capacity s < 10240#64) :
    AtZero linked s (zeroStart linked s) := by
  have start := access.run
  have pc := start.pc.trans (if_neg fits)
  have prep := zero_prepare start.resident pc
  obtain ⟨atCall, ptr, n, sp, input, scratch, output, mem⟩ := zero_args linked (guarded linked s)
  have site : (zeroArgs linked (guarded linked s)).pc = callPC linked 56 := by
    rw [atCall, pc, BitVec.add_assoc]
    rfl
  obtain ⟨path, image⟩ := call_run prep.loaded (by decide : 56 ∈ externalCallSites) site
  obtain ⟨target, ra, other, stable⟩ := call_state linked 56 (zeroArgs linked (guarded linked s))
  exact ⟨(start.path.thenRun prep.run).thenRun path, image, target, ra.trans (by
    unfold resumePC callPC; rw [BitVec.add_assoc]; rfl),
    (other 2 (by decide)).trans (sp.trans start.frame.stack),
    (other 10 (by decide)).trans (ptr.trans start.output), (other 11 (by decide)).trans n,
    (other 9 (by decide)).trans (input.trans start.record),
    (other 18 (by decide)).trans (scratch.trans start.scratch),
    (other 19 (by decide)).trans (output.trans start.output), stable.trans (mem.trans start.memory)⟩

end Discv5.ENRDecode.RISCV64
