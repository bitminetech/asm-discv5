import ImportedProofs.Discv5PacketDecode.RISCV64.StaticFields

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000

def fixedSite (n : Nat) (h : n < sites4.length) : Site := sites4[n]

def envelopeSetup : List Site := sites4.take 2
def envelopeStart : List Instruction := [⟨.addi 5 21 (-39), 4⟩, ⟨.addi 17 0 1, 2⟩]
def envelopeStartState (s : CPU) : CPU := run envelopeStart s

def testWho (s : CPU) : CPU := (⟨.branch .eq 23 17 12, 4⟩ : Instruction).step s
def setPacketLimit (s : CPU) : CPU := (⟨.addi 17 0 48, 4⟩ : Instruction).step s
def testPacketLimit (s : CPU) : CPU := (⟨.branch .ltu 5 17 276, 4⟩ : Instruction).step s
def testAuthPacket (s : CPU) : CPU := (⟨.branch .ltu 5 24 272, 4⟩ : Instruction).step s
def setAuthLimit (s : CPU) : CPU := (⟨.addi 17 0 473, 4⟩ : Instruction).step s
def testAuthLimit (s : CPU) : CPU := (⟨.branch .ltu 17 24 264, 4⟩ : Instruction).step s

theorem envelope_setup_shape (s : CPU) :
    (envelopeStartState s).reg 5 = s.reg 21 - 39#64 ∧
    (envelopeStartState s).reg 17 = 1#64 ∧
    (envelopeStartState s).mem = s.mem ∧
    ∀ r, r ≠ 5#5 → r ≠ 17#5 → (envelopeStartState s).reg r = s.reg r := by
  simp only [envelopeStartState, envelopeStart, run, List.foldl_cons, List.foldl_nil,
    Instruction.step, reg_put, reg_advance, memory_put, memory_advance]
  simp (config := {decide := true})
  refine ⟨?_, ?_⟩
  · rw [BitVec.sub_eq_add_neg]
    rfl
  · intro r h5 h17
    by_cases z : r = 0#5
    · subst r; rfl
    · simp [z, h5, h17]

theorem envelope_setup_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 250#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s envelopeSetup (envelopeStartState s) ∧
    (envelopeStartState s).pc = linkedAddress linked + 256#64 := by
  have order : linearSpans 250 envelopeSetup 256 := by decide +kernel
  have code : envelopeSetup.filterMap projectedInstruction = envelopeStart := by decide +kernel
  have members : ∀ site ∈ envelopeSetup, site ∈ sites linked := by
    intro site member
    have here : site ∈ sites4 := List.mem_of_mem_take member
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      (envelopeSetup.filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [code]
    exact fun _ h => False.elim (List.not_mem_nil h)
  have run := (LinearMemory.of_trace order loaded exec grants).replay order members
    (image_fits linked) (image_aligned linked) pc
  rw [code] at run
  exact run

def envelopeBranchSites : List Site := (sites4.drop 2).take 6

def firstCheck (flag : Addr) : List Site :=
  if flag = 1#64 then [fixedSite 2 (by decide)]
  else [fixedSite 2 (by decide), fixedSite 3 (by decide), fixedSite 4 (by decide)]

def checkSequence (flag : Addr) (left size : Nat) :=
  if flag ≠ 1#64 ∧ left < 48 then firstCheck flag
  else if left < size then firstCheck flag ++ [fixedSite 5 (by decide)]
  else firstCheck flag ++ [fixedSite 5 (by decide), fixedSite 6 (by decide), fixedSite 7 (by decide)]

theorem envelope_branches_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 256#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (who : s.reg 17#5 = 1#64) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s
      (checkSequence (s.reg 23#5) (s.reg 5#5).toNat (s.reg 24#5).toNat) out ∧
      out.pc = (if (s.reg 23#5 ≠ 1#64 ∧ (s.reg 5#5).toNat < 48) ∨
        (s.reg 5#5).toNat < (s.reg 24#5).toNat ∨ 473 < (s.reg 24#5).toNat
        then linkedAddress linked + 540#64 else linkedAddress linked + 280#64) ∧
      out.mem = s.mem ∧ ∀ r, r ≠ 17#5 → out.reg r = s.reg r := by
  have presentWho : siteAt linked 256 = some (fixedSite 2 (by decide)) := by cases linked <;> rfl
  have presentPacketSet : siteAt linked 260 = some (fixedSite 3 (by decide)) := by cases linked <;> rfl
  have presentPacket : siteAt linked 264 = some (fixedSite 4 (by decide)) := by cases linked <;> rfl
  have presentAuthPacket : siteAt linked 268 = some (fixedSite 5 (by decide)) := by cases linked <;> rfl
  have presentAuthSet : siteAt linked 272 = some (fixedSite 6 (by decide)) := by cases linked <;> rfl
  have presentAuth : siteAt linked 276 = some (fixedSite 7 (by decide)) := by cases linked <;> rfl
  have whoRun : LogicalLocalPath linked (linkedAddress linked) s [fixedSite 2 (by decide)] (testWho s) :=
    local_step (op := .branch .eq 23 17 12) presentWho rfl (by decide +kernel) pc loaded exec
      (fun _ h => False.elim (List.not_mem_nil h))
  let w := testWho s
  have one : w.pc = (if s.reg 23#5 = 1#64 then linkedAddress linked + 268#64
      else linkedAddress linked + 260#64) ∧ w.regs = s.regs ∧ w.mem = s.mem := by
    unfold w testWho
    simp only [Instruction.step, Branch.taken]
    rw [show s.reg 17 = 1#64 from who]
    by_cases flag : s.reg 23#5 = 1#64 <;> simp [flag, pc, CPU.advance, BitVec.add_assoc]
  have afterFirst : ∃ before,
      LogicalLocalPath linked (linkedAddress linked) s (firstCheck (s.reg 23#5)) before ∧
      before.pc = (if s.reg 23#5 ≠ 1#64 ∧ (s.reg 5#5).toNat < 48 then linkedAddress linked + 540#64
        else linkedAddress linked + 268#64) ∧ before.mem = s.mem ∧
      ∀ r, r ≠ 17#5 → before.reg r = s.reg r := by
    by_cases flag : s.reg 23#5 = 1#64
    · rw [firstCheck, if_pos flag]
      exact ⟨w,whoRun,by simp [flag, one.1],one.2.2,
        fun r _ => congrArg (fun regs => ({s with regs := regs} : CPU).reg r) one.2.1⟩
    · let l := setPacketLimit w
      have wp : w.pc = linkedAddress linked + 260#64 := one.1.trans (if_neg flag)
      have lp : l.pc = linkedAddress linked + 264#64 := by
        simp [l, setPacketLimit, Instruction.step, wp, BitVec.add_assoc]
      have lm : l.mem = s.mem := one.2.2
      have ls : ∀ r, r ≠ 17#5 → l.reg r = s.reg r := by
        intro r h
        have unchanged : l.reg r = w.reg r := by
          by_cases z : r = 0#5
          · subst r; rfl
          · simp (config := {decide := true}) [l, setPacketLimit, Instruction.step, reg_put,
              reg_advance, z, h]
        exact unchanged.trans (congrArg (fun regs => ({s with regs := regs} : CPU).reg r) one.2.1)
      have ll : l.reg 17#5 = 48#64 := by
        have zero : w.reg 0#5 = 0#64 := rfl
        simp (config := {decide := true}) [l, setPacketLimit, Instruction.step, reg_put, zero]
      have put : LogicalLocalPath linked (linkedAddress linked) w [fixedSite 3 (by decide)] l :=
        local_step (op := .addi 17 0 48) presentPacketSet rfl (by decide +kernel) wp
          (one.2.2.symm ▸ loaded) (one.2.2.symm ▸ exec) (fun _ h => False.elim (List.not_mem_nil h))
      have branch : LogicalLocalPath linked (linkedAddress linked) l [fixedSite 4 (by decide)] (testPacketLimit l) :=
        local_step (op := .branch .ltu 5 17 276) presentPacket rfl (by decide +kernel) lp
          (lm.symm ▸ loaded) (lm.symm ▸ exec) (fun _ h => False.elim (List.not_mem_nil h))
      rw [firstCheck, if_neg flag]
      refine ⟨_,whoRun.append (put.append branch), ?_⟩
      unfold testPacketLimit
      simp only [Instruction.step, Branch.taken, BitVec.ult_eq_decide]
      rw [show l.reg 5 = s.reg 5#5 from ls 5#5 (by decide), show l.reg 17 = 48#64 from ll]
      by_cases flagSize : (s.reg 5#5).toNat < 48
      all_goals
        simp [flag, flagSize, lp, CPU.advance, BitVec.add_assoc, lm]
        exact ls
  obtain ⟨before,path,beforePC,beforeMem,beforeRegs⟩ := afterFirst
  by_cases early : s.reg 23#5 ≠ 1#64 ∧ (s.reg 5#5).toNat < 48
  · rw [checkSequence, if_pos early]
    refine ⟨before,path,?_,beforeMem,beforeRegs⟩
    simpa [early] using beforePC
  · have bp : before.pc = linkedAddress linked + 268#64 := beforePC.trans (if_neg early)
    have firstAuth : LogicalLocalPath linked (linkedAddress linked) before [fixedSite 5 (by decide)]
        (testAuthPacket before) :=
      local_step (op := .branch .ltu 5 24 272) presentAuthPacket rfl (by decide +kernel) bp
        (beforeMem.symm ▸ loaded) (beforeMem.symm ▸ exec) (fun _ h => False.elim (List.not_mem_nil h))
    let p := testAuthPacket before
    have two : p.pc = (if (s.reg 5#5).toNat < (s.reg 24#5).toNat then linkedAddress linked + 540#64
        else linkedAddress linked + 272#64) ∧ p.regs = before.regs ∧ p.mem = s.mem := by
      unfold p testAuthPacket
      simp only [Instruction.step, Branch.taken, BitVec.ult_eq_decide]
      rw [show before.reg 5 = s.reg 5#5 from beforeRegs 5#5 (by decide),
        show before.reg 24 = s.reg 24#5 from beforeRegs 24#5 (by decide)]
      by_cases size : (s.reg 5#5).toNat < (s.reg 24#5).toNat <;>
        simp [size, bp, CPU.advance, BitVec.add_assoc, beforeMem]
    have pRegs r (h : r ≠ 17#5) : p.reg r = s.reg r :=
      (congrArg (fun regs => ({before with regs := regs} : CPU).reg r) two.2.1).trans (beforeRegs r h)
    by_cases size : (s.reg 5#5).toNat < (s.reg 24#5).toNat
    · rw [checkSequence, if_neg early, if_pos size]
      exact ⟨p,path.append firstAuth,by simpa [early, size] using two.1,two.2.2,pRegs⟩
    · let l := setAuthLimit p
      have pp : p.pc = linkedAddress linked + 272#64 := two.1.trans (if_neg size)
      have lp : l.pc = linkedAddress linked + 276#64 := by
        simp [l, setAuthLimit, Instruction.step, pp, BitVec.add_assoc]
      have lm : l.mem = s.mem := two.2.2
      have ls : ∀ r, r ≠ 17#5 → l.reg r = s.reg r := by
        intro r h
        have unchanged : l.reg r = p.reg r := by
          by_cases z : r = 0#5
          · subst r; rfl
          · simp (config := {decide := true}) [l, setAuthLimit, Instruction.step, reg_put,
              reg_advance, z, h]
        exact unchanged.trans (pRegs r h)
      have ll : l.reg 17#5 = 473#64 := by
        have zero : p.reg 0#5 = 0#64 := rfl
        simp (config := {decide := true}) [l, setAuthLimit, Instruction.step, reg_put, zero]
      have put : LogicalLocalPath linked (linkedAddress linked) p [fixedSite 6 (by decide)] l :=
        local_step (op := .addi 17 0 473) presentAuthSet rfl (by decide +kernel) pp
          (two.2.2.symm ▸ loaded) (two.2.2.symm ▸ exec) (fun _ h => False.elim (List.not_mem_nil h))
      have branch : LogicalLocalPath linked (linkedAddress linked) l [fixedSite 7 (by decide)] (testAuthLimit l) :=
        local_step (op := .branch .ltu 17 24 264) presentAuth rfl (by decide +kernel) lp
          (lm.symm ▸ loaded) (lm.symm ▸ exec) (fun _ h => False.elim (List.not_mem_nil h))
      rw [checkSequence, if_neg early, if_neg size]
      refine ⟨_,path.append (firstAuth.append (put.append branch)), ?_⟩
      unfold testAuthLimit
      simp only [Instruction.step, Branch.taken, BitVec.ult_eq_decide]
      rw [show l.reg 24 = s.reg 24#5 from ls 24#5 (by decide), show l.reg 17 = 473#64 from ll]
      by_cases limit : 473 < (s.reg 24#5).toNat
      all_goals
        simp [early, size, limit, lp, CPU.advance, BitVec.add_assoc, lm]
        exact ls

end Discv5.PacketDecode.RISCV64
