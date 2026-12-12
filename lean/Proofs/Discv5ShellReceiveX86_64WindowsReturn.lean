import Proofs.Discv5ShellReceiveX86_64WindowsFetch
import Proofs.Discv5ShellSendX86_64LinuxPops

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less return_effect read_word_unchanged immediate_add)
open Discv5.ShellSend.X86_64.Linux
  (popRegister popLength popInstruction popState pop_facts pop_register_effect)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def SavedRegisters (owner s : Cpu) : Prop :=
  ∀ k < 6, s.mem.readSize .q (spillAddress owner (k + 1)) = owner.regs.get (spillRegister k)

private theorem pop_site (n : Fin 6) :
    let slot : Fin chunks.length := ⟨75 + n.val, by change 75 + n.val < 82; have := n.isLt; omega⟩
    (∀ base, (Site.wrapper slot).pc base =
      base + 0x13e + BitVec.ofNat 64 (if n.val ≤ 4 then 2 * n.val else n.val + 4)) ∧
    decode (Site.wrapper slot).encoding = some (popInstruction n.val) := by
  intro slot
  have choices : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨ n.val = 5 := by
    have := n.isLt
    omega
  obtain ⟨n, fit⟩ := n
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨fun base => by rw [BitVec.add_assoc]; rfl, rfl⟩

private def popsOffset (n : Nat) : Nat := if n ≤ 4 then 2 * n else n + 4

theorem pop_properties (owner s : Cpu) (pc : s.rip = owner.rip + 0x13e)
    (sp : s.regs.rsp = spillAddress owner 6) (live : s.ms = none) (n : Nat) (fit : n ≤ 6) :
    (popState s n).ms = none ∧ (popState s n).mem = s.mem ∧
      (popState s n).regs.rsp = spillAddress owner (6 - n) ∧
      (popState s n).rip = owner.rip + 0x13e + BitVec.ofNat 64 (popsOffset n) := by
  induction n with
  | zero => exact ⟨live, rfl, sp, by simpa [popsOffset] using pc⟩
  | succ n ih =>
    have old := ih (by omega)
    have prop := pop_facts (popState s n) n (by omega) old.1
    change (step (popInstruction n) (popState s n)).ms = none ∧
      (step (popInstruction n) (popState s n)).mem = s.mem ∧
      (step (popInstruction n) (popState s n)).regs.rsp = spillAddress owner (6 - (n + 1)) ∧
      (step (popInstruction n) (popState s n)).rip = _
    refine ⟨prop.1, prop.2.1.trans old.2.1, ?_, ?_⟩
    · rw [prop.2.2.1, old.2.2.1]
      rw [← show 6 - (n + 1) + 1 = 6 - n by omega, ← spill_one_less, BitVec.sub_add_cancel]
    · rw [prop.2.2.2, old.2.2.2, BitVec.add_assoc, ← BitVec.ofNat_add]
      have shift : popsOffset n + popLength n = popsOffset (n + 1) := by
        unfold popsOffset popLength
        split <;> split <;> split <;> omega
      rw [shift]

theorem spill_in_stack {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) {n j : Nat} (positive : 0 < n) (fit : n ≤ 6) (inside : j < 8) :
    (stack owner).Contains (spillAddress owner n + BitVec.ofNat 64 j) := by
  have stackValid := entry.regionsValid (stack owner) (by simp [ownerWrites])
  have sum : BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 (304 - 8 * n) = 304#64 := by
    rw [← BitVec.ofNat_add, show 8 * n + (304 - 8 * n) = 304 by omega]
  have same : spillAddress owner n = (stack owner).base + BitVec.ofNat 64 (304 - 8 * n) := by
    change owner.regs.rsp - BitVec.ofNat 64 (8 * n) = owner.regs.rsp - 304#64 + _
    rw [← sum]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    generalize owner.regs.rsp = a
    generalize BitVec.ofNat 64 (8 * n) = b
    generalize BitVec.ofNat 64 (304 - 8 * n) = c
    calc
      a + -b = a + -b + (-c + c) := by rw [BitVec.add_left_neg, BitVec.add_zero]
      _ = a + (-b + -c) + c := by ac_rfl
  rw [same, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply Discv5.Bucket.X86_64.offset_in stackValid
  change 304 - 8 * n + j < 304
  omega

private theorem stack_spill {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (n : Nat) (positive : 0 < n) (fit : n ≤ 6) :
    Reads g owner (spillAddress owner n) 8 := by
  have stackRead : stack owner ∈ ownerReads owner := by simp [ownerReads]
  exact ⟨fun j inside => ⟨stack owner, stackRead, spill_in_stack entry positive fit inside⟩,
    fun j inside => entry.reads _ (by simp) _ (spill_in_stack entry positive fit inside)⟩

private theorem pop_loan {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (n : Nat) (fit : n < 6)
    (sp : s.regs.rsp = spillAddress owner (6 - n)) : AccessLoan g owner s (popInstruction n) := by
  have read := stack_spill entry (6 - n) (by omega) (by omega)
  rw [← sp] at read
  simp [AccessLoan, observe, Discv5.ShellReceive.X86_64.Linux.observe, popInstruction, read]

def popTrace (s : Cpu) (n : Nat) : List Trace :=
  (List.range n).map (fun k => .nativeInstruction (observe (popState s k) (popInstruction k)))

theorem pops {g api table socket deadline owner s} (entry : Entry g api table socket deadline owner)
    (pc : s.rip = owner.rip + 0x13e) (sp : s.regs.rsp = spillAddress owner 6)
    (live : s.ms = none) (stable : Frame owner s) (n : Nat) (fits : n ≤ 6) :
    Replay g api owner socket s none (popTrace s n) [] (popState s n) none := by
  induction n with
  | zero => exact .done _ _
  | succ n ih =>
    obtain ⟨running, memory, ptr, site⟩ := pop_properties owner s pc sp live n (by omega)
    have stableN : Frame owner (popState s n) := by
      intro a outside
      rw [memory]
      exact stable a outside
    let i : Fin 6 := ⟨n, by omega⟩
    let slot : Fin chunks.length := ⟨75 + n, by change 75 + n < 82; omega⟩
    have shape := pop_site i
    change (∀ base, (Site.wrapper slot).pc base = base + 0x13e + BitVec.ofNat 64 (popsOffset n)) ∧
      decode (Site.wrapper slot).encoding = some (popInstruction n) at shape
    have region : (⟨owner.rip, body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
    have loaded := stable_loaded entry stableN region entry.wrapper
    have run := retire_wrapper (error := none) entry loaded slot running
      (site.trans (shape.1 owner.rip).symm) shape.2 (pop_loan entry n (by omega) ptr)
    simpa [popTrace, List.range_succ, popState] using (ih (by omega)).append run

private theorem popped_register {owner s : Cpu} (pc : s.rip = owner.rip + 0x13e)
    (sp : s.regs.rsp = spillAddress owner 6) (live : s.ms = none)
    (n k : Nat) (nf : n ≤ 6) (kf : k < 6) :
    (popState s n).regs.get (spillRegister k) =
      if 6 - k ≤ n then s.mem.readSize .q (spillAddress owner (k + 1)) else s.regs.get (spillRegister k) := by
  induction n with
  | zero => simp [popState, show ¬6 - k ≤ 0 by omega]
  | succ n ih =>
    have facts := pop_properties owner s pc sp live n (by omega)
    change (step (popInstruction n) (popState s n)).regs.get (spillRegister k) = _
    rw [pop_register_effect _ n k (by omega) kf facts.1]
    by_cases current : k = 5 - n
    · rw [if_pos current, facts.2.1, facts.2.2.1, show 6 - n = k + 1 by omega, if_pos (by omega)]
    · simp only [current, if_false]
      rw [ih (by omega)]
      simp [show (6 - k ≤ n) ↔ (6 - k ≤ n + 1) by omega]

private theorem popped_status {owner s : Cpu} (pc : s.rip = owner.rip + 0x13e)
    (sp : s.regs.rsp = spillAddress owner 6) (live : s.ms = none) (n : Nat) (fits : n ≤ 6) :
    (popState s n).regs.rax = s.regs.rax := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have facts := pop_properties owner s pc sp live n (by omega)
    change (step (popInstruction n) (popState s n)).regs.rax = _
    have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [popInstruction, popRegister, popLength, spillRegister, Discv5.Bucket.X86_64.pop_effect,
        facts.1, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, ih (by omega)]

private theorem return_word {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s) :
    s.mem.readSize .q owner.regs.rsp = resume owner := by
  have immutable : returnWord owner ∈ linkedCode owner ++ stableData owner := by simp [stableData]
  have valid := entry.regionsValid (returnWord owner) (by simp [stableData])
  apply read_word_unchanged
  intro j inside
  apply stable
  intro written allowed hit
  exact entry.immutable _ immutable written allowed _
    (Discv5.Bucket.X86_64.offset_in valid inside) hit

private theorem return_loan {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (sp : s.regs.rsp = owner.regs.rsp) :
    AccessLoan g owner s ⟨.ret, 1⟩ := by
  have immutable : returnWord owner ∈ linkedCode owner ++ stableData owner := by simp [stableData]
  have valid := entry.regionsValid (returnWord owner) (by simp [stableData])
  have loan : returnWord owner ∈ ownerReads owner := by simp [ownerReads]
  have room (j : Nat) (inside : j < 8) :
      (returnWord owner).Contains (owner.regs.rsp + BitVec.ofNat 64 j) :=
    Discv5.Bucket.X86_64.offset_in valid inside
  have read : Reads g owner owner.regs.rsp 8 :=
    ⟨fun j inside => ⟨returnWord owner, loan, room j inside⟩,
     fun j inside => entry.reads _ (by simp [stableData]) _ (room j inside)⟩
  simp [AccessLoan, observe, Discv5.ShellReceive.X86_64.Linux.observe, sp, read]

structure Returned (owner s : Cpu) : Prop where
  pc : s.rip = resume owner
  stackPointer : s.regs.rsp = owner.regs.rsp + 8
  live : s.ms = none
  status : s.regs.rax = 0
  restored : ∀ k < 6, s.regs.get (spillRegister k) = owner.regs.get (spillRegister k)
  frame : Frame owner s

/-- Restore the six registers from the native save area, then retire RET
with the original return address and stack pointer. -/
theorem restore_and_return {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (saved : SavedRegisters owner s) (status : s.regs.rax = 0)
    (pc : s.rip = owner.rip + 0x13e) (sp : s.regs.rsp = spillAddress owner 6) :
    ∃ out trace, Replay g api owner socket s none trace [] out none ∧
      trace.length = 7 ∧ out.mem = s.mem ∧ Returned owner out := by
  let p := popState s 6
  obtain ⟨pLive, pMem, pSP, pPC⟩ := pop_properties owner s pc sp live 6 (by decide)
  change p.mem = _ at pMem
  have pFrame : Frame owner p := by
    intro a outside
    rw [pMem]
    exact stable a outside
  have pPtr : p.regs.rsp = owner.regs.rsp := by simpa [spillAddress] using pSP
  have pSite : p.rip = (Site.wrapper ⟨81, by decide⟩).pc owner.rip := by
    change p.rip = owner.rip + 0x148
    rw [pPC, BitVec.add_assoc]
    rfl
  have retWord : Discv5.Bucket.X86_64.continuation p = resume owner := by
    change p.mem.readSize .q p.regs.rsp = _
    rw [pPtr]
    exact return_word entry pFrame
  have canon : canonical (Discv5.Bucket.X86_64.continuation p) = true := by
    rw [retWord]
    exact (entry.apiCode _ (by simp)).1
  let out := (p.setReg .q .rsp (owner.regs.rsp + 8#64)).setRip (resume owner)
  have executed : step ⟨.ret, 1⟩ p = out := by
    rw [return_effect _ pLive canon, pPtr, retWord]
  have region : (⟨owner.rip, body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
  have ret := retire_wrapper (error := none) entry (stable_loaded entry pFrame region entry.wrapper)
    ⟨81, by decide⟩ pLive pSite (by decide +kernel : decode (Site.wrapper ⟨81, by decide⟩).encoding =
      some ⟨.ret, 1⟩) (return_loan entry pPtr)
  rw [executed] at ret
  have before := pops entry pc sp live stable 6 (by decide)
  have restored : ∀ k < 6, out.regs.get (spillRegister k) = owner.regs.get (spillRegister k) := by
    intro k fits
    have fromStack := popped_register pc sp live 6 k (by decide) fits
    have after : p.regs.get (spillRegister k) = owner.regs.get (spillRegister k) := by
      rw [if_pos (by omega : 6 - k ≤ 6)] at fromStack
      simpa [p, saved k fits] using fromStack
    have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases casesK with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [out, spillRegister, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView] using after
  refine ⟨out, _, before.append ret, by simp [popTrace], pMem, ⟨rfl, ?_, pLive, ?_, restored, pFrame⟩⟩
  · simp [out, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView_q]
  · exact (popped_status pc sp live 6 (by decide)).trans status

private def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def releaseLocals : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 200), 7⟩

/-- The common packet and idle epilogue writes zero status, unwinds
the local allocation, and returns to the native caller. -/
theorem return_from_status {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (saved : SavedRegisters owner s) (pc : s.rip = owner.rip + 0x135)
    (sp : s.regs.rsp = localBase owner) :
    ∃ out trace, Replay g api owner socket s none trace [] out none ∧
      trace.length = 9 ∧ out.mem = s.mem ∧ Returned owner out := by
  let cleared := step clearStatus s
  have zero : cleared.regs.rax = 0 ∧ cleared.regs.rsp = s.regs.rsp ∧ cleared.mem = s.mem ∧
      cleared.rip = s.rip + 2 ∧ cleared.ms = none := by
    rw [show cleared = step clearStatus s from rfl, clearStatus, step_xor_reg_reg .d .rax .rax live]
    simp [Regs.set, Value.writeView, Value.trunc, Size.mask, live]
  let p := step releaseLocals cleared
  have released : p.regs.rax = 0 ∧ p.regs.rsp = spillAddress owner 6 ∧ p.mem = s.mem ∧
      p.rip = owner.rip + 0x13e ∧ p.ms = none := by
    have stackPointer : cleared.regs.rsp + 200#64 = spillAddress owner 6 := by
      rw [zero.2.1, sp]
      change owner.regs.rsp - 248#64 + 200#64 = owner.regs.rsp - 48#64
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [zero.2.1] at stackPointer
    rw [show p = step releaseLocals cleared from rfl, releaseLocals,
      immediate_add _ _ _ _ zero.2.2.2.2]
    simp [Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set, Value.writeView_q, zero, pc,
      BitVec.add_assoc, Regs.get, stackPointer]
  have clearedFrame : Frame owner cleared := by
    intro a outside
    rw [zero.2.2.1]
    exact stable a outside
  have pFrame : Frame owner p := by
    intro a outside
    rw [released.2.2.1]
    exact stable a outside
  have pSaved : SavedRegisters owner p := by
    intro k fits
    rw [released.2.2.1]
    exact saved k fits
  have region : (⟨owner.rip, body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
  have first := retire_wrapper (error := none) entry (stable_loaded entry stable region entry.wrapper)
    ⟨73, by decide⟩ live pc (by decide +kernel : decode (Site.wrapper ⟨73, by decide⟩).encoding = some clearStatus)
    (by simp [AccessLoan, observe, Discv5.ShellReceive.X86_64.Linux.observe, clearStatus])
  have secondPC : cleared.rip = (Site.wrapper ⟨74, by decide⟩).pc owner.rip := by
    change cleared.rip = owner.rip + 0x137
    rw [zero.2.2.2.1, pc, BitVec.add_assoc]
    rfl
  have second := retire_wrapper (error := none) entry
    (stable_loaded entry clearedFrame region entry.wrapper) ⟨74, by decide⟩ zero.2.2.2.2 secondPC
    (by decide +kernel : decode (Site.wrapper ⟨74, by decide⟩).encoding = some releaseLocals)
    (by simp [AccessLoan, observe, Discv5.ShellReceive.X86_64.Linux.observe, releaseLocals])
  obtain ⟨out, tail, run, length, memory, ended⟩ :=
    restore_and_return entry pFrame released.2.2.2.2 pSaved released.1 released.2.2.2.1 released.2.1
  exact ⟨out, _, (first.append second).append run, by simp [length],
    memory.trans released.2.2.1, ended⟩

end Discv5.ShellReceive.X86_64.Windows
