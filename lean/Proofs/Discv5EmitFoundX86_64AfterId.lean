import Proofs.Discv5EmitFoundX86_64Calls

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less offset_in read_word_unchanged)
attribute [local irreducible] byteList
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

structure AfterId (s v w : Cpu) : Prop where
  frame : AuthorityFrame s w.mem
  output : w.regs.r12 = v.regs.rax
  byteList : w.regs.rbx = v.regs.rbx
  length : w.regs.rbp = v.regs.rbp
  scratch : w.regs.r15 = v.regs.r15
  direction : w.flags.df = v.flags.df
  rsp : w.regs.rsp = spillAddress s 7
  pc : w.rip = idResume s.rip
  offset : w.mem.readSize .q (offsetField s) = cachedOffset s

theorem after_identifier {g : Grants} {actual : Nat} {s v w : Cpu}
    {events : List Discv5.Copy.X86_64.Observation} (entry : Entry g actual s) (fits : Fits s)
    (out : v.regs.rax = (actionBytes s).base) (frame : AuthorityFrame s (idEntryState s v).mem)
    (copied : Copied (idEntryState s v) w events) : AfterId s v w := by
  have outer : AuthorityFrame s w.mem := by
    intro a stack nested loan
    apply (copied.outside a ?_).trans (frame a stack nested loan)
    intro inside
    exact loan (action_in_loan entry fits a (id_destination_subset entry fits out a inside))
  have sameRegs := copied.kept
  have output : w.regs.r12 = v.regs.rax := by
    have h := congrArg (fun x : Cpu => x.regs.r12) sameRegs
    exact h
  have list : w.regs.rbx = v.regs.rbx := by
    have h := congrArg (fun x : Cpu => x.regs.rbx) sameRegs
    exact h
  have len : w.regs.rbp = v.regs.rbp := by
    have h := congrArg (fun x : Cpu => x.regs.rbp) sameRegs
    exact h
  have scratch : w.regs.r15 = v.regs.r15 := by
    have h := congrArg (fun x : Cpu => x.regs.r15) sameRegs
    exact h
  have direction : w.flags.df = v.flags.df := by
    have h := congrArg (fun x : Cpu => x.flags.df) sameRegs
    exact h
  have rsp : w.regs.rsp = spillAddress s 7 := by
    rw [copied.stack]
    change spillAddress s 8 + 8#64 = spillAddress s 7
    rw [← spill_one_less s 7, BitVec.sub_add_cancel]
  have pc : w.rip = idResume s.rip := copied.returned.trans (id_continuation s v)
  have offset : w.mem.readSize .q (offsetField s) = cachedOffset s := by
    unfold cachedOffset
    apply read_word_unchanged
    intro i hi
    have valid : (headerLoan s).Valid := entry.readValid (headerLoan s) (by simp)
    have owned := offset_in valid (i := i) (by change i < 16; omega)
    exact read_out_of_loan entry outer (headerLoan s) (by simp [readRegions]) _ owned
  exact ⟨outer, output, list, len, scratch, direction, rsp, pc, offset⟩

end Discv5.EmitFound.X86_64
