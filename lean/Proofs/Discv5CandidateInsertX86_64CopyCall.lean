import Proofs.Discv5CandidateInsertX86_64ShiftArguments

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less call_effect read_write_word offset_in)
set_option maxRecDepth 4096

def copyResume (initial : Cpu) (next : Site) : Address := sitePC initial.rip next

def enteredCopy (initial before : Cpu) (next : Site) : Cpu :=
  (before.push .q (copyResume initial next)).setRip (copyPC initial.rip)

structure CopyArgs (a : Authority) (initial s : Cpu) (site next : Site) (src dst : Address) (width : Nat) : Prop where
  cursor : MutableCursor initial site s
  stackPtr : s.regs.rsp = spillAddress initial 7
  source : s.regs.rsi = src
  destination : s.regs.rdi = dst
  length : s.regs.rdx = BitVec.ofNat 64 width
  lengthBound : width < 2^64
  sourceValid : (⟨src, width⟩ : Region).Valid
  destinationValid : (⟨dst, width⟩ : Region).Valid
  disjoint : (⟨src, width⟩ : Region).Disjoint ⟨dst, width⟩
  sourceGrant : ∀ p, (⟨src, width⟩ : Region).Contains p → a.read p
  destinationTable : ∀ p, (⟨dst, width⟩ : Region).Contains p → (tableLoan initial).Contains p

theorem enter_copy {a : Authority} {initial s : Cpu} {site next : Site} {src dst : Address} {width : Nat}
    (entry : Entry a initial) (args : CopyArgs a initial s site next src dst width) (disp : Address)
    (op : instructionAt site = ⟨.call (.rel disp), 5⟩)
    (target : sitePC initial.rip site + 5#64 + disp = copyPC initial.rip)
    (resume : sitePC initial.rip site + 5#64 = copyResume initial next) :
    Replay initial.rip (continuation initial) s
      [⟨sitePC initial.rip site, 5, none, some (spillAddress initial 8, 8)⟩]
      (enteredCopy initial s next) ∧
    MutableFrame initial (enteredCopy initial s next).mem ∧
    (enteredCopy initial s next).regs.rsp = spillAddress initial 8 ∧
    (enteredCopy initial s next).mem.readSize .q (spillAddress initial 8) = copyResume initial next := by
  have region : (⟨copyPC initial.rip, Discv5.Copy.Image.x86_64.length⟩ : Region) ∈ code initial.rip := by simp [code]
  have valid := entry.codeValid _ region
  have atStart := offset_in valid (i := 0) (by decide : 0 < Discv5.Copy.Image.x86_64.length)
  have canonicalTarget : canonical (copyPC initial.rip) = true := by
    simpa using (entry.executable _ region _ atStart).2
  have effect : step (instructionAt site) s = enteredCopy initial s next := by
    rw [op, call_effect s _ args.cursor.live (by rw [args.cursor.pc, target]; exact canonicalTarget),
      args.cursor.pc, target, resume]
    rfl
  have obs : observe s (instructionAt site) =
      ⟨sitePC initial.rip site, 5, none, some (spillAddress initial 8, 8)⟩ := by
    rw [op]
    change (⟨s.rip, 5, none, some (s.regs.rsp - 8#64, 8)⟩ : Access) = _
    rw [args.cursor.pc, args.stackPtr, spill_one_less]
  have replay := args.cursor.instruction entry effect obs
  have stack : (enteredCopy initial s next).regs.rsp = spillAddress initial 8 := by
    change s.regs.rsp - 8#64 = _
    rw [args.stackPtr, spill_one_less]
  have memory : (enteredCopy initial s next).mem = s.mem.writeSize .q (spillAddress initial 8) (copyResume initial next) := by
    change s.mem.writeSize .q (s.regs.rsp - 8#64) _ = _
    rw [args.stackPtr, spill_one_less]
  refine ⟨replay, memory.symm ▸ args.cursor.frame.call entry _, stack, ?_⟩
  rw [memory, read_write_word]

end Discv5.CandidateInsert.X86_64
