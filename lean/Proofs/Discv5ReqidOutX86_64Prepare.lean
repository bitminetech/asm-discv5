import Proofs.Discv5ReqidOutX86_64Memory

namespace Discv5.ReqidOut.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spills spill_one_less)

set_option maxRecDepth 4096

def prepareTrace (s : Cpu) : List Access :=
  prologueTrace s 6 ++ [event s.rip 6, event s.rip 7, event s.rip 8,
    event s.rip 9, readEvent s.rip 10 (lengthAddress s) 8]

structure Arguments (initial current : Cpu) : Prop where
  dest : current.regs.rdi = destination initial
  src : current.regs.rsi = source initial
  len : current.regs.rdx = length initial
  stack : current.regs.rsp = spillAddress initial 7
  mem : current.mem = spills initial 6

theorem prepare {auth : Authority} {s : Cpu} (entry : Entry auth s) :
    ∃ t, Replay s.rip (continuation s) s (prepareTrace s) t ∧ Cursor s 11 t ∧ Arguments s t := by
  let t6 := afterPush s 6
  have c6 : Cursor s 6 t6 := ⟨rfl, entry.running, StackFrame.initial entry, rfl⟩
  obtain ⟨subtract, c7⟩ := c6.arithmeticAt (j := 7) entry .sub (Or.inr rfl) .rsp 8 4 rfl rfl
  obtain ⟨move, c8⟩ := c7.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  obtain ⟨dest, c9⟩ := c8.leaAt (j := 9) entry .rdi .r15 0x2b08 7 rfl rfl
  obtain ⟨src, c10⟩ := c9.leaAt (j := 10) entry .rsi .r15 0x40 4 rfl rfl
  obtain ⟨load, c11⟩ := c10.loadAt (j := 11) entry .rdx .r15 0x48 4 rfl rfl
  let t7 := arithmetic t6 .sub .rsp 8 (sitePC s.rip 7)
  let t8 := movePC t7 .r15 (scratch s) (sitePC s.rip 8)
  let t9 := movePC t8 .rdi (destination s) (sitePC s.rip 9)
  let t10 := movePC t9 .rsi (source s) (sitePC s.rip 10)
  let t := movePC t10 .rdx (t10.mem.readSize .q (lengthAddress s)) (sitePC s.rip 11)
  have same : t10.mem.readSize .q (lengthAddress s) = length s :=
    length_read_eq entry (fun p outside => spills_outside entry 6 (by decide) outside)
  have stack : t.regs.rsp = spillAddress s 7 := by
    change spillAddress s 6 - 8#64 = spillAddress s 7
    exact spill_one_less s 6
  exact ⟨t, (pushes entry 6 (by decide)).append (subtract.append (move.append
    (dest.append (src.append load)))), c11, rfl, rfl, same, stack, rfl⟩

end Discv5.ReqidOut.X86_64
