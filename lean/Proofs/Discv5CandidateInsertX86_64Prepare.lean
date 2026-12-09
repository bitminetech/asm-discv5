import Proofs.Discv5CandidateInsertX86_64Step

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

structure Arguments (initial s : Cpu) : Prop where
  cursor : Cursor initial 10 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial

def prepareTrace (s : Cpu) : List Access :=
  prologueTrace s 6 ++ [event s.rip 6, event s.rip 7, event s.rip 8, event s.rip 9]

theorem prepare {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∃ t, Replay s.rip (continuation s) s (prepareTrace s) t ∧ Arguments s t := by
  let x := afterPush s 6
  have first : Cursor s 6 x := ⟨rfl, entry.running, StackFrame.initial entry, rfl⟩
  let y := arithmetic x .sub .rsp 8 (sitePC s.rip 7)
  have p6 := first.arithmeticAt (j := 7) entry .sub (.inr rfl) .rsp 8 4 rfl (by decide)
  let z := movePC y .r15 y.regs.rdi (sitePC s.rip 8)
  have p7 := p6.2.moveAt (j := 8) entry .r15 .rdi 3 rfl (by decide)
  let w := movePC z .rbx z.regs.rsi (sitePC s.rip 9)
  have p8 := p7.2.moveAt (j := 9) entry .rbx .rsi 3 rfl (by decide)
  let t := movePC w .rbp w.regs.rdx (sitePC s.rip 10)
  have p9 := p8.2.moveAt (j := 10) entry .rbp .rdx 3 rfl (by decide)
  refine ⟨t, ((pushes entry 6 (by decide)).append (p6.1.append (p7.1.append (p8.1.append p9.1)))),
    p9.2, ?_, ?_, ?_, ?_⟩
  · exact Discv5.Bucket.X86_64.spill_one_less s 6
  · rfl
  · rfl
  · rfl

theorem Frame.contextWord {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    m.readSize .q (scratch s + 8#64) = statePtr s := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply frame
  intro inside
  have valid : (contextLoan s).Valid := by
    change (scratch s + 8#64).toNat + 8 ≤ 2^64
    rw [BitVec.toNat_add]
    have small : (scratch s).toNat + 8 < 2^64 := by have := entry.contextValid; omega
    simpa [Nat.mod_eq_of_lt small] using entry.contextValid
  have inContext : (contextLoan s).Contains (scratch s + 8#64 + BitVec.ofNat 64 i) :=
    Discv5.Bucket.X86_64.offset_in valid hi
  exact (entry.writableSeparate (contextLoan s) (by simp)).1 _ inContext inside

structure EqualCall (initial s : Cpu) : Prop where
  cursor : Cursor initial 14 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  left : s.regs.rdi = localId initial
  right : s.regs.rsi = node initial
  length : s.regs.rdx = 32#64

def equalSetupTrace (s : Cpu) : List Access :=
  [⟨sitePC s.rip 10, 4, some (scratch s + 8#64, 8), none⟩,
   event s.rip 11, event s.rip 12, event s.rip 13]

theorem equalSetup {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (start : Arguments initial s) :
    ∃ t, Replay initial.rip (continuation initial) s (equalSetupTrace initial) t ∧ EqualCall initial t := by
  let ea : Ea := {base := some .r15, disp := 8}
  have location : ea.addr s (sitePC initial.rip 11) = scratch initial + 8#64 := by
    simp [ea, Ea.addr, Ea.offset, Regs.get, start.scratchReg]
  have loaded : s.mem.readSize .q (scratch initial + 8#64) = statePtr initial :=
    start.cursor.frame.outside.contextWord entry
  let u := movePC s .rdi (statePtr initial) (sitePC initial.rip 11)
  have p10 := start.cursor.loadAt (j := 11) entry .rdi ea (statePtr initial)
    (scratch initial + 8#64) 4 rfl (by decide) rfl location loaded
  let v := arithmetic u .add .rdi 72 (sitePC initial.rip 12)
  have p11 := p10.2.arithmeticAt (j := 12) entry .add (.inl rfl) .rdi 72 4 rfl (by decide)
  let w := movePC v .rsi v.regs.rbp (sitePC initial.rip 13)
  have p12 := p11.2.moveAt (j := 13) entry .rsi .rbp 3 rfl (by decide)
  let t := movePC w .rdx (Value.trunc .d 32) (sitePC initial.rip 14)
  have p13 := p12.2.immAt (j := 14) entry .rdx 32 5 rfl (by decide)
  refine ⟨t, p10.1.append (p11.1.append (p12.1.append p13.1)), p13.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact start.stackPtr
  · exact start.scratchReg
  · exact start.lookupReg
  · exact start.nodeReg
  · rfl
  · exact start.nodeReg
  · rfl

end Discv5.CandidateInsert.X86_64
