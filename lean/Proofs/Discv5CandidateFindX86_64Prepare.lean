import Proofs.Discv5CandidateFindX86_64Compute
import Proofs.Discv5CandidateFindX86_64Loans

namespace Discv5.CandidateFind.X86_64

open X86 Discv5.Baseline Discv5.Reference.CandidateFind
open Discv5.Bucket.X86_64 (spillAddress)

structure LoopState (initial s : Cpu) (site : Site) (index : Nat) : Prop where
  cursor : Cursor initial site s
  stackPtr : s.regs.rsp = spillAddress initial 7
  tableReg : s.regs.rbx = lookup initial
  needleReg : s.regs.rbp = needle initial
  indexReg : s.regs.r12 = BitVec.ofNat 64 index

def prepareTrace (s : Cpu) : List Access :=
  prologueTrace s 6 ++ [event s.rip 6, event s.rip 7, event s.rip 8, event s.rip 9]

theorem prepare {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∃ t, Replay s.rip (continuation s) s (prepareTrace s) t ∧ LoopState s t 10 0 := by
  let x := afterPush s 6
  have first : Cursor s 6 x := ⟨rfl, entry.running, StackFrame.initial entry, rfl⟩
  let y := arithmetic x .sub .rsp 8 (sitePC s.rip 7)
  have p6 := first.arithmeticAt (j := 7) entry .sub (.inr rfl) .rsp 8 4 rfl (by decide)
  let z := movePC y .rbx y.regs.rdi (sitePC s.rip 8)
  have p7 := p6.2.moveAt (j := 8) entry .rbx .rdi 3 rfl (by decide)
  let w := movePC z .rbp z.regs.rsi (sitePC s.rip 9)
  have p8 := p7.2.moveAt (j := 9) entry .rbp .rsi 3 rfl (by decide)
  let t := retire 9 w
  have e9 := zeroIndex w p8.2.live
  have dst : w.rip + 3#64 = sitePC s.rip 10 := p8.2.pc ▸
    site_add s.rip 9 10 3 (by decide)
  have obs : observe w (instructionAt 9) = event s.rip 9 :=
    congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) p8.2.pc
  have p9 := e9.atSite entry p8.2 rfl dst obs
  refine ⟨t, ((pushes entry 6 (by decide)).append (p6.1.append (p7.1.append (p8.1.append p9.1)))),
    p9.2, ?_, ?_, ?_, ?_⟩
  · change (retire 9 w).regs.rsp = _
    rw [e9.regs]
    exact Discv5.Bucket.X86_64.spill_one_less s 6
  · rw [e9.regs]
    rfl
  · rw [e9.regs]
    rfl
  · rw [e9.regs]
    rfl

def guardTrace (s : Cpu) : List Access :=
  [⟨sitePC s.rip 10, 4, some (countAddress s, 8), none⟩, event s.rip 11]

theorem guard {a : Authority} {initial s : Cpu} (entry : Entry a initial) {i : Nat}
    (start : LoopState initial s 10 i) (within : i ≤ count initial) :
    ∃ t, Replay initial.rip (continuation initial) s (guardTrace initial) t ∧
      LoopState initial t (if i < count initial then 12 else 24) i := by
  obtain ⟨e10, carry⟩ := compareCount s start.cursor.live
  let u := retire 10 s
  have dst : s.rip + 4#64 = sitePC initial.rip 11 :=
    start.cursor.pc ▸ site_add initial.rip 10 11 4 (by decide)
  have obs : observe s (instructionAt 10) = ⟨sitePC initial.rip 10, 4, some (countAddress initial, 8), none⟩ := by
    change (⟨s.rip, 4, some ((relative .rbx 48).addr s (s.rip + 4#64), 8), none⟩ : Access) = _
    simp [relative, Ea.addr, Ea.offset, Regs.get, start.cursor.pc, start.tableReg, countAddress, countOffset]
  have p10 := e10.atSite entry start.cursor rfl dst obs
  have addr : s.regs.rbx + 48#64 = countAddress initial := by rw [start.tableReg]; rfl
  have cmp : u.flags.cf = decide (i < count initial) := by
    change (retire 10 s).flags.cf = _
    rw [carry, start.indexReg]
    change (BitVec.ofNat 64 i).ult (s.mem.readSize .q (s.regs.rbx + 48#64)) = _
    rw [addr, start.cursor.frame.outside.countWord entry]
    have iFits : i < 2^64 := Nat.lt_of_le_of_lt within (BitVec.isLt _)
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt iFits, count]
    rfl
  by_cases hit : i < count initial
  · rw [if_pos hit]
    have p11 := p10.2.branchAt (j := 12) entry .ae 40 false rfl (by change (!u.flags.cf) = _; simp [cmp, hit]) (by decide)
    exact ⟨_, p10.1.append p11.1, p11.2, e10.regs.symm ▸ start.stackPtr, e10.regs.symm ▸ start.tableReg,
      e10.regs.symm ▸ start.needleReg, e10.regs.symm ▸ start.indexReg⟩
  · rw [if_neg hit]
    have p11 := p10.2.branchAt (j := 24) entry .ae 40 true rfl (by change (!u.flags.cf) = _; simp [cmp, hit]) (by decide)
    exact ⟨_, p10.1.append p11.1, p11.2, e10.regs.symm ▸ start.stackPtr, e10.regs.symm ▸ start.tableReg,
      e10.regs.symm ▸ start.needleReg, e10.regs.symm ▸ start.indexReg⟩

end Discv5.CandidateFind.X86_64
