import Proofs.Discv5IPFitsX86_64Scalar

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_word_unchanged offset_in read_write_word)

set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def scratchWord (s : Cpu) (offset : Val) : Val := s.regs.rsp - 88#64 + offset

structure Arguments (initial s : Cpu) : Prop where
  candidate : s.regs.rbx = candidateBase initial
  bucket : s.regs.rbp = initial.regs.rdx
  exclude : s.regs.r12 = initial.regs.rcx
  state : s.mem.readSize .q (scratchWord initial 24) = stateBase initial

theorem context_valid {g : Grants} {s : Cpu} (entry : Entry g s) : (contextLoan s).Valid := by
  have valid := entry.contextValid
  change (s.regs.rdi + 8#64).toNat + 8 ≤ 2^64
  rw [BitVec.toNat_add]
  change (s.regs.rdi.toNat + 8) % 2^64 + 8 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem context_unchanged {g : Grants} {s t : Cpu} (entry : Entry g s)
    (preserved : stableBytes s t) : t.mem.readSize .q (context s) = stateBase s := by
  apply read_word_unchanged
  intro k within
  apply preserved
  exact entry.distinctStack _ (by simp [inputLoans]) _ (offset_in (context_valid entry) within)

theorem prepare {g : Grants} {initial : Cpu} (entry : Entry g initial) :
    ∃ s trace, Replay initial.rip (returnPC initial) initial trace s ∧ Cursor initial 13 s ∧
      Arguments initial s ∧ s.regs.rax = stateBase initial ∧ s.flags.df = initial.flags.df ∧ trace.length = 13 := by
  let first := afterStack initial
  obtain ⟨arg0, c8⟩ := (start_cursor entry).moveReg (j := 8) entry .r15 .rdi 3 (by decide) rfl rfl
  let a := moveValue first .r15 first.regs.rdi (sitePC initial.rip 8)
  obtain ⟨arg1, c9⟩ := c8.moveReg (j := 9) entry .rbx .rsi 3 (by decide) rfl rfl
  let b := moveValue a .rbx a.regs.rsi (sitePC initial.rip 9)
  obtain ⟨arg2, c10⟩ := c9.moveReg (j := 10) entry .rbp .rdx 3 (by decide) rfl rfl
  let c := moveValue b .rbp b.regs.rdx (sitePC initial.rip 10)
  obtain ⟨arg3, c11⟩ := c10.moveReg (j := 11) entry .r12 .rcx 3 (by decide) rfl rfl
  let d := moveValue c .r12 c.regs.rcx (sitePC initial.rip 11)
  have ptr : ({base := some .r15, disp := 8} : Ea).addr d (d.rip + 4#64) = context initial := by
    change initial.regs.rdi + 0#64 + 8#64 = _
    rw [BitVec.add_zero]
    rfl
  obtain ⟨read, c12⟩ := c11.loadWord (j := 12) entry .rax {base := some .r15, disp := 8}
    (context initial) 4 (by decide) rfl ptr rfl rfl
  let e := moveValue d .rax (d.mem.readSize .q (context initial)) (sitePC initial.rip 12)
  have at12 : Cursor initial 12 e := c12
  have actual : e.regs.rax = stateBase initial :=
    context_unchanged entry c11.memory
  have addr : ({base := some .rsp, disp := 24} : Ea).addr e (e.rip + 5#64) = scratchWord initial 24 := by
    change e.regs.rsp + 0#64 + 24#64 = _
    rw [BitVec.add_zero, at12.sp]
    rfl
  obtain ⟨store, c13⟩ := at12.storeReg (j := 13) entry .rax {base := some .rsp, disp := 24}
    (scratchWord initial 24) 5 rfl addr rfl rfl (workWord (off := 24) entry (by decide))
  let f := {e with mem := e.mem.writeSize .q (scratchWord initial 24) e.regs.rax, rip := sitePC initial.rip 13}
  have stored : f.mem.readSize .q (scratchWord initial 24) = stateBase initial :=
    (read_write_word _ _ _).trans actual
  have rbx : f.regs.rbx = candidateBase initial := rfl
  have rbp : f.regs.rbp = initial.regs.rdx := rfl
  have r12 : f.regs.r12 = initial.regs.rcx := rfl
  exact ⟨f, _, (allocate entry).append (arg0.append (arg1.append (arg2.append (arg3.append (read.append store))))),
    c13, ⟨rbx, rbp, r12, stored⟩, actual, rfl, rfl⟩

end Discv5.IPFits.X86_64
