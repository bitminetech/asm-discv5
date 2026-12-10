import Proofs.Discv5ShellCloseX86_64MacOSFrame

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed slot)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ShellClose.X86_64.Linux (testedSocket)
open Discv5.Bucket.X86_64 (spillAddress spill_one_less spills)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def beforeBranch (s : Cpu) : Cpu := compared (aligned s)
def afterBranch (s : Cpu) : Cpu := branches (beforeBranch s)

def headTrace (s : Cpu) : List Observation :=
  prologueTrace s 6 ++ [observe (afterPush s 6) (wrap 6).opcode] ++ branchTrace (aligned s)

theorem executeHead {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : Cpu} (entry : Entry g loader owned table s) :
    Prefix s.rip (continuation s) loader regs c s (headTrace s) (afterBranch s) := by
  have code : Stable s (aligned s).mem := stable_all entry (spillsWrites entry 6 (by decide))
  have a := pushes (regs := regs) (c := c) entry 6 (by decide)
  have b := alignStack (regs := regs) (c := c) entry
  have d := executeBranch (regs := regs) (c := c) (u := aligned s) entry entry.live code rfl
  exact (a.append b).append d

theorem afterBranchFacts {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) :
    (afterBranch s).ms = none ∧
    (afterBranch s).mem = spills s 6 ∧
    (afterBranch s).regs.rsp = spillAddress s 7 ∧
    (afterBranch s).regs.rbx = s.regs.rdi ∧
    (afterBranch s).regs.rax = slot owned ∧
    (afterBranch s).rip = if slot owned == closed then resume s.rip else s.rip + 26 := by
  have found : (aligned s).mem.readSize .q (contextArg (aligned s)).regs.rbx = slot owned :=
    (contextAfterSpills entry).trans entry.descriptor
  have flags : (beforeBranch s).flags.zf = (slot owned == closed) :=
    (flagsClosed (contextArg (aligned s))).trans (congrArg (· == closed) found)
  refine ⟨entry.live, rfl, rfl, rfl, found, ?_⟩
  have pc : (beforeBranch s).rip = s.rip + 24 := by
    change s.rip + 14 + 3 + 3 + 4 = _
    simp only [BitVec.add_assoc]
    rfl
  change (if (beforeBranch s).flags.zf then (beforeBranch s).rip + 2 + 14 else (beforeBranch s).rip + 2) = _
  rw [flags, pc]
  simp only [BitVec.add_assoc]
  rfl

def ownedCall (s : Cpu) : Cpu := callStub s.rip (fdArg (clearSocket (afterBranch s)))

def markedMemory (s : Cpu) := (spills s 6).writeSize .q s.regs.rdi closed

def callMemory (s : Cpu) := (markedMemory s).writeSize .q (spillAddress s 8) (resume s.rip)

theorem ownedCallFacts {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) :
    (ownedCall s).ms = none ∧ (ownedCall s).mem = callMemory s ∧
      (ownedCall s).regs.rsp = spillAddress s 8 ∧
      (ownedCall s).regs.rdi = Value.trunc .d (slot owned) ∧ (ownedCall s).rip = stubPC s.rip := by
  have facts := afterBranchFacts entry
  refine ⟨facts.1, ?_, ?_, ?_, rfl⟩
  · change ((afterBranch s).mem.writeSize .q (afterBranch s).regs.rbx closed).writeSize .q
      ((afterBranch s).regs.rsp - 8#64) (resume s.rip) = callMemory s
    rw [facts.2.1, facts.2.2.1, facts.2.2.2.1, spill_one_less]
    rfl
  · change (afterBranch s).regs.rsp - 8#64 = spillAddress s 8
    rw [facts.2.2.1, spill_one_less]
  · change Value.trunc .d (afterBranch s).regs.rax = _
    rw [facts.2.2.2.2.1]

theorem executeOwnedCall {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : Cpu} (entry : Entry g loader owned table s)
    (openSocket : slot owned ≠ closed) :
    Prefix s.rip (continuation s) loader regs c (afterBranch s)
      (callTrace (afterBranch s)) (ownedCall s) := by
  have facts := afterBranchFacts entry
  have writes := spillsWrites entry 6 (by decide)
  have fresh : Writes (allowedWrite s) s.mem (afterBranch s).mem := facts.2.1.symm ▸ writes
  have marked : (clearSocket (afterBranch s)).mem = markedMemory s := by
    change (afterBranch s).mem.writeSize .q (afterBranch s).regs.rbx closed = _
    rw [facts.2.1, facts.2.2.2.1]
    rfl
  have mark := writes.trans (markWrites entry (spills s 6))
  have code : Stable s (clearSocket (afterBranch s)).mem := by
    rw [marked]
    exact stable_all entry mark
  have pc : (afterBranch s).rip = s.rip + 26 := by
    rw [facts.2.2.2.2.2, if_neg (by simpa [beq_iff_eq] using openSocket)]
  exact executeCall entry facts.1 (stable_all entry fresh) code pc

end Discv5.ShellClose.X86_64.MacOS
