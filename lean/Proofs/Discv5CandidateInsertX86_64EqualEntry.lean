import Proofs.Discv5CandidateInsertX86_64EqualRun
import Proofs.Discv5CandidateInsertX86_64Loans

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096

private theorem point_offset {r : Region} {p : Address} (h : r.Contains p) :
    ∃ i < r.size, r.base + BitVec.ofNat 64 i = p := by
  let i := p.toNat - r.base.toNat
  refine ⟨i, by unfold Region.Contains at h; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  unfold Region.Contains at h
  have small : i < 2^64 := by have := p.isLt; omega
  have exact : r.base.toNat + i = p.toNat := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, exact, Nat.mod_eq_of_lt p.isLt]

theorem checkedEqualEntry {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : EqualCall initial s) :
    Discv5.Requirements.ByteEqual.X86_64.Entry a.toAuthority (enteredEqual initial s) := by
  obtain ⟨_, frame, spEq, link⟩ := enter_equal entry ready
  let entered := enteredEqual initial s
  have region : (⟨equalPC initial.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip := by simp [code]
  have valid := entry.codeValid _ region
  have executable := entry.executable _ region
  have resumeCanonical : canonical (equalResume initial.rip) = true := site_canonical entry 15
  have df : entered.flags.df = false := by
    change s.flags.df = false
    have flags := congrArg (fun cpu => cpu.flags.df) ready.cursor.stable
    exact flags.trans entry.directionClear
  refine ⟨frame.outside.equalImage entry, valid, executable, ready.cursor.live, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, df, ?_, ?_, ?_⟩
  · change (Region.mk s.regs.rdi s.regs.rdx.toNat).Valid
    rw [ready.left, ready.length]
    exact local_valid entry
  · change (Region.mk s.regs.rsi s.regs.rdx.toNat).Valid
    rw [ready.right, ready.length]
    have whole := entry.nodeValid
    change (node initial).toNat + 32 ≤ 2^64
    change (node initial).toNat + 104 ≤ 2^64 at whole
    omega
  · intro p inLoan
    have h : (Region.mk s.regs.rdi s.regs.rdx.toNat).Contains p := inLoan
    rw [ready.left, ready.length] at h
    exact entry.readable (localLoan initial) (by simp) p h
  · intro p inLoan
    have h : (Region.mk s.regs.rsi s.regs.rdx.toNat).Contains p := inLoan
    rw [ready.right, ready.length] at h
    apply entry.readable (nodeLoan initial) (by simp) p
    change (node initial).toNat ≤ p.toNat ∧ p.toNat < (node initial).toNat + 32 at h
    change (node initial).toNat ≤ p.toNat ∧ p.toNat < (node initial).toNat + 104
    exact ⟨h.1, by omega⟩
  · change (Region.mk entered.regs.rsp 8).Valid
    rw [spEq]
    exact call_slot_valid entry
  · intro p inLoan
    have h : (Region.mk entered.regs.rsp 8).Contains p := inLoan
    rw [spEq] at h
    obtain ⟨j, hj, eq⟩ := point_offset h
    exact entry.readable (stack initial) (by simp) p (eq ▸ slot_inside entry (by decide : 0 < 8) (by decide : 8 ≤ 16) hj)
  · change entered.regs.rsp.toNat % 16 = 8
    rw [spEq]
    exact call_slot_aligned entry
  · change canonical (entered.mem.readSize .q entered.regs.rsp) = true
    rw [spEq, link]
    exact resumeCanonical
  · change a.exec (entered.mem.readSize .q entered.regs.rsp)
    rw [spEq, link]
    exact (entry.executable _ (by simp [code]) _ (site_inside entry 15)).1
  · intro i eq
    change entered.mem.readSize .q entered.regs.rsp = Discv5.Model.ByteEqual.X86_64.sitePC (equalPC initial.rip) i at eq
    rw [spEq, link] at eq
    exact equal_return_outside initial.rip i eq

end Discv5.CandidateInsert.X86_64
