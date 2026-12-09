import Proofs.Discv5CandidateInsertX86_64CloserImage
import Proofs.Discv5CandidateInsertX86_64EqualEntry
import Requirements.Discv5CloserX86_64

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096

def closerAuthority (a : Authority) : Discv5.Requirements.Closer.X86_64.Authority := ⟨a.read, a.exec⟩

theorem closer_return_outside (base : Address) (i : Fin 18) :
    closerResume base ≠ Discv5.Model.Closer.X86_64.sitePC (closerPC base) i := by
  intro eq
  have eq' := congrArg (fun p => p - closerPC base) eq
  have left : closerResume base - closerPC base = 169#64 := by
    change (base + 105#64) - (base - 64#64) = 169#64
    simp only [BitVec.sub_eq_add_neg]
    bv_decide
  have right : Discv5.Model.Closer.X86_64.sitePC (closerPC base) i - closerPC base =
      BitVec.ofNat 64 Discv5.Model.Closer.X86_64.offsets[i.val]! := by
    unfold Discv5.Model.Closer.X86_64.sitePC
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  dsimp only at eq'
  rw [left, right] at eq'
  have apart : ∀ j : Fin 18, (169#64 : Address) ≠ BitVec.ofNat 64 Discv5.Model.Closer.X86_64.offsets[j.val]! := by decide +kernel
  exact apart i eq'

private theorem closer_point_offset {r : Region} {p : Address} (h : r.Contains p) :
    ∃ i < r.size, r.base + BitVec.ofNat 64 i = p := by
  let i := p.toNat - r.base.toNat
  refine ⟨i, by unfold Region.Contains at h; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  unfold Region.Contains at h
  have small : i < 2^64 := by have := p.isLt; omega
  have exact : r.base.toNat + i = p.toNat := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, exact, Nat.mod_eq_of_lt p.isLt]


theorem checkedCloserEntry {a : Authority} {initial s : Cpu} {index : Nat} (entry : Entry a initial)
    (inside : index < count initial) (ready : CloserCall initial s index) :
    Discv5.Requirements.Closer.X86_64.Entry (closerAuthority a) (enteredCloser initial s) := by
  let entered := enteredCloser initial s
  obtain ⟨_, frame, sp, link⟩ := enter_closer entry ready
  have region : (⟨closerPC initial.rip, Discv5.Model.Closer.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip := by simp [code]
  have df : entered.flags.df = false := by
    change s.flags.df = false
    have flags := congrArg (fun cpu => cpu.flags.df) ready.cursor.stable
    exact flags.trans entry.directionClear
  refine ⟨frame.outside.closerImage entry, entry.codeValid _ region, entry.executable _ region,
    ready.cursor.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, df, ?_, ?_, ?_⟩
  · change (Region.mk s.regs.rdi 32).Valid
    rw [ready.left]
    have h := entry.nodeValid
    change (node initial).toNat + 104 ≤ 2^64 at h
    change (node initial).toNat + 32 ≤ 2^64
    omega
  · change (Region.mk s.regs.rsi 32).Valid
    rw [ready.right]
    exact slot_valid entry inside
  · change (Region.mk s.regs.rdx 32).Valid
    rw [ready.target]
    have h := entry.lookupValid
    change (lookup initial).toNat + Discv5.Reference.CandidateFind.lookupSize ≤ 2^64 at h
    change (lookup initial).toNat + 32 ≤ 2^64
    unfold Discv5.Reference.CandidateFind.lookupSize Discv5.Reference.CandidateFind.arrayOffset
      Discv5.Reference.CandidateFind.capacity Discv5.Reference.CandidateFind.slotSize at h
    omega
  · change (Region.mk entered.regs.rsp 8).Valid
    rw [sp]
    exact call_slot_valid entry
  · intro p hp
    change (Region.mk s.regs.rdi 32).Contains p at hp
    rw [ready.left] at hp
    apply entry.readable (nodeLoan initial) (by simp) p
    change (node initial).toNat ≤ p.toNat ∧ p.toNat < (node initial).toNat + 32 at hp
    change (node initial).toNat ≤ p.toNat ∧ p.toNat < (node initial).toNat + 104
    omega
  · intro p hp
    change (Region.mk s.regs.rsi 32).Contains p at hp
    rw [ready.right] at hp
    exact entry.readable (lookupLoan initial) (by simp) p (slot_in_lookup entry inside hp)
  · intro p hp
    change (Region.mk s.regs.rdx 32).Contains p at hp
    rw [ready.target] at hp
    apply entry.readable (lookupLoan initial) (by simp) p
    change (lookup initial).toNat ≤ p.toNat ∧ p.toNat < (lookup initial).toNat + 32 at hp
    change (lookup initial).toNat ≤ p.toNat ∧ p.toNat < (lookup initial).toNat + Discv5.Reference.CandidateFind.lookupSize
    unfold Discv5.Reference.CandidateFind.lookupSize Discv5.Reference.CandidateFind.arrayOffset
      Discv5.Reference.CandidateFind.capacity Discv5.Reference.CandidateFind.slotSize
    omega
  · intro p hp
    change (Region.mk entered.regs.rsp 8).Contains p at hp
    rw [sp] at hp
    obtain ⟨j, hj, eq⟩ := closer_point_offset hp
    exact entry.readable (stack initial) (by simp) p (eq ▸ slot_inside entry (by decide : 0 < 8) (by decide : 8 ≤ 16) hj)
  · change entered.regs.rsp.toNat % 16 = 8
    rw [sp]
    exact call_slot_aligned entry
  · change canonical (entered.mem.readSize .q entered.regs.rsp) = true
    rw [sp, link]
    exact site_canonical entry 31
  · change a.exec (entered.mem.readSize .q entered.regs.rsp)
    rw [sp, link]
    exact (entry.executable _ (by simp [code]) _ (site_inside entry 31)).1
  · intro i eq
    change entered.mem.readSize .q entered.regs.rsp = Discv5.Model.Closer.X86_64.sitePC (closerPC initial.rip) i at eq
    rw [sp, link] at eq
    exact closer_return_outside initial.rip i eq

end Discv5.CandidateInsert.X86_64
