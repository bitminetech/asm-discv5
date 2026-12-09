import Proofs.Discv5CandidateInsertX86_64CopyCall

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress offset_in)
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def copyGrants (a : Authority) : Discv5.Copy.X86_64.Grants := ⟨a.exec, a.read, a.write⟩

theorem copy_resume_outside {a : Authority} {initial : Cpu} (entry : Entry a initial) (next : Site) :
    ¬(⟨copyPC initial.rip, Discv5.Copy.Image.x86_64.length⟩ : Region).Contains (copyResume initial next) := by
  have off : offsets[next.val]! < image.length := by
    have all : ∀ i : Site, offsets[i.val]! < image.length := by decide +kernel
    exact all next
  have valid : (callerCode initial.rip).Valid := entry.codeValid _ (by simp [code])
  change initial.rip.toNat + image.length ≤ 2^64 at valid
  have pc : (copyResume initial next).toNat = initial.rip.toNat + offsets[next.val]! := by
    unfold copyResume sitePC
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have code : (copyPC initial.rip).toNat = initial.rip.toNat - 11264 := by
    unfold copyPC
    rw [BitVec.toNat_sub_of_le (by simpa using entry.codeBelow)]
    rfl
  intro hit
  change (copyPC initial.rip).toNat ≤ (copyResume initial next).toNat ∧
    (copyResume initial next).toNat < (copyPC initial.rip).toNat + Discv5.Copy.Image.x86_64.length at hit
  rw [code, pc] at hit
  have low := entry.codeBelow
  have h := hit.2
  change initial.rip.toNat + offsets[next.val]! < initial.rip.toNat - 11264 + 9 at h
  omega

private theorem copy_point_offset {r : Region} {p : Address} (h : r.Contains p) :
    ∃ i < r.size, r.base + BitVec.ofNat 64 i = p := by
  let i := p.toNat - r.base.toNat
  refine ⟨i, by unfold Region.Contains at h; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  unfold Region.Contains at h
  have small : i < 2^64 := by have := p.isLt; omega
  have exact : r.base.toNat + i = p.toNat := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, exact, Nat.mod_eq_of_lt p.isLt]


theorem checkedCopyEntry {a : Authority} {initial s : Cpu} {site next : Site} {src dst : Address} {width : Nat}
    (entry : Entry a initial) (args : CopyArgs a initial s site next src dst width) (disp : Address)
    (op : instructionAt site = ⟨.call (.rel disp), 5⟩)
    (target : sitePC initial.rip site + 5#64 + disp = copyPC initial.rip)
    (resume : sitePC initial.rip site + 5#64 = copyResume initial next) :
    Discv5.Copy.X86_64.Entry (copyGrants a) (enteredCopy initial s next) := by
  let entered := enteredCopy initial s next
  obtain ⟨_, frame, sp, link⟩ := enter_copy entry args disp op target resume
  have region : (⟨copyPC initial.rip, Discv5.Copy.Image.x86_64.length⟩ : Region) ∈ code initial.rip := by simp [code]
  have df : entered.flags.df = false := by
    change s.flags.df = false
    have flags := congrArg (fun cpu => cpu.flags.df) args.cursor.stable
    exact flags.trans entry.directionClear
  have size : entered.regs.rdx.toNat = width := by
    change s.regs.rdx.toNat = width
    rw [args.length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt args.lengthBound]
  have source : entered.regs.rsi = src := args.source
  have destination : entered.regs.rdi = dst := args.destination
  refine ⟨frame.copyImage entry, args.cursor.live, df, entry.codeValid _ region, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (⟨entered.regs.rsi, entered.regs.rdx.toNat⟩ : Region).Valid
    rw [source, size]; exact args.sourceValid
  · change (⟨entered.regs.rdi, entered.regs.rdx.toNat⟩ : Region).Valid
    rw [destination, size]; exact args.destinationValid
  · change (⟨entered.regs.rsp, 8⟩ : Region).Valid
    rw [sp]; exact call_slot_valid entry
  · change (⟨entered.regs.rsi, entered.regs.rdx.toNat⟩ : Region).Disjoint ⟨entered.regs.rdi, entered.regs.rdx.toNat⟩
    rw [source, destination, size]; exact args.disjoint
  · intro p hp hd
    apply (entry.writableSeparate _ (List.mem_append_left _ region)).2 p hp
    apply args.destinationTable
    change (⟨entered.regs.rdi, entered.regs.rdx.toNat⟩ : Region).Contains p at hd
    rwa [destination, size] at hd
  · intro p hp hd
    apply table_stack_separate entry p ?_ ?_
    · apply args.destinationTable
      change (⟨entered.regs.rdi, entered.regs.rdx.toNat⟩ : Region).Contains p at hd
      rwa [destination, size] at hd
    · change (⟨entered.regs.rsp, 8⟩ : Region).Contains p at hp
      rw [sp] at hp
      obtain ⟨j, hj, eq⟩ := copy_point_offset hp
      exact eq ▸ slot_inside entry (by decide : 0 < 8) (by decide : 8 ≤ 16) hj
  · change entered.regs.rsp.toNat % 16 = 8
    rw [sp]; exact call_slot_aligned entry
  · change canonical (entered.mem.readSize .q entered.regs.rsp) = true
    rw [sp, link]; exact site_canonical entry next
  · change ¬(⟨copyPC initial.rip, Discv5.Copy.Image.x86_64.length⟩ : Region).Contains (entered.mem.readSize .q entered.regs.rsp)
    rw [sp, link]; exact copy_resume_outside entry next
  · change a.exec (entered.mem.readSize .q entered.regs.rsp)
    rw [sp, link]; exact (entry.executable _ (by simp [code]) _ (site_inside entry next)).1
  · intro p hp
    exact (entry.executable _ region p hp).1
  · intro p hp
    apply args.sourceGrant
    change (⟨entered.regs.rsi, entered.regs.rdx.toNat⟩ : Region).Contains p at hp
    rwa [source, size] at hp
  · intro p hp
    change (⟨entered.regs.rsp, 8⟩ : Region).Contains p at hp
    rw [sp] at hp
    obtain ⟨j, hj, eq⟩ := copy_point_offset hp
    exact (entry.readable (stack initial) (by simp) p (eq ▸ slot_inside entry (by decide : 0 < 8) (by decide : 8 ≤ 16) hj)).1
  · intro p hp
    apply entry.writable p
    right
    apply args.destinationTable
    change (⟨entered.regs.rdi, entered.regs.rdx.toNat⟩ : Region).Contains p at hp
    rwa [destination, size] at hp

end Discv5.CandidateInsert.X86_64
