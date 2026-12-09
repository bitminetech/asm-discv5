import Proofs.Discv5CandidateInsertX86_64FindGeometry
import Proofs.Discv5CandidateInsertX86_64EqualEntry

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

theorem find_count {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : FindCall initial s) :
    Discv5.CandidateFind.X86_64.count (enteredFind initial s) ≤ Discv5.Reference.CandidateFind.capacity := by
  have frame := (enter_find entry ready).2.1.outside
  change ((enteredFind initial s).mem.readSize .q (s.regs.rdi + 48#64)).toNat ≤ _
  rw [ready.left]
  change ((enteredFind initial s).mem.readSize .q (countAddress initial)).toNat ≤ _
  rw [frame.countWord entry]
  exact entry.countLimit

theorem find_inputs {initial s : Cpu} (ready : FindCall initial s) :
    Discv5.CandidateFind.X86_64.lookup (enteredFind initial s) = lookup initial ∧
      Discv5.CandidateFind.X86_64.needle (enteredFind initial s) = node initial := by
  exact ⟨ready.left, ready.right⟩

theorem find_stack_readable {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : FindCall initial s) :
    Discv5.CandidateFind.X86_64.Readable a.toAuthority
      (Discv5.CandidateFind.X86_64.stack (enteredFind initial s)) := by
  intro p inside
  exact entry.readable (stack initial) (by simp) p (find_stack_inside entry ready inside)

theorem find_stack_writable {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : FindCall initial s) :
    ∀ p, (Discv5.CandidateFind.X86_64.stack (enteredFind initial s)).Contains p → a.write p := by
  intro p inside
  exact entry.writable p (Or.inl (find_stack_inside entry ready inside))

end Discv5.CandidateInsert.X86_64

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000


private theorem find_point_offset {r : Region} {p : Address} (h : r.Contains p) :
    ∃ i < r.size, r.base + BitVec.ofNat 64 i = p := by
  let i := p.toNat - r.base.toNat
  refine ⟨i, by unfold Region.Contains at h; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  unfold Region.Contains at h
  have small : i < 2^64 := by have := p.isLt; omega
  have exact : r.base.toNat + i = p.toNat := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, exact, Nat.mod_eq_of_lt p.isLt]

theorem checkedFindEntry {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : FindCall initial s) :
    Discv5.CandidateFind.X86_64.Entry a (enteredFind initial s) := by
  let entered := enteredFind initial s
  obtain ⟨_, frame, sp, link⟩ := enter_find entry ready
  have inputs := find_inputs ready
  have code1 : (⟨findPC initial.rip, Discv5.CandidateFind.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip := by simp [code]
  have code2 : (⟨equalPC initial.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip := by simp [code]
  have target : Discv5.CandidateFind.X86_64.target entered.rip = equalPC initial.rip := find_target _
  have df : entered.flags.df = false := by
    change s.flags.df = false
    have flags := congrArg (fun cpu => cpu.flags.df) ready.cursor.stable
    exact flags.trans entry.directionClear
  refine ⟨ready.cursor.live, frame.outside.findImage entry, ?_, ?_, ?_, ?_, ?_, ?_, ?_, df,
    ?_, ?_, ?_, find_count entry ready, ?_, ?_, ?_, ?_, find_stack_readable entry ready,
    find_stack_writable entry ready, ?_, ?_, ?_, ?_, ?_⟩
  · change Discv5.Model.ByteEqual.X86_64.ImageLoaded (Discv5.CandidateFind.X86_64.target entered.rip) entered.mem
    rw [target]
    exact frame.outside.equalImage entry
  · exact entry.codeValid _ code1
  · change (⟨Discv5.CandidateFind.X86_64.target entered.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region).Valid
    rw [target]
    exact entry.codeValid _ code2
  · change 11072 ≤ (initial.rip - 160#64).toNat
    rw [BitVec.toNat_sub_of_le (by change 160 ≤ initial.rip.toNat; have := entry.codeBelow; omega)]
    have := entry.codeBelow
    simp only [BitVec.toNat_ofNat]
    omega
  · change (⟨Discv5.CandidateFind.X86_64.target entered.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region).Disjoint ⟨findPC initial.rip, Discv5.CandidateFind.Image.x86_64Bytes.length⟩
    rw [target]
    exact find_equal_separate entry
  · rw [sp, slot_nat entry (by decide : 8 ≤ 8)]
    have := entry.stackLower
    omega
  · rw [sp]
    exact call_slot_aligned entry
  · change (Region.mk entered.regs.rsp 8).Valid
    rw [sp]
    exact call_slot_valid entry
  · change (Region.mk s.regs.rsi 32).Valid
    rw [ready.right]
    have := entry.nodeValid
    change (node initial).toNat + 104 ≤ 2^64 at this
    change (node initial).toNat + 32 ≤ 2^64
    omega
  · change (Region.mk s.regs.rdi Discv5.Reference.CandidateFind.lookupSize).Valid
    rw [ready.left]
    exact entry.lookupValid
  · exact entry.executable _ code1
  · change Executable a.toAuthority (⟨Discv5.CandidateFind.X86_64.target entered.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region)
    rw [target]
    exact entry.executable _ code2
  · intro p inside
    change (Region.mk s.regs.rsi 32).Contains p at inside
    rw [ready.right] at inside
    apply entry.readable (nodeLoan initial) (by simp) p
    change (node initial).toNat ≤ p.toNat ∧ p.toNat < (node initial).toNat + 32 at inside
    change (node initial).toNat ≤ p.toNat ∧ p.toNat < (node initial).toNat + 104
    omega
  · intro p inside
    change (Region.mk s.regs.rdi Discv5.Reference.CandidateFind.lookupSize).Contains p at inside
    rw [ready.left] at inside
    exact entry.readable (lookupLoan initial) (by simp) p inside
  · intro p inside
    have h : (Region.mk entered.regs.rsp 8).Contains p := inside
    rw [sp] at h
    obtain ⟨j, hj, eq⟩ := find_point_offset h
    exact entry.readable (stack initial) (by simp) p (eq ▸ slot_inside entry (by decide : 0 < 8) (by decide : 8 ≤ 16) hj)
  · intro p inside
    have inStack := find_stack_inside entry ready inside
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => (entry.writableSeparate _ (List.mem_append_left _ code1)).1 p h inStack
    · intro h
      change (⟨Discv5.CandidateFind.X86_64.target entered.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region).Contains p at h
      rw [target] at h
      exact (entry.writableSeparate _ (List.mem_append_left _ code2)).1 p h inStack
    · intro h
      change (Region.mk s.regs.rsi 32).Contains p at h
      rw [ready.right] at h
      have nodeIn : (nodeLoan initial).Contains p := by
        change (node initial).toNat ≤ p.toNat ∧ p.toNat < (node initial).toNat + 32 at h
        change (node initial).toNat ≤ p.toNat ∧ p.toNat < (node initial).toNat + 104
        omega
      exact (entry.writableSeparate (nodeLoan initial) (by simp)).1 p nodeIn inStack
    · intro h
      change (Region.mk s.regs.rdi Discv5.Reference.CandidateFind.lookupSize).Contains p at h
      rw [ready.left] at h
      exact entry.stackLookup p h inStack
    · intro h
      change (Region.mk entered.regs.rsp 8).Contains p at h
      change (entered.regs.rsp - 64#64).toNat ≤ p.toNat ∧ p.toNat < (entered.regs.rsp - 64#64).toNat + 64 at inside
      change entered.regs.rsp.toNat ≤ p.toNat ∧ p.toNat < entered.regs.rsp.toNat + 8 at h
      have enough : 64 ≤ entered.regs.rsp.toNat := by
        rw [sp, slot_nat entry (by decide : 8 ≤ 8)]
        have := entry.stackLower
        omega
      rw [BitVec.toNat_sub_of_le (by change 64 ≤ entered.regs.rsp.toNat; exact enough)] at inside
      simp only [BitVec.toNat_ofNat] at inside
      omega
  · change canonical (entered.mem.readSize .q entered.regs.rsp) = true
    rw [sp, link]
    exact site_canonical entry 20
  · change a.exec (entered.mem.readSize .q entered.regs.rsp)
    rw [sp, link]
    exact (entry.executable _ (by simp [code]) _ (site_inside entry 20)).1
  · change ¬(⟨findPC initial.rip, Discv5.CandidateFind.Image.x86_64Bytes.length⟩ : Region).Contains (entered.mem.readSize .q entered.regs.rsp) ∧
      ¬(⟨Discv5.CandidateFind.X86_64.target entered.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region).Contains (entered.mem.readSize .q entered.regs.rsp)
    rw [sp, link, target]
    have resumeIn := site_inside entry 20
    change initial.rip.toNat ≤ (findResume initial.rip).toNat ∧ _ at resumeIn
    have findNat : (findPC initial.rip).toNat = initial.rip.toNat - 160 := by
      exact BitVec.toNat_sub_of_le (by change 160 ≤ initial.rip.toNat; have := entry.codeBelow; omega)
    have equalNat : (equalPC initial.rip).toNat = initial.rip.toNat - 11232 := by
      exact BitVec.toNat_sub_of_le (by change 11232 ≤ initial.rip.toNat; have := entry.codeBelow; omega)
    have smallFind : Discv5.CandidateFind.Image.x86_64Bytes.length < 160 := by decide
    have smallEqual : Discv5.Model.ByteEqual.Image.x86_64Bytes.length < 11232 := by decide
    constructor <;> intro h
    · change (findPC initial.rip).toNat ≤ (findResume initial.rip).toNat ∧ (findResume initial.rip).toNat < (findPC initial.rip).toNat + Discv5.CandidateFind.Image.x86_64Bytes.length at h
      rw [findNat] at h
      have := entry.codeBelow
      omega
    · change (equalPC initial.rip).toNat ≤ (findResume initial.rip).toNat ∧ (findResume initial.rip).toNat < (equalPC initial.rip).toNat + Discv5.Model.ByteEqual.Image.x86_64Bytes.length at h
      rw [equalNat] at h
      have := entry.codeBelow
      omega

end Discv5.CandidateInsert.X86_64
