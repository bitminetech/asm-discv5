import Proofs.Discv5CandidateInsertX86_64ShiftSetup

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spillRegister read_word_unchanged)
set_option maxRecDepth 4096

structure MutableFrame (s : Cpu) (m : Mem) : Prop where
  outside : ∀ p, ¬(stack s).Contains p → ¬(tableLoan s).Contains p → m.read p = s.mem.read p
  saved : ∀ i < 6, m.readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i)

theorem MutableFrame.ofStack {s : Cpu} {m : Mem} (frame : StackFrame s m) : MutableFrame s m :=
  ⟨fun p outside _ => frame.outside p outside, frame.saved⟩

theorem tableBaseNat {a : Authority} {s : Cpu} (entry : Entry a s) :
    (countAddress s).toNat = (lookup s).toNat + 48 := by
  have valid := entry.lookupValid
  change (lookup s).toNat + Discv5.Reference.CandidateFind.lookupSize ≤ 2^64 at valid
  have enough : (lookup s).toNat + 48 < 2^64 := by
    unfold Discv5.Reference.CandidateFind.lookupSize Discv5.Reference.CandidateFind.arrayOffset
      Discv5.Reference.CandidateFind.capacity Discv5.Reference.CandidateFind.slotSize at valid
    omega
  simp [countAddress, BitVec.toNat_add, Nat.mod_eq_of_lt enough]

theorem table_in_lookup {a : Authority} {s : Cpu} (entry : Entry a s) {p : Address}
    (inside : (tableLoan s).Contains p) : (lookupLoan s).Contains p := by
  change (countAddress s).toNat ≤ p.toNat ∧
    p.toNat < (countAddress s).toNat + (Discv5.Reference.CandidateFind.lookupSize - 48) at inside
  change (lookup s).toNat ≤ p.toNat ∧ p.toNat < (lookup s).toNat + Discv5.Reference.CandidateFind.lookupSize
  rw [tableBaseNat entry] at inside
  omega

theorem table_stack_separate {a : Authority} {s : Cpu} (entry : Entry a s) :
    (tableLoan s).Disjoint (stack s) := by
  intro p table stack
  exact entry.stackLookup p (table_in_lookup entry table) stack

theorem MutableFrame.afterTable {a : Authority} {s : Cpu} {before after : Mem}
    (entry : Entry a s) (frame : MutableFrame s before)
    (changed : ∀ p, ¬(tableLoan s).Contains p → after.read p = before.read p) : MutableFrame s after := by
  refine ⟨?_, ?_⟩
  · intro p outsideStack outsideTable
    rw [changed p outsideTable, frame.outside p outsideStack outsideTable]
  · intro i hi
    rw [← frame.saved i hi]
    apply read_word_unchanged
    intro j hj
    apply changed
    intro insideTable
    exact table_stack_separate entry _ insideTable (slot_inside entry (by omega : 0 < i + 1)
      (by omega : i + 1 ≤ 16) hj)

theorem MutableFrame.caller {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : MutableFrame s m) :
    ImageLoaded s.rip m := by
  change memoryImage s.rip m = image
  refine Eq.trans ?_ entry.callerImage
  unfold memoryImage
  apply List.map_congr_left
  intro i listed
  have valid : (callerCode s.rip).Valid := entry.codeValid _ (by simp [code])
  have apart := entry.writableSeparate (callerCode s.rip) (by simp [code])
  have inside := offset_in valid (List.mem_range.mp listed)
  change (callerCode s.rip).Contains (s.rip + BitVec.ofNat 64 i) at inside
  rw [frame.outside _ (fun hit => apart.1 _ inside hit) (fun hit => apart.2 _ inside hit)]

theorem MutableFrame.call {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s)
    (frame : MutableFrame s m) (link : Address) :
    MutableFrame s (m.writeSize .q (spillAddress s 8) link) := by
  refine ⟨?_, ?_⟩
  · intro p outsideStack outsideTable
    unfold Mem.writeSize
    rw [Discv5.Bucket.X86_64.writeN_outside, frame.outside p outsideStack outsideTable]
    intro j hj eq
    exact outsideStack (eq ▸ slot_inside entry (by decide : 0 < 8) (by decide : 8 ≤ 16) hj)
  · intro i hi
    rw [← frame.saved i hi]
    apply read_word_unchanged
    intro j hj
    unfold Mem.writeSize
    apply Discv5.Bucket.X86_64.writeN_outside
    intro k hk
    exact slots_separate entry (show 0 < i + 1 by omega) (by decide : 0 < 8)
      (show i + 1 ≤ 8 by omega) (by decide : 8 ≤ 8) (by omega) j hj k hk

theorem MutableFrame.copyImage {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : MutableFrame s m) :
    Discv5.Copy.X86_64.ImageLoaded (copyPC s.rip) m := by
  change Discv5.Copy.X86_64.memoryImage (copyPC s.rip) m = _
  refine Eq.trans ?_ entry.copyImage
  unfold Discv5.Copy.X86_64.memoryImage
  apply List.map_congr_left
  intro i listed
  have region : (⟨copyPC s.rip, Discv5.Copy.Image.x86_64.length⟩ : Region) ∈ code s.rip := by simp [code]
  have valid := entry.codeValid _ region
  have apart := entry.writableSeparate _ (List.mem_append_left _ region)
  have inside := offset_in valid (List.mem_range.mp listed)
  change (⟨copyPC s.rip, Discv5.Copy.Image.x86_64.length⟩ : Region).Contains (copyPC s.rip + BitVec.ofNat 64 i) at inside
  rw [frame.outside _ (fun hit => apart.1 _ inside hit) (fun hit => apart.2 _ inside hit)]

end Discv5.CandidateInsert.X86_64
