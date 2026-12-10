import Proofs.Discv5SetEndpointX86_64Linked

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)
set_option maxRecDepth 6000

/-- Before the first table call, only the private stack has changed. -/
def StackFrame (s : Cpu) (m : Mem) : Prop :=
  ∀ a, ¬(stack s).Contains a → m.read a = s.mem.read a

theorem StackFrame.caller {g : Grants} {s : Cpu} {m : Mem} (frame : StackFrame s m)
    (entry : Entry g s) : ImageLoaded s.rip m := by
  have equal : memoryImage s.rip m = memoryImage s.rip s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro j hj
    have inside := offset_in (entry.textValid (callerCode s) (by simp [codeRegions])) (List.mem_range.mp hj)
    exact congrArg UInt8.ofBitVec (frame _ (fun h => entry.stackApart (callerCode s) (by simp [codeRegions]) _ h inside))
  exact equal.trans entry.callerImage

theorem StackFrame.entryImage {g : Grants} {s : Cpu} {m : Mem} (frame : StackFrame s m)
    (entry : Entry g s) : Discv5.EntrySet.X86_64.ImageLoaded (entrySetTarget s.rip) m := by
  have equal : Discv5.EntrySet.X86_64.memoryImage (entrySetTarget s.rip) m =
      Discv5.EntrySet.X86_64.memoryImage (entrySetTarget s.rip) s.mem := by
    unfold Discv5.EntrySet.X86_64.memoryImage
    apply List.map_congr_left
    intro j hj
    have inside := offset_in (entry.textValid (entryCode s) (by simp [codeRegions])) (List.mem_range.mp hj)
    exact congrArg UInt8.ofBitVec (frame _ (fun h => entry.stackApart (entryCode s) (by simp [codeRegions]) _ h inside))
  exact equal.trans entry.entryImage

theorem StackFrame.copyImage {g : Grants} {s : Cpu} {m : Mem} (frame : StackFrame s m)
    (entry : Entry g s) :
    Discv5.Copy.X86_64.ImageLoaded (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)) m := by
  have equal : Discv5.Copy.X86_64.memoryImage (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)) m =
      Discv5.Copy.X86_64.memoryImage (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)) s.mem := by
    unfold Discv5.Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro j hj
    have inside := offset_in (entry.textValid (copyCode s) (by simp [codeRegions])) (List.mem_range.mp hj)
    exact congrArg UInt8.ofBitVec (frame _ (fun h => entry.stackApart (copyCode s) (by simp [codeRegions]) _ h inside))
  exact equal.trans entry.copyImage

theorem StackFrame.storeImage {g : Grants} {s : Cpu} {m : Mem} (frame : StackFrame s m)
    (entry : Entry g s) : Discv5.StoreBE.X86_64.ImageLoaded (storeBETarget s.rip) m := by
  have equal : Discv5.StoreBE.X86_64.memoryImage (storeBETarget s.rip) m =
      Discv5.StoreBE.X86_64.memoryImage (storeBETarget s.rip) s.mem := by
    unfold Discv5.StoreBE.X86_64.memoryImage
    apply List.map_congr_left
    intro j hj
    have inside := offset_in (entry.textValid (storeCode s) (by simp [codeRegions])) (List.mem_range.mp hj)
    exact congrArg UInt8.ofBitVec (frame _ (fun h => entry.stackApart (storeCode s) (by simp [codeRegions]) _ h inside))
  exact equal.trans entry.storeImage

theorem StackFrame.store {s : Cpu} {m : Mem} (frame : StackFrame s m)
    (p value : Address) (n : Nat) (within : ∀ i < n, (stack s).Contains (p+BitVec.ofNat 64 i)) :
    StackFrame s (m.writeN p value n) := by
  intro a outside
  rw [writeN_outside,frame _ outside]
  intro i hi same
  exact outside (same.symm ▸ within i hi)

theorem call_slot_in_stack {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (sp : s.regs.rsp = initial.regs.rsp - 72#64) :
    ∀ i < 8, (stack initial).Contains (s.regs.rsp - 8#64 + BitVec.ofNat 64 i) := by
  intro i fit
  have eq : s.regs.rsp - 8#64 + BitVec.ofNat 64 i =
      (stack initial).base + BitVec.ofNat 64 (80+i) := by
    rw [sp]
    change initial.regs.rsp - 72#64 - 8#64 + BitVec.ofNat 64 i =
      initial.regs.rsp - 160#64 + BitVec.ofNat 64 (80+i)
    rw [BitVec.ofNat_add]
    have constants : -72#64 + -8#64 = -160#64 + 80#64 := by decide +kernel
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [← BitVec.add_assoc (-72#64) (-8#64), ← BitVec.add_assoc (-160#64) 80#64, constants]
  rw [eq]
  exact offset_in (entry.readValid (stack initial) (by simp [readRegions])) (by change 80+i < 160; omega)

theorem StackFrame.linked {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (frame : StackFrame initial s.mem) (sp : s.regs.rsp = initial.regs.rsp - 72#64)
    (i : Site) (target : Address) : StackFrame initial (linked s initial.rip i target).mem := by
  exact frame.store _ _ 8 (call_slot_in_stack entry sp)

theorem StackFrame.table {g : Grants} {s : Cpu} {m : Mem} (frame : StackFrame s m)
    (entry : Entry g s) : ∀ a, (table s).Contains a → m.read a = s.mem.read a := by
  intro a inside
  exact frame a (fun overlap => entry.stackApart (Discv5.SetEndpoint.X86_64.table s) (by simp) a overlap inside)

theorem StackFrame.endpoint {g : Grants} {s : Cpu} {m : Mem} (frame : StackFrame s m)
    (entry : Entry g s) : ∀ a, (endpointRegion s).Contains a → m.read a = s.mem.read a := by
  intro a inside
  exact frame a (fun overlap => entry.stackApart (endpointRegion s) (by simp) a overlap inside)

theorem StackFrame.literal {g : Grants} {s : Cpu} {m : Mem} (frame : StackFrame s m)
    (entry : Entry g s) : ∀ datum ∈ literalBindings, ∀ i < datum.2.length,
      m.read ((literalRegion s.rip datum).base + BitVec.ofNat 64 i) = datum.2[i]!.toBitVec := by
  intro datum member i fit
  have region : literalRegion s.rip datum ∈ literals s := List.mem_map.mpr ⟨datum,member,rfl⟩
  have inside : (literalRegion s.rip datum).Contains ((literalRegion s.rip datum).base + BitVec.ofNat 64 i) :=
    offset_in (entry.readValid _ (by simp [readRegions,region])) fit
  rw [frame _ (fun overlap => entry.stackApart _ (by simp [region]) _ overlap inside)]
  exact entry.constants datum member i fit

theorem StackFrame.countWord {g : Grants} {s : Cpu} {m : Mem} (frame : StackFrame s m)
    (entry : Entry g s) :
    m.readSize .q (Discv5.EntrySet.X86_64.countAddress s) =
      s.mem.readSize .q (Discv5.EntrySet.X86_64.countAddress s) := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i fit
  apply frame.table entry
  have inside := offset_in (entry.readValid (Discv5.SetEndpoint.X86_64.table s) (by simp [readRegions]))
    (i:=i) (by change i < 8 + 16*96; omega)
  exact inside

theorem StackFrame.slotByte {g : Grants} {s : Cpu} {m : Mem} (frame : StackFrame s m)
    (entry : Entry g s) {slot off : Nat} (slotFit : slot < Discv5.EntrySet.capacity)
    (offFit : off < Discv5.EntrySet.slotSize) :
    Discv5.EntrySet.X86_64.slotByte s m slot off = Discv5.EntrySet.X86_64.slotByte s s.mem slot off := by
  unfold Discv5.EntrySet.X86_64.slotByte
  apply congrArg UInt8.ofBitVec
  apply frame.table entry
  have eq : Discv5.EntrySet.X86_64.slotAddress s slot + BitVec.ofNat 64 off =
      (Discv5.SetEndpoint.X86_64.table s).base + BitVec.ofNat 64 (8+slot*96+off) := by
    change Discv5.EntrySet.X86_64.stateAddress s + BitVec.ofNat 64 504 +
      BitVec.ofNat 64 (slot*96) + BitVec.ofNat 64 off =
      Discv5.EntrySet.X86_64.stateAddress s + BitVec.ofNat 64 496 + BitVec.ofNat 64 (8+slot*96+off)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : 504 + slot*96+off = 496+(8+slot*96+off) := by omega
    rw [h]
  rw [eq]
  exact offset_in (entry.readValid _ (by simp [readRegions])) (by
    change 8+slot*96+off < 8+16*96
    change slot < 16 at slotFit
    change off < 96 at offFit
    omega)

end Discv5.SetEndpoint.X86_64
