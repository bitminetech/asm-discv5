import Proofs.Discv5SetEndpointRISCV64IPv4

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 4096

private theorem child_kept {s t : Machine} (h : Discv5.EntrySet.RISCV64.Kept s t) : Kept s t :=
  ⟨fun r unchanged => h.registers r unchanged,h.tags,h.effects,h.cycles,h.choices⟩

theorem child_stack_base {s u : Machine}
    (sp : u.regs.get? .x2 = some (localStack s).base) :
    (Discv5.EntrySet.RISCV64.stack u).base = (stack s).base := by
  simp only [Discv5.EntrySet.RISCV64.stack,Discv5.EntrySet.RISCV64.stackPointer,sp,Option.getD_some,
    stack,localStack]
  rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem child_table_eq {s u : Machine} (state : u.regs.get? .x10 = some (stateAddress s)) :
    Discv5.EntrySet.RISCV64.table u = table s := by
  simp [table,Discv5.EntrySet.RISCV64.table,Discv5.EntrySet.RISCV64.countAddress,
    Discv5.EntrySet.RISCV64.stateAddress,stateAddress,state]

theorem child_state_eq {s u : Machine} (state : u.regs.get? .x10 = some (stateAddress s)) :
    Discv5.EntrySet.RISCV64.stateAddress u = Discv5.EntrySet.RISCV64.stateAddress s := by
  simp [Discv5.EntrySet.RISCV64.stateAddress,stateAddress,state]

theorem child_count_eq {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (state : u.regs.get? .x10 = some (stateAddress s))
    (memory : u.mem = (spillMemory p s 13).mem) :
    Discv5.EntrySet.RISCV64.count p u = Discv5.EntrySet.RISCV64.count p s := by
  have sameAddress : Discv5.EntrySet.RISCV64.countAddress u = Discv5.EntrySet.RISCV64.countAddress s := by
    simp [Discv5.EntrySet.RISCV64.countAddress,child_state_eq state]
  unfold Discv5.EntrySet.RISCV64.count
  rw [sameAddress]
  congr 1
  apply mappedBytes_congr_at
  intro i hi
  apply before_first_call_table entry memory
  have valid := entry.readValid (table s) (by simp [readRegions])
  have span : Span (table s) (Discv5.EntrySet.RISCV64.countAddress s) 8 := by
    have h := region_span valid (offset := 0) (width := 8) (by simp [table,Discv5.EntrySet.RISCV64.table])
    simpa [table,Discv5.EntrySet.RISCV64.table] using h
  exact span i hi

theorem child_ipv4_key {base : Address} {u : Machine}
    (key : u.regs.get? .x11 = some (base - 3068#64)) (size : u.regs.get? .x12 = some 2) :
    Discv5.EntrySet.RISCV64.keyLoan u = literalRegion base expectedIP := by
  simp only [Discv5.EntrySet.RISCV64.keyLoan,key,size,Option.getD_some,
    literalRegion,expectedIP]
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem child_ipv4_value {s u : Machine}
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64))
    (size : u.regs.get? .x14 = some 4) :
    Discv5.EntrySet.RISCV64.valueLoan u = ⟨endpointAddress s + 16#64,4⟩ := by
  simp [Discv5.EntrySet.RISCV64.valueLoan,value,size]

theorem child_stack_inside {s u : Machine} (sp : u.regs.get? .x2 = some (localStack s).base)
    {a : Address} (inside : (Discv5.EntrySet.RISCV64.stack u).Contains a) : (stack s).Contains a := by
  change (Discv5.EntrySet.RISCV64.stack u).base.toNat ≤ a.toNat ∧
    a.toNat < (Discv5.EntrySet.RISCV64.stack u).base.toNat + 112 at inside
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat + 240
  rw [child_stack_base sp] at inside
  omega

theorem entry_pc_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (entrySetPC base).toNat = base.toNat - 544 := by
  unfold entrySetPC
  exact BitVec.toNat_sub_of_le (show (544#64).toNat ≤ base.toNat by
    have low := entry.below
    simp only [BitVec.toNat_ofNat] at *
    omega)

theorem copy_pc_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)).toNat = base.toNat - 5008 := by
  unfold Discv5.EntrySet.RISCV64.copyPC
  rw [BitVec.toNat_sub_of_le (show (4464#64).toNat ≤ (entrySetPC base).toNat by
    rw [entry_pc_nat entry]
    have low := entry.below
    simp only [BitVec.toNat_ofNat]
    omega),entry_pc_nat entry]
  have low := entry.below
  simp only [BitVec.toNat_ofNat]
  omega

theorem child_code_disjoint {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (Discv5.EntrySet.RISCV64.callerCode (entrySetPC base)).Disjoint
      (Discv5.EntrySet.RISCV64.copyCode (entrySetPC base)) := by
  intro a caller copy
  change (entrySetPC base).toNat ≤ a.toNat ∧ a.toNat < (entrySetPC base).toNat + 256 at caller
  change (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)).toNat ≤ a.toNat ∧
    a.toNat < (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)).toNat + Discv5.Copy.Image.riscv64.length at copy
  rw [entry_pc_nat entry] at caller
  rw [copy_pc_nat entry] at copy
  have length : Discv5.Copy.Image.riscv64.length = 20 := by decide +kernel
  rw [length] at copy
  have low := entry.below
  omega

theorem child_text_inside {base a : Address}
    (inside : Discv5.EntrySet.RISCV64.Text (entrySetPC base) a) : Text base a := by
  obtain ⟨r,member,inside⟩ := inside
  simp only [Discv5.EntrySet.RISCV64.text,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact ⟨entryCode base,by simp [codeRegions],by simpa [entryCode,Discv5.EntrySet.RISCV64.callerCode] using inside⟩
  · exact ⟨copyCode base,by simp [codeRegions],by simpa [copyCode,Discv5.EntrySet.RISCV64.copyCode] using inside⟩

theorem child_entry_loaded {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u) :
    Discv5.EntrySet.RISCV64.Loaded p u (entrySetPC base) Discv5.EntrySet.RISCV64.image := by
  intro i hi
  have length : Discv5.EntrySet.RISCV64.image.length = 254 := by decide +kernel
  have valid := entry.textValid (entryCode base) (by simp [codeRegions])
  have inside : (entryCode base).Contains (entrySetPC base + BitVec.ofNat 64 i) := by
    apply offset_in_region valid
    simp only [length] at hi
    change i < 256
    omega
  have unchanged := code_unchanged entry frame ⟨entryCode base,by simp [codeRegions],inside⟩
  rw [unchanged]
  have imageEq : Discv5.EntrySet.RISCV64.image = Discv5.EntrySet.Image.riscv64 := by decide +kernel
  have mapped := entry.entryLoaded i (by simpa [imageEq] using hi)
  simpa [imageEq] using mapped

theorem child_copy_loaded {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u) :
    Discv5.EntrySet.RISCV64.Loaded p u (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base))
      Discv5.Copy.Image.riscv64 := by
  intro i hi
  have valid := entry.textValid (copyCode base) (by simp [codeRegions])
  have inside : (copyCode base).Contains
      (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base) + BitVec.ofNat 64 i) := by
    exact offset_in_region valid (by simpa [copyCode] using hi)
  exact (code_unchanged entry frame ⟨copyCode base,by simp [codeRegions],inside⟩).trans (entry.copyLoaded i hi)

theorem child_ipv4_value_inside {p : Placement} {s : Machine} {base a : Address}
    (entry : Entry p s base) (inside : (Region.mk (endpointAddress s + 16#64) 4).Contains a) :
    (endpointRegion s).Contains a := by
  have valid := endpoint_valid entry
  change (endpointAddress s).toNat + 32 ≤ 2^64 at valid
  change (endpointAddress s + 16#64).toNat ≤ a.toNat ∧
    a.toNat < (endpointAddress s + 16#64).toNat + 4 at inside
  change (endpointAddress s).toNat ≤ a.toNat ∧ a.toNat < (endpointAddress s).toNat + 32
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (endpointAddress s).toNat + 16 < 2^64)] at inside
  omega

theorem child_ipv4_read_inside {p : Placement} {s u : Machine} {base a : Address}
    (entry : Entry p s base) (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3068#64)) (keySize : u.regs.get? .x12 = some 2)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 4)
    (readable : Discv5.EntrySet.RISCV64.Readable u a) : Readable s base a := by
  obtain ⟨r,member,inside⟩ := readable
  simp only [Discv5.EntrySet.RISCV64.readRegions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨stack s,by simp [readRegions],child_stack_inside sp inside⟩
  · exact ⟨table s,by simp [readRegions],by simpa [child_table_eq state] using inside⟩
  · exact ⟨literalRegion base expectedIP,by simp [readRegions,literals,literalBindings],by simpa [child_ipv4_key key keySize] using inside⟩
  · exact ⟨endpointRegion s,by simp [readRegions],child_ipv4_value_inside entry (by simpa [child_ipv4_value value valueSize] using inside)⟩

theorem child_write_inside {s u : Machine} {a : Address}
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (writable : Discv5.EntrySet.RISCV64.Writable u a) : Writable s a := by
  obtain ⟨r,member,inside⟩ := writable
  simp only [Discv5.EntrySet.RISCV64.writeRegions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact ⟨stack s,by simp [writeRegions],child_stack_inside sp inside⟩
  · exact ⟨table s,by simp [writeRegions],by simpa [child_table_eq state] using inside⟩

/-- Transport the platform's grants to a nested table-update call after
proving that each child span is contained in the caller's actual loans. -/
theorem child_boundary {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u)
    (textIncluded : ∀ a, Discv5.EntrySet.RISCV64.Text (entrySetPC base) a → Text base a)
    (readIncluded : ∀ a, Discv5.EntrySet.RISCV64.Readable u a → Readable s base a)
    (writeIncluded : ∀ a, Discv5.EntrySet.RISCV64.Writable u a → Writable s a) :
    Discv5.EntrySet.RISCV64.Boundary p u (entrySetPC base) := by
  have stable {t : Machine} (h : Discv5.EntrySet.RISCV64.Stable p u t) : Stable p s t :=
    ⟨frame.stable.1.trans (child_kept h.1),frame.stable.2.trans h.2⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  · intro t kept
    exact entry.platform.profile t (frame.stable.1.trans (child_kept kept))
  · intro t st a n width text
    exact entry.platform.fetch t (stable st) a n width (fun i hi => textIncluded _ (text i hi))
  · intro t st a readable
    exact entry.platform.readByte t (stable st) a (readIncluded _ readable)
  · intro t st a readable aligned
    exact entry.platform.readWord t (stable st) a (fun i hi => readIncluded _ (readable i hi)) aligned
  · intro t st a writable
    exact entry.platform.writeByte t (stable st) a (writeIncluded _ writable)
  · intro t st a writable aligned
    exact entry.platform.writeWord t (stable st) a (fun i hi => writeIncluded _ (writable i hi)) aligned
  · intro t st a readable
    exact entry.platform.addressUnmasked t (stable st) a (readIncluded _ readable)
  · intro t st
    exact entry.platform.dataProfile t (stable st)
  · intro a text
    exact entry.platform.execGrant a (textIncluded _ text)
  · intro a readable
    exact entry.platform.readGrant a (readIncluded _ readable)
  · intro a writable
    exact entry.platform.writeGrant a (writeIncluded _ writable)
  · intro a writable aligned i hi
    exact entry.platform.contiguous a (fun j hj => writeIncluded _ (writable j hj)) aligned i hi
  · intro a b different writable other
    exact entry.platform.backingSeparate a b different (writeIncluded _ writable)
      (other.elim (fun h => .inl (readIncluded _ h)) (fun h => .inr (writeIncluded _ h)))
  · intro a b writable text
    exact entry.platform.codeSeparate a b (writeIncluded _ writable) (textIncluded _ text)

theorem ipv4_child_boundary {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u)
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3068#64)) (keySize : u.regs.get? .x12 = some 2)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 4) :
    Discv5.EntrySet.RISCV64.Boundary p u (entrySetPC base) :=
  child_boundary entry frame (fun _ => child_text_inside)
    (fun _ => child_ipv4_read_inside entry sp state key keySize value valueSize)
    (fun _ => child_write_inside sp state)

end Discv5.SetEndpoint.RISCV64
