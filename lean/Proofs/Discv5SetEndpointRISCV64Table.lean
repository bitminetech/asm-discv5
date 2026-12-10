import Proofs.Discv5SetEndpointRISCV64ChildBoundary
import Proofs.Discv5SetEndpointTable
import Equal.Discv5EntrySetRISCV64

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.EntrySet (entriesOffset countOffset capacity slotSize keyOffset valueOffset keyCapacity valueCapacity)
open Discv5.EntrySet.RISCV64 (slotAddress tableAddress countAddress)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem parent_slot_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (fit : i < 16) :
    (slotAddress s i).toNat = (stateAddress s).toNat + 504 + 96 * i := by
  have bound := entry.stateValid
  simp only [entriesOffset,capacity,slotSize] at bound
  have off : 96 * i < 2^64 := by omega
  have first : (stateAddress s).toNat + 504 < 2^64 := by omega
  have total : (stateAddress s).toNat + 504 + 96 * i < 2^64 := by omega
  simp only [slotAddress,tableAddress,entriesOffset,slotSize,BitVec.toNat_add,BitVec.toNat_ofNat]
  simp only [show 504 % 2^64 = 504 by decide]
  change (((stateAddress s).toNat + 504) % 2^64 + 96 * i % 2^64) % 2^64 = _
  rw [Nat.mod_eq_of_lt first,Nat.mod_eq_of_lt off,Nat.mod_eq_of_lt total]

theorem parent_slot_byte_in_table {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {i off : Nat} (fit : i < 16) (hoff : off < 96) :
    (table s).Contains (slotAddress s i + BitVec.ofNat 64 off) := by
  have bound := entry.stateValid
  simp only [entriesOffset,capacity,slotSize] at bound
  have slotNat := parent_slot_nat entry fit
  have first : (stateAddress s).toNat + 496 < 2^64 := by omega
  have countNat : (countAddress s).toNat = (stateAddress s).toNat + 496 := by
    simp only [countAddress,countOffset,BitVec.toNat_add,BitVec.toNat_ofNat]
    simp only [show 496 % 2^64 = 496 by decide]
    exact Nat.mod_eq_of_lt first
  have offSmall : off < 2^64 := by omega
  have total : (slotAddress s i).toNat + off < 2^64 := by omega
  change (countAddress s).toNat ≤ (slotAddress s i + BitVec.ofNat 64 off).toNat ∧
    (slotAddress s i + BitVec.ofNat 64 off).toNat < (countAddress s).toNat + (8+capacity*slotSize)
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt offSmall,Nat.mod_eq_of_lt total,countNat,slotNat]
  simp only [capacity,slotSize]
  omega

theorem parent_slot_byte_preserved {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (memory : u.mem = (spillMemory p s 13).mem)
    {i off : Nat} (fit : i < 16) (hoff : off < 96) :
    (view p u).byteAt (slotAddress s i + BitVec.ofNat 64 off) =
      (view p s).byteAt (slotAddress s i + BitVec.ofNat 64 off) :=
  before_first_call_table entry memory (parent_slot_byte_in_table entry fit hoff)

theorem child_slot_bytes {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (memory : u.mem = (spillMemory p s 13).mem)
    {i off n : Nat} (fit : i < 16) (bound : off + n ≤ 96) :
    Discv5.EntrySet.RISCV64.bytes p u (slotAddress s i + BitVec.ofNat 64 off) n =
      Discv5.EntrySet.RISCV64.bytes p s (slotAddress s i + BitVec.ofNat 64 off) n := by
  unfold Discv5.EntrySet.RISCV64.bytes
  apply List.map_congr_left
  intro k hk
  have hk' : k < n := List.mem_range.mp hk
  apply congrArg UInt8.ofBitVec
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact parent_slot_byte_preserved entry memory fit (by omega)

theorem child_read_slot {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (memory : u.mem = (spillMemory p s 13).mem)
    {i : Nat} (fit : i < Discv5.EntrySet.RISCV64.count p s) :
    Discv5.EntrySet.RISCV64.readSlot p s u i = Discv5.EntrySet.RISCV64.readSlot p s s i := by
  have fit16 : i < 16 := by have h := entry.countBound; simp only [capacity] at h; omega
  have valid : (Discv5.EntrySet.RISCV64.readSlot p s s i).Valid := by
    apply entry.slotsValid
    simp only [Discv5.EntrySet.RISCV64.oldEntries,Discv5.EntrySet.RISCV64.entries, List.mem_map, List.mem_range]
    exact ⟨i,fit,rfl⟩
  have keyBound : (Discv5.EntrySet.RISCV64.slotByte p s s i 0).toNat ≤ 16 := by
    simpa [Discv5.EntrySet.Entry.Valid,Discv5.EntrySet.RISCV64.readSlot,
      Discv5.EntrySet.RISCV64.bytes,keyCapacity] using valid.2.1
  have valueBound : (Discv5.EntrySet.RISCV64.slotByte p s s i 1).toNat ≤ 64 := by
    simpa [Discv5.EntrySet.Entry.Valid,Discv5.EntrySet.RISCV64.readSlot,
      Discv5.EntrySet.RISCV64.bytes,valueCapacity] using valid.2.2
  have keySame : Discv5.EntrySet.RISCV64.slotByte p s u i 0 = Discv5.EntrySet.RISCV64.slotByte p s s i 0 := by
    unfold Discv5.EntrySet.RISCV64.slotByte
    exact congrArg UInt8.ofBitVec (parent_slot_byte_preserved entry memory fit16 (by decide))
  have valueSame : Discv5.EntrySet.RISCV64.slotByte p s u i 1 = Discv5.EntrySet.RISCV64.slotByte p s s i 1 := by
    unfold Discv5.EntrySet.RISCV64.slotByte
    exact congrArg UInt8.ofBitVec (parent_slot_byte_preserved entry memory fit16 (by decide))
  unfold Discv5.EntrySet.RISCV64.readSlot
  rw [keySame,valueSame]
  congr 1
  · exact child_slot_bytes entry memory fit16 (by simp [keyOffset]; omega)
  · exact child_slot_bytes entry memory fit16 (by simp [valueOffset]; omega)

theorem child_old_entries {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (state : u.regs.get? .x10 = some (stateAddress s))
    (memory : u.mem = (spillMemory p s 13).mem) :
    Discv5.EntrySet.RISCV64.oldEntries p u = Discv5.EntrySet.RISCV64.oldEntries p s := by
  unfold Discv5.EntrySet.RISCV64.oldEntries Discv5.EntrySet.RISCV64.entries
  rw [child_count_eq entry state memory]
  apply List.map_congr_left
  intro i hi
  have slotSame : slotAddress u i = slotAddress s i := by
    simp [slotAddress,tableAddress,child_state_eq state]
  have byteSame : ∀ off, Discv5.EntrySet.RISCV64.slotByte p u u i off =
      Discv5.EntrySet.RISCV64.slotByte p s u i off := by
    intro off
    simp [Discv5.EntrySet.RISCV64.slotByte,slotSame]
  have readSame : Discv5.EntrySet.RISCV64.readSlot p u u i =
      Discv5.EntrySet.RISCV64.readSlot p s u i := by
    simp [Discv5.EntrySet.RISCV64.readSlot,slotSame,byteSame]
  rw [readSame]
  exact child_read_slot entry memory (List.mem_range.mp hi)

theorem child_stack_geometry {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (sp : u.regs.get? .x2 = some (localStack s).base) :
    112 ≤ (Discv5.EntrySet.RISCV64.stackPointer u).toNat ∧
    (Discv5.EntrySet.RISCV64.stackPointer u).toNat % 16 = 0 ∧
    (Discv5.EntrySet.RISCV64.stack u).Valid := by
  have pointer : Discv5.EntrySet.RISCV64.stackPointer u = (localStack s).base := by
    simp [Discv5.EntrySet.RISCV64.stackPointer,sp]
  have nat : (Discv5.EntrySet.RISCV64.stackPointer u).toNat = (stackPointer s).toNat - 128 := by
    rw [pointer,local_stack_nat entry]
  have low := entry.stackBelow
  have aligned := entry.stackAligned
  have valid := stack_valid entry
  rw [nat]
  refine ⟨by omega,by omega,?_⟩
  change (Discv5.EntrySet.RISCV64.stack u).base.toNat + 112 ≤ 2^64
  rw [child_stack_base sp]
  change (stack s).base.toNat + 240 ≤ 2^64 at valid
  omega

theorem child_text_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∀ r ∈ Discv5.EntrySet.RISCV64.text (entrySetPC base), r.Valid := by
  intro r member
  simp only [Discv5.EntrySet.RISCV64.text,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · simpa [entryCode,Discv5.EntrySet.RISCV64.callerCode] using
      entry.textValid (entryCode base) (by simp [codeRegions])
  · simpa [copyCode,Discv5.EntrySet.RISCV64.copyCode] using
      entry.textValid (copyCode base) (by simp [codeRegions])

theorem child_text_alignment {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (entrySetPC base).toNat % 2 = 0 ∧ 4464 ≤ (entrySetPC base).toNat ∧
    (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)).toNat % 4 = 0 := by
  rw [entry_pc_nat entry,copy_pc_nat entry]
  have low := entry.below
  have align := entry.alignment
  omega

theorem child_ipv4_return {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (resumePC base 62).toNat % 2 = 0 ∧ p.executable (resumePC base 62) ∧
      ¬Discv5.EntrySet.RISCV64.Text (entrySetPC base) (resumePC base 62) := by
  have valid := entry.textValid (callerCode base) (by simp [codeRegions])
  change base.toNat + 204 ≤ 2^64 at valid
  have atNat : (resumePC base 62).toNat = base.toNat + 66 := by
    simp only [resumePC,BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : base.toNat + 66 < 2^64)]
  have inside : Text base (resumePC base 62) := by
    refine ⟨callerCode base,by simp [codeRegions],?_⟩
    change base.toNat ≤ (resumePC base 62).toNat ∧ (resumePC base 62).toNat < base.toNat + 204
    rw [atNat]
    omega
  refine ⟨?_,(entry.platform.execGrant _ inside).1,?_⟩
  · rw [atNat]; have aligned := entry.alignment; omega
  · intro text
    obtain ⟨r,member,contains⟩ := text
    simp only [Discv5.EntrySet.RISCV64.text,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · change (entrySetPC base).toNat ≤ (resumePC base 62).toNat ∧
        (resumePC base 62).toNat < (entrySetPC base).toNat + 256 at contains
      rw [entry_pc_nat entry,atNat] at contains
      have low := entry.below
      omega
    · change (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)).toNat ≤ (resumePC base 62).toNat ∧
        (resumePC base 62).toNat < (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)).toNat + Discv5.Copy.Image.riscv64.length at contains
      rw [copy_pc_nat entry,atNat] at contains
      have len : Discv5.Copy.Image.riscv64.length = 20 := by decide +kernel
      rw [len] at contains
      have low := entry.below
      omega

theorem child_ipv4_value_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (⟨endpointAddress s + 16#64,4⟩ : Region).Valid := by
  have valid := endpoint_valid entry
  change (endpointAddress s).toNat + 32 ≤ 2^64 at valid
  change (endpointAddress s + 16#64).toNat + 4 ≤ 2^64
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (endpointAddress s).toNat + 16 < 2^64)]
  omega

theorem child_ipv4_read_valid {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3068#64)) (keySize : u.regs.get? .x12 = some 2)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 4) :
    ∀ r ∈ Discv5.EntrySet.RISCV64.readRegions u, r.Valid := by
  intro r member
  simp only [Discv5.EntrySet.RISCV64.readRegions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (child_stack_geometry entry sp).2.2
  · rw [child_table_eq state]
    exact entry.readValid (table s) (by simp [readRegions])
  · rw [child_ipv4_key key keySize]
    exact entry.readValid (literalRegion base expectedIP) (by simp [readRegions,literals,literalBindings])
  · rw [child_ipv4_value value valueSize]
    exact child_ipv4_value_valid entry

theorem child_ipv4_stack_apart {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3068#64)) (keySize : u.regs.get? .x12 = some 2)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 4) :
    ∀ r ∈ [Discv5.EntrySet.RISCV64.table u,Discv5.EntrySet.RISCV64.keyLoan u,
      Discv5.EntrySet.RISCV64.valueLoan u,Discv5.EntrySet.RISCV64.callerCode (entrySetPC base),
      Discv5.EntrySet.RISCV64.copyCode (entrySetPC base)], (Discv5.EntrySet.RISCV64.stack u).Disjoint r := by
  intro r member a stackInside other
  have own := child_stack_inside sp stackInside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact entry.stackApart (table s) (by simp) a own (by simpa [child_table_eq state] using other)
  · exact entry.stackApart (literalRegion base expectedIP) (by simp [literals,literalBindings]) a own
      (by simpa [child_ipv4_key key keySize] using other)
  · exact entry.stackApart (endpointRegion s) (by simp) a own
      (child_ipv4_value_inside entry (by simpa [child_ipv4_value value valueSize] using other))
  · exact entry.stackApart (entryCode base) (by simp [codeRegions]) a own (by simpa [entryCode,Discv5.EntrySet.RISCV64.callerCode] using other)
  · exact entry.stackApart (copyCode base) (by simp [codeRegions]) a own (by simpa [copyCode,Discv5.EntrySet.RISCV64.copyCode] using other)

theorem child_ipv4_table_apart {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3068#64)) (keySize : u.regs.get? .x12 = some 2)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 4) :
    ∀ r ∈ [Discv5.EntrySet.RISCV64.keyLoan u,Discv5.EntrySet.RISCV64.valueLoan u,
      Discv5.EntrySet.RISCV64.callerCode (entrySetPC base),Discv5.EntrySet.RISCV64.copyCode (entrySetPC base)],
      (Discv5.EntrySet.RISCV64.table u).Disjoint r := by
  intro r member a tableInside other
  have own : (table s).Contains a := by simpa [child_table_eq state] using tableInside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact entry.tableApart (literalRegion base expectedIP) (by simp [literals,literalBindings]) a own
      (by simpa [child_ipv4_key key keySize] using other)
  · exact entry.tableApart (endpointRegion s) (by simp) a own
      (child_ipv4_value_inside entry (by simpa [child_ipv4_value value valueSize] using other))
  · exact entry.tableApart (entryCode base) (by simp [codeRegions]) a own (by simpa [entryCode,Discv5.EntrySet.RISCV64.callerCode] using other)
  · exact entry.tableApart (copyCode base) (by simp [codeRegions]) a own (by simpa [copyCode,Discv5.EntrySet.RISCV64.copyCode] using other)

theorem child_ipv4_entry {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s u) (saved : SavedPresent u)
    (pc : u.regs.get? .PC = some (entrySetPC base))
    (ret : u.regs.get? .x1 = some (resumePC base 62))
    (sp : u.regs.get? .x2 = some (localStack s).base)
    (state : u.regs.get? .x10 = some (stateAddress s))
    (key : u.regs.get? .x11 = some (base - 3068#64)) (keySize : u.regs.get? .x12 = some 2)
    (value : u.regs.get? .x13 = some (endpointAddress s + 16#64)) (valueSize : u.regs.get? .x14 = some 4)
    (memory : u.mem = (spillMemory p s 13).mem) :
    Discv5.EntrySet.RISCV64.Entry p u (entrySetPC base) := by
  have olds := child_old_entries entry state memory
  have alignment := child_text_alignment entry
  have stackGeo := child_stack_geometry entry sp
  have returnGeo := child_ipv4_return entry
  have keyLoan := child_ipv4_key key keySize
  have valueLoan := child_ipv4_value value valueSize
  have linkEq : Discv5.LogDistance.RISCV64.link u = resumePC base 62 := by
    simp [Discv5.LogDistance.RISCV64.link,ret]
  refine {
    pc := pc
    loaded := child_entry_loaded entry frame
    copyLoaded := child_copy_loaded entry frame
    textValid := child_text_valid entry
    textDisjoint := child_code_disjoint entry
    alignment := alignment.1
    calleeBelow := alignment.2.1
    copyAlignment := alignment.2.2
    stateReg := ?_
    keyReg := ?_
    keyLengthReg := ?_
    valueReg := ?_
    valueLengthReg := ?_
    stackReg := ?_
    stackBelow := stackGeo.1
    stackAligned := stackGeo.2.1
    stateValid := ?_
    stateAligned := ?_
    keySize := ?_
    valueSize := ?_
    countBound := ?_
    slotsValid := ?_
    sorted := ?_
    readValid := child_ipv4_read_valid entry sp state key keySize value valueSize
    stackApart := child_ipv4_stack_apart entry sp state key keySize value valueSize
    tableApart := child_ipv4_table_apart entry state key keySize value valueSize
    saved := saved
    linkReg := ?_
    linkAligned := ?_
    linkExecutable := ?_
    linkOutside := ?_
    platform := ipv4_child_boundary entry frame sp state key keySize value valueSize }
  · simpa [child_state_eq state] using state
  · simpa [keyLoan,literalRegion,expectedIP,BitVec.sub_eq_add_neg] using key
  · simpa [keyLoan,literalRegion,expectedIP] using keySize
  · simpa [valueLoan] using value
  · simpa [valueLoan] using valueSize
  · simp [Discv5.EntrySet.RISCV64.stackPointer,sp]
  · simpa [child_state_eq state] using entry.stateValid
  · simpa [child_state_eq state] using entry.stateAligned
  · simp [keyLoan,literalRegion,expectedIP,keyCapacity]
  · simp [valueLoan,valueCapacity]
  · simpa [child_count_eq entry state memory] using entry.countBound
  · rw [olds]; exact entry.slotsValid
  · rw [olds]; exact entry.sorted
  · simpa [linkEq] using ret
  · simpa [linkEq] using returnGeo.1
  · simpa [linkEq] using returnGeo.2.1
  · simpa [linkEq] using returnGeo.2.2

theorem entry_pairs_injective {a b : List Discv5.EntrySet.Entry}
    (eq : a.map Discv5.EntrySet.Entry.enrPair = b.map Discv5.EntrySet.Entry.enrPair) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons h a ih =>
    cases b with
    | nil => simp at eq
    | cons k b =>
      simp only [List.map_cons,List.cons.injEq] at eq
      rw [Discv5.SetEndpoint.enrPair_injective eq.1,ih eq.2]

theorem child_updated_view {p : Placement} {s t : Machine} {base : Address}
    (entry : Discv5.EntrySet.RISCV64.Entry p s base) (result : Discv5.EntrySet.RISCV64.Result p s t) :
    let rows := (Discv5.EntrySet.update (Discv5.EntrySet.RISCV64.oldEntries p s) (Discv5.EntrySet.RISCV64.input p s)).2
    Discv5.RISCV64.LinuxRAM.mappedBytes (view p t) (countAddress s) 8 = BitVec.ofNat 64 rows.length ∧
      Discv5.EntrySet.RISCV64.entries p s t rows.length = rows ∧ rows.length ≤ capacity ∧
      rows.Pairwise Discv5.SetEndpoint.KeyBefore ∧ ∀ row ∈ rows, row.Valid := by
  have size : (Discv5.EntrySet.RISCV64.oldEntries p s).length = Discv5.EntrySet.RISCV64.count p s :=
    by simp [Discv5.EntrySet.RISCV64.oldEntries,Discv5.EntrySet.RISCV64.entries]
  have bound : (Discv5.EntrySet.RISCV64.oldEntries p s).length ≤ capacity := size ▸ entry.countBound
  exact ⟨result.2.1,entry_pairs_injective result.2.2.1,
    Discv5.SetEndpoint.update_length bound,Discv5.SetEndpoint.update_sorted entry.sorted,
    Discv5.SetEndpoint.update_valid entry.slotsValid (Discv5.EntrySet.RISCV64.input_valid entry)⟩

theorem table_bytes_same {p : Placement} {s old new : Machine} {base : Address}
    (entry : Entry p s base) (same : ∀ a, (table s).Contains a → (view p new).byteAt a = (view p old).byteAt a)
    {i off n : Nat} (fit : i < 16) (bound : off + n ≤ 96) :
    Discv5.EntrySet.RISCV64.bytes p new (slotAddress s i + BitVec.ofNat 64 off) n =
      Discv5.EntrySet.RISCV64.bytes p old (slotAddress s i + BitVec.ofNat 64 off) n := by
  unfold Discv5.EntrySet.RISCV64.bytes
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  apply congrArg UInt8.ofBitVec
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same _ (parent_slot_byte_in_table entry fit (by omega))

theorem table_read_slot_same {p : Placement} {s old new : Machine} {base : Address}
    (entry : Entry p s base) (same : ∀ a, (table s).Contains a → (view p new).byteAt a = (view p old).byteAt a)
    {i : Nat} (fit : i < 16) (valid : (Discv5.EntrySet.RISCV64.readSlot p s old i).Valid) :
    Discv5.EntrySet.RISCV64.readSlot p s new i = Discv5.EntrySet.RISCV64.readSlot p s old i := by
  have keyBound : (Discv5.EntrySet.RISCV64.slotByte p s old i 0).toNat ≤ 16 := by
    simpa [Discv5.EntrySet.Entry.Valid,Discv5.EntrySet.RISCV64.readSlot,
      Discv5.EntrySet.RISCV64.bytes,keyCapacity] using valid.2.1
  have valueBound : (Discv5.EntrySet.RISCV64.slotByte p s old i 1).toNat ≤ 64 := by
    simpa [Discv5.EntrySet.Entry.Valid,Discv5.EntrySet.RISCV64.readSlot,
      Discv5.EntrySet.RISCV64.bytes,valueCapacity] using valid.2.2
  have keySame : Discv5.EntrySet.RISCV64.slotByte p s new i 0 = Discv5.EntrySet.RISCV64.slotByte p s old i 0 := by
    unfold Discv5.EntrySet.RISCV64.slotByte
    exact congrArg UInt8.ofBitVec (same _ (parent_slot_byte_in_table entry fit (by decide)))
  have valueSame : Discv5.EntrySet.RISCV64.slotByte p s new i 1 = Discv5.EntrySet.RISCV64.slotByte p s old i 1 := by
    unfold Discv5.EntrySet.RISCV64.slotByte
    exact congrArg UInt8.ofBitVec (same _ (parent_slot_byte_in_table entry fit (by decide)))
  unfold Discv5.EntrySet.RISCV64.readSlot
  rw [keySame,valueSame]
  congr 1
  · exact table_bytes_same entry same fit (by simp [keyOffset]; omega)
  · exact table_bytes_same entry same fit (by simp [valueOffset]; omega)

theorem table_entries_same {p : Placement} {s old new : Machine} {base : Address} {n : Nat}
    (entry : Entry p s base) (same : ∀ a, (table s).Contains a → (view p new).byteAt a = (view p old).byteAt a)
    (bound : n ≤ 16) (valid : ∀ row ∈ Discv5.EntrySet.RISCV64.entries p s old n, row.Valid) :
    Discv5.EntrySet.RISCV64.entries p s new n = Discv5.EntrySet.RISCV64.entries p s old n := by
  unfold Discv5.EntrySet.RISCV64.entries
  apply List.map_congr_left
  intro i member
  have fit := List.mem_range.mp member
  have row : (Discv5.EntrySet.RISCV64.readSlot p s old i).Valid := by
    apply valid
    exact List.mem_map.mpr ⟨i,member,rfl⟩
  exact table_read_slot_same entry same (by omega) row

theorem table_entries_rebase {p : Placement} {s first current : Machine} {n : Nat}
    (state : first.regs.get? .x10 = some (stateAddress s)) :
    Discv5.EntrySet.RISCV64.entries p first current n = Discv5.EntrySet.RISCV64.entries p s current n := by
  simp [Discv5.EntrySet.RISCV64.entries,Discv5.EntrySet.RISCV64.readSlot,
    Discv5.EntrySet.RISCV64.slotByte,slotAddress,tableAddress,child_state_eq state]

theorem retained_table_view {p : Placement} {s first old new : Machine} {base : Address}
    (entry : Entry p s base) (firstState : first.regs.get? .x10 = some (stateAddress s))
    (newState : new.regs.get? .x10 = some (stateAddress s))
    (same : ∀ a, (table s).Contains a → (view p new).byteAt a = (view p old).byteAt a)
    (ready : Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base))
    (result : Discv5.EntrySet.RISCV64.Result p first old) :
    Discv5.EntrySet.RISCV64.count p new ≤ capacity ∧
      (∀ row ∈ Discv5.EntrySet.RISCV64.oldEntries p new, row.Valid) ∧
      (Discv5.EntrySet.RISCV64.oldEntries p new).Pairwise Discv5.SetEndpoint.KeyBefore ∧
      Discv5.EntrySet.RISCV64.oldEntries p new =
        (Discv5.EntrySet.update (Discv5.EntrySet.RISCV64.oldEntries p first) (Discv5.EntrySet.RISCV64.input p first)).2 := by
  let rows := (Discv5.EntrySet.update (Discv5.EntrySet.RISCV64.oldEntries p first)
    (Discv5.EntrySet.RISCV64.input p first)).2
  have updated := child_updated_view ready result
  have countWord : mappedBytes (view p old) (countAddress s) 8 = BitVec.ofNat 64 rows.length := by
    simpa [countAddress,child_state_eq firstState,rows] using updated.1
  have contents : Discv5.EntrySet.RISCV64.entries p s old rows.length = rows := by
    rw [← table_entries_rebase firstState]
    exact updated.2.1
  have bound : rows.length ≤ capacity := updated.2.2.1
  have valid : ∀ row ∈ rows, row.Valid := updated.2.2.2.2
  have countSame : mappedBytes (view p new) (countAddress s) 8 = mappedBytes (view p old) (countAddress s) 8 := by
    apply mappedBytes_congr_at
    intro i hi
    apply same
    have regionValid := entry.readValid (table s) (by simp [readRegions])
    have span : Span (table s) (countAddress s) 8 := by
      have h := region_span regionValid (offset := 0) (width := 8) (by simp [table,Discv5.EntrySet.RISCV64.table])
      simpa [table,Discv5.EntrySet.RISCV64.table] using h
    exact span i hi
  have countEq : Discv5.EntrySet.RISCV64.count p new = rows.length := by
    unfold Discv5.EntrySet.RISCV64.count
    rw [show countAddress new = countAddress s by simp [countAddress,child_state_eq newState],countSame,countWord,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound (by decide : capacity < 2^64))
  have validOld : ∀ row ∈ Discv5.EntrySet.RISCV64.entries p s old rows.length, row.Valid := by
    rw [contents]; exact valid
  have sameEntries := table_entries_same entry same (by simpa [capacity] using bound) validOld
  have oldEntries : Discv5.EntrySet.RISCV64.oldEntries p new = rows := by
    unfold Discv5.EntrySet.RISCV64.oldEntries
    rw [countEq,table_entries_rebase newState,sameEntries,contents]
  exact ⟨countEq ▸ bound,oldEntries ▸ valid,oldEntries ▸ updated.2.2.2.1,oldEntries⟩

end Discv5.SetEndpoint.RISCV64
