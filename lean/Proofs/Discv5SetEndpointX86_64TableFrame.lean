import Proofs.Discv5SetEndpointX86_64Frame
import Proofs.Discv5EntrySetX86_64Logical

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline Discv5.EntrySet
open Discv5.EntrySet.X86_64
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem StackFrame.readSlot {g : Grants} {s : Cpu} {mem : Mem} (frame : StackFrame s mem)
    (entry : Entry g s) {j : Nat} (used : j < count s) :
    Discv5.EntrySet.X86_64.readSlot s mem j = Discv5.EntrySet.X86_64.readSlot s s.mem j := by
  have same : ∀ off < slotSize, Discv5.EntrySet.X86_64.slotByte s mem j off = Discv5.EntrySet.X86_64.slotByte s s.mem j off := by
    intro off fit
    exact frame.slotByte entry (by have := entry.countBound; omega) fit
  have source := entries_at s s.mem (count s) j used
  have valid := entry.slotsValid _ (source ▸ List.getElem_mem (by change j < (entries s s.mem (count s)).length; rwa [entries_count]))
  have keyFit := valid.2.1
  have valFit := valid.2.2
  apply slot_matches valid
  · rw [same 0 (by decide)]
    change Discv5.EntrySet.X86_64.slotByte s s.mem j 0 = UInt8.ofNat (Discv5.EntrySet.X86_64.readSlot s s.mem j).key.length
    unfold Discv5.EntrySet.X86_64.readSlot
    rw [byteList_length]
    exact Eq.symm UInt8.ofNat_toNat
  · rw [same 1 (by decide)]
    change Discv5.EntrySet.X86_64.slotByte s s.mem j 1 = UInt8.ofNat (Discv5.EntrySet.X86_64.readSlot s s.mem j).value.length
    unfold Discv5.EntrySet.X86_64.readSlot
    rw [byteList_length]
    exact Eq.symm UInt8.ofNat_toNat
  · intro k hk
    have fits : keyOffset+k < slotSize := by
      change keyOffset+k < 96
      change 8+k < 96
      change (Discv5.EntrySet.X86_64.readSlot s s.mem j).key.length ≤ 16 at keyFit
      omega
    rw [same _ fits]
    have tagFit : k < (Discv5.EntrySet.X86_64.slotByte s s.mem j 0).toNat := by
      simpa only [Discv5.EntrySet.X86_64.readSlot, byteList_length] using hk
    exact (slot_read_at s s.mem j keyOffset _ tagFit).symm
  · intro k hk
    have fits : valueOffset+k < slotSize := by
      change 24+k < 96
      change (Discv5.EntrySet.X86_64.readSlot s s.mem j).value.length ≤ 64 at valFit
      omega
    rw [same _ fits]
    have tagFit : k < (Discv5.EntrySet.X86_64.slotByte s s.mem j 1).toNat := by
      simpa only [Discv5.EntrySet.X86_64.readSlot, byteList_length] using hk
    exact (slot_read_at s s.mem j valueOffset _ tagFit).symm

theorem StackFrame.entries {g : Grants} {s : Cpu} {mem : Mem} (frame : StackFrame s mem)
    (entry : Entry g s) {n : Nat} (bound : n ≤ count s) :
    Discv5.EntrySet.X86_64.entries s mem n = Discv5.EntrySet.X86_64.entries s s.mem n := by
  unfold Discv5.EntrySet.X86_64.entries
  apply List.map_congr_left
  intro i member
  exact frame.readSlot entry (by have h := List.mem_range.mp member; omega)

theorem StackFrame.oldEntries {g : Grants} {s u : Cpu} (frame : StackFrame s u.mem)
    (entry : Entry g s) (pointer : u.regs.rdi = s.regs.rdi) :
    Discv5.EntrySet.X86_64.oldEntries u = Discv5.EntrySet.X86_64.oldEntries s := by
  have countEq : count u = count s := by
    have h := congrArg BitVec.toNat (frame.countWord entry)
    simpa [Discv5.EntrySet.X86_64.count, Discv5.EntrySet.X86_64.countAddress,
      Discv5.EntrySet.X86_64.stateAddress, pointer] using h
  unfold Discv5.EntrySet.X86_64.oldEntries
  rw [countEq]
  have same : Discv5.EntrySet.X86_64.entries u u.mem (count s) =
      Discv5.EntrySet.X86_64.entries s u.mem (count s) := by
    simp [Discv5.EntrySet.X86_64.entries,Discv5.EntrySet.X86_64.readSlot,
      Discv5.EntrySet.X86_64.slotByte,Discv5.EntrySet.X86_64.slotAddress,
      Discv5.EntrySet.X86_64.entriesAddress,Discv5.EntrySet.X86_64.stateAddress,pointer]
  exact same.trans (frame.entries entry (Nat.le_refl _))

theorem copy_base (base : Address) :
    Discv5.EntrySet.X86_64.copyTarget (entrySetTarget base) = base-5872#64 := by
  unfold Discv5.EntrySet.X86_64.copyTarget entrySetTarget
  rw [BitVec.sub_sub]
  rfl

theorem entry_codes_apart {g : Grants} {s : Cpu} (entry : Entry g s) :
    (entryCode s).Disjoint (copyCode s) := by
  intro a caller child
  have lower := entry.below
  change (entrySetTarget s.rip).toNat ≤ a.toNat ∧ a.toNat < (entrySetTarget s.rip).toNat+285 at caller
  change (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)).toNat ≤ a.toNat ∧
    a.toNat < (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)).toNat+9 at child
  unfold entrySetTarget at caller
  rw [copy_base,BitVec.toNat_sub_of_le (by exact lower)] at child
  rw [BitVec.toNat_sub_of_le (by change 640 ≤ s.rip.toNat; omega)] at caller
  change s.rip.toNat-640 ≤ a.toNat ∧ a.toNat < s.rip.toNat-640+285 at caller
  change s.rip.toNat-5872 ≤ a.toNat ∧ a.toNat < s.rip.toNat-5872+9 at child
  omega

theorem child_stack_eq {s u : Cpu} (sp : u.regs.rsp = s.regs.rsp-80#64) :
    Discv5.EntrySet.X86_64.stack u = ⟨(stack s).base,80⟩ := by
  unfold Discv5.EntrySet.X86_64.stack stack
  rw [sp]
  congr 1
  bv_decide

theorem child_return_eq {s u : Cpu} (sp : u.regs.rsp = s.regs.rsp-80#64) :
    Discv5.EntrySet.X86_64.returnSlot u = ⟨(stack s).base+80#64,8⟩ := by
  unfold Discv5.EntrySet.X86_64.returnSlot stack
  rw [sp]
  congr 1
  bv_decide

theorem child_stack_subset {s u : Cpu}
    (sp : u.regs.rsp = s.regs.rsp-80#64) :
    ∀ a, (Discv5.EntrySet.X86_64.stack u).Contains a → (stack s).Contains a := by
  intro a inside
  rw [child_stack_eq sp] at inside
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat+80 at inside
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat+160
  omega

theorem child_return_subset {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) :
    ∀ a, (Discv5.EntrySet.X86_64.returnSlot u).Contains a → (stack s).Contains a := by
  intro a inside
  rw [child_return_eq sp] at inside
  apply Discv5.EntrySet.X86_64.piece_subset (entry.readValid _ (by simp [readRegions]))
    (off:=80) (n:=8) (by change 80+8 ≤ 160; decide) (by change 80 < 160; decide)
  exact inside

/-- Both address inputs are slices of the caller's 32-byte endpoint loan. -/
theorem endpoint_value_valid {g : Grants} {s : Cpu} (entry : Entry g s)
    {n : Nat} (fit : n ≤ 16) :
    (Discv5.EntrySet.X86_64.piece (endpointRegion s) 16 n).Valid := by
  apply Discv5.EntrySet.X86_64.piece_valid (entry.readValid _ (by simp [readRegions]))
  · change 16+n ≤ 32; omega
  · change 16 < 32; decide

theorem endpoint_value_subset {g : Grants} {s : Cpu} (entry : Entry g s)
    {n : Nat} (fit : n ≤ 16) :
    ∀ a, (Discv5.EntrySet.X86_64.piece (endpointRegion s) 16 n).Contains a →
      (endpointRegion s).Contains a := by
  intro a inside
  exact Discv5.EntrySet.X86_64.piece_subset
    (entry.readValid _ (by simp [readRegions])) (by change 16+n ≤ 32; omega)
    (by change 16 < 32; decide) inside

/-- The child frame and its native return slot occupy separate pieces of the caller stack. -/
theorem child_frame_return_apart {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) :
    (Discv5.EntrySet.X86_64.stack u).Disjoint (Discv5.EntrySet.X86_64.returnSlot u) := by
  rw [child_stack_eq sp,child_return_eq sp]
  intro a left right
  have valid := entry.readValid (stack s) (by simp [readRegions])
  change (stack s).base.toNat+160 ≤ 2^64 at valid
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat+80 at left
  change ((stack s).base+80#64).toNat ≤ a.toNat ∧ a.toNat < ((stack s).base+80#64).toNat+8 at right
  rw [BitVec.toNat_add] at right
  have small : (stack s).base.toNat + (80#64).toNat < 2^64 := by simp; omega
  rw [Nat.mod_eq_of_lt small] at right
  simp only [BitVec.toNat_ofNat] at right
  omega

/-- Exact argument regions at the two native IP update calls. -/
theorem ip4_linked_regions (initial s : Cpu)
    (state : s.regs.rbx = initial.regs.rdi)
    (endpoint : s.regs.rbp = initial.regs.rsi) :
    let u := linked (ip4Setup initial s) initial.rip 18 (entrySetTarget initial.rip)
    Discv5.EntrySet.X86_64.table u = table initial ∧
    Discv5.EntrySet.X86_64.keyLoan u = literalRegion initial.rip expectedIP ∧
    Discv5.EntrySet.X86_64.valueLoan u = Discv5.EntrySet.X86_64.piece (endpointRegion initial) 16 4 := by
  simp [linked,ip4Setup,movePC,Regs.set,Discv5.EntrySet.X86_64.table,
    Discv5.EntrySet.X86_64.countAddress,Discv5.EntrySet.X86_64.stateAddress,
    Discv5.EntrySet.X86_64.keyLoan,Discv5.EntrySet.X86_64.keyLength,
    Discv5.EntrySet.X86_64.valueLoan,Discv5.EntrySet.X86_64.valueLength,
    literalRegion,expectedIP,Discv5.EntrySet.X86_64.piece,endpointRegion,
    Discv5.SetEndpoint.X86_64.table,state,endpoint]
  bv_decide

theorem ip6_linked_regions (initial s : Cpu)
    (state : s.regs.rbx = initial.regs.rdi)
    (endpoint : s.regs.rbp = initial.regs.rsi) :
    let u := linked (ip6Setup initial s) initial.rip 30 (entrySetTarget initial.rip)
    Discv5.EntrySet.X86_64.table u = table initial ∧
    Discv5.EntrySet.X86_64.keyLoan u = literalRegion initial.rip expectedIP6 ∧
    Discv5.EntrySet.X86_64.valueLoan u = Discv5.EntrySet.X86_64.piece (endpointRegion initial) 16 16 := by
  simp [linked,ip6Setup,movePC,Regs.set,Discv5.EntrySet.X86_64.table,
    Discv5.EntrySet.X86_64.countAddress,Discv5.EntrySet.X86_64.stateAddress,
    Discv5.EntrySet.X86_64.keyLoan,Discv5.EntrySet.X86_64.keyLength,
    Discv5.EntrySet.X86_64.valueLoan,Discv5.EntrySet.X86_64.valueLength,
    literalRegion,expectedIP6,Discv5.EntrySet.X86_64.piece,endpointRegion,
    Discv5.SetEndpoint.X86_64.table,state,endpoint]
  bv_decide

/-- The caller's explicit loan grants cover every byte of the nested IP value. -/
theorem endpoint_value_grants {g : Grants} {s : Cpu} (entry : Entry g s)
    {n : Nat} (fit : n ≤ 16) (a : Address)
    (inside : (Discv5.EntrySet.X86_64.piece (endpointRegion s) 16 n).Contains a) :
    g.readable a ∧ canonical a = true := by
  have within := endpoint_value_subset entry fit a inside
  exact ⟨entry.readGranted _ (by simp [readRegions]) _ within,
    entry.readCanonical _ (by simp [readRegions]) _ within⟩

theorem child_frame_grants {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) (a : Address)
    (inside : (Discv5.EntrySet.X86_64.stack u).Contains a) :
    g.readable a ∧ g.writable a ∧ canonical a = true := by
  have within := child_stack_subset sp a inside
  exact ⟨entry.readGranted _ (by simp [readRegions]) _ within,
    entry.writeGranted _ (by simp [writeRegions]) _ within,
    entry.readCanonical _ (by simp [readRegions]) _ within⟩

theorem child_return_grants {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) (a : Address)
    (inside : (Discv5.EntrySet.X86_64.returnSlot u).Contains a) :
    g.readable a ∧ canonical a = true := by
  have within := child_return_subset entry sp a inside
  exact ⟨entry.readGranted _ (by simp [readRegions]) _ within,
    entry.readCanonical _ (by simp [readRegions]) _ within⟩

theorem child_frame_valid {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) :
    (Discv5.EntrySet.X86_64.stack u).Valid := by
  rw [child_stack_eq sp]
  have valid := entry.readValid (stack s) (by simp [readRegions])
  change (stack s).base.toNat+160 ≤ 2^64 at valid
  change (stack s).base.toNat+80 ≤ 2^64
  omega

theorem child_return_valid {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) :
    (Discv5.EntrySet.X86_64.returnSlot u).Valid := by
  rw [child_return_eq sp]
  exact Discv5.EntrySet.X86_64.piece_valid (entry.readValid (stack s) (by simp [readRegions]))
    (off:=80) (n:=8) (by change 80+8 ≤ 160; decide) (by change 80 < 160; decide)

theorem child_frame_apart {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) {r : Region}
    (external : r ∈ [returnSlot s,table s,endpointRegion s] ++ codeRegions s ++ literals s) :
    (Discv5.EntrySet.X86_64.stack u).Disjoint r := by
  intro a inside outside
  exact entry.stackApart r external a (child_stack_subset sp a inside) outside

theorem table_child_return_apart {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) :
    (table s).Disjoint (Discv5.EntrySet.X86_64.returnSlot u) := by
  intro a tableHit returnHit
  exact entry.stackApart (table s) (by simp) a (child_return_subset entry sp a returnHit) tableHit

theorem table_endpoint_value_apart {g : Grants} {s : Cpu} (entry : Entry g s)
    {n : Nat} (fit : n ≤ 16) :
    (table s).Disjoint (Discv5.EntrySet.X86_64.piece (endpointRegion s) 16 n) := by
  intro a tableHit valueHit
  exact entry.tableApart (endpointRegion s) (by simp) a tableHit
    (endpoint_value_subset entry fit a valueHit)

theorem key_region_member (s : Cpu) {datum : Int × List UInt8}
    (member : datum ∈ literalBindings) : literalRegion s.rip datum ∈ literals s := by
  exact List.mem_map.mpr ⟨datum,member,rfl⟩

theorem key_region_grants {g : Grants} {s : Cpu} (entry : Entry g s)
    {datum : Int × List UInt8} (member : datum ∈ literalBindings) (a : Address)
    (inside : (literalRegion s.rip datum).Contains a) :
    g.readable a ∧ canonical a = true := by
  have present := key_region_member s member
  exact ⟨entry.readGranted _ (by simp [readRegions,present]) _ inside,
    entry.readCanonical _ (by simp [readRegions,present]) _ inside⟩

theorem key_region_valid {g : Grants} {s : Cpu} (entry : Entry g s)
    {datum : Int × List UInt8} (member : datum ∈ literalBindings) :
    (literalRegion s.rip datum).Valid := by
  have present := key_region_member s member
  exact entry.readValid _ (by simp [readRegions,present])

theorem child_frame_key_apart {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) {datum : Int × List UInt8}
    (member : datum ∈ literalBindings) :
    (Discv5.EntrySet.X86_64.stack u).Disjoint (literalRegion s.rip datum) := by
  have present := key_region_member s member
  exact child_frame_apart entry sp (by simp [present])

theorem table_key_apart {g : Grants} {s : Cpu} (entry : Entry g s)
    {datum : Int × List UInt8} (member : datum ∈ literalBindings) :
    (table s).Disjoint (literalRegion s.rip datum) := by
  have present := key_region_member s member
  exact entry.tableApart _ (by simp [present])

/-- Derive the entire nested read loan from the caller's loans. -/
theorem child_read_authority {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) {datum : Int × List UInt8} {n : Nat}
    (member : datum ∈ literalBindings) (fit : n ≤ 16)
    (tableEq : Discv5.EntrySet.X86_64.table u = table s)
    (keyEq : Discv5.EntrySet.X86_64.keyLoan u = literalRegion s.rip datum)
    (valueEq : Discv5.EntrySet.X86_64.valueLoan u = Discv5.EntrySet.X86_64.piece (endpointRegion s) 16 n) :
    ∀ r ∈ Discv5.EntrySet.X86_64.readRegions u,
      r.Valid ∧ ∀ a, r.Contains a → g.readable a ∧ canonical a = true := by
  intro r region
  simp only [Discv5.EntrySet.X86_64.readRegions,List.mem_cons,List.not_mem_nil,or_false] at region
  rcases region with rfl | rfl | rfl | rfl | rfl
  · refine ⟨child_frame_valid entry sp, ?_⟩
    intro a inside
    have authority := child_frame_grants entry sp a inside
    exact ⟨authority.1,authority.2.2⟩
  · exact ⟨child_return_valid entry sp, child_return_grants entry sp⟩
  · rw [tableEq]
    exact ⟨entry.readValid _ (by simp [readRegions]), fun a inside =>
      ⟨entry.readGranted _ (by simp [readRegions]) a inside,
       entry.readCanonical _ (by simp [readRegions]) a inside⟩⟩
  · rw [keyEq]
    exact ⟨key_region_valid entry member, key_region_grants entry member⟩
  · rw [valueEq]
    exact ⟨endpoint_value_valid entry fit, endpoint_value_grants entry fit⟩

theorem child_write_authority {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64)
    (tableEq : Discv5.EntrySet.X86_64.table u = table s) :
    ∀ r ∈ Discv5.EntrySet.X86_64.writeRegions u, ∀ a, r.Contains a → g.writable a := by
  intro r region a inside
  simp only [Discv5.EntrySet.X86_64.writeRegions,List.mem_cons,List.not_mem_nil,or_false] at region
  rcases region with rfl | rfl
  · exact (child_frame_grants entry sp a inside).2.1
  · rw [tableEq] at inside
    exact entry.writeGranted _ (by simp [writeRegions]) a inside

theorem child_stack_separation {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) {datum : Int × List UInt8} {n : Nat}
    (member : datum ∈ literalBindings) (fit : n ≤ 16)
    (tableEq : Discv5.EntrySet.X86_64.table u = table s)
    (keyEq : Discv5.EntrySet.X86_64.keyLoan u = literalRegion s.rip datum)
    (valueEq : Discv5.EntrySet.X86_64.valueLoan u = Discv5.EntrySet.X86_64.piece (endpointRegion s) 16 n)
    (callerEq : Discv5.EntrySet.X86_64.callerCode u = entryCode s)
    (copyEq : Discv5.EntrySet.X86_64.copyCode u = copyCode s) :
    ∀ r ∈ [Discv5.EntrySet.X86_64.returnSlot u, Discv5.EntrySet.X86_64.table u,
      Discv5.EntrySet.X86_64.keyLoan u, Discv5.EntrySet.X86_64.valueLoan u,
      Discv5.EntrySet.X86_64.callerCode u, Discv5.EntrySet.X86_64.copyCode u],
      (Discv5.EntrySet.X86_64.stack u).Disjoint r := by
  intro r region
  simp only [List.mem_cons,List.not_mem_nil,or_false] at region
  rcases region with rfl | rfl | rfl | rfl | rfl | rfl
  · exact child_frame_return_apart entry sp
  · rw [tableEq]; exact child_frame_apart entry sp (by simp)
  · rw [keyEq]; exact child_frame_key_apart entry sp member
  · rw [valueEq]
    intro a stackHit valueHit
    exact entry.stackApart (endpointRegion s) (by simp) a (child_stack_subset sp a stackHit)
      (endpoint_value_subset entry fit a valueHit)
  · rw [callerEq]; exact child_frame_apart entry sp (by simp [codeRegions])
  · rw [copyEq]; exact child_frame_apart entry sp (by simp [codeRegions])

theorem child_table_separation {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) {datum : Int × List UInt8} {n : Nat}
    (member : datum ∈ literalBindings) (fit : n ≤ 16)
    (tableEq : Discv5.EntrySet.X86_64.table u = table s)
    (keyEq : Discv5.EntrySet.X86_64.keyLoan u = literalRegion s.rip datum)
    (valueEq : Discv5.EntrySet.X86_64.valueLoan u = Discv5.EntrySet.X86_64.piece (endpointRegion s) 16 n)
    (callerEq : Discv5.EntrySet.X86_64.callerCode u = entryCode s)
    (copyEq : Discv5.EntrySet.X86_64.copyCode u = copyCode s) :
    ∀ r ∈ [Discv5.EntrySet.X86_64.returnSlot u, Discv5.EntrySet.X86_64.keyLoan u,
      Discv5.EntrySet.X86_64.valueLoan u, Discv5.EntrySet.X86_64.callerCode u,
      Discv5.EntrySet.X86_64.copyCode u], (Discv5.EntrySet.X86_64.table u).Disjoint r := by
  intro r region
  rw [tableEq]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at region
  rcases region with rfl | rfl | rfl | rfl | rfl
  · exact table_child_return_apart entry sp
  · rw [keyEq]; exact table_key_apart entry member
  · rw [valueEq]; exact table_endpoint_value_apart entry fit
  · rw [callerEq]; exact entry.tableApart _ (by simp [codeRegions])
  · rw [copyEq]; exact entry.tableApart _ (by simp [codeRegions])

theorem child_code_regions {s u : Cpu} (pc : u.rip = entrySetTarget s.rip) :
    Discv5.EntrySet.X86_64.callerCode u = entryCode s ∧
    Discv5.EntrySet.X86_64.copyCode u = copyCode s := by
  simp [Discv5.EntrySet.X86_64.callerCode, Discv5.EntrySet.X86_64.copyCode,
    entryCode,copyCode,pc]

theorem child_text_authority {g : Grants} {s u : Cpu} (entry : Entry g s)
    (pc : u.rip = entrySetTarget s.rip) :
    (∀ r ∈ Discv5.EntrySet.X86_64.codeRegions u, r.Valid ∧
      ∀ a, r.Contains a → g.executable a ∧ canonical a = true) ∧
    (Discv5.EntrySet.X86_64.callerCode u).Disjoint (Discv5.EntrySet.X86_64.copyCode u) := by
  obtain ⟨callerEq,copyEq⟩ := child_code_regions pc
  constructor
  · intro r member
    simp only [Discv5.EntrySet.X86_64.codeRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · rw [callerEq]
      exact ⟨entry.textValid _ (by simp [codeRegions]), entry.textGranted _ (by simp [codeRegions])⟩
    · rw [copyEq]
      exact ⟨entry.textValid _ (by simp [codeRegions]), entry.textGranted _ (by simp [codeRegions])⟩
  · rw [callerEq,copyEq]
    exact entry_codes_apart entry

theorem return_site_inside {g : Grants} {s : Cpu} (entry : Entry g s) {i : Site}
    (site : EntryCall i) : (callerCode s).Contains (sitePC s.rip i+5#64) := by
  rcases site with rfl | rfl | rfl
  · have h := Discv5.Bucket.X86_64.offset_in (entry.textValid (callerCode s) (by simp [codeRegions])) (i:=63) (by change 63 < 216; decide)
    simpa [sitePC,offsets,BitVec.add_assoc,← BitVec.ofNat_add] using h
  · have h := Discv5.Bucket.X86_64.offset_in (entry.textValid (callerCode s) (by simp [codeRegions])) (i:=117) (by change 117 < 216; decide)
    simpa [sitePC,offsets,BitVec.add_assoc,← BitVec.ofNat_add] using h
  · have h := Discv5.Bucket.X86_64.offset_in (entry.textValid (callerCode s) (by simp [codeRegions])) (i:=195) (by change 195 < 216; decide)
    simpa [sitePC,offsets,BitVec.add_assoc,← BitVec.ofNat_add] using h

theorem caller_entry_apart {g : Grants} {s : Cpu} (entry : Entry g s) :
    (callerCode s).Disjoint (entryCode s) := by
  intro a caller child
  have lower := entry.below
  change s.rip.toNat ≤ a.toNat ∧ a.toNat < s.rip.toNat+216 at caller
  change (entrySetTarget s.rip).toNat ≤ a.toNat ∧ a.toNat < (entrySetTarget s.rip).toNat+285 at child
  unfold entrySetTarget at child
  rw [BitVec.toNat_sub_of_le (by change 640 ≤ s.rip.toNat; omega)] at child
  change s.rip.toNat-640 ≤ a.toNat ∧ a.toNat < s.rip.toNat-640+285 at child
  omega

theorem caller_copy_apart {g : Grants} {s : Cpu} (entry : Entry g s) :
    (callerCode s).Disjoint (copyCode s) := by
  intro a caller child
  have lower := entry.below
  change s.rip.toNat ≤ a.toNat ∧ a.toNat < s.rip.toNat+216 at caller
  change (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)).toNat ≤ a.toNat ∧
    a.toNat < (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)).toNat+9 at child
  rw [copy_base,BitVec.toNat_sub_of_le (by exact lower)] at child
  change s.rip.toNat-5872 ≤ a.toNat ∧ a.toNat < s.rip.toNat-5872+9 at child
  omega

theorem child_return_target {g : Grants} {s : Cpu} (entry : Entry g s) {i : Site}
    (site : EntryCall i) :
    (∀ r ∈ [entryCode s, copyCode s], ¬r.Contains (sitePC s.rip i+5#64)) ∧
    g.executable (sitePC s.rip i+5#64) ∧ canonical (sitePC s.rip i+5#64) = true := by
  have inside := return_site_inside entry site
  have grant := entry.textGranted (callerCode s) (by simp [codeRegions]) _ inside
  refine ⟨?_,grant⟩
  intro r member hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact caller_entry_apart entry _ inside hit
  · exact caller_copy_apart entry _ inside hit

end Discv5.SetEndpoint.X86_64
