import Models.Discv5SetEndpointX86_64Public
import Proofs.Discv5SetEndpointX86_64StoreCall
import Proofs.Discv5SetEndpointTable

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6000

def secondSetup (initial s : Cpu) : Cpu :=
  let a := movePC s .rdi s.regs.rbx (sitePC initial.rip 45)
  let b := movePC a .rsi s.regs.r12 (sitePC initial.rip 46)
  let c := movePC b .rdx s.regs.r13 (sitePC initial.rip 47)
  let d := movePC c .rcx s.regs.rsp (sitePC initial.rip 48)
  movePC d .r8 s.regs.r14 (sitePC initial.rip 49)

theorem second_setup {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 44 s) :
    Replay g initial.rip (continuation initial) s
      ([44,45,46,47,48].map (marked initial.rip)) (secondSetup initial s) ∧
    Cursor initial.rip 49 (secondSetup initial s) := by
  let a := movePC s .rdi s.regs.rbx (sitePC initial.rip 45)
  let b := movePC a .rsi s.regs.r12 (sitePC initial.rip 46)
  let c := movePC b .rdx s.regs.r13 (sitePC initial.rip 47)
  let d := movePC c .rcx s.regs.rsp (sitePC initial.rip 48)
  have ca : Cursor initial.rip 45 a := ⟨cursor.loaded,cursor.live,rfl⟩
  have cb : Cursor initial.rip 46 b := ⟨cursor.loaded,cursor.live,rfl⟩
  have cc : Cursor initial.rip 47 c := ⟨cursor.loaded,cursor.live,rfl⟩
  have cd : Cursor initial.rip 48 d := ⟨cursor.loaded,cursor.live,rfl⟩
  have first := move_at (j:=45) entry cursor .rdi .rbx 3 rfl (by decide)
  have second := move_at (j:=46) entry ca .rsi .r12 3 rfl (by decide)
  have third := move_at (j:=47) entry cb .rdx .r13 3 rfl (by decide)
  have fourth := move_at (j:=48) entry cc .rcx .rsp 3 rfl (by decide)
  have fifth := move_at (j:=49) entry cd .r8 .r14 3 rfl (by decide)
  constructor
  · simpa [secondSetup,a,b,c,d,movePC,Regs.get,Regs.set] using
      first.append (second.append (third.append (fourth.append fifth)))
  · exact ⟨cursor.loaded,cursor.live,rfl⟩

theorem second_setup_registers (initial s : Cpu) :
    (secondSetup initial s).regs.rdi = s.regs.rbx ∧
    (secondSetup initial s).regs.rsi = s.regs.r12 ∧
    (secondSetup initial s).regs.rdx = s.regs.r13 ∧
    (secondSetup initial s).regs.rcx = s.regs.rsp ∧
    (secondSetup initial s).regs.r8 = s.regs.r14 ∧
    (secondSetup initial s).regs.rsp = s.regs.rsp := by
  simp [secondSetup,movePC,Regs.set]

/-- The port bytes occupy the caller stack above the child frame and return slot. -/
def portValue (s : Cpu) (n : Nat) : Region := Discv5.EntrySet.X86_64.piece (stack s) 88 n

theorem port_value_valid {g : Grants} {s : Cpu} (entry : Entry g s) {n : Nat}
    (width : n ≤ 8) : (portValue s n).Valid := by
  unfold portValue
  apply Discv5.EntrySet.X86_64.piece_valid (entry.readValid (stack s) (by simp [readRegions]))
  · change 88+n ≤ 160; omega
  · change 88 < 160; decide

theorem port_value_subset {g : Grants} {s : Cpu} (entry : Entry g s) {n : Nat}
    (width : n ≤ 8) : ∀ a, (portValue s n).Contains a → (stack s).Contains a := by
  intro a hit
  exact Discv5.EntrySet.X86_64.piece_subset (entry.readValid (stack s) (by simp [readRegions]))
    (off:=88) (n:=n) (by change 88+n ≤ 160; omega) (by change 88 < 160; decide) hit

theorem child_frame_port_apart {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) {n : Nat} :
    (Discv5.EntrySet.X86_64.stack u).Disjoint (portValue s n) := by
  rw [child_stack_eq sp]
  intro a left right
  have valid := entry.readValid (stack s) (by simp [readRegions])
  change (stack s).base.toNat+160 ≤ 2^64 at valid
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat+80 at left
  change ((stack s).base+88#64).toNat ≤ a.toNat ∧ a.toNat < ((stack s).base+88#64).toNat+n at right
  rw [BitVec.toNat_add] at right
  have small : (stack s).base.toNat+(88#64).toNat < 2^64 := by simp; omega
  rw [Nat.mod_eq_of_lt small] at right
  simp only [BitVec.toNat_ofNat] at right
  omega

theorem table_port_apart {g : Grants} {s : Cpu} (entry : Entry g s) {n : Nat}
    (width : n ≤ 8) : (table s).Disjoint (portValue s n) := by
  intro a tableHit portHit
  exact entry.stackApart (table s) (by simp) a (port_value_subset entry width a portHit) tableHit

theorem second_read_authority {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) {datum : Int × List UInt8} {n : Nat}
    (member : datum ∈ literalBindings) (width : n ≤ 8)
    (tableEq : Discv5.EntrySet.X86_64.table u = table s)
    (keyEq : Discv5.EntrySet.X86_64.keyLoan u = literalRegion s.rip datum)
    (valueEq : Discv5.EntrySet.X86_64.valueLoan u = portValue s n) :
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
    refine ⟨port_value_valid entry width, ?_⟩
    intro a inside
    have hit := port_value_subset entry width a inside
    exact ⟨entry.readGranted _ (by simp [readRegions]) a hit,
      entry.readCanonical _ (by simp [readRegions]) a hit⟩

theorem second_stack_separation {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) {datum : Int × List UInt8} {n : Nat}
    (member : datum ∈ literalBindings)
    (tableEq : Discv5.EntrySet.X86_64.table u = table s)
    (keyEq : Discv5.EntrySet.X86_64.keyLoan u = literalRegion s.rip datum)
    (valueEq : Discv5.EntrySet.X86_64.valueLoan u = portValue s n)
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
  · rw [valueEq]; exact child_frame_port_apart entry sp
  · rw [callerEq]; exact child_frame_apart entry sp (by simp [codeRegions])
  · rw [copyEq]; exact child_frame_apart entry sp (by simp [codeRegions])

theorem second_table_separation {g : Grants} {s u : Cpu} (entry : Entry g s)
    (sp : u.regs.rsp = s.regs.rsp-80#64) {datum : Int × List UInt8} {n : Nat}
    (member : datum ∈ literalBindings) (width : n ≤ 8)
    (tableEq : Discv5.EntrySet.X86_64.table u = table s)
    (keyEq : Discv5.EntrySet.X86_64.keyLoan u = literalRegion s.rip datum)
    (valueEq : Discv5.EntrySet.X86_64.valueLoan u = portValue s n)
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
  · rw [valueEq]; exact table_port_apart entry width
  · rw [callerEq]; exact entry.tableApart _ (by simp [codeRegions])
  · rw [copyEq]; exact entry.tableApart _ (by simp [codeRegions])

theorem PostFrame.entryImage {g : Grants} {s : Cpu} {m : Mem} (frame : PostFrame s m)
    (entry : Entry g s) : Discv5.EntrySet.X86_64.ImageLoaded (entrySetTarget s.rip) m := by
  have equal : Discv5.EntrySet.X86_64.memoryImage (entrySetTarget s.rip) m =
      Discv5.EntrySet.X86_64.memoryImage (entrySetTarget s.rip) s.mem := by
    unfold Discv5.EntrySet.X86_64.memoryImage
    apply List.map_congr_left
    intro j hj
    have inside := Discv5.Bucket.X86_64.offset_in
      (entry.textValid (entryCode s) (by simp [codeRegions])) (List.mem_range.mp hj)
    exact congrArg UInt8.ofBitVec (frame _
      (fun h => entry.stackApart (entryCode s) (by simp [codeRegions]) _ h inside)
      (fun h => entry.tableApart (entryCode s) (by simp [codeRegions]) _ h inside))
  exact equal.trans entry.entryImage

theorem PostFrame.copyImage {g : Grants} {s : Cpu} {m : Mem} (frame : PostFrame s m)
    (entry : Entry g s) :
    Discv5.Copy.X86_64.ImageLoaded (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)) m := by
  have equal : Discv5.Copy.X86_64.memoryImage (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)) m =
      Discv5.Copy.X86_64.memoryImage (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)) s.mem := by
    unfold Discv5.Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro j hj
    have inside := Discv5.Bucket.X86_64.offset_in
      (entry.textValid (copyCode s) (by simp [codeRegions])) (List.mem_range.mp hj)
    exact congrArg UInt8.ofBitVec (frame _
      (fun h => entry.stackApart (copyCode s) (by simp [codeRegions]) _ h inside)
      (fun h => entry.tableApart (copyCode s) (by simp [codeRegions]) _ h inside))
  exact equal.trans entry.copyImage

theorem second_child_ready {g : Grants} {s u : Cpu} (entry : Entry g s)
    (frame : PostFrame s u.mem) (live : u.ms = none)
    (pc : u.rip = entrySetTarget s.rip) (sp : u.regs.rsp = s.regs.rsp-80#64)
    (direction : u.flags.df = false) (pointer : u.regs.rdi = s.regs.rdi)
    {datum : Int × List UInt8} {n : Nat} (member : datum ∈ literalBindings) (fit : n ≤ 8)
    (keyEq : Discv5.EntrySet.X86_64.keyLoan u = literalRegion s.rip datum)
    (valueEq : Discv5.EntrySet.X86_64.valueLoan u = portValue s n)
    (keys : 0 < Discv5.EntrySet.X86_64.keyLength u ∧ Discv5.EntrySet.X86_64.keyLength u ≤ Discv5.EntrySet.keyCapacity)
    (values : Discv5.EntrySet.X86_64.valueLength u ≤ Discv5.EntrySet.valueCapacity)
    (countBound : Discv5.EntrySet.X86_64.count u ≤ Discv5.EntrySet.capacity)
    (slotsValid : ∀ row ∈ Discv5.EntrySet.X86_64.oldEntries u, row.Valid)
    (sorted : (Discv5.EntrySet.X86_64.oldEntries u).Pairwise
      (fun a b => EthLib.Networking.Enr.keyLt a.enrPair.1 b.enrPair.1))
    {i : Site} (site : EntryCall i)
    (returns : Discv5.EntrySet.X86_64.continuation u = sitePC s.rip i+5#64) :
    Discv5.EntrySet.X86_64.Entry g u := by
  have tableEq : Discv5.EntrySet.X86_64.table u = table s := by
    simp [Discv5.EntrySet.X86_64.table,Discv5.EntrySet.X86_64.countAddress,
      Discv5.EntrySet.X86_64.stateAddress,Discv5.SetEndpoint.X86_64.table,pointer]
  obtain ⟨callerEq,copyEq⟩ := child_code_regions pc
  have text := child_text_authority entry pc
  have read := second_read_authority entry sp member fit tableEq keyEq valueEq
  have write := child_write_authority entry sp tableEq
  have stackApart := second_stack_separation entry sp member tableEq keyEq valueEq callerEq copyEq
  have tableApart := second_table_separation entry sp member fit tableEq keyEq valueEq callerEq copyEq
  have target := child_return_target entry site
  have spNat : u.regs.rsp.toNat = s.regs.rsp.toNat - 80 := by
    rw [sp,BitVec.toNat_sub_of_le (by change 80 ≤ s.regs.rsp.toNat; have := entry.stackLower; omega)]
    rfl
  refine {
    live := live
    callerImage := ?_
    copyImage := ?_
    below := ?_
    stackLower := ?_
    stackUpper := ?_
    stackAligned := ?_
    directionClear := direction
    stateValid := ?_
    keys := keys
    values := values
    countBound := ?_
    validSlots := ?_
    ordered := ?_
    textValid := ?_
    textSeparate := text.2
    readValid := ?_
    readGranted := ?_
    readCanonical := ?_
    writeGranted := write
    textGranted := ?_
    stackApart := stackApart
    tableApart := tableApart
    returnOutside := ?_
    returnExecutable := ?_
    returnCanonical := ?_ }
  · rw [pc]; exact frame.entryImage entry
  · rw [pc]; exact frame.copyImage entry
  · rw [pc]; unfold entrySetTarget
    rw [BitVec.toNat_sub_of_le (by change 640 ≤ s.rip.toNat; have := entry.below; omega)]
    change 5232 ≤ s.rip.toNat - 640
    have := entry.below; omega
  · rw [spNat]; have := entry.stackLower; omega
  · rw [spNat]; have := entry.stackUpper; omega
  · rw [spNat]; have lo := entry.stackLower; have aligned := entry.stackAligned; omega
  · simpa [Discv5.EntrySet.X86_64.stateAddress,pointer,Discv5.SetEndpoint.X86_64.stateAddress] using entry.stateValid
  · exact countBound
  · exact slotsValid
  · exact sorted
  · intro r hr; exact (text.1 r hr).1
  · intro r hr; exact (read r hr).1
  · intro r hr a ha; exact ((read r hr).2 a ha).1
  · intro r hr a ha; exact ((read r hr).2 a ha).2
  · intro r hr; exact (text.1 r hr).2
  · intro r hr
    rw [returns]
    apply target.1 r
    simpa [Discv5.EntrySet.X86_64.codeRegions,callerEq,copyEq] using hr
  · rw [returns]; exact target.2.1
  · rw [returns]; exact target.2.2

theorem second_linked_regions (initial s : Cpu)
    (state : s.regs.rbx = initial.regs.rdi)
    (sp : s.regs.rsp = initial.regs.rsp-72#64)
    {datum : Int × List UInt8} (key : s.regs.r12 = (literalRegion initial.rip datum).base)
    (keyLen : s.regs.r13.toNat = datum.2.length) :
    let u := linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip)
    Discv5.EntrySet.X86_64.table u = table initial ∧
    Discv5.EntrySet.X86_64.keyLoan u = literalRegion initial.rip datum ∧
    Discv5.EntrySet.X86_64.valueLoan u = portValue initial s.regs.r14.toNat := by
  simp only [linked,secondSetup,movePC,Regs.set,Discv5.EntrySet.X86_64.table,
    Discv5.EntrySet.X86_64.countAddress,Discv5.EntrySet.X86_64.stateAddress,
    Discv5.EntrySet.X86_64.keyLoan,Discv5.EntrySet.X86_64.keyLength,
    Discv5.EntrySet.X86_64.valueLoan,Discv5.EntrySet.X86_64.valueLength,
    Discv5.SetEndpoint.X86_64.table,portValue,Discv5.EntrySet.X86_64.piece,
    stack,state,sp,key,keyLen]
  refine ⟨trivial, ?_, ?_⟩
  · cases datum; rfl
  · congr 1
    bv_decide

/-- The second native call is ready once the first update's table invariant is established. -/
theorem second_linked_ready {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 44 s) (frame : PostFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (state : s.regs.rbx = initial.regs.rdi)
    (direction : s.flags.df = false) {datum : Int × List UInt8}
    (member : datum ∈ literalBindings) (key : s.regs.r12 = (literalRegion initial.rip datum).base)
    (keyLen : s.regs.r13.toNat = datum.2.length)
    (keyBounds : 0 < datum.2.length ∧ datum.2.length ≤ Discv5.EntrySet.keyCapacity)
    (width : s.regs.r14.toNat ≤ 8)
    (countBound : Discv5.EntrySet.X86_64.count
      (linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip)) ≤ Discv5.EntrySet.capacity)
    (slotsValid : ∀ row ∈ Discv5.EntrySet.X86_64.oldEntries
      (linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip)), row.Valid)
    (sorted : (Discv5.EntrySet.X86_64.oldEntries
      (linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip))).Pairwise
      (fun a b => EthLib.Networking.Enr.keyLt a.enrPair.1 b.enrPair.1)) :
    Discv5.EntrySet.X86_64.Entry g
      (linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip)) := by
  let v := secondSetup initial s
  let u := linked v initial.rip 49 (entrySetTarget initial.rip)
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (second_setup_registers initial s).2.2.2.2.2.trans sp
  have uf : PostFrame initial u.mem := by
    intro a noStack noTable
    change (v.mem.writeN (v.regs.rsp-8#64) (sitePC initial.rip 49+5#64) 8).read a = initial.mem.read a
    rw [Discv5.Bucket.X86_64.writeN_outside]
    · exact frame a noStack noTable
    · intro i hi same
      exact noStack (same.symm ▸ call_slot_in_stack entry vsp i hi)
  have usp : u.regs.rsp = initial.regs.rsp-80#64 := by
    simp only [u,linked,Regs.set,vsp]
    bv_decide
  have ptr : u.regs.rdi = initial.regs.rdi := by simp [u,linked,v,secondSetup,movePC,Regs.set,state]
  have regions := second_linked_regions initial s state sp key keyLen
  apply second_child_ready entry uf (datum:=datum) (n:=s.regs.r14.toNat) (i:=49)
    ?_ rfl usp ?_ ptr member width regions.2.1 regions.2.2 ?_ ?_ countBound slotsValid sorted (by simp [EntryCall])
  · exact linked_return v initial.rip 49 (entrySetTarget initial.rip)
  · simpa [u,linked,v,secondSetup,movePC] using cursor.live
  · simpa [u,linked,v,secondSetup,movePC] using direction
  · simpa [u,linked,v,secondSetup,movePC,Regs.set,Discv5.EntrySet.X86_64.keyLength,keyLen] using keyBounds
  · simp [u,linked,v,secondSetup,movePC,Regs.set,Discv5.EntrySet.X86_64.valueLength]
    change s.regs.r14.toNat ≤ 64
    omega

private theorem list_pair_injective : Function.Injective (List.map Discv5.EntrySet.Entry.enrPair) := by
  intro a b eq
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons h a ih =>
    cases b with
    | nil => simp at eq
    | cons k b =>
      simp only [List.map_cons,List.cons.injEq] at eq
      rw [Discv5.SetEndpoint.enrPair_injective eq.1,ih eq.2]

theorem entry_update_view {g : Grants} {s t : Cpu} (entry : Discv5.EntrySet.X86_64.Entry g s)
    (result : Discv5.EntrySet.X86_64.Result s t) :
    let rows := (Discv5.EntrySet.update (Discv5.EntrySet.X86_64.oldEntries s) (Discv5.EntrySet.X86_64.input s)).2
    t.mem.readSize .q (Discv5.EntrySet.X86_64.countAddress s) = BitVec.ofNat 64 rows.length ∧
      Discv5.EntrySet.X86_64.entries s t.mem rows.length = rows ∧ rows.length ≤ Discv5.EntrySet.capacity ∧
      rows.Pairwise Discv5.SetEndpoint.KeyBefore ∧ ∀ row ∈ rows, row.Valid := by
  have size : (Discv5.EntrySet.X86_64.oldEntries s).length = Discv5.EntrySet.X86_64.count s :=
    by simp [Discv5.EntrySet.X86_64.oldEntries,Discv5.EntrySet.X86_64.entries]
  have bound : (Discv5.EntrySet.X86_64.oldEntries s).length ≤ Discv5.EntrySet.capacity := size ▸ entry.countBound
  exact ⟨result.2.1,list_pair_injective result.2.2.1,
    Discv5.SetEndpoint.update_length bound,Discv5.SetEndpoint.update_sorted entry.ordered,
    Discv5.SetEndpoint.update_valid entry.validSlots (Discv5.EntrySet.X86_64.input_valid entry)⟩

theorem table_slot_byte_same {g : Grants} {s : Cpu} (entry : Entry g s) {old new : Mem}
    (same : ∀ a, (table s).Contains a → new.read a = old.read a)
    {slot off : Nat} (slotFit : slot < Discv5.EntrySet.capacity)
    (offFit : off < Discv5.EntrySet.slotSize) :
    Discv5.EntrySet.X86_64.slotByte s new slot off = Discv5.EntrySet.X86_64.slotByte s old slot off := by
  unfold Discv5.EntrySet.X86_64.slotByte
  apply congrArg UInt8.ofBitVec
  apply same
  have eq : Discv5.EntrySet.X86_64.slotAddress s slot + BitVec.ofNat 64 off =
      (table s).base + BitVec.ofNat 64 (8+slot*96+off) := by
    change Discv5.EntrySet.X86_64.stateAddress s + BitVec.ofNat 64 504 +
      BitVec.ofNat 64 (slot*96) + BitVec.ofNat 64 off =
      Discv5.EntrySet.X86_64.stateAddress s + BitVec.ofNat 64 496 + BitVec.ofNat 64 (8+slot*96+off)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : 504 + slot*96+off = 496+(8+slot*96+off) := by omega
    rw [h]
  rw [eq]
  exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ (by simp [readRegions])) (by
    change 8+slot*96+off < 8+16*96
    change slot < 16 at slotFit
    change off < 96 at offFit
    omega)

theorem table_slot_same {g : Grants} {s : Cpu} (entry : Entry g s) {old new : Mem}
    (same : ∀ a, (table s).Contains a → new.read a = old.read a)
    {j : Nat} (used : j < Discv5.EntrySet.capacity)
    (valid : (Discv5.EntrySet.X86_64.readSlot s old j).Valid) :
    Discv5.EntrySet.X86_64.readSlot s new j = Discv5.EntrySet.X86_64.readSlot s old j := by
  have sameByte : ∀ off < Discv5.EntrySet.slotSize,
      Discv5.EntrySet.X86_64.slotByte s new j off = Discv5.EntrySet.X86_64.slotByte s old j off := by
    intro off fit
    exact table_slot_byte_same entry same used fit
  have keyFit := valid.2.1
  have valFit := valid.2.2
  apply Discv5.EntrySet.X86_64.slot_matches valid
  · rw [sameByte 0 (by decide)]
    change Discv5.EntrySet.X86_64.slotByte s old j 0 = UInt8.ofNat (Discv5.EntrySet.X86_64.readSlot s old j).key.length
    unfold Discv5.EntrySet.X86_64.readSlot
    rw [Discv5.EntrySet.X86_64.byteList_length]
    exact Eq.symm UInt8.ofNat_toNat
  · rw [sameByte 1 (by decide)]
    change Discv5.EntrySet.X86_64.slotByte s old j 1 = UInt8.ofNat (Discv5.EntrySet.X86_64.readSlot s old j).value.length
    unfold Discv5.EntrySet.X86_64.readSlot
    rw [Discv5.EntrySet.X86_64.byteList_length]
    exact Eq.symm UInt8.ofNat_toNat
  · intro k hk
    have fits : Discv5.EntrySet.keyOffset+k < Discv5.EntrySet.slotSize := by
      change 8+k < 96
      change (Discv5.EntrySet.X86_64.readSlot s old j).key.length ≤ 16 at keyFit
      omega
    rw [sameByte _ fits]
    have tagFit : k < (Discv5.EntrySet.X86_64.slotByte s old j 0).toNat := by
      simpa only [Discv5.EntrySet.X86_64.readSlot,Discv5.EntrySet.X86_64.byteList_length] using hk
    exact (Discv5.EntrySet.X86_64.slot_read_at s old j Discv5.EntrySet.keyOffset _ tagFit).symm
  · intro k hk
    have fits : Discv5.EntrySet.valueOffset+k < Discv5.EntrySet.slotSize := by
      change 24+k < 96
      change (Discv5.EntrySet.X86_64.readSlot s old j).value.length ≤ 64 at valFit
      omega
    rw [sameByte _ fits]
    have tagFit : k < (Discv5.EntrySet.X86_64.slotByte s old j 1).toNat := by
      simpa only [Discv5.EntrySet.X86_64.readSlot,Discv5.EntrySet.X86_64.byteList_length] using hk
    exact (Discv5.EntrySet.X86_64.slot_read_at s old j Discv5.EntrySet.valueOffset _ tagFit).symm

theorem table_entries_same {g : Grants} {s : Cpu} (entry : Entry g s) {old new : Mem} {n : Nat}
    (same : ∀ a, (table s).Contains a → new.read a = old.read a)
    (bound : n ≤ Discv5.EntrySet.capacity)
    (valid : ∀ row ∈ Discv5.EntrySet.X86_64.entries s old n, row.Valid) :
    Discv5.EntrySet.X86_64.entries s new n = Discv5.EntrySet.X86_64.entries s old n := by
  unfold Discv5.EntrySet.X86_64.entries
  apply List.map_congr_left
  intro i member
  have fit := List.mem_range.mp member
  have row : (Discv5.EntrySet.X86_64.readSlot s old i).Valid := by
    apply valid
    exact List.mem_map.mpr ⟨i,member,rfl⟩
  exact table_slot_same entry same (by omega) row

theorem retained_table_view {g : Grants} {s u : Cpu} (entry : Entry g s) {old : Mem}
    {rows : List Discv5.EntrySet.Entry} (ptr : u.regs.rdi = s.regs.rdi)
    (same : ∀ a, (table s).Contains a → u.mem.read a = old.read a)
    (countWord : old.readSize .q (Discv5.EntrySet.X86_64.countAddress s) = BitVec.ofNat 64 rows.length)
    (contents : Discv5.EntrySet.X86_64.entries s old rows.length = rows)
    (bound : rows.length ≤ Discv5.EntrySet.capacity)
    (valid : ∀ row ∈ rows, row.Valid) :
    Discv5.EntrySet.X86_64.count u = rows.length ∧
      Discv5.EntrySet.X86_64.oldEntries u = rows := by
  have read : u.mem.readSize .q (Discv5.EntrySet.X86_64.countAddress s) =
      old.readSize .q (Discv5.EntrySet.X86_64.countAddress s) := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    apply same
    exact Discv5.Bucket.X86_64.offset_in (entry.readValid (table s) (by simp [readRegions]))
      (by change i < 8+16*96; omega)
  have countEq : Discv5.EntrySet.X86_64.count u = rows.length := by
    unfold Discv5.EntrySet.X86_64.count Discv5.EntrySet.X86_64.countAddress
    rw [show Discv5.EntrySet.X86_64.stateAddress u = Discv5.EntrySet.X86_64.stateAddress s from ptr,← Discv5.EntrySet.X86_64.countAddress,read,countWord,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound (by decide : Discv5.EntrySet.capacity < 2^64))
  refine ⟨countEq,?_⟩
  unfold Discv5.EntrySet.X86_64.oldEntries
  rw [countEq]
  have sourceValid : ∀ row ∈ Discv5.EntrySet.X86_64.entries s old rows.length, row.Valid := by
    rw [contents]; exact valid
  have equal := table_entries_same entry same bound sourceValid
  have pointers : Discv5.EntrySet.X86_64.entries u u.mem rows.length =
      Discv5.EntrySet.X86_64.entries s u.mem rows.length := by
    simp [Discv5.EntrySet.X86_64.entries,Discv5.EntrySet.X86_64.readSlot,
      Discv5.EntrySet.X86_64.slotByte,Discv5.EntrySet.X86_64.slotAddress,
      Discv5.EntrySet.X86_64.entriesAddress,Discv5.EntrySet.X86_64.stateAddress,ptr]
  exact pointers.trans (equal.trans contents)

/-- A checked first update supplies the invariant needed by the second call. -/
theorem updated_table_invariant {g : Grants} {initial first after u : Cpu}
    (entry : Entry g initial) (ready : Discv5.EntrySet.X86_64.Entry g first)
    (result : Discv5.EntrySet.X86_64.Result first after)
    (firstPtr : first.regs.rdi = initial.regs.rdi) (nextPtr : u.regs.rdi = initial.regs.rdi)
    (same : ∀ a, (table initial).Contains a → u.mem.read a = after.mem.read a) :
    Discv5.EntrySet.X86_64.count u ≤ Discv5.EntrySet.capacity ∧
    (∀ row ∈ Discv5.EntrySet.X86_64.oldEntries u, row.Valid) ∧
    (Discv5.EntrySet.X86_64.oldEntries u).Pairwise
      (fun a b => EthLib.Networking.Enr.keyLt a.enrPair.1 b.enrPair.1) := by
  let rows := (Discv5.EntrySet.update (Discv5.EntrySet.X86_64.oldEntries first)
    (Discv5.EntrySet.X86_64.input first)).2
  have view := entry_update_view ready result
  have countWord : after.mem.readSize .q (Discv5.EntrySet.X86_64.countAddress initial) =
      BitVec.ofNat 64 rows.length := by
    simpa [Discv5.EntrySet.X86_64.countAddress,Discv5.EntrySet.X86_64.stateAddress,firstPtr] using view.1
  have contents : Discv5.EntrySet.X86_64.entries initial after.mem rows.length = rows := by
    have pointers : Discv5.EntrySet.X86_64.entries first after.mem rows.length =
        Discv5.EntrySet.X86_64.entries initial after.mem rows.length := by
      simp [Discv5.EntrySet.X86_64.entries,Discv5.EntrySet.X86_64.readSlot,
        Discv5.EntrySet.X86_64.slotByte,Discv5.EntrySet.X86_64.slotAddress,
        Discv5.EntrySet.X86_64.entriesAddress,Discv5.EntrySet.X86_64.stateAddress,firstPtr]
    exact pointers.symm.trans view.2.1
  have retained := retained_table_view entry nextPtr same countWord contents view.2.2.1 view.2.2.2.2
  exact ⟨retained.1 ▸ view.2.2.1,retained.2 ▸ view.2.2.2.2,retained.2 ▸ view.2.2.2.1⟩

theorem second_ready_after_first {g : Grants} {initial s first after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 44 s) (frame : PostFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (state : s.regs.rbx = initial.regs.rdi)
    (direction : s.flags.df = false) {datum : Int × List UInt8}
    (member : datum ∈ literalBindings) (key : s.regs.r12 = (literalRegion initial.rip datum).base)
    (keyLen : s.regs.r13.toNat = datum.2.length)
    (keyBounds : 0 < datum.2.length ∧ datum.2.length ≤ Discv5.EntrySet.keyCapacity)
    (width : s.regs.r14.toNat ≤ 8)
    (firstReady : Discv5.EntrySet.X86_64.Entry g first)
    (firstResult : Discv5.EntrySet.X86_64.Result first after)
    (firstPtr : first.regs.rdi = initial.regs.rdi)
    (same : ∀ a, (table initial).Contains a →
      (linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip)).mem.read a = after.mem.read a) :
    Discv5.EntrySet.X86_64.Entry g
      (linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip)) := by
  have nextPtr : (linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip)).regs.rdi =
      initial.regs.rdi := by simp [linked,secondSetup,movePC,Regs.set,state]
  have invariant := updated_table_invariant entry firstReady firstResult firstPtr nextPtr same
  exact second_linked_ready entry cursor frame sp state direction member key keyLen keyBounds width
    invariant.1 invariant.2.1 invariant.2.2

theorem second_call_after_first {g : Grants} {initial s first after : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 44 s) (frame : PostFrame initial s.mem)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) (state : s.regs.rbx = initial.regs.rdi)
    (direction : s.flags.df = false) {datum : Int × List UInt8}
    (member : datum ∈ literalBindings) (key : s.regs.r12 = (literalRegion initial.rip datum).base)
    (keyLen : s.regs.r13.toNat = datum.2.length)
    (keyBounds : 0 < datum.2.length ∧ datum.2.length ≤ Discv5.EntrySet.keyCapacity)
    (width : s.regs.r14.toNat ≤ 8)
    (firstReady : Discv5.EntrySet.X86_64.Entry g first)
    (firstResult : Discv5.EntrySet.X86_64.Result first after)
    (firstPtr : first.regs.rdi = initial.regs.rdi)
    (same : ∀ a, (table initial).Contains a →
      (linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip)).mem.read a = after.mem.read a) :
    ∃ (t : Cpu) (child : List Discv5.EntrySet.X86_64.Event),
      Replay g initial.rip (continuation initial) s
        ([44,45,46,47,48].map (marked initial.rip) ++
          [.caller ⟨sitePC initial.rip 49,5,none,some (s.regs.rsp-8#64,8)⟩] ++ child.map Event.entrySet) t ∧
      Discv5.EntrySet.X86_64.Result (linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip)) t ∧
      t.rip = sitePC initial.rip 49+5#64 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ child.length ≤ 6500 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧ t.flags.df = s.flags.df ∧
      Discv5.EntrySet.X86_64.Completed
        (linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip)) t child := by
  obtain ⟨setup,atCall⟩ := second_setup entry cursor
  have ready := second_ready_after_first entry cursor frame sp state direction member key keyLen keyBounds width
    firstReady firstResult firstPtr same
  obtain ⟨t,child,path,result,ret,live,restored,bound,native⟩ :=
    call_entry _root_.X86_64.discv5_entry_set.equal entry atCall (by simp [EntryCall]) ready
  have abi := _root_.X86_64.discv5_entry_set.equal.abi g _ t child ready native
  have effects := _root_.X86_64.discv5_entry_set.equal.effects g _ t child ready native
  refine ⟨t,child,?_,result,ret,live,?_,bound,?_⟩
  · simpa [second_setup_registers] using setup.append path
  · simpa [second_setup_registers] using restored
  · simpa [linked,secondSetup,movePC,Regs.set,and_assoc] using
      And.intro (And.intro abi.2.2.2 effects.1) native

theorem second_linked_table_same {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (sp : s.regs.rsp = initial.regs.rsp-72#64) :
    ∀ a, (table initial).Contains a →
      (linked (secondSetup initial s) initial.rip 49 (entrySetTarget initial.rip)).mem.read a = s.mem.read a := by
  let v := secondSetup initial s
  have vsp : v.regs.rsp = initial.regs.rsp-72#64 := (second_setup_registers initial s).2.2.2.2.2.trans sp
  intro a hit
  have noStack : ¬(stack initial).Contains a := fun inside =>
    entry.stackApart (table initial) (by simp) a inside hit
  change (v.mem.writeN (v.regs.rsp-8#64) (sitePC initial.rip 49+5#64) 8).read a = s.mem.read a
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · rfl
  · intro i hi same
    exact noStack (same.symm ▸ call_slot_in_stack entry vsp i hi)

end Discv5.SetEndpoint.X86_64
