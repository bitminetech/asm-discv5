import Proofs.Discv5SetEndpointARM64IP
import Proofs.Discv5EntrySetARM64Readback

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read64_same)
open Discv5.EntrySet.ARM64 (readBytes_length read_at)

set_option maxRecDepth 10000
set_option maxHeartbeats 1900000

theorem slot_in_table {s : State} (entry : Entry s) {i off : Nat}
    (fits : i < Discv5.EntrySet.capacity) (inside : off < Discv5.EntrySet.slotSize) :
    (table s).Contains (Discv5.EntrySet.ARM64.slotAddress s i + BitVec.ofNat 64 off) := by
  have equal : Discv5.EntrySet.ARM64.slotAddress s i+BitVec.ofNat 64 off =
      (table s).base+BitVec.ofNat 64 (8+96*i+off) := by
    unfold Discv5.EntrySet.ARM64.slotAddress Discv5.EntrySet.ARM64.tableAddress table
      Discv5.EntrySet.ARM64.table Discv5.EntrySet.ARM64.countAddress
    simp only [BitVec.add_assoc,← BitVec.ofNat_add]
    have indexes : Discv5.EntrySet.entriesOffset+Discv5.EntrySet.slotSize*i+off =
        Discv5.EntrySet.countOffset+(8+96*i+off) := by
      unfold Discv5.EntrySet.entriesOffset Discv5.EntrySet.slotSize Discv5.EntrySet.countOffset
      omega
    rw [indexes]
  rw [equal]
  have valid := entry.readValid (table s) (by simp [readRegions])
  have h : 8+96*i+off < (table s).size := by
    change i < 16 at fits
    change off < 96 at inside
    change 8+96*i+off < 1544
    omega
  exact offset_in valid h

theorem StackFrame.tableCells {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s)
    {a : Address} (there : (table s).Contains a) : m.cells a=s.mem.cells a :=
  frame.outside _ (fun h => entry.stackApart (table s) (by simp) _ h there)

theorem StackFrame.countWord {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s) :
    m.read64 (Discv5.EntrySet.ARM64.countAddress s) = s.mem.read64 (Discv5.EntrySet.ARM64.countAddress s) := by
  apply read64_same
  intro i hi
  apply frame.tableCells entry
  have valid := entry.readValid (table s) (by simp [readRegions])
  exact offset_in valid (by change i<1544; omega)

theorem table_byte_eq {s : State} {old m : Memory} (entry : Entry s)
    (same : ∀ a, (table s).Contains a → m.cells a = old.cells a)
    {i off : Nat} (fit : i < Discv5.EntrySet.capacity) (within : off < Discv5.EntrySet.slotSize) :
    Discv5.EntrySet.ARM64.oldByte s m i off = Discv5.EntrySet.ARM64.oldByte s old i off := by
  unfold Discv5.EntrySet.ARM64.oldByte Memory.read8
  rw [same _ (slot_in_table entry fit within)]

theorem table_payload_eq {s : State} {old m : Memory} (entry : Entry s)
    (same : ∀ a, (table s).Contains a → m.cells a = old.cells a)
    {i off n : Nat} (fit : i < Discv5.EntrySet.capacity) (bounds : off+n ≤ Discv5.EntrySet.slotSize) :
    Discv5.EntrySet.ARM64.readBytes m (Discv5.EntrySet.ARM64.slotAddress s i+BitVec.ofNat 64 off) n =
      Discv5.EntrySet.ARM64.readBytes old (Discv5.EntrySet.ARM64.slotAddress s i+BitVec.ofNat 64 off) n := by
  apply List.ext_getElem
  · rw [readBytes_length,readBytes_length]
  · intro j hl hr
    have within : j<n := by rwa [readBytes_length] at hl
    apply UInt8.toBitVec_inj.mp
    rw [read_at _ _ _ _ within,read_at _ _ _ _ within,BitVec.add_assoc,← BitVec.ofNat_add]
    unfold Memory.read8
    rw [same _ (slot_in_table entry fit (by omega : off+j < Discv5.EntrySet.slotSize))]

theorem stack_byte_eq {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s)
    {i off : Nat} (fit : i < Discv5.EntrySet.capacity) (within : off < Discv5.EntrySet.slotSize) :
    Discv5.EntrySet.ARM64.oldByte s m i off = Discv5.EntrySet.ARM64.oldByte s s.mem i off :=
  table_byte_eq entry (fun _ h => frame.tableCells entry h) fit within

theorem stack_payload_eq {s : State} {m : Memory} (frame : StackFrame s m) (entry : Entry s)
    {i off n : Nat} (fit : i < Discv5.EntrySet.capacity) (bounds : off+n ≤ Discv5.EntrySet.slotSize) :
    Discv5.EntrySet.ARM64.readBytes m (Discv5.EntrySet.ARM64.slotAddress s i+BitVec.ofNat 64 off) n =
      Discv5.EntrySet.ARM64.readBytes s.mem (Discv5.EntrySet.ARM64.slotAddress s i+BitVec.ofNat 64 off) n :=
  table_payload_eq entry (fun _ h => frame.tableCells entry h) fit bounds

theorem stack_old_entries {s u : State} (entry : Entry s) (frame : StackFrame s u.mem)
    (samePtr : u.readReg64 .x0 = s.readReg64 .x0) :
    Discv5.EntrySet.ARM64.count u = Discv5.EntrySet.ARM64.count s ∧
    Discv5.EntrySet.ARM64.oldEntries u = Discv5.EntrySet.ARM64.oldEntries s := by
  have countAddr : Discv5.EntrySet.ARM64.countAddress u = Discv5.EntrySet.ARM64.countAddress s := by
    simp [Discv5.EntrySet.ARM64.countAddress,Discv5.EntrySet.ARM64.stateAddress,samePtr]
  have sameCount : Discv5.EntrySet.ARM64.count u = Discv5.EntrySet.ARM64.count s := by
    unfold Discv5.EntrySet.ARM64.count
    rw [countAddr,frame.countWord entry]
  refine ⟨sameCount,?_⟩
  unfold Discv5.EntrySet.ARM64.oldEntries Discv5.EntrySet.ARM64.entries
  rw [sameCount]
  apply List.map_inj_left.mpr
  intro i member
  have hi := List.mem_range.mp member
  have fit := Nat.lt_of_lt_of_le hi entry.countBound
  have addresses : Discv5.EntrySet.ARM64.slotAddress u i = Discv5.EntrySet.ARM64.slotAddress s i := by
    simp [Discv5.EntrySet.ARM64.slotAddress,Discv5.EntrySet.ARM64.tableAddress,
      Discv5.EntrySet.ARM64.stateAddress,samePtr]
  have valid := entry.slotsValid (Discv5.EntrySet.ARM64.readSlot s s.mem i)
    (List.mem_map.mpr ⟨i,member,rfl⟩)
  have keyLimit : (Discv5.EntrySet.ARM64.oldByte s s.mem i 0).toNat ≤ Discv5.EntrySet.keyCapacity := by
    have bounded := valid.2.1
    simpa only [Discv5.EntrySet.ARM64.readSlot,readBytes_length] using bounded
  have valueLimit : (Discv5.EntrySet.ARM64.oldByte s s.mem i 1).toNat ≤ Discv5.EntrySet.valueCapacity := by
    have bounded := valid.2.2
    simpa only [Discv5.EntrySet.ARM64.readSlot,readBytes_length] using bounded
  unfold Discv5.EntrySet.ARM64.readSlot
  have tag (off : Nat) : Discv5.EntrySet.ARM64.oldByte u u.mem i off = Discv5.EntrySet.ARM64.oldByte s u.mem i off := by
    unfold Discv5.EntrySet.ARM64.oldByte
    rw [addresses]
  rw [tag 0,tag 1,stack_byte_eq frame entry fit (by decide : 0<Discv5.EntrySet.slotSize),
    stack_byte_eq frame entry fit (by decide : 1<Discv5.EntrySet.slotSize),addresses]
  rw [stack_payload_eq frame entry fit (by
    change 8+(Discv5.EntrySet.ARM64.oldByte s s.mem i 0).toNat ≤ 96
    change (Discv5.EntrySet.ARM64.oldByte s s.mem i 0).toNat ≤ 16 at keyLimit
    omega),
    stack_payload_eq frame entry fit (by
    change 24+(Discv5.EntrySet.ARM64.oldByte s s.mem i 1).toNat ≤ 96
    change (Discv5.EntrySet.ARM64.oldByte s s.mem i 1).toNat ≤ 64 at valueLimit
    omega)]


def addressRow (s : State) (v6 : Bool) : Discv5.EntrySet.Entry :=
  if v6 then ⟨EthLib.Networking.Enr.KEY_IP6.data.toList,(ipBytes s 16).toArray.toList⟩
  else ⟨EthLib.Networking.Enr.KEY_IP.data.toList,(ipBytes s 4).toArray.toList⟩

theorem address_row {s : State} (entry : Entry s) (v6 : Bool) :
    Discv5.EntrySet.ARM64.input (ipLinked s v6) = addressRow s v6 := by
  have frame : Frame s (ipLinked s v6).mem := Frame.fromStack (spilled_frame entry 6 (by decide))
  have regs := ip_registers s v6
  unfold Discv5.EntrySet.ARM64.input
  rw [regs.2.1,regs.2.2]
  let binding := if v6 then literalBindings[2]! else literalBindings[0]!
  have present : binding ∈ literalBindings := by cases v6 <;> decide
  have keyBytes : binding.2 = (addressRow s v6).key := by cases v6 <;> rfl
  have keyRegion : ipKey s v6 = literalRegion s.pc binding := rfl
  have bytes : Discv5.EntrySet.ARM64.readBytes (ipLinked s v6).mem (ipKey s v6).base (ipKey s v6).size =
      (addressRow s v6).key := by
    rw [keyRegion,← keyBytes]
    apply List.ext_getElem
    · rw [readBytes_length]
      rfl
    · intro i hi bound
      apply UInt8.toBitVec_inj.mp
      have fit : i < (literalRegion s.pc binding).size := bound
      rw [read_at _ _ _ _ fit]
      have loaded := entry.constants binding present i bound
      have ix := frame.stable entry (r:=literalRegion s.pc binding)
        (a:=(literalRegion s.pc binding).base+BitVec.ofNat 64 i)
        (by have : literalRegion s.pc binding ∈ literals s := List.mem_map.mpr ⟨_,present,rfl⟩; simp [this])
        (by have : literalRegion s.pc binding ∈ literals s := List.mem_map.mpr ⟨_,present,rfl⟩; simp [this])
      have known := (ip_key_grant entry v6).valid
      rw [keyRegion] at known
      have point := offset_in known bound
      unfold Memory.read8 at loaded ⊢
      rw [ix point,loaded]
      simp only [getElem!_pos,bound]
  have payload (n : Nat) (fits : n ≤ 16) :
      Discv5.EntrySet.ARM64.readBytes (ipLinked s v6).mem ((endpointRegion s).base+16#64) n =
        (ipBytes s n).toArray.toList := by
    apply List.ext_getElem
    · rw [readBytes_length]
      simp
    · intro i hi bound
      have atByte : i<n := by rwa [readBytes_length] at hi
      apply UInt8.toBitVec_inj.mp
      rw [read_at _ _ _ _ atByte]
      have safe := entry.readValid (endpointRegion s) (by simp [readRegions])
      have point : (endpointRegion s).Contains ((endpointRegion s).base+16#64+BitVec.ofNat 64 i) := by
        rw [BitVec.add_assoc,show 16#64 = BitVec.ofNat 64 16 from rfl,← BitVec.ofNat_add]
        exact offset_in safe (by change 16+i<32; omega)
      have stable := frame.stable entry (r:=endpointRegion s) (by simp) (by simp) point
      simp only [ipBytes,List.toList_toArray,List.getElem_map,List.getElem_range,UInt8.toBitVec_ofBitVec]
      unfold Memory.read8
      rw [stable]
  rw [bytes]
  cases v6
  · exact congrArg (fun value => (⟨(addressRow s false).key,value⟩ : Discv5.EntrySet.Entry)) (payload 4 (by decide))
  · exact congrArg (fun value => (⟨(addressRow s true).key,value⟩ : Discv5.EntrySet.Entry)) (payload 16 (by decide))


theorem table_entries_eq {s : State} (entry : Entry s) {old new : Memory} {n : Nat}
    (countBound : n ≤ Discv5.EntrySet.capacity)
    (valid : ∀ row ∈ Discv5.EntrySet.ARM64.entries s old n, row.Valid)
    (same : ∀ a, (table s).Contains a → new.cells a = old.cells a) :
    Discv5.EntrySet.ARM64.entries s new n = Discv5.EntrySet.ARM64.entries s old n := by
  unfold Discv5.EntrySet.ARM64.entries
  apply List.map_inj_left.mpr
  intro i member
  have fit := Nat.lt_of_lt_of_le (List.mem_range.mp member) countBound
  have row := valid (Discv5.EntrySet.ARM64.readSlot s old i) (List.mem_map.mpr ⟨i,member,rfl⟩)
  have keyFits : (Discv5.EntrySet.ARM64.oldByte s old i 0).toNat ≤ 16 :=
    (by simpa only [Discv5.EntrySet.ARM64.readSlot,readBytes_length] using row.2.1)
  have valueFits : (Discv5.EntrySet.ARM64.oldByte s old i 1).toNat ≤ 64 :=
    (by simpa only [Discv5.EntrySet.ARM64.readSlot,readBytes_length] using row.2.2)
  unfold Discv5.EntrySet.ARM64.readSlot
  rw [table_byte_eq entry same fit (by decide : 0<Discv5.EntrySet.slotSize),
    table_byte_eq entry same fit (by decide : 1<Discv5.EntrySet.slotSize)]
  rw [table_payload_eq entry same fit (by change 8+(Discv5.EntrySet.ARM64.oldByte s old i 0).toNat≤96; omega),
    table_payload_eq entry same fit (by change 24+(Discv5.EntrySet.ARM64.oldByte s old i 1).toNat≤96; omega)]

theorem entries_ptr_eq {s u : State} (ptr : u.readReg64 .x0 = s.readReg64 .x0) (m : Memory) (n : Nat) :
    Discv5.EntrySet.ARM64.entries u m n = Discv5.EntrySet.ARM64.entries s m n := by
  unfold Discv5.EntrySet.ARM64.entries
  apply List.map_inj_left.mpr
  intro i _
  simp only [Discv5.EntrySet.ARM64.readSlot,Discv5.EntrySet.ARM64.oldByte,
    Discv5.EntrySet.ARM64.slotAddress,Discv5.EntrySet.ARM64.tableAddress,Discv5.EntrySet.ARM64.stateAddress,ptr]


theorem Frame.literalBytes {s : State} {m : Memory} (frame : Frame s m) (entry : Entry s)
    (datum : Int × List UInt8) (present : datum ∈ literalBindings) :
    Discv5.EntrySet.ARM64.readBytes m (literalRegion s.pc datum).base (literalRegion s.pc datum).size = datum.2 := by
  let r := literalRegion s.pc datum
  have member : r ∈ literals s := List.mem_map.mpr ⟨datum,present,rfl⟩
  have safe := entry.readValid r (by simp [readRegions,member])
  apply List.ext_getElem
  · rw [readBytes_length]
    rfl
  · intro i _ bound
    apply UInt8.toBitVec_inj.mp
    have fit : i < r.size := bound
    rw [read_at _ _ _ _ fit]
    have loaded := entry.constants datum present i bound
    have same := frame.stable entry (r:=r) (by simp [member]) (by simp [member]) (offset_in safe fit)
    unfold Memory.read8 at loaded ⊢
    rw [same,loaded]
    simp only [getElem!_pos,bound]

theorem copy_read_eq (m : Memory) (a : Address) (n : Nat) :
    Discv5.Copy.ARM64.readBytes m a n = m.readBytes a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Discv5.Copy.ARM64.readBytes Memory.readBytes
    change _ :: Discv5.Copy.ARM64.readBytes m (a+1#64) n = _
    rw [ih]

end Discv5.SetEndpoint.ARM64
