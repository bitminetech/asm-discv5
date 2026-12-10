import Proofs.Discv5SetEndpointARM64UDP
import Proofs.Discv5SetEndpointABI

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.EntrySet.ARM64 (piece)
open Discv5.Bucket.ARM64 (offset_in read64_same)

set_option maxRecDepth 10500
set_option maxHeartbeats 2300000

def portRow (initial : State) (v6 : Bool) : Discv5.EntrySet.Entry :=
  let key := if v6 then EthLib.Networking.Enr.KEY_UDP6 else EthLib.Networking.Enr.KEY_UDP
  ⟨key.data.toList,abiPortBytes (port initial)⟩

theorem udp_pair {initial before s : State} (entry : Entry initial) {v6 : Bool}
    (stored : StoredPort initial before s v6) (nonzero : port initial ≠ 0#64) :
    Discv5.EntrySet.ARM64.input (udpLinked initial s) = portRow initial v6 := by
  have args := udp_registers stored
  let datum := if v6 then literalBindings[3]! else literalBindings[1]!
  have known : datum ∈ literalBindings := by cases v6 <;> decide
  have key : (portRow initial v6).key = datum.2 := by cases v6 <;> rfl
  have framed := stored.frame.literalBytes entry datum known
  have pointed : literalRegion initial.pc datum = udpKey initial v6 := rfl
  rw [pointed,← key] at framed
  unfold Discv5.EntrySet.ARM64.input
  rw [args.2.1,args.2.2]
  have keyOK : Discv5.EntrySet.ARM64.readBytes (udpLinked initial s).mem
      (udpKey initial v6).base (udpKey initial v6).size = (portRow initial v6).key := framed
  rw [keyOK]
  apply congrArg (fun value => (⟨(portRow initial v6).key,value⟩ : Discv5.EntrySet.Entry))
  change (Discv5.Copy.ARM64.readBytes s.mem (portBuffer initial).base (portBuffer initial).size).map
    (fun b => UInt8.ofNat b.toNat) = _
  rw [copy_read_eq,stored.readback]
  have expected := abi_port_store (port initial) nonzero
  change (portRow initial v6).value.map UInt8.toBitVec = portBytes initial at expected
  rw [← expected,List.map_map]
  simp only [Function.comp_def,UInt8.ofNat_toNat,UInt8.toNat_toBitVec]
  cases v6 <;> simp [portRow]

theorem retained_rows {initial before s : State} (entry : Entry initial) {v6 : Bool}
    (ip : IPDone initial before v6) (stored : StoredPort initial before s v6) :
    Discv5.EntrySet.ARM64.count (udpLinked initial s) = (afterAddress initial v6).2.length ∧
    Discv5.EntrySet.ARM64.oldEntries (udpLinked initial s) = (afterAddress initial v6).2 := by
  let u := udpLinked initial s
  let rows := (afterAddress initial v6).2
  have ptr : u.readReg64 .x0 = initial.readReg64 .x0 := (udp_registers stored).1
  have addr : Discv5.EntrySet.ARM64.countAddress u = Discv5.EntrySet.ARM64.countAddress initial := by
    unfold Discv5.EntrySet.ARM64.countAddress Discv5.EntrySet.ARM64.stateAddress
    rw [ptr]
  have same (a : Address) (there : (table initial).Contains a) : u.mem.cells a = before.mem.cells a := by
    change s.mem.cells a = before.mem.cells a
    rw [stored.mem]
    apply written_at_port entry
    intro hit
    exact entry.stackApart (table initial) (by simp) a (port_buffer_stack entry hit) there
  have bound : rows.length ≤ Discv5.EntrySet.capacity := by
    have initialLen : (Discv5.EntrySet.ARM64.oldEntries initial).length = Discv5.EntrySet.ARM64.count initial :=
      by simp [Discv5.EntrySet.ARM64.oldEntries,Discv5.EntrySet.ARM64.entries]
    exact update_length (fresh:=addressRow initial v6) (initialLen ▸ entry.countBound)
  have countEq : Discv5.EntrySet.ARM64.count u = rows.length := by
    unfold Discv5.EntrySet.ARM64.count
    rw [addr]
    have read : u.mem.read64 (Discv5.EntrySet.ARM64.countAddress initial) =
        before.mem.read64 (Discv5.EntrySet.ARM64.countAddress initial) := by
      apply read64_same
      intro j hj
      exact same _ (offset_in (entry.readValid (table initial) (by simp [readRegions]))
        (by change j<1544; omega))
    rw [read,ip.countWord,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound (by decide : Discv5.EntrySet.capacity < 2^64))
  refine ⟨countEq,?_⟩
  unfold Discv5.EntrySet.ARM64.oldEntries
  rw [countEq,entries_ptr_eq ptr]
  have slotsValid : ∀ row ∈ Discv5.EntrySet.ARM64.entries initial before.mem rows.length, row.Valid := by
    rw [ip.tableContents]
    exact update_valid entry.slotsValid (by
      unfold Discv5.EntrySet.Entry.Valid addressRow
      cases v6 <;> simp [EthLib.Networking.Enr.KEY_IP,EthLib.Networking.Enr.KEY_IP6,
        Discv5.EntrySet.keyCapacity,Discv5.EntrySet.valueCapacity])
  exact (table_entries_eq entry bound slotsValid same).trans ip.tableContents

theorem udp_entry {initial before s : State} (entry : Entry initial) {v6 : Bool}
    (ip : IPDone initial before v6) (stored : StoredPort initial before s v6) :
    Discv5.EntrySet.ARM64.Entry (udpLinked initial s) := by
  let u := udpLinked initial s
  have args := udp_registers stored
  have old := retained_rows entry ip stored
  have ipValid : (addressRow initial v6).Valid := by
    unfold Discv5.EntrySet.Entry.Valid addressRow
    cases v6 <;> simp [EthLib.Networking.Enr.KEY_IP,EthLib.Networking.Enr.KEY_IP6,
      Discv5.EntrySet.keyCapacity,Discv5.EntrySet.valueCapacity]
  have initialLen : (Discv5.EntrySet.ARM64.oldEntries initial).length = Discv5.EntrySet.ARM64.count initial :=
    by simp [Discv5.EntrySet.ARM64.oldEntries,Discv5.EntrySet.ARM64.entries]
  have ready : TableReady initial u := {
    running := stored.cursor.running
    outerFrame := stored.frame
    pc := rfl
    sp := stored.sp
    tablePointer := args.1
    link := ⟨49,Or.inr (Or.inr rfl),rfl⟩
    tableReadable := stored.tableReadable
    stackReadable := stored.stackReadable
    countBound := old.1.symm ▸ update_length (fresh:=addressRow initial v6) (initialLen ▸ entry.countBound)
    slotsValid := old.2.symm ▸ update_valid entry.slotsValid ipValid
    sorted := old.2.symm ▸ update_sorted entry.sorted
  }
  have key := udp_key_grant entry stored
  have value := udp_value_grant entry stored
  rw [← args.2.1] at key
  rw [← args.2.2] at value
  have keySize : Discv5.EntrySet.ARM64.keyLength u = (udpKey initial v6).size := congrArg Region.size args.2.1
  have valSize : Discv5.EntrySet.ARM64.valueLength u = (portBuffer initial).size := congrArg Region.size args.2.2
  apply table_entry_for entry ready key value
  · rw [keySize]
    cases v6
    · change 0<3 ∧ 3≤16
      decide
    · change 0<4 ∧ 4≤16
      decide
  · rw [valSize]
    exact Nat.le_trans (port_width_bounds (port initial).toNat).2 (by decide : 2≤64)

end Discv5.SetEndpoint.ARM64
