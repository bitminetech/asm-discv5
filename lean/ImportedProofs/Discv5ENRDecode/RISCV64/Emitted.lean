import ImportedProofs.Discv5ENRDecode.RISCV64.ParsedScan

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)
open Crypto.Reference (ByteList)

variable {wire : ByteArray} {rows : Array Record} {i n : Nat} {key value : Record} {s t : CPU}
  {m last : Memory} {flags count : Addr} {prev : Option Record} {result : Bool} {input : ByteList}

inductive Emitted (s : CPU) (input : ByteList) (rows : Array Record) :
    Nat → Nat → Memory → Memory → List (ByteArray × Item) → Prop
  | done {i n m} (finish : rows.size ≤ i) : Emitted s input rows i n m m []
  | step {i n m mid last pairs} (inside : i < rows.size) (present : i+1 < rows.size)
      (kind : (recordAt rows i).kind = .bytes) (room : n < 128)
      (accepted : pairAction input rows i ≠ .reject)
      (writes : Iteration s input rows i n (savedLength s m (recordAt rows i)) mid)
      (tail : Emitted s input rows (nextIndex rows i) (n+1) mid last pairs) :
      Emitted s input rows i n m last (rowPair input.bytes rows i :: pairs)

variable {pairs : List (ByteArray × Item)}

theorem PairWalk.emitted (walk : PairWalk s input rows i n flags prev m last count result)
    (wf : WellFormed rows input.bytes) (good : result = true)
    (view : (childIndices rows i rows.size).map (itemAt rows input.bytes) = flatten pairs) :
    Emitted s input rows i n m last pairs ∧ count = BitVec.ofNat 64 (n + pairs.length) := by
  induction walk generalizing pairs with
  | endRows done =>
    rw [childIndices, if_neg (Nat.not_lt.mpr done), List.map_nil] at view
    cases pairs with
    | nil => exact ⟨.done done, rfl⟩
    | cons => contradiction
  | invalid => contradiction
  | @step i n flags prev m mid last count result inside ok writes tail ih =>
    rw [ok.uncons wf inside] at view
    cases pairs with
    | nil => contradiction
    | cons p rest =>
      obtain ⟨key, item⟩ := p
      change _ :: _ :: _ = .bytes key :: item :: flatten rest at view
      obtain ⟨head, restView⟩ := List.cons.inj view
      obtain ⟨value, restView⟩ := List.cons.inj restView
      rw [← Item.bytes.inj head, ← value]
      obtain ⟨em, eq⟩ := ih good restView
      exact ⟨.step inside ok.present ok.valid.1 ok.room ok.accepted writes em,
        by rw [List.length_cons, eq, show n+1+rest.length = n+(rest.length+1) by omega]⟩

theorem Scanned.emitted {linked : LinkedImage} {u v : CPU}
    (scan : Scanned linked s u v input rows)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows) :
    ∃ record point, RequiredRecord input.bytes rows record point ∧
      Emitted s input rows 3 0 (scanMemory s input rows (savedSignature s u.mem)) v.mem record.pairs ∧
      v.reg 25#5 = BitVec.ofNat 64 record.pairs.length := by
  obtain ⟨record, point, req⟩ := scan.required
  have view := (Portable.checkedRecordNativeView parsed req.decoded req.size).2
  obtain ⟨output, total⟩ := scan.walk.emitted (Discv5.RLPDecode.canonical_table parsed).1 rfl view
  rw [Nat.zero_add] at total
  exact ⟨record, point, req, output, total⟩

end Discv5.ENRDecode.RISCV64
