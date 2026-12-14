import ImportedProofs.Discv5ENRDecode.X86WalkReject

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

variable {wire : ByteArray} {rows : Array Record} {i n : Nat} {key value : Record} {s t : Cpu}
  {m last : Mem} {off : Nat} {flags : Val} {prev : Option Record} {result : Bool}

inductive Emitted (s : Cpu) (off : Nat) (wire : ByteArray) (rows : Array Record) :
    Nat → Nat → Mem → Mem → List (ByteArray × Item) → Prop
  | done {i n m} (finish : rows.size ≤ i) (count : pairCount s m = n) :
      Emitted s off wire rows i n m m []
  | step {i n m mid last pairs} (inside : i < rows.size) (present : i + 1 < rows.size)
      (kind : (recordAt rows i).kind = .bytes) (room : n < 128)
      (accepted : pairAction wire rows i ≠ .reject)
      (writes : Iteration s off wire rows i n m mid)
      (tail : Emitted s off wire rows (nextIndex rows i) (n+1) mid last pairs) :
      Emitted s off wire rows i n m last (rowPair wire rows i :: pairs)

variable {pairs : List (ByteArray × Item)}

theorem PairWalk.emitted (walk : PairWalk s off wire rows i n flags prev m last result)
    (wf : WellFormed rows wire) (good : result = true)
    (view : (childIndices rows i rows.size).map (itemAt rows wire) = flatten pairs) :
    Emitted s off wire rows i n m last pairs := by
  induction walk generalizing pairs with
  | endRows done count =>
    rw [childIndices, if_neg (Nat.not_lt.mpr done), List.map_nil] at view
    cases pairs with
    | nil => exact .done done count
    | cons => contradiction
  | invalid => contradiction
  | @step i n flags prev m mid last result inside ok writes tail ih =>
    rw [ok.uncons wf inside] at view
    cases pairs with
    | nil => contradiction
    | cons p rest =>
      obtain ⟨key, item⟩ := p
      change _ :: _ :: _ = .bytes key :: item :: flatten rest at view
      obtain ⟨head, restView⟩ := List.cons.inj view
      obtain ⟨value, restView⟩ := List.cons.inj restView
      rw [← Item.bytes.inj head, ← value]
      exact .step inside ok.present ok.valid.1 ok.room ok.accepted writes (ih good restView)

theorem Emitted.count (emitted : Emitted s off wire rows i n m last pairs) :
    pairCount s last = n + pairs.length := by
  induction emitted with
  | done _ count => exact count
  | step _ _ _ _ _ _ _ ih => rw [List.length_cons, ih]; omega

theorem PairWalk.success (walk : PairWalk s off wire rows 3 0 0 none m last true)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) (bounded : wire.size ≤ 300) :
    ∃ record point, RequiredRecord wire rows record point ∧
      Emitted s off wire rows 3 0 m last record.pairs ∧ pairCount s last = record.pairs.length := by
  obtain ⟨record, point, req⟩ := walk.record parsed shape bounded
  have view := (Portable.checkedRecordNativeView parsed req.decoded req.size).2
  have output := walk.emitted (Discv5.RLPDecode.canonical_table parsed).1 rfl view
  exact ⟨record, point, req, output, by simpa using output.count⟩

end Discv5.ENRDecode.X86_64
