import ImportedProofs.Discv5ENRDecode.X86SequenceReference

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

open EthLib.Networking.Enr (readPairs MAX_RECORD_SIZE)
open EthLib.Serialization.Rlp (Codec RlpError decode)

structure RequiredRecord (wire : ByteArray) (rows : Array Record) (record : Enr) (point : ByteArray) : Prop where
  signature : record.signature = wireRowBytes wire (recordAt rows 1)
  size : record.signature.size = 64
  seq : record.seq = UInt64.ofNat (sequenceNumber wire rows)
  count : record.pairs.length ≤ 128
  ordered : checkKeys record.pairs = .ok ()
  decoded : EthLib.Networking.Enr.decode wire = .ok record
  identity : record.get KEY_ID = some (.bytes schemeV4)
  publicKey : record.get keySecp256k1 = some (.bytes point)
  length : point.size = 33

theorem PairWalk.record (walk : PairWalk s off wire rows 3 0 0 none m last true)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) (bounded : wire.size ≤ 300) :
    ∃ record point, RequiredRecord wire rows record point := by
  obtain ⟨wf, tree⟩ := Discv5.RLPDecode.canonical_table parsed
  obtain ⟨pairs, read, count, check, mask, _⟩ := walk.read wf rfl (by decide)
  obtain ⟨rootList, ⟨first, sigBytes, sigSize⟩, seqShape⟩ := shape
  have second := seqShape.1.1
  have one := (wf.record 1 first).2.2
  have two := (wf.record 2 second).2.2
  rw [sigBytes] at one
  rw [seqShape.1.2] at two
  let signature := wireRowBytes wire (recordAt rows 1)
  have size : signature.size = 64 := (bytes_len one.2).trans sigSize
  have items : decode wire = .ok (.list (.bytes signature :: itemAt rows wire 2 ::
      (childIndices rows 3 rows.size).map (itemAt rows wire))) := by
    rw [tree, itemAt.eq_def, dif_pos wf.nonempty]
    simp only [rootList, List.map_subtype, List.unattach_attach, childrenOf, wf.root, Nat.zero_add]
    rw [childIndices, if_pos first, one.1, Nat.max_self]
    change Except.ok (Item.list ((itemAt rows wire 1) :: _)) = _
    rw [wireRowBytes_item first sigBytes, childIndices, if_pos second, two.1, Nat.max_self]
    rfl
  let record : Enr := ⟨signature, UInt64.ofNat (sequenceNumber wire rows), pairs⟩
  have maskOK : recordRequiredMask record.pairs = 3#64 := by
    change 0#64 ||| recordRequiredMask pairs = 3#64 at mask
    rw [BitVec.zero_or] at mask
    exact mask
  obtain ⟨id, point, secp, pointSize⟩ := (recordRequiredMask_complete record check).mp maskOK
  have member : (KEY_ID, Item.bytes schemeV4) ∈ record.pairs := by
    unfold Enr.get at id
    exact (pairLookup (checkKeys_pairwise check)).mp id
  have someId : pairs.any (·.1 = KEY_ID) = true :=
    List.any_eq_true.mpr ⟨(KEY_ID, Item.bytes schemeV4), member, by simp⟩
  rw [Nat.zero_add] at count
  refine ⟨record, point, rfl, size, rfl, count, check, ?_, id, secp, pointSize⟩
  have seq := sequence_ofTable wf seqShape
  have fits : ¬ MAX_RECORD_SIZE < wire.size := Nat.not_lt.mpr bounded
  unfold EthLib.Networking.Enr.decode
  simp only [fits, if_false, bind, Except.bind, items, Except.mapError, seq, read, check, record,
    pure, Except.pure, someId, if_true]

end Discv5.ENRDecode.X86_64
