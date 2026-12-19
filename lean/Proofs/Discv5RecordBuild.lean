import Reference.Discv5RecordBuild
import Proofs.Discv5RLPUIntEthLib
import Proofs.Discv5RLPBytesEthLib
import Proofs.Discv5RLPBytes
import Proofs.Discv5RLPHeader

namespace Discv5.RecordBuild
open EthLib.Networking.Enr
open EthLib.Serialization.Rlp
open Discv5.EntrySet (Entry)

theorem pack_size (xs : Bytes) : (pack xs).size = xs.length := by
  simp [pack,ByteArray.size]

theorem pack_append (xs ys : Bytes) : pack (xs ++ ys) = pack xs ++ pack ys := by
  apply ByteArray.ext
  simp [pack]

theorem small_header (n : Nat) (bound : n < 65536) (base : BitVec 64) :
    (RLPHeader.reference (BitVec.ofNat 64 n) base).length =
      if n ≤ 55 then 1 else if n < 256 then 2 else 3 := by
  have fits : (BitVec.ofNat 64 n).toNat = n :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (by omega))
  rw [RLPHeader.reference_length, RLPHeader.lengthBytes_eq_ethlib, fits]
  split
  · rfl
  · have nz : n ≠ 0 := by omega
    rw [EthLib.Base.ByteOrder.byteLength, if_neg nz]
    have u : n.log2 < 16 := (Nat.log2_lt nz).mpr bound
    have l : n.log2 < 8 ↔ n < 256 := Nat.log2_lt nz
    split <;> omega

theorem short_field (xs : Bytes) (small : xs.length < 256) :
    (RLPBytes.reference xs).length ≤ 2 + xs.length := by
  have hdr := small_header xs.length (by omega) 0x80#64
  cases xs with
  | nil => decide +kernel
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [RLPBytes.reference]
      split <;> simp only [List.length_append, List.length_cons,List.length_nil] <;> decide +kernel
    | cons y ys =>
      simp only [RLPBytes.reference,RLPBytes.header,List.length_append,hdr,if_pos small]
      split <;> omega

theorem fields_size (xs : List Entry) (ok : ∀ e ∈ xs, e.Valid) :
    (fields xs).length ≤ 84 * xs.length := by
  induction xs with
  | nil => simp [fields]
  | cons x xs ih =>
    have key : x.key.length ≤ 16 := (ok x (.head _)).2.1
    have value : x.value.length ≤ 64 := (ok x (.head _)).2.2
    have bound (bs : List UInt8) (h : bs.length ≤ 64) : (field bs).length ≤ 2 + bs.length := by
      unfold field
      simpa only [List.length_map] using short_field (bs.map UInt8.toBitVec)
        (by rw [List.length_map]; omega)
    have tail := ih (fun e mem => ok e (.tail _ mem))
    have a := bound _ (show x.key.length ≤ 64 by omega)
    have b := bound _ value
    change (field x.key ++ field x.value ++ fields xs).length ≤ _
    rw [List.length_append,List.length_append,List.length_cons]
    omega

theorem payload_space (x : Input) (ok : x.Valid) : (payload x).length ≤ 1353 := by
  have count : x.entries.length ≤ 16 := ok.1
  have entries := fields_size _ ok.2
  have seq := RLPUInt.reference_bound x.seq.toBitVec
  rw [payload,List.length_append]
  omega

private theorem decode_read {result : Except RlpError ByteArray} {bytes : Bytes}
    (eq : RLPHeader.readEthLib result = .ok bytes) : result = .ok (pack bytes) := by
  cases result with
  | error => contradiction
  | ok array =>
    change Except.ok (ε := RlpError) (array.data.toList.map UInt8.toBitVec) = .ok bytes at eq
    rw [← Except.ok.inj eq]
    congr 1
    apply ByteArray.ext
    simp [pack, List.map_map, Function.comp_def]

theorem bytes_encode (xs : Bytes) (fits : xs.length < 2^64) :
    encode (.bytes (pack xs)) = .ok (pack (RLPBytes.reference xs)) := by
  rw [encode]
  exact decode_read (RLPBytes.ethlib_equivalent xs fits)

private theorem field_encode (xs : List UInt8) (fits : xs.length < 2^64) :
    encode (.bytes ⟨xs.toArray⟩) = .ok (pack (field xs)) := by
  have same : pack (xs.map UInt8.toBitVec) = ⟨xs.toArray⟩ := by
    simp [pack,List.map_map,Function.comp_def]
  rw [← same]
  exact bytes_encode _ (by rw [List.length_map];exact fits)

private theorem seq_encode (seq : UInt64) :
    encode (Codec.toItem seq) = .ok (pack (RLPUInt.reference seq.toBitVec)) :=
  decode_read (RLPUInt.encode_scalar_ethlib seq.toBitVec)

theorem flatten_encode (xs : List Entry) (ok : ∀ e ∈ xs, e.Valid) (acc : ByteArray) :
    joinEncodingsFrom (flatten (xs.map Entry.enrPair)) acc = .ok (acc ++ pack (fields xs)) := by
  induction xs generalizing acc with
  | nil =>
    change Except.ok (ε := RlpError) acc = .ok (acc ++ ByteArray.empty)
    rw [ByteArray.append_empty]
  | cons x xs ih =>
    have key : x.key.length ≤ 16 := (ok x (.head _)).2.1
    have value : x.value.length ≤ 64 := (ok x (.head _)).2.2
    have step := ih (fun e mem => ok e (.tail _ mem))
    rw [List.map_cons,Entry.enrPair,flatten,joinEncodingsFrom,field_encode _ (by omega)]
    simp only [bind,Except.bind]
    rw [joinEncodingsFrom,field_encode _ (by omega)]
    simp only [bind,Except.bind]
    rw [step,show fields (x :: xs) = field x.key ++ field x.value ++ fields xs from rfl,
      pack_append,pack_append,ByteArray.append_assoc,ByteArray.append_assoc,ByteArray.append_assoc]

private theorem list_encode {items : List Item} {xs : Bytes}
    (joined : joinEncodings items = .ok (pack xs)) (bound : xs.length < 2^64) :
    encode (.list items) = .ok (pack (wrap xs)) := by
  have hdr := decode_read (RLPHeader.lengthPrefix_ethlib .list (BitVec.ofNat 64 xs.length))
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at hdr
  rw [encode,joined]
  simp only [bind,Except.bind,pack_size,hdr,wrap,pack_append]
  rfl

theorem content_ethlib (x : Input) (ok : x.Valid) (sig : ByteArray) :
    encode (x.record sig).content = .ok (pack (content x)) := by
  have h := payload_space _ ok
  apply list_encode (xs := payload x) _ (by omega)
  change joinEncodings (Codec.toItem x.seq :: flatten (x.entries.map Entry.enrPair)) = _
  rw [joinEncodings,seq_encode]
  simp only [bind,Except.bind,flatten_encode _ ok.2,payload,pack_append]

theorem signature_size (sig : Bytes) (size : sig.length = 64) :
    (RLPBytes.reference sig).length = 66 := by
  cases sig with
  | nil => contradiction
  | cons b rest =>
    cases rest with
    | nil => simp at size
    | cons c tail =>
      simp only [RLPBytes.reference,List.length_append,size]
      decide +kernel

theorem signed_ethlib (x : Input) (ok : x.Valid) (sig : Bytes) (size : sig.length = 64) :
    (x.record (pack sig)).encode = .ok (pack (signed x sig)) := by
  have h := payload_space _ ok
  unfold Enr.encode
  apply list_encode (xs := RLPBytes.reference sig ++ payload x) _
    (by rw [List.length_append,signature_size sig size];omega)
  change joinEncodings (.bytes (pack sig) :: Codec.toItem x.seq ::
    flatten (x.entries.map Entry.enrPair)) = _
  rw [joinEncodings,bytes_encode sig (by omega)]
  simp only [bind,Except.bind]
  rw [joinEncodingsFrom,seq_encode]
  simp only [bind,Except.bind,flatten_encode _ ok.2,payload,pack_append,ByteArray.append_assoc]

theorem work_space (x : Input) (sig : Bytes) (size : sig.length = 64)
    (early : (payload x).length ≤ 233) :
    (content x).length ≤ 235 ∧ (signed x sig).length ≤ 302 := by
  simp only [content,signed,wrap,List.length_append,signature_size sig size]
  rw [small_header _ (by omega),small_header _ (by omega)]
  constructor <;> split <;> first | omega | split <;> omega

theorem fits_record (x : Input) (ok : x.Valid) (sig : Bytes) (size : sig.length = 64) :
    (signed x sig).length ≤ MAX_RECORD_SIZE ↔ (payload x).length ≤ 231 := by
  have p := payload_space _ ok
  simp only [signed,wrap,List.length_append,signature_size sig size,MAX_RECORD_SIZE]
  rw [small_header _ (by omega)]
  split <;> first | omega | split <;> omega

theorem early_rejection (x : Input) (ok : x.Valid) (sig : Bytes) (size : sig.length = 64)
    (early : (payload x).length > 233) : MAX_RECORD_SIZE < (signed x sig).length :=
  Nat.lt_of_not_ge (fun h => by have := (fits_record x ok sig size).mp h; omega)

end Discv5.RecordBuild
