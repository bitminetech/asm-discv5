import ImportedProofs.Discv5ENRDecode.RISCV64.WalkAccept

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

theorem PairWalk.reject (walk : PairWalk s input rows 3 0 0 none m last count false)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    {capacity : Nat} (enough : 10240 ≤ capacity) :
    reference capacity input.bytes = .invalidRecord := by
  unfold reference referenceUsing
  rw [if_neg (Nat.not_lt.mpr enough)]
  cases decoded : EthLib.Networking.Enr.decode input.bytes with
  | error _ => rfl
  | ok record =>
    change (match checkV4 record with | none => Outcome.invalidRecord | some r => Outcome.checked r) =
      Outcome.invalidRecord
    cases checked : checkV4 record with
    | none => rfl
    | some verified =>
      obtain ⟨_, sig, count, id, secp, size⟩ := checkV4Using_checked checked
      obtain ⟨_, view⟩ := Portable.checkedRecordNativeView parsed decoded sig
      have ordered := (decodedRecordShapeAndSequence decoded).2.2.2
      have wf := (Discv5.RLPDecode.canonical_table parsed).1
      have mask := (recordRequiredMask_complete record ordered).mpr ⟨id, _, secp, size⟩
      have checkedTail : CheckedTail input.bytes rows record 3 0 0 none record.pairs :=
        ⟨view, checkKeys_pairwise ordered, fun _ h => h, by simp, by simpa using count,
          by rw [mask]; rfl⟩
      exact Bool.noConfusion (walk.accept wf ordered id secp size checkedTail)

theorem PairWalk.iff_required (walk : PairWalk s input rows 3 0 0 none m last count result)
    (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (shape : Portable.acceptedPrefix input.bytes rows) (bounded : input.bytes.size ≤ 300) :
    result = true ↔ ∃ record point, RequiredRecord input.bytes rows record point := by
  constructor
  · rintro rfl; exact walk.record parsed shape bounded
  · rintro ⟨record, point, req⟩
    have view := (Portable.checkedRecordNativeView parsed req.decoded req.size).2
    have mask := (recordRequiredMask_complete record req.ordered).mpr
      ⟨req.identity, point, req.publicKey, req.length⟩
    have checkedTail : CheckedTail input.bytes rows record 3 0 0 none record.pairs :=
      ⟨view, checkKeys_pairwise req.ordered, fun _ h => h, by simp, by simpa using req.count,
        by rw [mask]; rfl⟩
    exact walk.accept (Discv5.RLPDecode.canonical_table parsed).1 req.ordered req.identity req.publicKey req.length checkedTail

end Discv5.ENRDecode.RISCV64
