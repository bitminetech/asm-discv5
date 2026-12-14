import ImportedProofs.Discv5ENRDecode.X86WalkAccept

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

theorem PairWalk.reject (walk : PairWalk s off wire rows 3 0 0 none m last false)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    {capacity : Nat} (enough : 10240 ≤ capacity) :
    reference capacity wire = .invalidRecord := by
  unfold reference referenceUsing
  rw [if_neg (Nat.not_lt.mpr enough)]
  cases decoded : EthLib.Networking.Enr.decode wire with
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
      have input : CheckedTail wire rows record 3 0 0 none record.pairs :=
        ⟨view, checkKeys_pairwise ordered, fun _ h => h, by simp, by simpa using count,
          by rw [mask]; rfl⟩
      exact Bool.noConfusion (walk.accept wf ordered id secp size input)

theorem PairWalk.iff_required (walk : PairWalk s off wire rows 3 0 0 none m last result)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) (bounded : wire.size ≤ 300) :
    result = true ↔ ∃ record point, RequiredRecord wire rows record point := by
  constructor
  · rintro rfl; exact walk.record parsed shape bounded
  · rintro ⟨record, point, req⟩
    have view := (Portable.checkedRecordNativeView parsed req.decoded req.size).2
    have mask := (recordRequiredMask_complete record req.ordered).mpr
      ⟨req.identity, point, req.publicKey, req.length⟩
    have input : CheckedTail wire rows record 3 0 0 none record.pairs :=
      ⟨view, checkKeys_pairwise req.ordered, fun _ h => h, by simp, by simpa using req.count,
        by rw [mask]; rfl⟩
    exact walk.accept (Discv5.RLPDecode.canonical_table parsed).1 req.ordered req.identity req.publicKey req.length input

end Discv5.ENRDecode.X86_64
