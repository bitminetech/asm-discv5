import Proofs.Discv5DeriveKeysBoundary
import Proofs.Discv5DeriveKeysPreserve

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.Reference (ByteList)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HKDFSHA256 (ExpandData)
open AES128GHASH.RV64 (octets)

variable {m n : Memory} {p : Address} {i : Input} {secret : ByteArray}

theorem Retains.encoded {off : Nat} {value : ByteList} (kept : Retains m n p 0 752)
    (encoded : EncodedByteList m (p + BitVec.ofNat 64 off) value)
    (layout : value.WellFormed) (bound : off + value.size ≤ 752) :
    EncodedByteList n (p + BitVec.ofNat 64 off) value := by
  obtain ⟨header, _, _, payload⟩ := layout
  refine ⟨(kept.word off (by omega) (by omega)).trans encoded.size, ?_, ?_, ?_⟩
  · apply Eq.trans _ encoded.offset
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kept.word _ (by omega) (by omega)
  · apply Eq.trans _ encoded.count
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kept.word _ (by omega) (by omega)
  · intro j
    apply Eq.trans _ (encoded.bytes j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.read8_of_cell _ (kept _ (by omega) (by omega))

theorem ExtractData.keep (data : ExtractData m p i secret) (kept : Retains m n p 0 752) :
    ExtractData n p i secret := by
  refine ⟨data.saltLayout, data.ikmLayout, kept.encoded (off := 64) data.saltBytes
    data.saltLayout (by change 64 + 88 ≤ 752; decide), ?_,
    (kept.word 152 (by decide) (by decide)).trans data.capacity,
    kept.header (off := 288) data.keyHeader (by decide) (by decide)⟩
  have encoded : EncodedByteList m (p + BitVec.ofNat 64 0) (ikm secret) := by
    simpa using data.ikmBytes
  simpa using kept.encoded (off := 0) encoded data.ikmLayout (by change 0 + 64 ≤ 752; decide)

theorem keepExpand {stack : Region}
    (data : ExpandData (expandRegions p stack) m (keyList i secret) (context i) 32)
    (kept : Retains m n p 0 752) :
    ExpandData (expandRegions p stack) n (keyList i secret) (context i) 32 := by
  refine ⟨data.prkLayout, data.infoLayout, data.prkFits, data.infoFits, data.prkSize, data.infoSize,
    data.prkLength, data.infoLength, ?_, ?_, data.lengthSize, ?_, data.scratchMin,
    data.scratchSize, ?_, data.outputMin, data.outputSize, ?_⟩
  · exact kept.encoded (off := 288) data.prkBytes data.prkLayout (by change 288 + 56 ≤ 752; decide)
  · exact kept.encoded (off := 344) data.infoBytes data.infoLayout (by change 344 + 120 ≤ 752; decide)
  · exact (kept.word 464 (by decide) (by decide)).trans data.lengthBytes
  · exact (kept.word 472 (by decide) (by decide)).trans data.scratchBytes
  · exact (kept.word 696 (by decide) (by decide)).trans data.outputBytes

theorem salt_to_extract {staged copied : Memory} (point : Header m p 64 33)
    (stage : Updated .salt m staged p)
    (same : Retains staged copied p 0 88)
    (bytes : octets copied (p + 88#64) 63 = i.challenge.toList)
    (finish : Updated .extract copied n p) :
    ExtractData n p i (secretAt m (p + 24#64)) := by
  have stable : Retains m staged p 0 64 :=
    stage.retains (by decide) (by simp only [Stage.writes]; intros; omega)
  have held := stable.trans (same.narrow (by decide) (by decide))
  apply extract_data finish _ _ (secret_size _ _) _ bytes
  · exact point.keep (fun j => held _ (by omega) (by omega))
  · exact same.header (off := 64) stage.initialized (by decide) (by decide)
  · exact (held.payload (off := 24) (by decide) (by decide)).trans (by simp [secretAt])

end Discv5.DeriveKeys
