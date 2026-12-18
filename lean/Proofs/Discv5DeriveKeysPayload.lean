import Proofs.Discv5DeriveKeysData
import ImportedProofs.Discv5HKDFExtract.Reference

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (memoryBytes32)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HKDFSHA256 (ExpandData)
open Imported.HKDFExtract (packedOutput)
open AES128GHASH.RV64 (octets)

theorem Retains.narrow {m n : Memory} {p : Address} {lo hi start stop : Nat}
    (h : Retains m n p lo hi) (lower : lo ≤ start) (upper : stop ≤ hi) :
    Retains m n p start stop :=
  fun k left right => h k (Nat.le_trans lower left) (Nat.lt_of_lt_of_le right upper)

theorem extract_after_copy {entry saved ecdh staged copied final : Memory} {p : Address} {i : Input}
    (init : Updated .secret entry saved p)
    (returned : Retains saved ecdh p 0 24)
    (saltSetup : Updated .salt ecdh staged p)
    (kept : Retains staged copied p 0 88)
    (challenge : octets copied (p + 88#64) 63 = i.challenge.toList)
    (extractSetup : Updated .extract copied final p) :
    ExtractData final p i (secretAt ecdh (p + 24#64)) := by
  have quiet : Retains ecdh staged p 0 64 :=
    saltSetup.retains (by decide) (by simp only [Stage.writes]; intros; omega)
  have secret := quiet.trans (kept.narrow (Nat.le_refl _) (by decide))
  have fresh : Header saved p 64 33 := init.initialized
  have intact : Retains saved copied p 0 24 :=
    returned.trans (secret.narrow (Nat.le_refl _) (by decide))
  apply extract_data extractSetup _ _ (secret_size _ _) _ challenge
  · exact fresh.keep (fun k => intact k.val (by omega) k.isLt)
  · exact kept.header (off := 64) saltSetup.initialized (by decide) (by decide)
  · exact (secret.payload (off := 24) (by decide) (by decide)).trans (by simp [secretAt])

theorem extracted_key {m : Memory} {p : Address} {i : Input} {secret : ByteArray}
    (out : packedOutput (memoryBytes32 m (p + 312#64)) = prk i secret) :
    octets m (p + 312#64) 32 = (prk i secret).data.toList := by
  rw [← out]
  apply List.ext_getElem
  · simp [octets, packedOutput, EthLib.Base.packBytes]
  · intro j hj _
    simp only [octets, List.getElem_map, List.getElem_range, packedOutput, EthLib.Base.packBytes,
      Array.getElem_toList, Vector.getElem_toArray, Vector.getElem_map, memoryBytes32,
      Vector.getElem_ofFn]

def domain : List UInt8 := "discovery v5 key agreement".toUTF8.data.toList

def participants (i : Input) : List UInt8 := i.initiator.toList ++ i.recipient.toList

theorem context_bytes {m : Memory} {p : Address} {i : Input}
    (label : octets m (p + 368#64) 26 = domain)
    (ids : octets m (p + 394#64) 64 = participants i) :
    octets m (p + 368#64) 90 = (info i.initiator i.recipient).data.toList := by
  have first := IDVerify.octets_take m (p + 368#64) 90 26 (by decide)
  have rest := IDVerify.octets_drop m (p + 368#64) 90 26
  rw [BitVec.add_assoc] at rest
  have allBytes := List.take_append_drop 26 (octets m (p + 368#64) 90)
  change (octets m (p + 368#64) 90).drop 26 = octets m (p + 394#64) 64 at rest
  rw [first, rest, label, ids] at allBytes
  rw [← allBytes, info, ByteArray.data_append, ByteArray.data_append,
    Array.toList_append, Array.toList_append, List.append_assoc]
  rfl

theorem expand_after_copies {before extracted staged labeled ready copied final : Memory}
    {p : Address} {i : Input} {secret : ByteArray} (stack : Region)
    (len : secret.size = 33) (inputs : ExtractData before p i secret)
    (kept : Retains before extracted p 288 312)
    (key : packedOutput (memoryBytes32 extracted (p + 312#64)) = prk i secret)
    (labelSetup : Updated .label extracted staged p)
    (labelPreserved : Retains staged labeled p 288 368)
    (label : octets labeled (p + 368#64) 26 = domain)
    (idsSetup : Updated .ids labeled ready p)
    (idsPreserved : Retains ready copied p 288 394)
    (ids : octets copied (p + 394#64) 64 = participants i)
    (expandSetup : Updated .expand copied final p) :
    ExpandData (expandRegions p stack) final (keyList i secret) (context i) 32 := by
  have quiet : Retains extracted staged p 288 344 :=
    labelSetup.retains (by decide) (by simp only [Stage.writes]; intros; omega)
  have still : Retains labeled ready p 288 394 :=
    idsSetup.retains (by decide) (by simp [Stage.writes])
  have afterLabel := still.trans idsPreserved
  have afterSetup := labelPreserved.trans (afterLabel.narrow (Nat.le_refl _) (by decide))
  have afterExtract := quiet.trans (afterSetup.narrow (Nat.le_refl _) (by decide))
  have header := kept.trans (afterExtract.narrow (Nat.le_refl _) (by decide))
  apply expand_data stack expandSetup _ _ len
  · exact (afterExtract.payload (off := 312) (by decide) (by decide)).trans (extracted_key key)
  · exact context_bytes ((afterLabel.payload (off := 368) (by decide) (by decide)).trans label) ids
  · exact header.header (off := 288) inputs.keyHeader (by decide) (by decide)
  · exact afterSetup.header (off := 344) labelSetup.initialized (by decide) (by decide)

end Discv5.DeriveKeys
