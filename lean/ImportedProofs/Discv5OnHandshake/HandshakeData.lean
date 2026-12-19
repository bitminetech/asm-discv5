import ImportedProofs.Discv5OnHandshake.ResolvedFrame
import ImportedProofs.Discv5OnHandshake.Identity

namespace Discv5.OnHandshake

open Arm64 (Memory)
open Crypto.Baseline (Region)
open SendMessage (Layout Within offsets_apart offset_within disjoint_flip workPrefix)
open SendMessage.Layout (atOffset session_inside)
open PacketEncode (SameBytes)
open OnMessagePacket (Intact ScanFrame OpenKeep)
open AES128GHASH.RV64 (octets)

set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

variable {l : Layout} {d : SendMessage.Input} {m n t : Memory} {i : Input}
  {j off : Nat} {src : Source} {code : Word}

/-- Bytes needed from the selected challenge, local state and wire image.
    Both cryptographic calls consume the same ephemeral key. -/
structure HandshakeData (l : Layout) (i : Input) (j off : Nat) (m : Memory) : Prop where
  cache : Cache l i m
  record : EmbeddedAt l i m
  cipher : CipherInput l i off m
  header : octets m (decodedHeader l).base 1064 = i.decoded.toList
  recipient : octets m l.sourceId.base 32 = i.recipient.toList
  scalar : octets m l.state 32 = i.privateKey.toList
  challenge : octets m (keyBuffers l j).challenge 63 = (i.challenge j).toList

theorem HandshakeData.sender (h : HandshakeData l i j off m) :
    octets m (l.scratch.base + 176) 32 = i.sender.toList := by
  apply List.ext_getElem
  · simp [octets]
  intro b hb _
  have fit : b < 32 := by simpa [octets] using hb
  have eq := h.cache.sender b fit
  simp only [bytes,dif_pos fit,field] at eq
  simp only [octets,List.getElem_map,List.getElem_range,eq]
  rfl

theorem HandshakeData.ingredients (h : HandshakeData l i j off m) : Ingredients l i j m := by
  refine ⟨h.scalar,?_,h.challenge⟩
  apply List.ext_getElem
  · simp [octets]
  intro b hb _
  have fit : b < 33 := by simpa [octets] using hb
  have eq := congrArg (fun xs => xs[160+b]!) h.header
  have hi : 160+b < (octets m (decodedHeader l).base 1064).length := by simp [octets]; omega
  have hj : 160+b < i.decoded.toList.length := by simp; omega
  simp only [getElem!_pos (octets m (decodedHeader l).base 1064) (160+b) hi,
    getElem!_pos i.decoded.toList (160+b) hj] at eq
  simp only [octets,List.getElem_map,List.getElem_range,Vector.getElem_toList,
    ephemeral,Vector.getElem_ofFn] at eq ⊢
  have addr : (decodedHeader l).base + BitVec.ofNat 64 (160+b) =
      l.scratch.base + 296 + BitVec.ofNat 64 b := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
    change l.scratch.base + 136#64 + 160#64 + _ = _
    rw [BitVec.add_assoc l.scratch.base 136#64 160#64]
    rfl
  rw [addr] at eq
  exact eq

theorem HandshakeData.verifier (h : HandshakeData l i j off m)
    (key : octets m (staticKey l src) 33 = (src.key i).toList) : VerifyData l i j src m :=
  ⟨key,h.challenge,h.header,h.recipient⟩

theorem HandshakeData.advance (h : HandshakeData l i j off m)
    (v : l.Valid d) (dec : Decoded i) (bound : j < 32) (keep : BeforeOpen l m n) :
    HandshakeData l i j off n := by
  have areas := key_loan v bound
  have dest := keep.state.slice (off := 72) (len := 32) (by change 72+32 ≤ 245392; decide)
  have key := keep.state.inside areas.privateKey
  have salt := keep.state.inside areas.salt
  exact ⟨keep.cache v h.cache,keep.embeddedAt v dec h.record,keep.cipher dec h.cipher,
    (kept_octets keep.header.1 keep.header.2).trans h.header,
    (kept_octets dest.1 dest.2).trans h.recipient,
    (kept_octets key.1 key.2).trans h.scalar,(kept_octets salt.1 salt.2).trans h.challenge⟩

theorem HandshakeData.after_probe (h : HandshakeData l i j off m)
    (v : l.Valid d) (dec : Decoded i) (bound : j < 32) (run : ScanFrame l m n) :
    HandshakeData l i j off n := by
  have w := run.scratch v
  have dest := (tables_unchanged v run).slice (off := 72) (len := 32)
    (by change 72+32 ≤ 228784; decide)
  have args := ingredients_preserved v run bound h.ingredients
  have fields := decrypt_regions v
  have header := w.inside fields.head
  have record := w.inside (record_areas v 0 (by decide)).record
  exact ⟨h.cache.after_probe v run,h.record.preserve v dec record.2,
    h.cipher.transfer dec header (w.inside fields.source)
      ((w.inside fields.destination).first (by change 8 ≤ 1304; decide)),
    (kept_octets header.1 header.2).trans h.header,
    (kept_octets dest.1 dest.2).trans h.recipient,args.scalar,args.challenge⟩

end Discv5.OnHandshake
