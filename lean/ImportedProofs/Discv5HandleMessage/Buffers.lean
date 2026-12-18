import ImportedProofs.Discv5HandleMessage.Ready

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}

open Crypto.Baseline (Region Authority)
open SendMessage (offset_within Within)
variable {d : SendMessage.Input} {mem after : Crypto.Baseline.Memory}
  {size : RLPDecode.Site.admits .message body} {status : Nat} {tag : UInt8}

/-- Agreement with the staging writes covers only the descriptor, active
    payload and output size. The output records and input padding are free. -/
structure Prepared (l : Layout) (m : Memory) (body : ByteArray)
    (mem : Crypto.Baseline.Memory) : Prop where
  input : ∀ j < 24+body.size, mem ((encodedArea l).base + BitVec.ofNat 64 j) =
    (staged l m body).read8 ((encodedArea l).base + BitVec.ofNat 64 j)
  output : ∀ j < 8, mem ((OnPong.itemsArea l).base + BitVec.ofNat 64 j) =
    (staged l m body).read8 ((OnPong.itemsArea l).base + BitVec.ofNat 64 j)

namespace Prepared
variable (h : Prepared l m body mem)
include h

theorem header {k value : Nat} (room : k+8 ≤ 24)
    (word : WordAt (staged l m body).read8 (encodedArea l).base k value) :
    WordAt mem (encodedArea l).base k value :=
  ⟨word.1,fun i => (h.input _ (by omega)).trans (word.2 i)⟩

theorem valid (v : l.Valid d) (admitted : RLPDecode.Site.admits .message body) :
    (decoder l body admitted).call.valid mem := by
  have ready := decoder_valid v m admitted
  change ByteListAt _ (encodedArea l) 24 body ∧ Sized _ (OnPong.itemsArea l) at ready ⊢
  obtain ⟨⟨⟨⟨ok,align,min,cap⟩,low,even,fit,off,len⟩,data⟩,area,a,b,out⟩ := ready
  refine ⟨⟨⟨⟨ok,align,min,h.header (by decide) cap⟩,low,even,fit,h.header (by decide) off,
    h.header (by decide) len⟩,?_⟩,area,a,b,out.1,?_⟩
  · exact fun i => (h.input _ (by omega)).trans (data i)
  · exact fun i => (h.output _ (by omega)).trans (out.2 i)

theorem preserved (v : l.Valid d) (small : body.size ≤ 1279)
    (frame : ∀ q, (encodedArea l).Contains q → after q = mem q) :
    BytesAt after l.scratch.base 9408 body := by
  intro i
  have b : 24+i.val < (encodedArea l).bytes := by change _ < 1304; omega
  have region : Within (encodedArea l) l.scratch :=
    offset_within v.scratch.1 (by have := v.room; omega) (by decide)
  have inside := Crypto.ARM64.Imported.caller_region_contains_offset _ region.1 _ b
  have eq := (frame _ inside).trans (h.input (24+i.val) (by omega))
  have atByte := eq.trans (staged_bytes l m small i)
  change after (l.scratch.base + BitVec.ofNat 64 9384 + BitVec.ofNat 64 (24+i.val)) = _ at atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add,← Nat.add_assoc] at atByte
  exact atByte

theorem path {out : Memory} (v : l.Valid d)
    (result : (decoder l body size).resultAt out.read8 status)
    (frame : ∀ q, (encodedArea l).Contains q → out.read8 q = mem q) :
    Envelope l out body tag status (inspect tag body) :=
  envelope v size (h.preserved v size.2 frame) result

end Prepared
end Discv5.HandleMessage
