import ImportedProofs.Discv5HandleMessage.ARM64Preamble

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : State}
open Rlp.Reference (Record itemAt)
variable {c : Driver l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


def RootResult (initial : State) (l : Layout) (body : ByteArray) (tag : UInt8)
    (outcome : Decision) (z : State) :=
  (Cursor initial 82 z ∧ (outcome = .malformed ∨ outcome = .nonList)) ∨
  (Cursor initial 42 z ∧
    ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
      Table l z.mem rs body ∧ itemAt rs body 0 = .list fields ∧
      FieldPath l z.mem body tag fields outcome)

theorem decode_prefix (o : Origin l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (env : EnvelopeHost c offset tag body) :
    ∃ z, certified c (headParts initial l offset body (inspect tag body)) z ∧
      Station l code initial z ∧ Tagged l tag z ∧ RootResult initial l body tag (inspect tag body) z := by
  obtain ⟨s,prefixPath,data,frame,pc,label,ptr⟩ := copy_prefix o size split env
  have host := env.parser s prefixPath.reaches
  obtain ⟨setup,input,t,events,path,ret,bound,safe,effects,timing,disclosure,_,_,_,z,check,post,held,result⟩ :=
    frame.decode o size data pc label ptr host
  have progress : ParseAudit c body (decodeCall initial.pc c.pl (enterState initial.pc l s)) events t :=
    ⟨size,input,path,ret,bound,safe,effects,timing,disclosure⟩
  have prep := Block.native (c := c) setup
  have decode := Block.decoder progress
  have inspectRun := Block.native (c := c) check
  exact ⟨z,prefixPath.extend (prep.append (decode.append inspectRun)),post,held,result⟩

end Discv5.HandleMessage.ARM64
