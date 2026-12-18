import ImportedProofs.Discv5HandleMessage.X86_64Preamble

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Cpu}
open Rlp.Reference (Record itemAt)
variable {c : Driver auth l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


def RootResult (initial : Cpu) (l : Layout) (body : ByteArray) (tag : UInt8)
    (outcome : Decision) (z : Cpu) :=
  (Cursor initial 71 z ∧ (outcome = .malformed ∨ outcome = .nonList)) ∨
  (Cursor initial 33 z ∧
    ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
      Table l (byteView z.mem) rs body ∧ itemAt rs body 0 = .list fields ∧
      FieldPath l (byteView z.mem) body tag fields outcome)

theorem decode_prefix (o : Origin auth l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (env : EnvelopeHost c offset tag body) :
    ∃ z, certified c (headParts initial l offset body (inspect tag body)) z ∧
      Station l code initial z ∧ Tagged l tag z ∧ RootResult initial l body tag (inspect tag body) z := by
  obtain ⟨s,prefixPath,data,frame,pc,label,ptr⟩ := copy_prefix o size split env
  have host := env.parser s prefixPath.reaches
  obtain ⟨setup,input,t,events,path,ret,bound,safe,effects,timing,disclosure,_,_,_,z,check,post,held,result⟩ :=
    frame.decode o size data pc label ptr host
  have progress : ParseAudit c body (decodeCall initial.rip (decodePC c.pl) (enterState initial.rip l s)) events t :=
    ⟨size,input,path,ret,bound,safe,effects,timing,disclosure⟩
  have prep := Block.native (c := c) setup
  have decode := Block.decoder progress
  have inspectRun := Block.native (c := c) check
  exact ⟨z,prefixPath.extend (prep.append (decode.append inspectRun)),post,held,result⟩

end Discv5.HandleMessage.X86_64
