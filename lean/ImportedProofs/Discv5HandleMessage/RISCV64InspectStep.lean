import ImportedProofs.Discv5HandleMessage.RISCV64Preamble

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Machine}
open Rlp.Reference (Record itemAt)
variable {c : Driver p base l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


def RootResult (p : Placement) (base : Address) (_initial : Machine) (l : Layout) (body : ByteArray) (tag : UInt8)
    (outcome : Decision) (z : Machine) :=
  (z.regs.get? .PC = some (sitePC base 95) ∧ (outcome = .malformed ∨ outcome = .nonList)) ∨
  (z.regs.get? .PC = some (sitePC base 54) ∧
    ∃ rs fields, RLPDecode.reference .message body = .ok rs ∧
      Table l (ramView p z) rs body ∧ itemAt rs body 0 = .list fields ∧
      FieldPath l (ramView p z) body tag fields outcome)

theorem decode_prefix (o : Origin p base l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (env : EnvelopeHost c offset tag body) :
    ∃ z, certified c (headParts base initial l offset body (inspect tag body)) z ∧
      Station p base l code initial z ∧ Tagged l tag z ∧ RootResult p base initial l body tag (inspect tag body) z := by
  obtain ⟨s,prefixPath,data,frame,pc,label,ptr⟩ := copy_prefix o size split env
  have host := env.parser s prefixPath.reaches size
  obtain ⟨setup,input,t,asts,u,path,ticks,bound,safe,stackOk,measured,sys,effects,frame,noPeer,ret,status,_,_,_,z,check,post,held,result⟩ :=
    frame.decode o size data pc label ptr host
  have progress : ParseAudit c body (decodeCall base c.pl (enterState p base l s)) asts t :=
    ⟨size,input,u,path,ticks,bound,safe,stackOk,measured,sys,effects,frame,noPeer,ret,status⟩
  have prep := Block.native (c := c) setup
  have decode := Block.decoder progress
  have inspectRun := Block.native (c := c) check
  exact ⟨z,prefixPath.extend (prep.append (decode.append inspectRun)),post,held,result⟩

end Discv5.HandleMessage.RISCV64
