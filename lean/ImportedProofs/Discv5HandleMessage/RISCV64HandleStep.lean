import ImportedProofs.Discv5HandleMessage.RISCV64FinalPath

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


theorem selected_certified (c : Driver p base l code d b initial) (id : ByteArray) (xs : List Item)
    (h : Handler) (t : Machine) :
    Certified p code t (selectedService c id xs h t) :=
  service_certified (c.select id xs h t)

theorem handler_tail (o : Origin p base l code d initial plaintext offset)
    (hit : outcome = .identified id xs (some h))
    (checked : certified c (handoffParts base initial l offset body outcome h) t)
    (prepared : Offered p base l code initial t h (c.child h) d b body id xs)
    (entry : (selectedService c id xs h t).entry)
    (host : ReturnHost c offset body outcome)
    {e : HandlerTrace h} (run : (selectedService c id xs h t).run e u) :
    Audit c (.handle id xs h) t (.handler h e) u ∧
    Complete c [.native (joinTrace base h),.native (exitTrace initial base)] u (Result c body outcome) := by
  have cert := selected_certified c id xs h t
  obtain ⟨bound,_,returns⟩ := service_returns cert entry
  have platform := host.resume id xs h t e u hit checked.reaches run
  obtain ⟨result,safe,isolated,effects,go,memory,restore⟩ :=
    prepared.departure.recover platform cert entry run
  have joined := Block.native (c := c) go
  have reached : Reaches c (beforeExit base initial l offset body outcome) (joinState base u h) := by
    rw [handle_parts hit]
    obtain ⟨_,before⟩ := checked.reaches
    exact ⟨_,before.append (.cons (.handler run) joined.fixed.run)⟩
  obtain ⟨v,finish,same,abi⟩ := restore.finish o (host.restore _ reached)
  refine ⟨.handler entry run bound result safe isolated effects (returns _ _ run),?_⟩
  apply (joined.append (Block.native finish)).complete
  exact ⟨abi,.inr ⟨id,xs,h,t,e,u,hit,prepared,entry,run,result,effects,same.trans memory⟩⟩

theorem finish_handle (o : Origin p base l code d initial plaintext offset)
    (hit : outcome = .identified id xs (some h))
    (checked : certified c (handoffParts base initial l offset body outcome h) t)
    (prepared : Offered p base l code initial t h (c.child h) d b body id xs)
    (entry : (selectedService c id xs h t).entry)
    (host : ReturnHost c offset body outcome) :
    Complete c (beforeExit base initial l offset body outcome ++ [.native (exitTrace initial base)])
      initial (Result c body outcome) := by
  have cert := selected_certified c id xs h t
  have post := fun {e u} (run : (selectedService c id xs h t).run e u) =>
    handler_tail o hit checked prepared entry host run
  rw [handle_parts hit,List.append_assoc]
  obtain ⟨_,path⟩ := checked
  apply path.prepend
  obtain ⟨e,v,run⟩ := (cert.terminates entry).1
  obtain ⟨_,_,after⟩ := (post run).2.1
  refine ⟨⟨_,_,.cons (.handler run) after⟩,?_⟩
  intro es z execution
  cases execution with
  | cons first more =>
    cases first with
    | handler child =>
      obtain ⟨safe,complete⟩ := post child
      obtain ⟨audit,result⟩ := complete.2 _ _ more
      exact ⟨.cons safe audit,result⟩

theorem complete_long (o : Origin p base l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (decision : inspect tag body = outcome)
    (env : DispatchHost c offset tag body outcome)
    (host : ReturnHost c offset body outcome) :
    Complete c (parts base initial l offset body outcome) initial (Result c body outcome) := by
  have long : outcome ≠ .short := decision ▸ inspect_long tag body
  rw [long_parts long]
  obtain ⟨t,waiting⟩ := dispatch_prefix o size split decision env
  rcases waiting with ⟨path,restore,kept,rejected,stored⟩ | ⟨id,xs,h,hit,path,prepared,entry⟩
  · exact finish_drop o path restore kept rejected stored host
  · exact finish_handle o hit path prepared entry host

end Discv5.HandleMessage.RISCV64
