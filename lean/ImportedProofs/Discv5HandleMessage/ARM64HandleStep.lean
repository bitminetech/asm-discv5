import ImportedProofs.Discv5HandleMessage.ARM64FinalPath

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


theorem selected_certified (c : Driver l code d b initial) (id : ByteArray) (xs : List Item)
    (h : Handler) (t : State) :
    Certified code t (selectedService c id xs h t) :=
  service_certified (c.select id xs h t)

theorem handler_tail (o : Origin l code d initial plaintext offset)
    (hit : outcome = .identified id xs (some h))
    (checked : certified c (handoffParts initial l offset body outcome h) t)
    (prepared : Offered l code initial t h (c.child h) d b body id xs)
    (entry : (selectedService c id xs h t).entry)
    (host : ReturnHost c offset body outcome)
    {e : HandlerTrace h} (run : (selectedService c id xs h t).run e u) :
    Audit c (.handle id xs h) t (.handler h e) u ∧
    Complete c [.native (joinTrace initial.pc h),.native (finishTrace initial)] u (Result c body outcome) := by
  have cert := selected_certified c id xs h t
  obtain ⟨bound,_,returns⟩ := service_returns cert entry
  have platform := host.resume id xs h t e u hit checked.reaches run
  obtain ⟨result,safe,isolated,effects,go,memory,restore⟩ :=
    prepared.departure.recover o cert entry run platform.1 platform.2
  have joined := Block.native (c := c) go
  have reached : Reaches c (beforeExit initial l offset body outcome) (joinState initial.pc u h) := by
    rw [handle_parts hit]
    obtain ⟨_,before⟩ := checked.reaches
    exact ⟨_,before.append (.cons (.handler run) joined.fixed.run)⟩
  obtain ⟨v,finish,same,abi⟩ := restore.finish o (host.restore _ reached)
  refine ⟨.handler entry run bound result safe isolated effects (returns _ _ run),?_⟩
  apply (joined.append (Block.native finish)).complete
  exact ⟨abi,.inr ⟨id,xs,h,t,e,u,hit,prepared,entry,run,result,effects,same.trans memory⟩⟩

theorem finish_handle (o : Origin l code d initial plaintext offset)
    (hit : outcome = .identified id xs (some h))
    (checked : certified c (handoffParts initial l offset body outcome h) t)
    (prepared : Offered l code initial t h (c.child h) d b body id xs)
    (entry : (selectedService c id xs h t).entry)
    (host : ReturnHost c offset body outcome) :
    Complete c (beforeExit initial l offset body outcome ++ [.native (finishTrace initial)])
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

theorem complete_long (o : Origin l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (decision : inspect tag body = outcome)
    (env : DispatchHost c offset tag body outcome)
    (host : ReturnHost c offset body outcome) :
    Complete c (parts initial l offset body outcome) initial (Result c body outcome) := by
  have long : outcome ≠ .short := decision ▸ inspect_long tag body
  rw [long_parts long]
  obtain ⟨t,waiting⟩ := dispatch_prefix o size split decision env
  rcases waiting with ⟨path,restore,kept,rejected,stored⟩ | ⟨id,xs,h,hit,path,prepared,entry⟩
  · exact finish_drop o path restore kept rejected stored host
  · exact finish_handle o hit path prepared entry host

end Discv5.HandleMessage.ARM64
