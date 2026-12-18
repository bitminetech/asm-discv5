import ImportedProofs.Discv5HandleMessage.X86_64FinalPath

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


theorem selected_certified (c : Driver auth l code d b initial) (id : ByteArray) (xs : List Item)
    (h : Handler) (t : Cpu) :
    Certified code t (selectedService c id xs h t) :=
  service_certified (c.select id xs h t)

theorem handler_tail (o : Origin auth l code d initial plaintext offset)
    (hit : outcome = .identified id xs (some h))
    (_checked : certified c (handoffParts initial l offset body outcome h) t)
    (prepared : Offered l code initial t h (c.child h) d b body id xs)
    (entry : (selectedService c id xs h t).entry)
    {e : HandlerTrace h} (run : (selectedService c id xs h t).run e u) :
    Audit c (.handle id xs h) t (.handler h e) u ∧
    Complete c [.native (joinTrace initial.rip h),.native (finishTrace initial)] u (Result c body outcome) := by
  have cert := selected_certified c id xs h t
  obtain ⟨bound,_,returns⟩ := service_returns cert entry
  obtain ⟨result,safe,isolated,effects,go,memory,restore⟩ :=
    prepared.departure.recover o cert entry run
  have joined := Block.native (c := c) go
  obtain ⟨v,finish,same,abi⟩ := restore.finish o
  refine ⟨.handler entry run bound result safe isolated effects (returns _ _ run),?_⟩
  apply (joined.append (Block.native finish)).complete
  exact ⟨abi,.inr ⟨id,xs,h,t,e,u,hit,prepared,entry,run,result,effects,same.trans memory⟩⟩

theorem finish_handle (o : Origin auth l code d initial plaintext offset)
    (hit : outcome = .identified id xs (some h))
    (checked : certified c (handoffParts initial l offset body outcome h) t)
    (prepared : Offered l code initial t h (c.child h) d b body id xs)
    (entry : (selectedService c id xs h t).entry) :
    Complete c (beforeExit initial l offset body outcome ++ [.native (finishTrace initial)])
      initial (Result c body outcome) := by
  have cert := selected_certified c id xs h t
  have post := fun {e u} (run : (selectedService c id xs h t).run e u) =>
    handler_tail o hit checked prepared entry run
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

theorem complete_long (o : Origin auth l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (decision : inspect tag body = outcome)
    (env : DispatchHost c offset tag body outcome) :
    Complete c (parts initial l offset body outcome) initial (Result c body outcome) := by
  have long : outcome ≠ .short := decision ▸ inspect_long tag body
  rw [long_parts long]
  obtain ⟨t,waiting⟩ := dispatch_prefix o size split decision env
  rcases waiting with ⟨path,restore,kept,rejected,stored⟩ | ⟨id,xs,h,hit,path,prepared,entry⟩
  · exact finish_drop o path restore kept rejected stored
  · exact finish_handle o hit path prepared entry

end Discv5.HandleMessage.X86_64
