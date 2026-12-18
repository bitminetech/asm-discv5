import ImportedProofs.Discv5OnMessagePacket.X86_64Handle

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


/-- Carry the protected caller bytes through the final join as well as
    through the dispatcher's own stack restoration. -/
theorem packet_tail (o : Origin auth l code d initial plaintext offset)
    (_hit : outcome = .identified id xs (some h))
    (_checked : certified c (handoffParts initial l offset body outcome h) t)
    (prepared : Offered l code initial t h (c.child h) d b body id xs)
    (entry : (selectedService c id xs h t).entry)
    {e : HandlerTrace h} (run : (selectedService c id xs h t).run e u) :
    Audit c (.handle id xs h) t (.handler h e) u ∧
    Complete c [.native (joinTrace initial.rip h),.native (finishTrace initial)] u (fun v => Shield code (byteView (frameState initial).mem) (byteView v.mem)) := by
  have cert := selected_certified c id xs h t
  obtain ⟨bound,_,returns⟩ := service_returns cert entry
  obtain ⟨result,safe,isolated,effects,go,_,restore⟩ :=
    prepared.departure.recover o cert entry run
  have joined := Block.native (c := c) go
  obtain ⟨v,finish,same,_⟩ := restore.finish o
  refine ⟨.handler entry run bound result safe isolated effects (returns _ _ run),?_⟩
  apply (joined.append (Block.native finish)).complete
  rw [same]
  exact restore.saved

theorem packet_handler (o : Origin auth l code d initial plaintext offset)
    (hit : outcome = .identified id xs (some h))
    (checked : certified c (handoffParts initial l offset body outcome h) t)
    (prepared : Offered l code initial t h (c.child h) d b body id xs)
    (entry : (selectedService c id xs h t).entry) :
    Complete c (beforeExit initial l offset body outcome ++ [.native (finishTrace initial)])
      initial (fun v => Shield code (byteView (frameState initial).mem) (byteView v.mem)) := by
  have cert := selected_certified c id xs h t
  have post := fun {e u} (run : (selectedService c id xs h t).run e u) =>
    packet_tail o hit checked prepared entry run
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

theorem packet_long (o : Origin auth l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (decision : inspect tag body = outcome)
    (env : DispatchHost c offset tag body outcome) :
    Complete c (parts initial l offset body outcome) initial (fun v => Shield code (byteView (frameState initial).mem) (byteView v.mem)) := by
  have long : outcome ≠ .short := decision ▸ inspect_long tag body
  rw [long_parts long]
  obtain ⟨t,waiting⟩ := dispatch_prefix o size split decision env
  rcases waiting with ⟨path,restore,_,_,_⟩ | ⟨id,xs,h,hit,path,prepared,entry⟩
  · obtain ⟨v,finish,same,_⟩ := restore.finish o
    obtain ⟨_,steps⟩ := path
    apply (steps.append (Block.native finish)).complete
    rw [same]
    exact restore.saved
  · exact packet_handler o hit path prepared entry

theorem packet_shield (env : Boundary c plaintext offset) :
    Complete c (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial (fun v => Shield code (byteView (frameState initial).mem) (byteView v.mem)) := by
  have o := env.origin
  by_cases small : plaintext.size < 2
  · obtain ⟨decision,v,path,same,_,_⟩ :=
      short_run o.entry o.arg o.valid o.input o.separate small
        o.exitPC o.top o.back
    rw [decision]
    apply (Block.native (c := c) path).complete
    rw [same]
    exact ⟨fun _ _ => rfl⟩
  · have long := Nat.le_of_not_gt small
    obtain ⟨split,len,decision⟩ := message_parts plaintext long
    have size : RLPDecode.Site.admits .message (messageBody plaintext) := by
      have limit := o.input.bounds.2.2
      change 0 < (messageBody plaintext).size ∧ (messageBody plaintext).size ≤ 1279
      omega
    exact packet_long o size split decision.symm (env.dispatch long)

theorem caller_bytes {es v} (env : Boundary c plaintext offset)
    (run : Execution c plaintext offset es v) :
    Shield code (byteView (frameState initial).mem) (byteView v.mem) :=
  ((packet_shield env).2 es v run).2

private theorem spill_view (m n : Mem) (q : Address) (h : n.read q = m.read q) :
    (byteView n).read8 q = (byteView m).read8 q := h

theorem outer_bytes {es v} (env : Boundary c plaintext offset)
    (run : Execution c plaintext offset es v) {q : Address}
    (held : code q) (outside : ¬(stack initial).Contains q) :
    (byteView v.mem).read8 q = (byteView initial.mem).read8 q := by
  rw [(caller_bytes env run).byte q held]
  rw [show (frameState initial).mem = Discv5.NodeAdd.X86_64.spills initial 6 from
    (setup_cursor initial).2.2.1]
  exact spill_view _ _ q (spills_outside env.origin.entry 6 (by decide) outside)

end Discv5.HandleMessage.X86_64
