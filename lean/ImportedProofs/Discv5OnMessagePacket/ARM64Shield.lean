import ImportedProofs.Discv5OnMessagePacket.ARM64Handle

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


/-- Carry the protected caller bytes through the final join as well as
    through the dispatcher's own stack restoration. -/
theorem packet_tail (o : Origin l code d initial plaintext offset)
    (hit : outcome = .identified id xs (some h))
    (checked : certified c (handoffParts initial l offset body outcome h) t)
    (prepared : Offered l code initial t h (c.child h) d b body id xs)
    (entry : (selectedService c id xs h t).entry)
    (host : ReturnHost c offset body outcome)
    {e : HandlerTrace h} (run : (selectedService c id xs h t).run e u) :
    Audit c (.handle id xs h) t (.handler h e) u ∧
    Complete c [.native (joinTrace initial.pc h),.native (finishTrace initial)] u (fun v => Shield code (pushed initial 6).mem v.mem) := by
  have cert := selected_certified c id xs h t
  obtain ⟨bound,_,returns⟩ := service_returns cert entry
  have platform := host.resume id xs h t e u hit checked.reaches run
  obtain ⟨result,safe,isolated,effects,go,_,restore⟩ :=
    prepared.departure.recover o cert entry run platform.1 platform.2
  have joined := Block.native (c := c) go
  have reached : Reaches c (beforeExit initial l offset body outcome) (joinState initial.pc u h) := by
    rw [handle_parts hit]
    obtain ⟨_,before⟩ := checked.reaches
    exact ⟨_,before.append (.cons (.handler run) joined.fixed.run)⟩
  obtain ⟨v,finish,same,_⟩ := restore.finish o (host.restore _ reached)
  refine ⟨.handler entry run bound result safe isolated effects (returns _ _ run),?_⟩
  apply (joined.append (Block.native finish)).complete
  rw [same]
  exact restore.saved

theorem packet_handler (o : Origin l code d initial plaintext offset)
    (hit : outcome = .identified id xs (some h))
    (checked : certified c (handoffParts initial l offset body outcome h) t)
    (prepared : Offered l code initial t h (c.child h) d b body id xs)
    (entry : (selectedService c id xs h t).entry)
    (host : ReturnHost c offset body outcome) :
    Complete c (beforeExit initial l offset body outcome ++ [.native (finishTrace initial)])
      initial (fun v => Shield code (pushed initial 6).mem v.mem) := by
  have cert := selected_certified c id xs h t
  have post := fun {e u} (run : (selectedService c id xs h t).run e u) =>
    packet_tail o hit checked prepared entry host run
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

theorem packet_long (o : Origin l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (decision : inspect tag body = outcome)
    (env : DispatchHost c offset tag body outcome)
    (host : ReturnHost c offset body outcome) :
    Complete c (parts initial l offset body outcome) initial (fun v => Shield code (pushed initial 6).mem v.mem) := by
  have long : outcome ≠ .short := decision ▸ inspect_long tag body
  rw [long_parts long]
  obtain ⟨t,waiting⟩ := dispatch_prefix o size split decision env
  rcases waiting with ⟨path,restore,_,_,_⟩ | ⟨id,xs,h,hit,path,prepared,entry⟩
  · obtain ⟨v,finish,same,_⟩ := restore.finish o (host.restore t path.reaches)
    obtain ⟨_,steps⟩ := path
    apply (steps.append (Block.native finish)).complete
    rw [same]
    exact restore.saved
  · exact packet_handler o hit path prepared entry host

theorem packet_shield (env : Boundary c plaintext offset) :
    Complete c (parts initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial (fun v => Shield code (pushed initial 6).mem v.mem) := by
  have o := env.origin
  by_cases small : plaintext.size < 2
  · obtain ⟨decision,v,path,same,_,_⟩ :=
      short_run o.entry o.arg o.valid o.input o.separate small
        (env.shortRead small) (env.shortExit small)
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
    exact packet_long o size split decision.symm (env.dispatch long) (env.returnHost long)

theorem caller_bytes {es v} (env : Boundary c plaintext offset)
    (run : Execution c plaintext offset es v) :
    Shield code (pushed initial 6).mem v.mem :=
  ((packet_shield env).2 es v run).2

theorem outer_bytes {es v} (env : Boundary c plaintext offset)
    (run : Execution c plaintext offset es v) {q : Address}
    (held : code q) (outside : ¬(stack initial).Contains q) :
    v.mem.read8 q = initial.mem.read8 q := by
  rw [(caller_bytes env run).byte q held]
  apply Crypto.ARM64.Imported.read8_of_cell
  exact stack_prefix_outside (bytes := Discv5.Bucket.ARM64.savedBytes initial 6)
    env.origin.entry (by rw [Discv5.Bucket.ARM64.saved_length]) outside

end Discv5.HandleMessage.ARM64
