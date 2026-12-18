import ImportedProofs.Discv5OnMessagePacket.RISCV64Handle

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


/-- Carry the protected caller bytes through the final join as well as
    through the dispatcher's own stack restoration. -/
theorem packet_tail (o : Origin p base l code d initial plaintext offset)
    (hit : outcome = .identified id xs (some h))
    (checked : certified c (handoffParts base initial l offset body outcome h) t)
    (prepared : Offered p base l code initial t h (c.child h) d b body id xs)
    (entry : (selectedService c id xs h t).entry)
    (host : ReturnHost c offset body outcome)
    {e : HandlerTrace h} (run : (selectedService c id xs h t).run e u) :
    Audit c (.handle id xs h) t (.handler h e) u ∧
    Complete c [.native (joinTrace base h),.native (exitTrace initial base)] u (fun v => Shield code (ramView p (pushState p initial base 13)) (ramView p v)) := by
  have cert := selected_certified c id xs h t
  obtain ⟨bound,_,returns⟩ := service_returns cert entry
  have platform := host.resume id xs h t e u hit checked.reaches run
  obtain ⟨result,safe,isolated,effects,go,_,restore⟩ :=
    prepared.departure.recover platform cert entry run
  have joined := Block.native (c := c) go
  have reached : Reaches c (beforeExit base initial l offset body outcome) (joinState base u h) := by
    rw [handle_parts hit]
    obtain ⟨_,before⟩ := checked.reaches
    exact ⟨_,before.append (.cons (.handler run) joined.fixed.run)⟩
  obtain ⟨v,finish,same,_⟩ := restore.finish o (host.restore _ reached)
  refine ⟨.handler entry run bound result safe isolated effects (returns _ _ run),?_⟩
  apply (joined.append (Block.native finish)).complete
  simp only [ramView,view,same]
  exact restore.saved

theorem packet_handler (o : Origin p base l code d initial plaintext offset)
    (hit : outcome = .identified id xs (some h))
    (checked : certified c (handoffParts base initial l offset body outcome h) t)
    (prepared : Offered p base l code initial t h (c.child h) d b body id xs)
    (entry : (selectedService c id xs h t).entry)
    (host : ReturnHost c offset body outcome) :
    Complete c (beforeExit base initial l offset body outcome ++ [.native (exitTrace initial base)])
      initial (fun v => Shield code (ramView p (pushState p initial base 13)) (ramView p v)) := by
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

theorem packet_long (o : Origin p base l code d initial plaintext offset)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (decision : inspect tag body = outcome)
    (env : DispatchHost c offset tag body outcome)
    (host : ReturnHost c offset body outcome) :
    Complete c (parts base initial l offset body outcome) initial (fun v => Shield code (ramView p (pushState p initial base 13)) (ramView p v)) := by
  have long : outcome ≠ .short := decision ▸ inspect_long tag body
  rw [long_parts long]
  obtain ⟨t,waiting⟩ := dispatch_prefix o size split decision env
  rcases waiting with ⟨path,restore,_,_,_⟩ | ⟨id,xs,h,hit,path,prepared,entry⟩
  · obtain ⟨v,finish,same,_⟩ := restore.finish o (host.restore t path.reaches)
    obtain ⟨_,steps⟩ := path
    apply (steps.append (Block.native finish)).complete
    simp only [ramView,view,same]
    exact restore.saved
  · exact packet_handler o hit path prepared entry host

theorem packet_shield (env : Boundary c plaintext offset) :
    Complete c (parts base initial l offset (messageBody plaintext) (reference plaintext.data.toList)) initial (fun v => Shield code (ramView p (pushState p initial base 13)) (ramView p v)) := by
  have o := env.origin
  by_cases small : plaintext.size < 2
  · obtain ⟨decision,v,path,same,_,_⟩ :=
      short_run o.entry o.arg o.valid o.input o.separate small
        (env.shortRegion small) (env.shortRead small) o.distinct (env.shortExit small)
    rw [decision]
    apply (Block.native (c := c) path).complete
    simp only [ramView,view,same]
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
    Shield code (ramView p (pushState p initial base 13)) (ramView p v) :=
  ((packet_shield env).2 es v run).2

theorem outer_bytes {es v} (env : Boundary c plaintext offset)
    (run : Execution c plaintext offset es v) {q : Address}
    (held : code q) (outside : ¬(stack initial).Contains q) :
    (ramView p v).read8 q = (ramView p initial).read8 q := by
  rw [(caller_bytes env run).byte q held]
  have same := (prologue_frame env.origin.entry 13 (by decide)).outside (p.physical q) (by
    rintro ⟨b,h,eq⟩
    have dist := env.origin.unique q b (.inl held) (.inl (env.origin.saved b h)) eq
    exact outside (dist.symm ▸ h))
  exact congrArg (fun z => Option.getD z 0) same

end Discv5.HandleMessage.RISCV64
