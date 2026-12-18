import ImportedProofs.Discv5HandleMessage.ARM64Branch

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 480000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode.ARM64 (fixedRegs)
variable {v : State} {h : Handler} {code : Address → Prop}

theorem join_frame (initial : State) (v : State) (h : Handler) :
    let z := joinState initial.pc v h
    z.sp = v.sp ∧ fixedRegs z = fixedRegs v ∧ z.mem = v.mem := by
  cases h <;> exact ⟨rfl,rfl,rfl⟩

theorem after_handler {g : Service (HandlerTrace h)}
    (cert : Certified code s g) (ready : g.entry)
    {e : HandlerTrace h} (path : g.run e v)
    (back : continuation s = sitePC initial.pc (resume h))
    (entry : SaveEntry initial)
    (image : ImageLoaded initial.pc s.mem)
    (cover : ∀ q, (callerCode initial).Contains q → code q)
    (exec : ∀ i, v.mem.canExec (sitePC initial.pc i) 4 = true) :
    let z := joinState initial.pc v h
    g.result e v ∧ g.safe e v ∧ g.isolated e v ∧ g.effects e v ∧
    Replay initial.pc (continuation initial) v (joinTrace initial.pc h) z ∧ (joinTrace initial.pc h).length ≤ 1 ∧
    Cursor initial 82 z ∧ z.sp = s.sp ∧ fixedRegs z = fixedRegs s ∧
    z.mem = v.mem ∧ (∀ q, code q → z.mem.read8 q = s.mem.read8 q) := by
  obtain ⟨result,safe,race,effects,abi,same⟩ := cert.check ready _ _ path
  have atSite : Cursor initial (resume h) v :=
    ⟨abi.pc.trans back,abi.running,image_preserved entry image exec (fun q hit => same q (cover q hit))⟩
  obtain ⟨replay,cursor⟩ := join_run h entry atSite
  obtain ⟨stack,fixed,bytes⟩ := join_frame initial v h
  refine ⟨result,safe,race,effects,replay,join_bound _ _,cursor,stack.trans abi.sp,
    fixed.trans abi.fixed,bytes,?_⟩
  intro q hit
  rw [bytes]
  exact same q hit

end Discv5.HandleMessage.ARM64
