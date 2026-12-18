import ImportedProofs.Discv5HandleMessage.X86_64Branch

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 480000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode.X86_64 (fixedRegs)
variable {v : Cpu} {h : Handler} {code : Address → Prop}

theorem join_frame (initial : Cpu) (v : Cpu) (h : Handler) :
    let z := joinState initial.rip v h
    z.regs.rsp = v.regs.rsp ∧ fixedRegs z = fixedRegs v ∧ z.mem = v.mem := by
  cases h <;> exact ⟨rfl,rfl,rfl⟩

theorem after_handler {g : Service (HandlerTrace h)}
    (cert : Certified code s g) (ready : g.entry)
    {e : HandlerTrace h} (path : g.run e v)
    (back : continuation s = sitePC initial.rip (resume h))
    (entry : SaveEntry initial)
    (image : ImageLoaded initial.rip s.mem)
    (cover : ∀ q, (callerCode initial).Contains q → code q)
    (valid : canonical (sitePC initial.rip 71) = true) :
    let z := joinState initial.rip v h
    g.result e v ∧ g.safe e v ∧ g.isolated e v ∧ g.effects e v ∧
    Replay initial.rip (continuation initial) v (joinTrace initial.rip h) z ∧ (joinTrace initial.rip h).length ≤ 1 ∧
    Cursor initial 71 z ∧ z.regs.rsp = s.regs.rsp + 8#64 ∧ fixedRegs z = fixedRegs s ∧
    z.mem = v.mem ∧ (∀ q, code q → (byteView z.mem).read8 q = (byteView s.mem).read8 q) := by
  obtain ⟨result,safe,race,effects,abi,same⟩ := cert.check ready _ _ path
  have atSite : Cursor initial (resume h) v :=
    ⟨abi.pc.trans back,abi.running,image_preserved entry image (fun q hit => same q (cover q hit))⟩
  obtain ⟨replay,cursor⟩ := join_run h entry atSite valid
  obtain ⟨stack,fixed,bytes⟩ := join_frame initial v h
  refine ⟨result,safe,race,effects,replay,join_bound _ _,cursor,stack.trans abi.sp,
    fixed.trans abi.fixed,bytes,?_⟩
  intro q hit
  rw [bytes]
  exact same q hit

end Discv5.HandleMessage.X86_64
