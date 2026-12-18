import Proofs.Discv5ShellOpenX86_64WindowsScratch

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.Bucket.X86_64 (read_write_word writeN_outside call_effect)

def called (t : Cpu) (link target : Val) := (t.push .q link).setRip target

structure CallFacts (ep : UDPEndpoint) (s t : Cpu) (c : Exchange) (flags : Clobbers)
    (slot : Slot) (link target : Val) (old : Option UInt32 := none) : Prop where
  run : Replay c flags s t
    [.user (projected (layout ep s) slot)] [] (called t link target) old old
  safe : (Observation.user (projected (layout ep s) slot)).Within s
  stack : (called t link target).regs.rsp = s.regs.rsp - 656
  stored : continuation (called t link target) = link
  confined : Confined s t.mem (called t link target).mem

theorem Path.call {old} (p : Path ep s c flags t v i n log old) (e : Entry g ep s)
    (link target delta : Val) (meaning : instruction i = ⟨.call (.rel delta), 5⟩)
    (edge : pcAt s.rip i + 5#64 = link) (dest : link + delta = target)
    (exec : canonical target = true)
    (width : widths[i.val]! = 5 := by rfl)
    (rd : (layout ep s).read i.val = none := by rfl)
    (wr : (layout ep s).write i.val = some (localBase s - 8, 8) := by rfl) :
    CallFacts ep s t c flags i link target old := by
  have pc := (congrArg (· + 5#64) p.pc).trans edge
  have valid : canonical (t.rip + 5#64 + delta) = true := by
    rw [pc, dest]
    exact exec
  have retired : step ⟨.call (.rel delta), 5⟩ t = called t link target := by
    rw [call_effect _ _ p.work.live valid, pc, dest]; rfl
  have observed : observe t ⟨.call (.rel delta), 5⟩ = projected (layout ep s) i := by
    change Access.mk t.rip 5 none (some (t.regs.rsp - 8, 8)) = _
    rw [p.pc, p.work.stack, projected, width, rd, wr]; rfl
  have stack : t.regs.rsp - 8 = s.regs.rsp - 656 := by
    rw [p.work.stack, localBase, BitVec.sub_sub]; rfl
  have area (a : Nat) (h : a < 8) : (workArea s).Contains (localBase s - 8 + BitVec.ofNat 64 a) := by
    rw [← p.work.stack, stack]
    simpa only [BitVec.add_zero] using workArea_span e (width := 656) (off := 0) (i := a)
      (by decide) (by omega) (by omega)
  refine ⟨?_, ⟨parent_fetch_within (slot := i) e rfl (slot_bounds i),
    AccessWithin.writeOnly rd wr (fun a h => .inl (workInFrame (area a h)))⟩, ?_, ?_, ?_⟩
  · rw [← observed]
    exact ordinaryPending old e i _ meaning p.work.live p.work.frame p.pc retired
  · exact stack
  · exact read_write_word t.mem (t.regs.rsp - 8) link
  · intro a away
    apply writeN_outside
    intro j h same
    apply away
    rw [same]
    rw [← p.work.stack] at area
    exact area j h

end Discv5.ShellOpen.X86_64.Windows
