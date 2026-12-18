import ImportedProofs.Discv5HandleMessage.ARM64Prologue

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 445000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (stack pushed savedBytes saved_length setupTrace)
variable {d : SendMessage.Input}


def shortTrace (initial : State) (l : Layout) :=
  prologue initial ++ (headTrace initial.pc l ++ finishTrace initial)

theorem short_length (initial : State) (l : Layout) :
    (shortTrace initial l).length = 20 := rfl

theorem head_frame (s : State) (n : Nat) :
    let z := headState initial.pc n s
    z.mem = s.mem ∧ z.sp = s.sp ∧ fixedRegs z = fixedRegs s := by
  exact ⟨rfl,rfl,rfl⟩

theorem short_run (entry : SaveEntry initial)
    (arg : initial.readReg64 (.gpr 0) = l.scratch.base) (v : l.Valid d)
    (input : Incoming l initial.mem plaintext offset)
    (sep : ∀ q, Borrowed l q → ¬(stack initial).Contains q)
    (small : plaintext.size < 2)
    (read : (pushed initial 6).mem.canRead (l.plaintext.base + 16#64) 8 = true)
    (restore : ∀ q, (stack initial).Contains q → (pushed initial 6).mem.canRead q 1 = true) :
    reference plaintext.data.toList = .short ∧
    ∃ t, Replay initial.pc (continuation initial) initial (shortTrace initial l) t ∧
      t.mem = (pushed initial 6).mem ∧ Retained l initial.mem t.mem ∧
      OnPing.ARM64.Returned initial t := by
  have decision := short (xs := plaintext.data.toList) (by
    rw [Array.length_toList]
    exact small)
  obtain ⟨startPath,pc,stackEq,work,fixed,plain,kept⟩ := prologue_run entry arg v input sep
  let z := headState initial.pc plaintext.size (pushed initial 6)
  obtain ⟨steps,cursor⟩ := head_run entry pc work plain read
  rw [if_pos small] at cursor
  obtain ⟨same,sp,regs⟩ := head_frame (initial := initial) (pushed initial 6) plaintext.size
  have stable : Shield (fun _ => True) (pushed initial 6).mem z.mem := by
    rw [show z.mem = _ from same]
    exact ⟨fun _ _ => rfl⟩
  obtain ⟨t,finishPath,mem,abi⟩ := leave entry cursor (sp.trans stackEq)
    (regs.trans fixed) stable (fun _ _ => trivial) restore
  have frame := mem.trans same
  refine ⟨decision,t,startPath.append (steps.append finishPath),frame,?_,abi⟩
  rw [frame]
  exact kept

end Discv5.HandleMessage.ARM64
