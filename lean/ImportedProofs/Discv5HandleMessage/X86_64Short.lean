import ImportedProofs.Discv5HandleMessage.X86_64Prologue

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 445000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode.X86_64 (fixedRegs)
open Discv5.NodeAdd.X86_64 (spills)
variable {d : SendMessage.Input}


def shortTrace (initial : Cpu) (l : Layout) :=
  prologue initial ++ (headTrace initial.rip l ++ finishTrace initial)

theorem short_length (initial : Cpu) (l : Layout) :
    (shortTrace initial l).length = 20 := rfl

theorem head_frame (s : Cpu) (n : Nat) :
    let z := headState initial.rip n s
    z.mem = s.mem ∧ z.regs.rsp = s.regs.rsp ∧ fixedRegs z = fixedRegs s := by
  refine ⟨rfl,rfl,?_⟩
  simp only [fixedRegs,Crypto.X86_64.platformState,headState,shortBodyState,
    countState,plainState,movePC,Flags.sub,Flags.fromResult]

theorem short_run (entry : SaveEntry initial)
    (arg : initial.regs.rdi = l.scratch.base) (v : l.Valid d)
    (input : Incoming l (byteView initial.mem) plaintext offset)
    (sep : ∀ q, Borrowed l q → ¬(stack initial).Contains q)
    (small : plaintext.size < 2)
    (valid : canonical (sitePC initial.rip 71) = true)
    (top : initial.regs.rsp.toNat + 8 ≤ 2^64)
    (back : canonical (continuation initial) = true) :
    reference plaintext.data.toList = .short ∧
    ∃ t, Replay initial.rip (continuation initial) initial (shortTrace initial l) t ∧
      t.mem = (frameState initial).mem ∧ Retained l (byteView initial.mem) (byteView t.mem) ∧
      OnPing.X86_64.Returned initial t := by
  have decision := short (xs := plaintext.data.toList) (by
    rw [Array.length_toList]
    exact small)
  obtain ⟨startPath,pc,stackEq,work,fixed,plain,kept⟩ := prologue_run entry arg v input sep
  let z := headState initial.rip plaintext.size (frameState initial)
  obtain ⟨steps,cursor⟩ := head_run entry pc work plain valid
  rw [if_pos small] at cursor
  obtain ⟨same,sp,regs⟩ := head_frame (initial := initial) (frameState initial) plaintext.size
  have stable : Shield (fun _ => True) (byteView (frameState initial).mem) (byteView z.mem) := by
    rw [show z.mem = _ from same]
    exact ⟨fun _ _ => rfl⟩
  obtain ⟨t,finishPath,mem,abi⟩ := leave entry cursor (sp.trans stackEq)
    (regs.trans fixed) stable (fun _ _ => trivial) (fun _ _ => trivial) top back
  have frame := mem.trans same
  refine ⟨decision,t,startPath.append (steps.append finishPath),frame,?_,abi⟩
  rw [frame]
  exact kept

end Discv5.HandleMessage.X86_64
