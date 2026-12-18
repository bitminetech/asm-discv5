import ImportedProofs.Discv5HandleMessage.RISCV64Prologue

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 445000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {initial : Machine}
variable {d : SendMessage.Input}


def shortTrace (base : Address) (initial : Machine) (l : Layout) :=
  prologue base initial ++ (headTrace base l ++ exitTrace initial base)

theorem short_length (initial : Machine) (l : Layout) :
    (shortTrace base initial l).length = 36 := rfl

theorem head_frame (base : Address) (l : Layout) (s : Machine) (n : Nat) :
    let z := headState base l n s
    z.mem = s.mem ∧ z.regs.get? .x2 = s.regs.get? .x2 ∧ fixedRegs z = fixedRegs s := by
  refine ⟨rfl,?_,Prod.ext ?_ ?_⟩ <;>
    simp (disch := decide) only [fixedRegs,headState,shortBodyState,branchState,
      countState,plainState,read_put_other,advance_other]

theorem short_run (entry : SaveEntry p initial base)
    (arg : initial.regs.get? .x10 = some l.scratch.base) (v : l.Valid d)
    (input : Incoming l (ramView p initial) plaintext offset)
    (sep : ∀ q, Borrowed l q → ∀ b, (stack initial).Contains b → p.physical q ≠ p.physical b)
    (small : plaintext.size < 2)
    (region : RegionReady p (pushState p initial base 13) base (link initial))
    (read : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem →
      WordRead p t (l.plaintext.base + 16#64))
    (distinct : DistinctSlots p initial)
    (platform : ExitPlatform p initial (headState base l plaintext.size (pushState p initial base 13)) base) :
    reference plaintext.data.toList = .short ∧
    ∃ t, BodyReplay base (link initial) initial (shortTrace base initial l) t ∧
      t.mem = (pushState p initial base 13).mem ∧ Retained l (ramView p initial) (ramView p t) ∧
      OnPing.RISCV64.Returned initial t := by
  have decision := short (xs := plaintext.data.toList) (by
    rw [Array.length_toList]
    exact small)
  obtain ⟨startPath,pc,stackEq,work,fixed,plain,kept⟩ := prologue_run entry arg v input sep
  let z := headState base l plaintext.size (pushState p initial base 13)
  obtain ⟨steps,_,cursor⟩ := head_run region pc work plain read
  rw [if_pos small] at cursor
  obtain ⟨same,sp,regs⟩ := head_frame base l (pushState p initial base 13) plaintext.size
  have stable : Shield (fun _ => True) (ramView p (pushState p initial base 13)) (ramView p z) := by
    have eq : ramView p z = ramView p (pushState p initial base 13) := by
      change z.mem = (pushState p initial base 13).mem at same
      simp only [ramView,view,same]
    rw [eq]
    exact ⟨fun _ _ => rfl⟩
  obtain ⟨t,finishPath,mem,abi⟩ := leave entry cursor (sp.trans stackEq)
    (regs.trans fixed) stable (fun _ _ => trivial) distinct platform
  have frame := mem.trans same
  refine ⟨decision,t,startPath.append (steps.append finishPath),frame,?_,abi⟩
  have eq : ramView p t = ramView p (pushState p initial base 13) := by simp only [ramView,view,frame]
  rw [eq]
  exact kept

end Discv5.HandleMessage.RISCV64
