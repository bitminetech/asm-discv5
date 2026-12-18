import ImportedProofs.Discv5HandleMessage.Borrow
import ImportedProofs.Discv5HandleMessage.RISCV64Exit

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

def prologue (base : Address) (initial : Machine) :=
  observed initial base (siteAt 0) :: spillTrace initial base 13

theorem prologue_run (entry : SaveEntry p initial base)
    (arg : initial.regs.get? .x10 = some l.scratch.base) (v : l.Valid d)
    (input : Incoming l (ramView p initial) plaintext offset)
    (sep : ∀ q, Borrowed l q → ∀ b, (stack initial).Contains b → p.physical q ≠ p.physical b) :
    let t := pushState p initial base 13
    BodyReplay base (link initial) initial (prologue base initial) t ∧
    t.regs.get? .PC = some (sitePC base 14) ∧ t.regs.get? .x2 = some (stack initial).base ∧ t.regs.get? .x10 = some l.scratch.base ∧
    fixedRegs t = fixedRegs initial ∧
    Incoming l (ramView p t) plaintext offset ∧ Retained l (ramView p initial) (ramView p t) := by
  let t := pushState p initial base 13
  have saved : Shield (Borrowed l) (ramView p initial) (ramView p t) := by
    constructor
    intro q hit
    have frame := (prologue_frame entry 13 (by decide)).outside (p.physical q) (by
      rintro ⟨b,k,eq⟩
      exact sep q hit b k eq)
    exact congrArg (fun v => Option.getD v 0) frame
  obtain ⟨plain,held⟩ := after_save v input saved
  have frame := (setup entry).2
  have fixed : fixedRegs t = fixedRegs initial :=
    Prod.ext (frame.stable.1.registers .x3 rfl) (frame.stable.1.registers .x4 rfl)
  obtain ⟨pc,sp,_,work,_⟩ := setup_cursor p initial base
  exact ⟨(setup entry).1,pc,sp,work.trans arg,fixed,plain,held⟩

end Discv5.HandleMessage.RISCV64
