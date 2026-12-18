import ImportedProofs.Discv5HandleMessage.RISCV64Short
import ImportedProofs.Discv5HandleMessage.RISCV64Return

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


def LocalReturn (base : Address) (initial : Machine) (xs : List Access) (t : Machine) :=
  BodyReplay base (link initial) initial xs t ∧ t.regs.get? .PC = some (link initial)

theorem short_complete (entry : SaveEntry p initial base)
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
    (∃ xs t, LocalReturn base initial xs t) ∧
    ∀ xs t, LocalReturn base initial xs t →
      xs = shortTrace base initial l ∧ xs.length = 36 ∧
      t.mem = (pushState p initial base 13).mem ∧ Retained l (ramView p initial) (ramView p t) ∧
      OnPing.RISCV64.Returned initial t := by
  obtain ⟨decision,t,run,frame,kept,abi⟩ :=
    short_run entry arg v input sep small region read distinct platform
  refine ⟨decision,⟨_,t,run,abi.pc⟩,?_⟩
  rintro xs u ⟨path,pc⟩
  obtain ⟨rfl,rfl⟩ := run.return_unique path abi.pc pc
  exact ⟨rfl,short_length initial l,frame,kept,abi⟩

end Discv5.HandleMessage.RISCV64
