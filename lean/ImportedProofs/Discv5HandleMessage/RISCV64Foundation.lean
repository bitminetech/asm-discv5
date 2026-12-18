import ImportedProofs.Discv5HandleMessage.RISCV64LocalSafety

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

structure Origin (p : Placement) (base : Address) (l : Layout) (code : Word → Prop) (d : SendMessage.Input)
    (initial : Machine) (plaintext : ByteArray) (offset : Nat) : Prop where
  entry : SaveEntry p initial base
  arg : initial.regs.get? .x10 = some l.scratch.base
  valid : l.Valid d
  input : Incoming l (ramView p initial) plaintext offset
  grants : LocalGrants p base l initial
  separate : ∀ q, Borrowed l q → ∀ b, (stack initial).Contains b → p.physical q ≠ p.physical b
  free : ∀ q, code q → ¬l.scratch.Contains q
  saved : ∀ q, (stack initial).Contains q → code q
  image : ∀ q, (callerCode base).Contains q → code q
  distinct : DistinctSlots p initial
  unique : Reply.RISCV64.Unique p l code
  aligned : (stack initial).base.toNat % 16 = 0

/-- Facts propagated from the native saves to each dispatcher boundary. -/
structure Station (p : Placement) (base : Address) (l : Layout) (code : Word → Prop) (initial s : Machine) : Prop where
  data : Retained l (ramView p initial) (ramView p s)
  saved : Shield code (ramView p (pushState p initial base 13)) (ramView p s)
  stack : s.regs.get? .x2 = some (stack initial).base
  fixed : fixedRegs s = fixedRegs initial
  resident : Resident s

theorem Station.next (here : Station p base l code initial s)
    (segment : Framed p l code s t) (regs : Resident t) : Station p base l code initial t :=
  ⟨here.data.trans segment.data,here.saved.trans segment.protectedBytes,
    segment.stack.trans here.stack,segment.fixed.trans here.fixed,regs⟩

theorem Origin.begin_run (h : Origin p base l code d initial plaintext offset) :
    let s := pushState p initial base 13
    BodyReplay base (link initial) initial (prologue base initial) s ∧
    s.regs.get? .PC = some (sitePC base 14) ∧ s.regs.get? .x10 = some l.scratch.base ∧
    Incoming l (ramView p s) plaintext offset ∧ Station p base l code initial s := by
  obtain ⟨path,pc,stack,work,fixed,plain,kept⟩ :=
    prologue_run h.entry h.arg h.valid h.input h.separate
  have regs : Resident (pushState p initial base 13) := by
    intro j hj
    rw [Discv5.Bucket.RISCV64.saved_values_equal]
    exact h.entry.saved j hj
  exact ⟨path,pc,work,plain,kept,⟨fun _ _ => rfl⟩,stack,fixed,regs⟩

theorem Origin.local (h : Origin p base l code d initial plaintext offset) :
    LocalSafety p base l initial (wrapper base initial l offset (reference plaintext.data.toList)) :=
  local_safety h.entry h.valid h.input h.grants

end Discv5.HandleMessage.RISCV64
