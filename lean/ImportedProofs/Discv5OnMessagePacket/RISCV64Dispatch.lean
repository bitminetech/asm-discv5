import ImportedProofs.Discv5OnMessagePacket.Borrow
import ImportedProofs.Discv5OnMessagePacket.RISCV64Launch
import ImportedProofs.Discv5HandleMessage.RISCV64Foundation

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

open OnMessagePacket (borrowed_stack borrowed_data dispatch_base stack_slice)
open OnMessagePacket.RISCV64 (Arguments actual)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

structure PacketHost (p : Placement) (base : Address) (l : Layout) (code : Word → Prop)
    (initial : Machine) : Prop where
  savedRegs : ∀ i < 13, ∃ v, savedGpr initial i = some v
  callerValid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains (link initial)
  callerLoaded : Present p initial base
  profile : ∀ t, Stable p initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Stable p initial t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Stable p initial t → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (stack initial).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  disjoint : ∀ a b, (callerCode base).Contains a → (stack initial).Contains b → p.physical a ≠ p.physical b
  grants : LocalGrants p base l initial
  free : ∀ q, code q → ¬l.scratch.Contains q
  saved : ∀ q, (stack initial).Contains q → code q
  image : ∀ q, (callerCode base).Contains q → code q
  unique : Reply.RISCV64.Unique p l code

theorem packet_origin {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (input : Incoming l (ramView p initial) plaintext 24)
    (args : Arguments l.scratch.base slot initial .dispatch)
    (pc : initial.regs.get? .PC = some base)
    (reg : initial.regs.get? .x2 = some (stackPointer initial))
    (ptr : (stackPointer initial) = l.sp - 112#64) (aligned : (stackPointer initial).toNat % 16 = 0)
    (host : PacketHost p base l code initial) :
    Origin p base l code d initial plaintext 24 := by
  simp only [Arguments,actual,OnMessagePacket.Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    and_true] at args
  obtain ⟨enough,frame⟩ := stack_slice valid (stackPointer initial) 112 112 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have save : SaveEntry p initial base :=
    ⟨pc,
     reg,
     enough,
     aligned,
     host.savedRegs,
     host.callerValid,
     host.alignment,
     host.outside,
     host.callerLoaded,
     host.profile,
     host.fetchRam,
     host.stackWriteRam,
     host.normal,
     host.contiguous,
     host.disjoint⟩
  have inside (q : Address) (h : Borrowed l q) : Reply.footprint l code q := by
    rcases borrowed_data valid h with ctx|queue|state
    · exact .inr (.inr (.inr (.inr (.inl ctx))))
    · exact .inr (.inr (.inr (.inr (.inr queue))))
    · exact .inr (.inr (.inr (.inl state)))
  have apart (q : Address) (h : Borrowed l q) (b : Address) (st : (stack initial).Contains b) :
      p.physical q ≠ p.physical b := by
    intro eq
    have same := host.unique q b (inside _ h) (.inl (host.saved b st)) eq
    exact borrowed_stack valid h (same.symm ▸ frame.2 _ st)
  have distinct : DistinctSlots p initial :=
    fun a b x y => host.unique a b (.inl (host.saved _ x)) (.inl (host.saved _ y))
  exact ⟨save,
    args,
    valid,
    input,
    host.grants,
    apart,
    host.free,
    host.saved,
    host.image,
    distinct,
    host.unique,
    dispatch_base _ 112 enough aligned (by decide)⟩

end Discv5.HandleMessage.RISCV64
