import ImportedProofs.Discv5HandleMessage.RISCV64NodesHost
import ImportedProofs.Discv5HandleMessage.Allocation

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)
open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)
open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
open LookupAdvance (lookupArea)
open OnPong (Compatible privateByte)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage (FrameAt Directory Stored pingInput pongInput findInput nodesInput ReplyRoom)
open MsgFinish (nativeBytes)
open Discv5.Bucket.RISCV64 (Stable OrdinaryWordWrite)

variable {l : Layout} {d : SendMessage.Input} {code : Address → Prop} {initial : Machine}
  {m : Arm64.Memory} {body id : ByteArray} {xs : List EthLib.Serialization.Rlp.Item}
  {b : Directory} {sp : Word}
variable {p : Placement} {base : Address}
variable {c : Driver p base l (nodesInput l m d b id xs) d code initial}

structure SaveMap (p : Placement) (s : Machine) (base : Address) : Prop where
  callerValid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains (link s)
  callerLoaded : ImageMapped (view p s) base linkedBytes
  integerM : ∀ t, Discv5.Bucket.RISCV64.Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t
  optionalM : ∀ t, Discv5.Bucket.RISCV64.Stable p s t → ∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  profile : ∀ t, Discv5.Bucket.RISCV64.Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Discv5.Bucket.RISCV64.Stable p s t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Discv5.Bucket.RISCV64.Stable p s t → ∀ addr, Span (stack s) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (stack s).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack s) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  disjoint : ∀ a b, (callerCode base).Contains a → (stack s).Contains b → p.physical a ≠ p.physical b

theorem from_dispatch (arch : l.isa = .riscv64) (allocation : FrameAt (own l) sp)
    (mapping : SaveMap p initial base)
    (pc : initial.regs.get? .PC = some base)
    (reg : initial.regs.get? .x2 = some sp)
    (saved : ∀ j < 13, ∃ v, savedGpr initial j = some v)
    (work : initial.regs.get? .x10 = some l.scratch.base)
    (data : HandleMessage.Supplied l m (ramView p initial) d b id xs .nodes)
    {r : OnAddNode.Reader} (views : Views r m)
    (needs : HandleMessage.Needs l m d b id xs .nodes)
    (held : HandleMessage.Retained l m (ramView p initial))
    (usable : Selected (nodesInput l m d b id xs) → UsableLookup (activeRow r l (nodesInput l m d b id xs)))
    (host : MessageHost c) :
    Boundary c := by
  have atSP : stackPointer initial = sp := by rw [stackPointer,reg]; rfl
  have givenSP : initial.regs.get? .x2 = some (stackPointer initial) := by rw [atSP]; exact reg
  have bytes : (own l).bytes = 112 + 0 := by
    change (match l.isa with | .arm64 => 96 | .x86_64 => 80 | .riscv64 => 112) = _
    rw [arch]
  obtain ⟨low,baseEq,inside⟩ := allocation.save (u := (stackPointer initial)) 112 0 bytes
    (by rw [atSP]; exact (BitVec.sub_zero sp).symm)
  have position : (stack initial).base = top l := by
    exact baseEq
  have entry : SaveEntry p initial base := {
    pc := pc
    stackReg := givenSP
    stackLower := low
    stackAligned := by rw [atSP]; exact allocation.aligned
    saved := saved
    callerValid := mapping.callerValid
    alignment := mapping.alignment
    outside := mapping.outside
    callerLoaded := mapping.callerLoaded
    integerM := mapping.integerM
    optionalM := mapping.optionalM
    profile := mapping.profile
    fetchRam := mapping.fetchRam
    stackWriteRam := mapping.stackWriteRam
    normal := mapping.normal
    contiguous := mapping.contiguous
    disjoint := mapping.disjoint }
  obtain ⟨before,sources⟩ := data
  have origin : Start p base l (nodesInput l m d b id xs) d code initial := {
    entry := entry
    arch := arch
    sp := position
    work := work
    image := host.image
    envelope := host.envelope
    retire := host.retire
    before := before
    linear := host.linear
    scratchAligned := host.scratchAligned
    aligned := host.aligned }
  apply message_entry host origin
  intro sel
  refine ⟨sources,?_⟩
  rw [HandleMessage.active_preserved views (record_views p initial) before.valid needs held]
  exact usable sel

end Discv5.OnNodes.RISCV64
