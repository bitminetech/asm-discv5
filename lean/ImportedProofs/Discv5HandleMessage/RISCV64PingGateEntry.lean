import ImportedProofs.Discv5HandleMessage.RISCV64PingHost
import ImportedProofs.Discv5HandleMessage.Allocation

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)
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
variable {c : SendMessage.RISCV64.Context p l d (Reply.loan l (loan l code))}

structure SaveMap (p : Placement) (s : Machine) (base : Address) : Prop where
  callerValid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains (link s)
  callerLoaded : ImageMapped (view p s) base linkedBytes
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Stable p s t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Stable p s t → ∀ addr, Span (stack s) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (stack s).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack s) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  disjoint : ∀ a b, (callerCode base).Contains a → (stack s).Contains b → p.physical a ≠ p.physical b

theorem from_dispatch (arch : l.isa = .riscv64) (allocation : FrameAt (outer l) sp)
    (mapping : SaveMap p initial base)
    (pc : initial.regs.get? .PC = some base)
    (reg : initial.regs.get? .x2 = some sp)
    (saved : ∀ j < 13, ∃ v, savedGpr initial j = some v)
    (work : initial.regs.get? .x10 = some l.scratch.base)
    (data : HandleMessage.Supplied l m (ramView p initial) d b id xs .ping)
    (stored : HandleMessage.Stored l (ramView p initial) body id xs)
    (room : ReplyRoom l d (response (pingInput l m d id)) code)
    (host : MessageHost room.area.valid base (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) c initial) :
    Entry base (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) c initial := by
  have atSP : stackPointer initial = sp := by rw [stackPointer,reg]; rfl
  have givenSP : initial.regs.get? .x2 = some (stackPointer initial) := by rw [atSP]; exact reg
  have bytes : (outer l).bytes = 112 + 0 := by
    change (match l.isa with | .arm64 => 96 | .x86_64 => 64 | .riscv64 => 112) = _
    rw [arch]
  obtain ⟨low,baseEq,inside⟩ := allocation.save (u := (stackPointer initial)) 112 0 bytes
    (by rw [atSP]; exact (BitVec.sub_zero sp).symm)
  have linkSize : l.linkBytes = 0 := by
    unfold SendMessage.Layout.linkBytes PacketEncode.Frame.linkSize
    rw [arch]; rfl
  have position : (stack initial).base = level l := by
    change ((stackPointer initial) - BitVec.ofNat 64 112) = level l
    rw [baseEq]
    change (level l + BitVec.ofNat 64 l.linkBytes) = level l
    rw [linkSize]
    exact BitVec.add_zero _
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
    profile := mapping.profile
    fetchRam := mapping.fetchRam
    stackWriteRam := mapping.stackWriteRam
    normal := mapping.normal
    contiguous := mapping.contiguous
    disjoint := mapping.disjoint }
  obtain ⟨before,src,parsed,incoming⟩ := data
  have origin : Start p base l d (pingInput l m d id) code initial := {
    space := HandleMessage.ping_space stored room
    entry := entry
    arch := arch
    sp := position
    work := work
    input := before
    parsed := parsed
    source := src
    image := host.image
    distinct := host.distinct
    aligned := host.aligned
    region := host.savedRegion }
  exact message_entry host origin incoming

end Discv5.OnPing.RISCV64
