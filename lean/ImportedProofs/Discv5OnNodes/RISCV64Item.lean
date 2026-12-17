import ImportedProofs.Discv5OnPong.Index
import Requirements.Discv5ItemUIntRISCV64
import ImportedProofs.Discv5OnNodes.RISCV64Field

noncomputable section

namespace Discv5.ItemUInt.RISCV64
open Discv5.Baseline
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (codeView)

/-- Resolved code image, continuation and platform access permissions. -/
structure NodesMapping (layout : Discv5.Copy.RISCV64.Placement) (s : Machine) (base : Address) (image : Address → Prop) : Prop where
  text : ∀ q, (textRegion base).Contains q → image q
  fetch : FetchBoundary layout s base
  loaded : CodeLoaded layout base s
  linkAligned : (link s).toNat % 2 = 0
  linkOutside : ¬(textRegion base).Contains (link s)
  linkExecutable : layout.executable (link s)
  user : s.regs.get? .cur_privilege = some .User
  dataProfile : ∀ m, Kept s m → ∃ status : Address, ∃ mode : SATPMode,
    m.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run m = .ok mode m
  dataRAM : ∀ m, Kept s m → ∀ a width, DataGranted layout s a width →
    OrdinaryRead (codeView layout m) m a width (.Load .Data)
  addressUnmasked : ∀ m, Kept s m → ∀ a width, DataGranted layout s a width →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  executeGrant : ∀ a, (textRegion base).Contains a → layout.executable a
  dataGrant : ∀ a width, DataGranted layout s a width → ∀ i < width,
    layout.readable (a + BitVec.ofNat 64 i)

end Discv5.ItemUInt.RISCV64

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open SendMessage (Layout Word)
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

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {source : SendMessage.Input} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {d : Query} {r : Word}

def copyPlacement (p : Placement) : Discv5.Copy.RISCV64.Placement :=
  ⟨p.physical,p.executable,p.writable,p.readable,p.ordinary⟩

theorem item_view (p : Placement) (s : Machine) (q : Address) (n : Nat) :
    ItemUInt.RISCV64.readBytes (Copy.RISCV64.codeView (copyPlacement p) s) q n =
      Copy.ARM64.readBytes (ramView p s) q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [ItemUInt.RISCV64.readBytes,Copy.ARM64.readBytes,ih]
    rfl

structure ItemArgs (p : Placement) (l : Layout) (d : Query) (r : Word) (s : Machine) : Prop extends AtChild l s where
  work : ItemUInt.RISCV64.scratch s = l.scratch.base
  field : ItemUInt.RISCV64.item s = OnPong.field l d r
  incoming : Decoded (ramView p s) l d
  workReg : s.regs.get? .x10 = some (ItemUInt.RISCV64.scratch s)
  fieldReg : s.regs.get? .x11 = some (ItemUInt.RISCV64.item s)
  linkReg : s.regs.get? .x1 = some (ItemUInt.RISCV64.link s)

namespace ItemArgs
variable (h : ItemArgs p l d r s)
include h

theorem kind : ItemUInt.RISCV64.kind (copyPlacement p) s = (ramView p s).read64 (OnPong.field l d r) := by
  rw [ItemUInt.RISCV64.kind,h.field]
  exact (view_word p s ((OnPong.field l d r))).symm

theorem size : ItemUInt.RISCV64.length (copyPlacement p) s = width (ramView p s) (OnPong.field l d r) := by
  rw [ItemUInt.RISCV64.length,h.field]
  exact (view_word p s ((OnPong.field l d r) + 16#64)).symm

theorem offset : ItemUInt.RISCV64.payloadOffset (copyPlacement p) s = OnPong.start (ramView p s) (OnPong.field l d r) := by
  rw [ItemUInt.RISCV64.payloadOffset,h.field]
  exact (view_word p s ((OnPong.field l d r) + 8#64)).symm

theorem payload : ItemUInt.RISCV64.payload (copyPlacement p) s = OnPong.payload l (ramView p s) (OnPong.field l d r) := by
  rw [ItemUInt.RISCV64.payload,ItemUInt.RISCV64.payloadAddress,h.work,h.size,h.offset,item_view]
  rfl

theorem decoded (v : l.Valid source) : ItemUInt.RISCV64.ethlibResult (copyPlacement p) s = number d r := by
  rw [ItemUInt.RISCV64.ethlibResult,h.field,h.kind,h.size,h.payload]
  exact h.incoming.scalar r v

theorem enter (o : Start p base l i source code initial)
    (m : ItemUInt.RISCV64.NodesMapping (copyPlacement p) s (childPC base .item_uint) code)
    (pc : s.regs.get? .PC = some (childPC base .item_uint)) :
    ItemUInt.RISCV64.Entry (copyPlacement p) s (childPC base .item_uint) := by
  have v := o.before.valid
  refine ⟨pc,m.fetch,m.loaded,h.fieldReg,h.workReg,?_,?_,?_,⟨_,h.sp,o.envelope.aligned v⟩,h.linkReg,
    m.linkAligned,m.linkOutside,m.linkExecutable,m.user,m.dataProfile,m.dataRAM,m.addressUnmasked,
    m.executeGrant,m.dataGrant⟩
  · rw [h.field]; exact h.incoming.field_alignment v
  · rw [ItemUInt.RISCV64.itemRegion,h.field]
    exact h.incoming.readable v
  · rw [ItemUInt.RISCV64.parsedBytes,h.field,h.kind,h.size,h.work,h.offset]
    exact fun z pos => h.incoming.span v z.1 z.2.1 z.2.2 pos

theorem status (vld : l.Valid source) {xs} (checked : Equal ItemUInt.RISCV64.requirements)
    (entry : ItemUInt.RISCV64.Entry (copyPlacement p) s (childPC base .item_uint))
    (run : ItemUInt.RISCV64.Completed (copyPlacement p) (childPC base .item_uint) s t xs) :
    t.regs.get? .x11 = some ((if (number d r).isSome then 1#64 else 0#64)) ∧
    ∀ v, number d r = some v → t.regs.get? .x10 = some (v) := by
  have result := (checked.reference (copyPlacement p) s (childPC base .item_uint) t xs entry run)
  rw [ItemUInt.RISCV64.ethlibStatus,h.decoded vld] at result
  refine ⟨result.2,?_⟩
  intro v ok
  have word := result.1
  rw [ItemUInt.RISCV64.ethlibValue,h.decoded vld,ok] at word
  have accepted := (h.decoded vld).trans ok
  unfold ItemUInt.RISCV64.ethlibResult at accepted
  have present : ItemUInt.RISCV64.item s ≠ 0#64 := by
    intro bad
    rw [if_pos bad] at accepted
    contradiction
  rw [if_neg present] at accepted
  rw [if_neg] at word
  · exact word
  rintro (none | bad)
  · exact present none
  · simp [ItemUInt.ethlibReference,bad] at accepted

end ItemArgs
end Discv5.OnNodes.RISCV64
