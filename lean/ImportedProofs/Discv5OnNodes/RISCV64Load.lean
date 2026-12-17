import ImportedProofs.Discv5OnNodes.RISCV64MatchPost
noncomputable section

namespace Discv5.LoadBE.RISCV64
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

structure NodesHost (mapping : LinuxMapping) (s : Machine) (base : Address) (image : Address → Prop) : Prop where
  text : ∀ q, (textRegion base).Contains q → image q
  codeAlignment : base.toNat % 4 = 0
  codeExtent : (textRegion base).Valid
  loaded : LoadedImage mapping base
  linkAligned : (link s).toNat % 2 = 0
  linkOutside : ¬ (textRegion base).Contains (link s)
  linkExecutable : mapping.executable (link s)
  platform : LinuxBoundary mapping s (textRegion base) (byteLoan (pointer s) 8)

end Discv5.LoadBE.RISCV64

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

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

structure LoadArgs (l : Layout) (s : Machine) : Prop where
  pointer : s.regs.get? .x10 = some (l.scratch.base+64)
  count : s.regs.get? .x11 = some 8#64

variable {u : Machine}

theorem load_entry (o : Start p base l i d code initial)
    (call : Handoff p base l code initial u s (childPC base .load_be) (sitePC base 36))
    (arg : LoadArgs l s) (host : LoadBE.RISCV64.NodesHost (view p s) s (childPC base .load_be) code) :
    LoadBE.RISCV64.Entry (view p s) s (childPC base .load_be) 8 := by
  have v := o.before.valid
  have extent : (l.scratch.base+64).toNat + 8 ≤ 2^64 :=
    (SendMessage.offset_within (off := 64) (n := 8) v.scratch.1 (by have := v.room; omega) (by decide)).1
  have ptr : LoadBE.RISCV64.pointer s = l.scratch.base+64 := by
    rw [LoadBE.RISCV64.pointer,arg.pointer]; rfl
  refine ⟨call.pc,host.codeAlignment,host.codeExtent,?_,host.loaded,arg.count,?_,by decide,
    ⟨_,call.sp,o.envelope.aligned v⟩,?_,host.linkAligned,host.linkOutside,host.linkExecutable,host.platform⟩
  · rw [ptr]; exact extent
  · rw [ptr]; exact arg.pointer
  · obtain ⟨value,hv⟩ := call.live 0 (by decide)
    change s.regs.get? .x1 = some value at hv
    rw [LoadBE.RISCV64.link,hv]; rfl

theorem load_bytes (p : Placement) (s : Machine) (a : Word) (n : Nat) :
    LoadBE.RISCV64.inputBytes (view p s) a n =
      (Copy.ARM64.readBytes (ramView p s) a n).map UInt8.ofBitVec := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [LoadBE.RISCV64.inputBytes,Copy.ARM64.readBytes,List.map_cons,ih]
    rfl

theorem load_result (data : Supplied l i d (ramView p s)) (full : i.id.length = 8)
    (arg : LoadArgs l s) {ys} (entry : LoadBE.RISCV64.Entry (view p s) s (childPC base .load_be) 8)
    (run : LoadBE.RISCV64.Completed (childPC base .load_be) s t ys) :
    t.regs.get? .x10 = some (identifier i) := by
  have out := RISCV64.discv5_load_be.equal.reference (view p s) s (childPC base .load_be) 8 t ys entry run
  have id := data.id full
  unfold readId at id
  have answer := out.1
  have ptr : LoadBE.RISCV64.pointer s = l.scratch.base+64 := by
    rw [LoadBE.RISCV64.pointer,arg.pointer]; rfl
  rw [ptr,load_bytes,id] at answer
  rw [out.2.resultWritten]
  apply congrArg some
  rw [identifier,← answer,BitVec.ofNat_toNat,BitVec.setWidth_eq]

end Discv5.OnNodes.RISCV64
