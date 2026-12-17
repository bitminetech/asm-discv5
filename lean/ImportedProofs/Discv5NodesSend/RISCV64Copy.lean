import ImportedProofs.Discv5NodesSend.Transfer
import ImportedProofs.Discv5NodesSend.RISCV64Record

noncomputable section

namespace Discv5.NodesSend.RISCV64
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

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {rec : Record} {a : Id}

structure CopyMapping (p : Placement) (base : Address) (s : Machine) (image : Address → Prop) : Prop where
  loaded : Copy.RISCV64.CodeLoaded (ReqidOut.RISCV64.layout p) (childPC base .copy) s
  valid : (Copy.RISCV64.codeRegion (childPC base .copy)).Valid
  text : ∀ q, (Copy.RISCV64.codeRegion (childPC base .copy)).Contains q → image q
  aligned : (childPC base .copy).toNat % 4 = 0
  linkAligned : Sail.BitVec.access (Copy.RISCV64.link s) 0 = 0#1
  resume : p.executable (Copy.RISCV64.link s)
  outside : ¬ (Copy.RISCV64.codeRegion (childPC base .copy)).Contains (Copy.RISCV64.link s)
  ram : Copy.RISCV64.LinuxBoundary (ReqidOut.RISCV64.layout p) s (Copy.RISCV64.codeRegion (childPC base .copy))
    (Copy.RISCV64.input s) (Copy.RISCV64.output s)

structure CopyArgs (p : Placement) (l : Layout) (a : Id) (rec : Record) (s : Machine) : Prop extends AtChild l s where
  ptr : Copy.RISCV64.pointer s = atField l a.length
  src : Copy.RISCV64.sourcePointer s = rec.ptr l
  count : Copy.RISCV64.count s = rec.size
  lease : Lease l (ramView p s) rec
  arg0 : s.regs.get? .x10 = some (Copy.RISCV64.pointer s)
  arg1 : s.regs.get? .x11 = some (Copy.RISCV64.sourcePointer s)
  arg2 : s.regs.get? .x12 = some (Copy.RISCV64.count s)
  linkReg : s.regs.get? .x1 = some (Copy.RISCV64.link s)

private theorem copy_view (p : Placement) (s : Machine) (q : Address) (n : Nat) :
    Copy.RISCV64.inputBytes (ReqidOut.RISCV64.layout p) s n q = Copy.ARM64.readBytes (ramView p s) q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Copy.RISCV64.inputBytes,Copy.ARM64.readBytes,ih]
    rfl

namespace CopyArgs
variable (h : CopyArgs p l a rec s) (g : Space l i r code) (out : Slice l code a rec.bytes)
include h

theorem output : Copy.RISCV64.output s = ⟨atField l a.length,rec.bytes.length⟩ := by
  rw [Copy.RISCV64.output,h.count,h.lease.size_eq,h.ptr]

theorem input : Copy.RISCV64.input s = recordSpan l rec := by
  rw [Copy.RISCV64.input,h.count,h.lease.size_eq,h.src]
  rfl

include g out in
theorem enter (m : CopyMapping p base s code)
    (pc : s.regs.get? .PC = some (childPC base .copy)) :
    Copy.RISCV64.Entry (ReqidOut.RISCV64.layout p) (childPC base .copy) s := by
  refine ⟨m.loaded,pc,h.arg0,h.arg1,h.arg2,h.linkReg,m.valid,?_,?_,?_,?_,m.aligned,⟨_,h.known,h.align g⟩,
    m.linkAligned,m.resume,m.outside,m.ram⟩
  · rw [h.input]; exact (h.lease.source g.inner.valid).1
  · rw [h.input,h.output]; exact h.lease.separate g.inner.valid out
  · rw [h.output]; exact out.inside.1
  · rw [h.output]; exact out.separate m.text

include g out in
theorem effect {xs} (distinct : Reply.RISCV64.Unique p l (loan l code))
    (entry : Copy.RISCV64.Entry (ReqidOut.RISCV64.layout p) (childPC base .copy) s)
    (run : Copy.RISCV64.Call (childPC base .copy) s t xs) :
    t.regs.get? .x10 = some (atField l (a ++ rec.bytes).length) ∧
    Appended l code a rec.bytes (ramView p s) (ramView p t) := by
  have safe := links.copy.memorySafety (ReqidOut.RISCV64.layout p) (childPC base .copy) s t xs entry run
  have written := links.copy.reference (ReqidOut.RISCV64.layout p) (childPC base .copy) s t xs entry run
  rw [Copy.RISCV64.disclosed,Copy.RISCV64.output,Copy.RISCV64.input,h.ptr,h.src,h.count] at written
  dsimp only at written
  rw [h.lease.size_eq,copy_view,copy_view,h.lease.data] at written
  refine ⟨?_,copied written.1,?_⟩
  · rw [← advance]; exact written.2
  · intro q area _ miss
    have outside := safe.2.2.2.1 (p.physical q).toNat (by
      rintro ⟨j,hj,eq⟩
      rw [h.output] at hj
      rw [h.ptr] at eq
      have hit := out.byte j hj
      have same := distinct q _ area (out.area g hit) (BitVec.eq_of_toNat_eq eq)
      exact miss (same.symm ▸ hit))
    exact congrArg (fun z : Option (BitVec 8) => z.getD 0) outside

end CopyArgs
end Discv5.NodesSend.RISCV64
