import ImportedProofs.Discv5HandleMessage.Ranges
import ImportedProofs.Discv5HandleMessage.RISCV64ParserResult
import ImportedProofs.Discv5OnPong.RISCV64CopyPost

namespace Discv5.HandleMessage.RISCV64
open OnPong.RISCV64 (CopyArgs CopyMapping copyPlacement)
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

variable {l : Layout} {code : Address → Prop} {dst fromAddr : Word} {n : Nat}
variable {u t : Machine} {p : Placement} {base : Address}

private theorem copy_view (p : Placement) (s : Machine) (q : Address) (n : Nat) :
    Copy.RISCV64.inputBytes (copyPlacement p) s n q = Copy.ARM64.readBytes (ramView p s) q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Copy.RISCV64.inputBytes,Copy.ARM64.readBytes,ih]
    rfl

variable (h : CopyArgs dst fromAddr n u) (mv : Ranges l dst fromAddr n)
    (free : ∀ q, code q → ¬l.scratch.Contains q)
include h

theorem copy_output : Copy.RISCV64.output u = ⟨dst,n⟩ := by
  rw [Copy.RISCV64.output,h.length,h.ptr]

theorem copy_input : Copy.RISCV64.input u = ⟨fromAddr,n⟩ := by
  rw [Copy.RISCV64.input,h.length,h.src]

include mv free in
theorem copy_entry (pc : u.regs.get? .PC = some base)
    (lr : u.regs.get? .x1 = some (Copy.RISCV64.link u))
    (sp : ∃ v, u.regs.get? .x2 = some v ∧ v.toNat % 16 = 0)
    (m : CopyMapping p base u code) :
    Copy.RISCV64.Entry (copyPlacement p) base u := by
  refine ⟨m.loaded,pc,h.arg0,h.arg1,h.arg2,lr,m.valid,?_,?_,?_,?_,m.aligned,sp,
    m.linkAligned,m.resume,m.outside,m.ram⟩
  · rw [copy_input h]; exact mv.input.1
  · rw [copy_input h,copy_output h]; exact fun q a b => mv.separate q ⟨a,b⟩
  · rw [copy_output h]; exact mv.output.1
  · rw [copy_output h]; exact mv.text free m.text

theorem copy_progress (entry : Copy.RISCV64.Entry (copyPlacement p) base u) :
    ∃ t xs, Copy.RISCV64.Call base u t xs ∧ xs.length ≤ 7 * n + 4 := by
  obtain ⟨t,xs,run,limit⟩ := (links.copy.termination (copyPlacement p) base u entry).1
  rw [copy_output h] at limit
  change xs.length = 7 * n + 2 at limit
  exact ⟨t,xs,run,by omega⟩

include mv in
theorem copy_effect {xs} (distinct : Reply.RISCV64.Unique p l code)
    (entry : Copy.RISCV64.Entry (copyPlacement p) base u)
    (run : Copy.RISCV64.Call base u t xs) :
    Copied l code dst fromAddr n (ramView p u) (ramView p t) := by
  have safe := links.copy.memorySafety (copyPlacement p) base u t xs entry run
  have written := links.copy.reference (copyPlacement p) base u t xs entry run
  rw [Copy.RISCV64.disclosed,copy_output h,copy_input h,h.ptr] at written
  dsimp only at written
  rw [copy_view,copy_view,h.src] at written
  refine ⟨written.1,?_⟩
  intro q area miss
  have outside := safe.2.2.2.1 (p.physical q).toNat (by
    rintro ⟨j,hj,eq⟩
    rw [copy_output h] at hj
    rw [h.ptr] at eq
    have same := distinct q _ area (mv.area j hj) (BitVec.eq_of_toNat_eq eq)
    apply miss
    rw [same]
    have v : dst.toNat+n ≤ 2^64 := mv.output.1
    change j < n at hj
    simp only [Crypto.Baseline.Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (show dst.toNat+j < 2^64 by omega)]
    omega)
  exact congrArg (fun z : Option (BitVec 8) => z.getD 0) outside

end Discv5.HandleMessage.RISCV64
