import ImportedProofs.Discv5OnPong.Move
import ImportedProofs.Discv5OnPong.RISCV64ActionPost
noncomputable section

namespace Discv5.OnPong.RISCV64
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

structure CopyMapping (p : Placement) (base : Address) (s : Machine) (image : Address → Prop) : Prop where
  loaded : Copy.RISCV64.CodeLoaded (copyPlacement p) base s
  valid : (Copy.RISCV64.codeRegion base).Valid
  text : ∀ q, (Copy.RISCV64.codeRegion base).Contains q → image q
  aligned : base.toNat % 4 = 0
  linkAligned : Sail.BitVec.access (Copy.RISCV64.link s) 0 = 0#1
  resume : p.executable (Copy.RISCV64.link s)
  outside : ¬ (Copy.RISCV64.codeRegion base).Contains (Copy.RISCV64.link s)
  ram : Copy.RISCV64.LinuxBoundary (copyPlacement p) s (Copy.RISCV64.codeRegion base)
    (Copy.RISCV64.input s) (Copy.RISCV64.output s)

structure CopyArgs (dst fromAddr : Word) (n : Nat) (s : Machine) : Prop where
  ptr : Copy.RISCV64.pointer s = dst
  src : Copy.RISCV64.sourcePointer s = fromAddr
  length : (Copy.RISCV64.count s).toNat = n
  arg0 : s.regs.get? .x10 = some (Copy.RISCV64.pointer s)
  arg1 : s.regs.get? .x11 = some (Copy.RISCV64.sourcePointer s)
  arg2 : s.regs.get? .x12 = some (Copy.RISCV64.count s)

private theorem copy_view (p : Placement) (s : Machine) (q : Address) (n : Nat) :
    Copy.RISCV64.inputBytes (copyPlacement p) s n q = Copy.ARM64.readBytes (ramView p s) q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Copy.RISCV64.inputBytes,Copy.ARM64.readBytes,ih]
    rfl

namespace CopyArgs
variable {u : Machine} {back fromAddr : Word} {off : Nat}
variable (h : CopyArgs (baseAt l d off) fromAddr n u)
    (mv : Move l d off fromAddr n) (v : l.Valid d) (bound : Bounds l code)
include h

theorem output : Copy.RISCV64.output u = ⟨(baseAt l d off),n⟩ := by
  rw [Copy.RISCV64.output,h.length,h.ptr]

theorem input : Copy.RISCV64.input u = ⟨fromAddr,n⟩ := by
  rw [Copy.RISCV64.input,h.length,h.src]


include mv in
theorem enter (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .copy) back)
    (m : CopyMapping p (childPC base .copy) u code) :
    Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) u := by
  have v := o.before.valid
  obtain ⟨val,known⟩ := call.live 0 (by decide)
  change u.regs.get? .x1 = some val at known
  refine ⟨m.loaded,call.pc,h.arg0,h.arg1,h.arg2,by rw [Copy.RISCV64.link,known]; rfl,m.valid,?_,?_,?_,?_,m.aligned,⟨_,call.sp,o.envelope.aligned v⟩,
    m.linkAligned,m.resume,m.outside,m.ram⟩
  · rw [h.input]; exact mv.input.1
  · rw [h.input,h.output]; exact fun q a b => mv.apart v q ⟨a,b⟩
  · rw [h.output]; exact (mv.output v).1
  · rw [h.output]; exact mv.text v o.envelope m.text

include mv v bound in
theorem effect {xs} (distinct : Reply.RISCV64.Unique p l (reserve l code))
    (entry : Copy.RISCV64.Entry (copyPlacement p) base u)
    (run : Copy.RISCV64.Call base u t xs) :
    Copied l (reserve l code) (baseAt l d off) fromAddr n (ramView p u) (ramView p t) := by
  have safe := RISCV64.discv5_copy.equal.memorySafety (copyPlacement p) base u t xs entry run
  have written := RISCV64.discv5_copy.equal.reference (copyPlacement p) base u t xs entry run
  rw [Copy.RISCV64.disclosed,h.output,h.input,h.ptr] at written
  dsimp only at written
  rw [copy_view,copy_view,h.src] at written
  refine ⟨written.1,?_⟩
  intro q area miss
  have outside := safe.2.2.2.1 (p.physical q).toNat (by
    rintro ⟨j,hj,eq⟩
    rw [h.output] at hj
    rw [h.ptr] at eq
    have same := distinct q _ area (mv.area v bound j hj) (BitVec.eq_of_toNat_eq eq)
    apply miss
    rw [same]
    have v : (baseAt l d off).toNat+n ≤ 2^64 := (mv.output v).1
    change j < n at hj
    simp only [Crypto.Baseline.Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (show (baseAt l d off).toNat+j < 2^64 by omega)]
    omega)
  exact congrArg (fun z : Option (BitVec 8) => z.getD 0) outside

end CopyArgs
end Discv5.OnPong.RISCV64
