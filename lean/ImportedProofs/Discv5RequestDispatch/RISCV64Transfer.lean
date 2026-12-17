import ImportedProofs.Discv5RequestDispatch.Transfer
import ImportedProofs.Discv5RequestDispatch.RISCV64Sent

noncomputable section

namespace Discv5.RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}

variable {code : Address → Prop} {dst fromAddr : Word} {n : Nat}

structure CopyMapping (p : Placement) (base : Address) (s : Machine) (image : Address → Prop) : Prop where
  loaded : Copy.RISCV64.CodeLoaded (MsgFinish.RISCV64.layout p) base s
  valid : (Copy.RISCV64.codeRegion base).Valid
  text : ∀ q, (Copy.RISCV64.codeRegion base).Contains q → image q
  aligned : base.toNat % 4 = 0
  linkAligned : Sail.BitVec.access (Copy.RISCV64.link s) 0 = 0#1
  resume : p.executable (Copy.RISCV64.link s)
  outside : ¬ (Copy.RISCV64.codeRegion base).Contains (Copy.RISCV64.link s)
  ram : Copy.RISCV64.LinuxBoundary (MsgFinish.RISCV64.layout p) s (Copy.RISCV64.codeRegion base)
    (Copy.RISCV64.input s) (Copy.RISCV64.output s)

structure CopyArgs (l : Layout) (dst fromAddr : Word) (n : Nat) (s : Machine) : Prop where
  arch : l.isa = .riscv64
  known : s.regs.get? .x2 = some l.sp
  ptr : Copy.RISCV64.pointer s = dst
  src : Copy.RISCV64.sourcePointer s = fromAddr
  length : (Copy.RISCV64.count s).toNat = n
  arg0 : s.regs.get? .x10 = some (Copy.RISCV64.pointer s)
  arg1 : s.regs.get? .x11 = some (Copy.RISCV64.sourcePointer s)
  arg2 : s.regs.get? .x12 = some (Copy.RISCV64.count s)
  linkReg : s.regs.get? .x1 = some (Copy.RISCV64.link s)

private theorem copy_view (p : Placement) (s : Machine) (q : Address) (n : Nat) :
    Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) s n q = Copy.ARM64.readBytes (ramView p s) q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Copy.RISCV64.inputBytes,Copy.ARM64.readBytes,ih]
    rfl

namespace CopyArgs
variable (h : CopyArgs l dst fromAddr n s) (d : Transfer l dst fromAddr n) (g : Space l i code)
include h

theorem output : Copy.RISCV64.output s = ⟨dst,n⟩ := by
  rw [Copy.RISCV64.output,h.length,h.ptr]

theorem input : Copy.RISCV64.input s = ⟨fromAddr,n⟩ := by
  rw [Copy.RISCV64.input,h.length,h.src]

include g d in
theorem enter (m : CopyMapping p base s code)
    (pc : s.regs.get? .PC = some base) :
    Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) base s := by
  refine ⟨m.loaded,pc,h.arg0,h.arg1,h.arg2,h.linkReg,m.valid,?_,?_,?_,?_,m.aligned,⟨_,h.known,by rw [g.valid.stackAlign,Layout.linkBytes,h.arch]; rfl⟩,
    m.linkAligned,m.resume,m.outside,m.ram⟩
  · rw [h.input]; exact d.input
  · rw [h.input,h.output]; exact fun q a b => d.apart q ⟨a,b⟩
  · rw [h.output]; exact d.output.1
  · rw [h.output]; exact d.text g m.text

include d in
theorem effect {xs} (distinct : Reply.RISCV64.Unique p l code)
    (entry : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) base s)
    (run : Copy.RISCV64.Call base s t xs) :
    Copied l code dst fromAddr n (ramView p s) (ramView p t) := by
  have safe := RISCV64.discv5_copy.equal.memorySafety (MsgFinish.RISCV64.layout p) base s t xs entry run
  have written := RISCV64.discv5_copy.equal.reference (MsgFinish.RISCV64.layout p) base s t xs entry run
  rw [Copy.RISCV64.disclosed,h.output,h.input,h.ptr] at written
  dsimp only at written
  rw [copy_view,copy_view,h.src] at written
  refine ⟨written.1,?_⟩
  intro q area miss
  have outside := safe.2.2.2.1 (p.physical q).toNat (by
    rintro ⟨j,hj,eq⟩
    rw [h.output] at hj
    rw [h.ptr] at eq
    have same := distinct q _ area (d.area j hj) (BitVec.eq_of_toNat_eq eq)
    apply miss
    rw [same]
    have v : dst.toNat+n ≤ 2^64 := d.output.1
    change j < n at hj
    simp only [Crypto.Baseline.Region.Contains,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (show dst.toNat+j < 2^64 by omega)]
    omega)
  exact congrArg (fun z : Option (BitVec 8) => z.getD 0) outside

end CopyArgs

end Discv5.RequestDispatch.RISCV64
