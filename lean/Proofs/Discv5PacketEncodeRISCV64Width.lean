import Proofs.Discv5PacketEncodeRISCV64Extract

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM)

def sizeBytes1 (p : Placement) (s : Machine) (base addr n : Address) :=
  putByte s (base+196#64) (p.physical (addr+0#64)) ((n >>> 8).setWidth 8)
def sizeBytesWritten (p : Placement) (s : Machine) (base addr n : Address) :=
  putByte (sizeBytes1 p s base addr n) (base+200#64) (p.physical (addr+1#64)) (n.setWidth 8)

theorem sizeBytes_path {addr n : Address}
    (start : s.regs.get? .PC = some (sitePC linked base 66))
    (dst : s.regs.get? .x10 = some addr) (hi : s.regs.get? .x6 = some (n >>> 8))
    (lo : s.regs.get? .x5 = some n)
    (r0 : Ready linked p s base stop)
    (w0 : OrdinaryByteWrite (put s .nextPC (fallPC linked base 66))
      (addr+0#64) (p.physical (addr+0#64)))
    (r1 : Ready linked p (sizeBytes1 p s base addr n) base stop)
    (w1 : OrdinaryByteWrite (put (sizeBytes1 p s base addr n) .nextPC (fallPC linked base 67))
      (addr+1#64) (p.physical (addr+1#64))) :
    let u := sizeBytes1 p s base addr n
    let t := sizeBytesWritten p s base addr n
    BodyReplay linked base stop s [(s,siteAt linked 66),(u,siteAt linked 67)] t ∧
    t.regs.get? .PC = some (sitePC linked base 68) ∧ t.regs.get? .x10 = some addr := by
  let a := sizeBytes1 p s base addr n
  have first := store_byte r0 66 start (.Regidx 6) (.Regidx 10) 0 addr (n >>> 8) rfl dst hi w0
  rw [fallPC,sitePC,BitVec.add_assoc] at first
  have ptr : a.regs.get? .x10 = some addr := by
    change (put (put s .nextPC (base+196#64)) .PC (base+196#64)).regs.get? .x10 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),dst]
  have value : a.regs.get? .x5 = some n := by
    change (put (put s .nextPC (base+196#64)) .PC (base+196#64)).regs.get? .x5 = _
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),lo]
  have last := store_byte r1 67 (read_put _ _ _) (.Regidx 5) (.Regidx 10) 1 addr n rfl ptr value w1
  rw [fallPC,sitePC,BitVec.add_assoc] at last
  refine ⟨first.append last,read_put _ _ _,?_⟩
  change (put (put a .nextPC (base+200#64)) .PC (base+200#64)).regs.get? .x10 = _
  rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),ptr]

open Discv5.Bucket.RISCV64 (view)

theorem sizeBytes_effect (p : Placement) (s : Machine) (base addr n : Address)
    (apart : p.physical addr ≠ p.physical (addr+1#64)) :
    let t := sizeBytesWritten p s base addr n
    (view p t).byteAt addr = (n >>> 8).setWidth 8 ∧
    (view p t).byteAt (addr+1#64) = n.setWidth 8 ∧
    (∀ a : Address, a ≠ p.physical addr → a ≠ p.physical (addr+1#64) →
      t.mem[a.toNat]? = s.mem[a.toNat]?) := by
  let u := sizeBytes1 p s base addr n
  have first := store_value s (base+196#64) (p.physical (addr+0#64)) ((n >>> 8).setWidth 8)
  have last := store_value u (base+200#64) (p.physical (addr+1#64)) (n.setWidth 8)
  have zero : addr + 0#64 = addr := by simp
  have high : u.mem[(p.physical addr).toNat]? = some ((n >>> 8).setWidth 8) := by
    have h : u.mem[(p.physical (addr+0#64)).toNat]? = some ((n >>> 8).setWidth 8) := first.2.1
    rwa [zero] at h
  refine ⟨?_,?_,fun a left right =>
    (last.2.2 a right).trans (first.2.2 a (by rw [zero]; exact left))⟩
  · exact congrArg (fun v : Option (BitVec 8) => v.getD 0) ((last.2.2 _ apart).trans high)
  · exact congrArg (fun v : Option (BitVec 8) => v.getD 0) last.2.1

end Discv5.PacketEncode.RISCV64
