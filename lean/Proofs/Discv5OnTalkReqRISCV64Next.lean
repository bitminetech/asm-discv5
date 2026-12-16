import Proofs.Discv5NodeRemoveRISCV64Store
import Proofs.Discv5OnTalkReqRISCV64Calls

namespace Discv5.OnTalkReq.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM patchRAM_at patchRAM_outside)
open Discv5.Model.NodeRemove.RISCV64 (write_byte_from_register run_storeByte)
open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc)

def putByte (s : Machine) (next physical : Address) (v : BitVec 8) :=
  put (patchRAM (put s .nextPC next) physical v) .PC next

variable {p : Placement} {s : Machine} {base stop work ptr : Address}

theorem store_byte (entry : Ready p s base stop) (i : SiteIndex)
    (atPC : s.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (origin value : Address)
    (op : (siteAt i).scalar = .STORE (imm,src,dst,1))
    (based : decodeGPR s dst = some origin) (loaded : decodeGPR s src = some value)
    (grant : OrdinaryByteWrite (put s .nextPC (fallPC base i)) (origin + imm.signExtend 64)
      (p.physical (origin + imm.signExtend 64))) :
    let addr := origin + imm.signExtend 64
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)]
      (putByte s (fallPC base i) (p.physical addr) (value.setWidth 8)) := by
  let ready := put s .nextPC (fallPC base i)
  let patched := patchRAM ready (p.physical (origin + imm.signExtend 64)) (value.setWidth 8)
  have srcAt := read_gpr_known ready src value ((decodeGPR_put_pc _ _ _).trans loaded)
  have dstAt := read_gpr_known ready dst origin ((decodeGPR_put_pc _ _ _).trans based)
  have write := write_byte_from_register grant dst origin (imm.signExtend 64) dstAt rfl (value.setWidth 8)
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) patched := by
    rw [op]
    exact run_storeByte src dst imm value srcAt write
  have next : patched.regs.get? .nextPC = some (fallPC base i) := read_put _ _ _
  exact retire_at entry i atPC effect next

theorem store_value (s : Machine) (next addr : Address) (b : BitVec 8) :
    let t := putByte s next addr b
    t.regs.get? .PC = some next ∧ t.mem[addr.toNat]? = some b ∧
    (∀ a : Address, a ≠ addr → t.mem[a.toNat]? = s.mem[a.toNat]?) := by
  exact ⟨read_put _ _ _,patchRAM_at _ _ _,fun a diff => patchRAM_outside (put s .nextPC next) addr b a.toNat
    (fun h => diff (BitVec.eq_of_toNat_eq h))⟩


def prepared (s : Machine) (base : Address) := advanceData s (sitePC base 17) .x5 128

def appended (p : Placement) (s : Machine) (base ptr : Address) :=
  putByte (prepared s base) (sitePC base 18) (p.physical ptr) 128

def storeEvents (base ptr : Address) :=
  [mark base 16,observe (sitePC base 17) (siteAt 17) ptr]

theorem append_empty (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 16)) (arg : s.regs.get? .x10 = some ptr)
    (grant : OrdinaryByteWrite (put (prepared s base) .nextPC (sitePC base 18)) ptr (p.physical ptr)) :
    BodyReplay base stop s (storeEvents base ptr) (appended p s base ptr) := by
  let t := prepared s base
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have first : BodyReplay base stop s [mark base 16] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 16 pc (.Regidx 0) (.Regidx 5) 128 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 16 17 _ rfl] at run
    exact run
  have h : t.regs.get? .x10 = some ptr :=
    (advance_other s (sitePC base 17) .x5 128 .x10 (by decide) (by decide) (by decide)).trans arg
  have value : t.regs.get? .x5 = some 128 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have edge : fallPC base 17 = sitePC base 18 := pc_add base 17 18 _ rfl
  have second := store_byte (region _ kt rfl) 17 (read_put _ _ _) (.Regidx 5) (.Regidx 10) 0
    ptr 128 rfl h value (by rw [edge,show (0 : BitVec 12).signExtend 64 = 0#64 from rfl,BitVec.add_zero]; exact grant)
  have addr : effectiveAddress t (siteAt 17) = ptr := by
    change (t.regs.get? .x10).getD 0 + 0#64 = ptr
    rw [h,BitVec.add_zero]; rfl
  rw [edge,show (0 : BitVec 12).signExtend 64 = 0#64 from rfl,BitVec.add_zero,observed,addr] at second
  exact first.append second

def replyCall (s : Machine) (base work ptr : Address) :=
  let t := advanceData s (sitePC base 19) .x12 (ptr+1)
  let u := advanceData t (sitePC base 20) .x10 work
  let v := advanceData u (sitePC base 21) .x11 6
  called v (childPC base .reply) (sitePC base 22)

def replyEvents (base : Address) := [mark base 18,mark base 19,mark base 20,mark base 21]

theorem reply_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 18)) (arg : s.regs.get? .x26 = some work)
    (out : s.regs.get? .x10 = some ptr)
    (aligned : Sail.BitVec.access (childPC base .reply) 0 = 0#1) :
    BodyReplay base stop s (replyEvents base) (replyCall s base work ptr) ∧
      Kept s (replyCall s base work ptr) := by
  let t := advanceData s (sitePC base 19) .x12 (ptr+1)
  let u := advanceData t (sitePC base 20) .x10 work
  let v := advanceData u (sitePC base 21) .x11 6
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have first : BodyReplay base stop s [mark base 18] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 18 pc (.Regidx 10) (.Regidx 12) 1 ptr rfl out
    rw [registerStep,fallPC,pc_add _ 18 19 _ rfl] at run
    exact run
  have h : t.regs.get? .x26 = some work :=
    (advance_other s (sitePC base 19) .x12 (ptr+1) .x26 (by decide) (by decide) (by decide)).trans arg
  have second : BodyReplay base stop t [mark base 19] u := by
    have run := move_register (region _ kt rfl) 19 (read_put _ _ _) (.Regidx 26) (.Regidx 10) work rfl h
    rw [registerStep,fallPC,pc_add _ 19 20 _ rfl] at run
    exact run
  have third : BodyReplay base stop u [mark base 20] v := by
    have run := add_register_immediate (region _ ku rfl) 20 (read_put _ _ _) (.Regidx 0) (.Regidx 11) 6 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 20 21 _ rfl] at run
    exact run
  have last : BodyReplay base stop v [mark base 21] (replyCall s base work ptr) :=
    call (region _ kv rfl) 21 22 (read_put _ _ _) .reply (-370) rfl rfl rfl aligned
      (region _ (kept_put kv .nextPC _ rfl) rfl).compressed
  exact ⟨first.append (second.append (third.append last)),
    kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.OnTalkReq.RISCV64
