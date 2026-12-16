import Proofs.Discv5PacketEncodeRISCV64Fork

import Proofs.Discv5ENRTextDecodeRISCV64Arithmetic

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData)

set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

variable {linked : LinkedImage} {base stop : Address} {s : Machine} {p : Placement}

open Sail.ConcurrencyInterfaceV1
open Discv5.ENRTextDecode.RISCV64 (shift_execute)
open Discv5.SetEndpoint.RISCV64 (decodeGPR_put_pc read_gpr_known)

def widthSub (s : Machine) (base header : Address) :=
  advanceData s (base+188#64) .x5 (header-39#64)
def widthReady (s : Machine) (base header : Address) :=
  advanceData (widthSub s base header) (base+192#64) .x6 ((header-39#64) >>> 8)
def widthTrace (linked : LinkedImage) (s : Machine) (base header : Address) : List (Machine × Site) :=
  [(s,siteAt linked 64),(widthSub s base header,siteAt linked 65)]

theorem width_path {header : Address} (start : Ready linked p s base stop)
    (second : Ready linked p (widthSub s base header) base stop)
    (pc : s.regs.get? .PC = some (sitePC linked base 64))
    (len : s.regs.get? .x23 = some header) :
    let t := widthReady s base header
    let n := header-39#64
    BodyReplay linked base stop s (widthTrace linked s base header) t ∧
    t.regs.get? .PC = some (sitePC linked base 66) ∧ t.regs.get? .x5 = some n ∧
    t.regs.get? .x6 = some (n >>> 8) ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧ t.mem = s.mem := by
  let a := widthSub s base header
  have first : BodyReplay linked base stop s [(s,siteAt linked 64)] a := by
    have run := add_register_immediate start 64 pc (.Regidx 23) (.Regidx 5) (-39) header rfl len
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc,
      show header + (-39 : BitVec 12).signExtend 64 = header - 39#64 by rw [BitVec.sub_eq_add_neg]; rfl] at run
    exact run
  have arg : a.regs.get? .x5 = some (header-39#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  let u := put a .nextPC (fallPC linked base 65)
  have read := read_gpr_known u (.Regidx 5) (header-39#64) ((decodeGPR_put_pc _ _ _).trans arg)
  have write : (wX_bits (.Regidx 6) ((header-39#64) >>> 8)).run u =
      .ok () (put u .x6 ((header-39#64) >>> 8)) := rfl
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt linked 65).scalar).run u =
      .ok (.Retire_Success ()) (put u .x6 ((header-39#64) >>> 8)) :=
    shift_execute .right 8 (.Regidx 5) (.Regidx 6) (header-39#64) read write
  have next : (put u .x6 ((header-39#64) >>> 8)).regs.get? .nextPC = some (fallPC linked base 65) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have run := retire_at second 65 (read_put _ _ _) effect next
  unfold u at run
  rw [fallPC,sitePC,BitVec.add_assoc] at run
  refine ⟨first.append run,read_put _ _ _,?_,?_,?_,rfl⟩
  all_goals simp [widthReady,widthSub,advanceData,read_put_other,read_put] <;> rfl

end Discv5.PacketEncode.RISCV64
