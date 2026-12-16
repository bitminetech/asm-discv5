import Proofs.Discv5PacketEncodeRISCV64Steps

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement advanceData stackPointer)
open Discv5.SetEndpoint.RISCV64 (assignGPR_run)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable {linked : LinkedImage} {p : Placement} {base stop : Address} {s : Machine}

def highPart (s : Machine) (base : Address) :=
  advanceData s (base+2#64) .x5 (-4096#64)

def combined (s : Machine) (base : Address) :=
  advanceData (highPart s base) (base+6#64) .x5 (-2464#64)

def allocated (s : Machine) (base : Address) :=
  advanceData (combined s base) (base+8#64) .x2 (stackPointer s - 2464#64)

def allocationTrace (linked : LinkedImage) (s : Machine) (base : Address) : List (Machine × Site) :=
  [(s,siteAt linked 0),(highPart s base,siteAt linked 1),(combined s base,siteAt linked 2)]

theorem allocate_stack (entry : Ready linked p s base stop)
    (high : Ready linked p (highPart s base) base stop)
    (low : Ready linked p (combined s base) base stop)
    (start : s.regs.get? .PC = some base)
    (sp : s.regs.get? .x2 = some (stackPointer s)) :
    BodyReplay linked base stop s (allocationTrace linked s base) (allocated s base) ∧
    (allocated s base).regs.get? .PC = some (sitePC linked base 3) ∧
    (allocated s base).regs.get? .x2 = some (stackPointer s - 2464#64) ∧
    (allocated s base).mem = s.mem := by
  let a := highPart s base
  let b := combined s base
  have pc : s.regs.get? .PC = some (sitePC linked base 0) := by
    change s.regs.get? .PC = some (base+0#64)
    rwa [BitVec.add_zero]
  have first : BodyReplay linked base stop s [(s,siteAt linked 0)] a := by
    let pre := put s .nextPC (base+2#64)
    have run : (Discv5.NodeFind.RISCV64.executeScalar (siteAt linked 0).scalar).run
        (put s .nextPC (sitePC linked base 0 + BitVec.ofNat 64 (siteAt linked 0).encoding.width)) =
        .ok (.Retire_Success ()) (put pre .x5 (-4096#64)) := by
      change (execute_UTYPE (-1) (.Regidx 5) .LUI).run (put s .nextPC (base+0#64+2#64)) = _
      rw [BitVec.add_zero]
      simp only [execute_UTYPE,run_bind,run_pure,assignGPR_run,RETIRE_SUCCESS]
      rfl
    have next : (put pre .x5 (-4096#64)).regs.get? .nextPC = some (base+2#64) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    exact retire_at entry 0 pc run next
  have second : BodyReplay linked base stop a [(a,siteAt linked 1)] b := by
    have arg : a.regs.get? .x5 = some (-4096#64) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := add_register_immediate high 1 (read_put _ _ _) (.Regidx 5) (.Regidx 5)
      1632 (-4096#64) rfl arg
    have edge : fallPC linked base 1 = base+6#64 := by rw [fallPC,sitePC,BitVec.add_assoc]; rfl
    rw [registerStep,edge] at run
    exact run
  have third : BodyReplay linked base stop b [(b,siteAt linked 2)] (allocated s base) := by
    have stack : b.regs.get? .x2 = some (stackPointer s) := by
      simp [b,combined,highPart,advanceData,read_put_other,sp]
    have arg : b.regs.get? .x5 = some (-2464#64) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := add_registers low 2 (read_put _ _ _) (.Regidx 5) (.Regidx 2) (.Regidx 2)
      (stackPointer s) (-2464#64) rfl stack arg
    have edge : fallPC linked base 2 = base+8#64 := by rw [fallPC,sitePC,BitVec.add_assoc]; rfl
    rw [registerStep,edge,← BitVec.sub_eq_add_neg] at run
    exact run
  exact ⟨first.append (second.append third),read_put _ _ _,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),rfl⟩

end Discv5.PacketEncode.RISCV64
