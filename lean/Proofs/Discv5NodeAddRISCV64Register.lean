import Proofs.Discv5NodeAddRISCV64Execute
import Proofs.Discv5SetEndpointRISCV64RegisterStep

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement add_immediate)
open Discv5.SetEndpoint.RISCV64 (assignGPR decodeGPR read_gpr_known decodeGPR_put_pc assignGPR_nextPC assignGPR_run regNumber numberedReg)

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem Frame.assign {p : Placement} {s t : Machine} (frame : Frame p s t)
    (dst : regidx) (value : Address) (allow : regNumber dst ≠ 3 ∧ regNumber dst ≠ 4) :
    Frame p s (assignGPR t dst value) := by
  cases dst with
  | Regidx n =>
    split_gpr n <;> simp [assignGPR, regNumber, numberedReg] at allow ⊢ <;>
      first | exact frame | exact frame.put _ _ rfl

def registerStep (base : Address) (i : SiteIndex) (t : Machine) (dst : regidx) (value : Address) : Machine :=
  put (assignGPR (put t .nextPC (fallPC base i)) dst value) .PC (fallPC base i)

theorem register_frame {p : Placement} {s t : Machine} {base : Address} {i : SiteIndex}
    (frame : Frame p s t) (dst : regidx) (value : Address) (allow : regNumber dst ≠ 3 ∧ regNumber dst ≠ 4) :
    Frame p s (registerStep base i t dst value) :=
  (((frame.put .nextPC _ rfl).assign dst value allow).put .PC _ rfl)

theorem register_pc (base : Address) (i : SiteIndex) (t : Machine) (dst : regidx) (value : Address) :
    (registerStep base i t dst value).regs.get? .PC = some (fallPC base i) := read_put _ _ _

theorem register_memory (base : Address) (i : SiteIndex) (s : Machine) (dst : regidx) (value : Address) :
    (registerStep base i s dst value).mem = s.mem := by
  cases dst with
  | Regidx n =>
    split_gpr n <;> rfl

theorem add_register_immediate {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (value : Address)
    (op : (siteAt i).scalar = .ITYPE (imm, src, dst, .ADDI))
    (known : decodeGPR t src = some value) :
    NativeStep base t (observed t (sitePC base i) (siteAt i))
      (registerStep base i t dst (value + imm.signExtend 64)) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst (value + imm.signExtend 64)
  have input : decodeGPR prepared src = some value :=
    (decodeGPR_put_pc _ _ _).trans known
  have run : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_ITYPE imm src dst .ADDI).run prepared = _
    exact add_immediate imm src dst value (read_gpr_known _ _ _ input) (assignGPR_run _ _ _)
  exact retire_at i entry frame pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

theorem move_register {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (value : Address)
    (op : (siteAt i).scalar = .RTYPE (src, .Regidx 0, dst, .ADD))
    (known : decodeGPR t src = some value) :
    NativeStep base t (observed t (sitePC base i) (siteAt i)) (registerStep base i t dst value) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst value
  have input : decodeGPR prepared src = some value :=
    (decodeGPR_put_pc _ _ _).trans known
  have zero : (rX_bits (.Regidx 0)).run prepared = .ok 0 prepared := rfl
  have run : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_RTYPE src (.Regidx 0) dst .ADD).run prepared = _
    simp only [execute_RTYPE, run_bind, run_pure, zero, read_gpr_known _ _ _ input, assignGPR_run, RETIRE_SUCCESS, update]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (assignGPR prepared dst (0#64 + value)) = _
    rw [BitVec.zero_add]
  exact retire_at i entry frame pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

theorem add_registers {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i))
    (rhs lhs dst : regidx) (left right : Address)
    (op : (siteAt i).scalar = .RTYPE (rhs, lhs, dst, .ADD))
    (knownLeft : decodeGPR t lhs = some left) (knownRight : decodeGPR t rhs = some right) :
    NativeStep base t (observed t (sitePC base i) (siteAt i)) (registerStep base i t dst (left + right)) := by
  let prepared := put t .nextPC (fallPC base i)
  let update := assignGPR prepared dst (left + right)
  have l := read_gpr_known prepared lhs left ((decodeGPR_put_pc _ _ _).trans knownLeft)
  have r := read_gpr_known prepared rhs right ((decodeGPR_put_pc _ _ _).trans knownRight)
  have run : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run prepared =
      .ok (.Retire_Success ()) update := by
    rw [op]
    change (execute_RTYPE rhs lhs dst .ADD).run prepared = _
    simp only [execute_RTYPE,run_bind,run_pure,l,r,assignGPR_run,RETIRE_SUCCESS,update]
  exact retire_at i entry frame pc run ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

end Discv5.NodeAdd.RISCV64
