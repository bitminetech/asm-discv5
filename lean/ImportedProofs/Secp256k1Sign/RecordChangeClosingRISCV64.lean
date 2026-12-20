import ImportedProofs.Secp256k1Sign.RecordChangeIssuedRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeJourneyRISCV64


namespace Discv5.RecordChange.RISCV64

open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Baseline (Address)
open Discv5.EmitRecord.RISCV64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

variable {p : Placement} {base : Address} {actual : Nat} {s u : Machine}

variable {initial second : Crypto.RISCV64.CPU} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {key alt : Fn} {buffer : Address} {used : Nat}
    {a : Publication p base actual s} {b : Publication p base actual u}

open LeanRV64D Crypto.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
variable {layout : TranslatedMemory}

private theorem unmap {z : Option Addr} {v : Addr} (eq : z.map id = some v) : z = some v := by
  rwa [Option.map_id] at eq

structure Closing (initial v : CPU) : Prop where
  pc : v.pc = initial.pc + 152
  stack : v.reg 2 = frameSP initial

def skipRestore (t : CPU) := (⟨.jump 26,2⟩ : Instruction).step t

theorem Issued.closing {t tr} {v : CPU}
    (h : Issued p base actual initial s x req sk key buffer used a) (done : a.Done t tr)
    (mapped : VirtualState layout t v) :
    v.pc = initial.pc + 126 ∧ v.reg 2 = frameSP initial ∧
    Closing initial (skipRestore v) ∧ (skipRestore v).mem = v.mem := by
  obtain ⟨ip,sp,_⟩ := _root_.RISCV64.discv5_emit_record.equal.abi _ _ _ _ _ _ a.entry done.1
  have back := (Option.some.inj (mapped.regs.pc.symm.trans ip)).trans h.back
  have reg : t.regs.get? .x2 = some (v.reg 2) := by
    apply unmap
    exact mapped.regs.gprs 2
  have stack : v.reg 2 = frameSP initial := by
    rw [← h.stack,stackPointer,← sp,reg,Option.getD_some]
  refine ⟨back,stack,⟨?_,stack⟩,rfl⟩
  change v.pc + 26 = _
  rw [back,BitVec.add_assoc];rfl

variable {r v : CPU}

theorem Recovery.Restored.closing {tr} {p : Copy.RISCV64.Placement} {m n : Machine}
    (bad : Recovery.Failed initial r x req sk)
    (run : Recovery.Restored p initial.pc r m n tr)
    (mapped : VirtualState layout n v) :
    Closing initial v := by
  have reg : n.regs.get? .x2 = some (v.reg 2) := by
    apply unmap
    exact mapped.regs.gprs 2
  exact ⟨Option.some.inj (mapped.regs.pc.symm.trans run.2.1),
    (Option.some.inj (reg.symm.trans run.2.2.1)).trans bad.stack⟩

theorem Closing.finish (h : Closing initial v)
    (saved : StackSaved initial v) (even : initial.reg 1 &&& ~~~(1#64) = initial.reg 1) :
    Positioned (addresses initial) v .exit ∧
    WrapperReturnABI initial (exitState v) ∧ (exitState v).mem = v.mem :=
  ⟨exit_position h.pc h.stack,finish_frame saved h.stack even⟩

end Discv5.RecordChange.RISCV64
