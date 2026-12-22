import ImportedProofs.Secp256k1Sign.WhoPermitRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}

def ExitAccess (r : Runtime layout ordinary) :=
  ∀ slot ∈ savedRegs, ReadAccess r (frameSP r.initial + BitVec.ofNat 64 (slot.2 * 8))

theorem Running.finish (cpu : Running r m s) (tick : Nat)
    (pc : s.pc = r.initial.pc + 510) (stack : s.reg 2 = frameSP r.initial)
    (rights : ExitAccess r) :
    ∃ out, r.localRun tick m s .exit out ∧ Running r out (RecordChange.RISCV64.exitState s) := by
  apply cpu.block tick .exit pc
  intro ev seen
  simp only [Segment.operands,List.mem_map] at seen
  obtain ⟨⟨reg,i⟩,member,rfl⟩ := seen
  rw [stack]
  exact cpu.read _ (rights _ member).1 (rights _ member).2

end Discv5.OnWhoareyou.RISCV64
