import ImportedProofs.Secp256k1Sign.WhoEmptyOpenRISCV64
import ImportedProofs.Secp256k1Sign.WhoEmptyRightsRISCV64
import ImportedProofs.Secp256k1Sign.WhoSearchRISCV64

namespace Discv5.OnWhoareyou.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4600000

def runtime : Runtime flat ordinary :=
  ⟨.linuxNode,cpu,entered,platform 2097152 regs contents,
    by intro e; cases e <;> rfl,ordinary,fun _ => none⟩

theorem allowed : ∀ a ∈ Segment.operands cpu .findRequest, a.permitted cpu.mem = true := by
  intro a seen
  simp only [Segment.operands,List.mem_map] at seen
  rcases seen with ⟨slot,mem,rfl⟩
  exact (stackOK slot.2 (fits slot mem)).1

theorem entry : SearchEntry runtime placement (Empty.input .riscv64) := by
  refine ⟨⟨initial,installed,allowed⟩,?_,?_,?_,rfl⟩
  · intro m first
    have h := arrived first.1.mapped first.1.system first.1.ram
    refine ⟨opening first.1.mapped h,rfl,?_⟩
    intro q x
    obtain ⟨lo,hi⟩ := exec_range q x
    exact ⟨hi,h.free q (.inr (Nat.le_trans (by decide : 917504 ≤ 1048576) lo))⟩
  · intro j hit
    rw [Empty.miss] at hit
    contradiction
  · intro slot mem
    have grants := stackOK slot.2 (fits slot mem)
    exact ⟨grants.2.2,grants.2.1⟩

end Discv5.OnWhoareyou.RISCV64.Example
