import ImportedProofs.Secp256k1Sign.WhoEmptyStackRISCV64
import ImportedProofs.Secp256k1Sign.WhoEmptyCodeRISCV64
import ImportedProofs.Secp256k1Sign.WhoFetchRISCV64

namespace Discv5.OnWhoareyou.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4600000

theorem installed : Installed .linuxNode cpu.pc cpu := by
  refine ⟨?_,fun _ h => instruction h⟩
  intro j bound
  rw [image_extent] at bound
  exact code j bound

theorem exec_range (q : Addr) (x : (cpu.mem.perm q).x = true) : executable q := by
  by_cases bound : q.toNat < total
  · simp only [cpu,start,memory,Arm64.Memory.perm,if_pos bound] at x
    exact ⟨of_decide_eq_true x,bound⟩
  · simp [cpu,start,memory,Arm64.Memory.perm,bound] at x

end Discv5.OnWhoareyou.RISCV64.Example
