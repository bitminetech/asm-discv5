import ImportedProofs.Secp256k1Sign.InitBadZeroRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

open Crypto.ARM64.Imported (write64_cells_outside)
open Discv5.Reseed.RISCV64 (SamePermission step_keeps_permissions projected_permissions projectedMemory)
open Discv5.RecordChange.RISCV64 (projection)

theorem saved_cells (s : CPU) (q : Addr) (off : Outside s q) :
    (startCPU s).mem.cells q = s.mem.cells q := by
  have keep (rs : List (Reg × Nat)) (m : Memory) (fits : ∀ r ∈ rs, r.2 < 13) :
      (rs.foldl (fun mem (r,i) => Width.double.store mem (frameSP s + BitVec.ofNat 64 (i*8))
        (s.reg r)) m).cells q = m.cells q := by
    induction rs generalizing m with
    | nil => rfl
    | cons r rs ih =>
      rw [List.foldl_cons,ih _ (fun t h => fits t (List.mem_cons_of_mem _ h))]
      apply write64_cells_outside
      by_contra! small
      let p := frameSP s + BitVec.ofNat 64 (r.2*8)
      have bound := fits r (by simp)
      apply off (r.2*8 + (q-p).toNat) (by unfold p; omega)
      rw [BitVec.ofNat_add,← BitVec.add_assoc,BitVec.ofNat_toNat]
      change q = p + (q-p)
      rw [BitVec.add_comm,BitVec.sub_add_cancel]
  rw [startCPU,(open_frame s).memory,saveFrame]
  exact keep _ _ (by decide +kernel)

theorem opened : SamePermission cpu (startCPU cpu) := by
  have keep (ops : List Instruction) (u : CPU) :
      SamePermission u (ops.foldl (fun v op => op.step v) u) := by
    induction ops generalizing u with
    | nil => exact fun _ => rfl
    | cons i ops ih => exact fun q => (step_keeps_permissions i u q).trans (ih _ q)
  exact keep prepare cpu

theorem raw_after {g : ZeroLoan plan .stage (startCPU cpu)} {u tr}
    (run : ZeroRun g 2096 u tr) (q : Addr) (off : Outside cpu q) :
    u.mem.rawPerm q = cpu.mem.rawPerm q := by
  obtain ⟨m,_,_,rfl⟩ := run
  change (projectedMemory plan.layout m atZero.mem).rawPerm q = _
  rw [projected_permissions,atZero,invoke_memory]
  unfold Arm64.Memory.rawPerm
  rw [saved_cells cpu q off]

end Discv5.Init.RISCV64.Example
