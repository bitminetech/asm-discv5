import Models.Discv5ShellNowLinuxRISCV64Boundary
import Proofs.Discv5ShellNowLinuxRISCV64
import Proofs.RISCV64LinkedFetch

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)

/-- The pinned ISA semantics exposes a U-mode ECALL to Linux without
executing any Linux code or silently retiring the trap as a normal step. -/
theorem user_trap (s : Machine) (atPC : Address)
    (user : s.regs.get? .cur_privilege = some .User) (counter : s.regs.get? .PC = some atPC) :
    (execute_ECALL ()).run s = .ok (userEnvCall atPC) s := by
  simp only [execute_ECALL, trap, run_bind, run_pure, run_read s .cur_privilege .User user,
    run_read s .PC atPC counter, userEnvCall]

theorem prepare_clock_trap (s : Machine) (atPC : Address)
    (user : s.regs.get? .cur_privilege = some .User) (counter : s.regs.get? .PC = some atPC) :
    (prepare 4 (.ECALL ())).run s = .ok (userEnvCall atPC) (put s .nextPC (atPC + 4#64)) := by
  let ready := put s .nextPC (atPC + 4#64)
  have up : ready.regs.get? .cur_privilege = some .User :=
    (read_put_other _ _ _ _ (by decide)).trans user
  have here : ready.regs.get? .PC = some atPC :=
    (read_put_other _ _ _ _ (by decide)).trans counter
  simp only [prepare, run_bind, run_read s .PC atPC counter, get_arch_pc, run_next_pc,
    executeLeaf, expand, executeScalar]
  exact user_trap ready atPC up here

theorem site_listed (i : Slot) : siteAt i ∈ sites := List.getElem_mem (by exact i.isLt)

private instance (i : Slot) : Decidable (ValidSite imageBytes 52 (siteAt i)) := by
  unfold ValidSite
  cases (siteAt i).encoding <;> infer_instance

theorem site_geometry (i : Slot) : ValidSite imageBytes 52 (siteAt i) := by
  exact (by decide +kernel : ∀ j : Slot, ValidSite imageBytes 52 (siteAt j)) i

theorem live_fetch {place : Placement} {base stack : Address} {initial s : Machine}
    (boundary : LinuxRAMBoundary place base stack initial) (stable : Stable place base initial s)
    (loaded : ImageMapped place.executable base imageBytes) (extent : (code base).Valid)
    (aligned : base.toNat % 4 = 0) (i : Slot) (here : s.regs.get? .PC = some (sitePC base i)) :
    (fetch ()).run s = .ok (siteAt i).encoding.fetchResult s ∧
    (siteAt i).encoding.decode.run s = .ok (siteAt i).instr s := by
  obtain ⟨compressed, landingPads, integerM, bits, optionalM⟩ := boundary.profile s stable
  exact ⟨fetch_site extent aligned loaded compressed
      (fun a w width spans => (boundary.fetchRAM s stable a w width spans).ordinary)
      (site_geometry i) here,
    decoded_with_extensions s compressed landingPads integerM optionalM (site_listed i)⟩

end Discv5.ShellNow.LinuxRISCV64
