import ImportedProofs.Discv5ENRDecode.RISCV64.MoveMap
import ImportedProofs.Discv5ENRDecode.RISCV64.MoveMemory

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64 (Entry Call output input codeRegion Kept pointer sourcePointer count link
  outputBacking LinuxBoundary virtualMemory imageBytes publicTrace)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {s u v : CPU} {linked : LinkedImage} {site n : Nat} {p : CopyLayout}
  {src dst : Addr} {events : List Discv5.Copy.RISCV64.Access}
  {peers : List (Option (PeerWrite layout ram))}

open Discv5.SendWhoareyou.RISCV64 (zero_region_byte)

def moveResult (u : CPU) (out : RegisterMachine) (src dst : Addr) (n : Nat) :=
  projectedCPU out (moved u.mem src dst n)

theorem MoveMap.view (geo : MoveMap layout ram p linked src dst n)
    (args : MoveArgs linked site src dst n u) (view : VirtualState layout m u)
    (entry : Entry p (copyAddress linked) m) (call : Call (copyAddress linked) m out events) :
    VirtualState layout out (moveResult u out src dst n) := by
  refine ⟨projected_registers entry call view.regs _, ?_⟩
  intro a ha
  change _ = (moved u.mem src dst n).read8 a
  rw [← projected_read (mem := u.mem) ha]
  by_cases hit : (Region.mk dst n).Contains a
  · obtain ⟨i, hi, eq⟩ : ∃ i < n, dst + BitVec.ofNat 64 i = a := ⟨_, moved_address hit⟩
    subst a
    obtain ⟨ptr, fromPtr, len, _⟩ := args.params view
    have byte := copy_output_cell entry call view geo.address i
      (by change i < (count m).toNat; rwa [len])
      (by rw [ptr]; exact geo.data _ (zero_region_byte args.destination hi))
      (by rw [fromPtr]; exact geo.read _ (zero_region_byte args.source hi))
    rw [ptr, fromPtr] at byte
    rw [byte, moved_byte args.destination i hi]
  · rw [copy_preserved_cell entry call view a (geo.outside args view a ha hit),
      Crypto.ARM64.Imported.read8_of_cell _ (moved_outside a hit)]

theorem move_reg (view : VirtualState layout m u) (kept : Kept m out)
    (r : Reg) (h5 : r ≠ 5) (h10 : r ≠ 10) (h11 : r ≠ 11) (h12 : r ≠ 12) :
    (moveResult u out src dst n).reg r = u.reg r := by
  have h : readGpr out r = readGpr m r := by
    unfold readGpr
    rw [kept.protectedRegisters]
    revert r
    decide +kernel
  rw [moveResult, projected_reg, h, view.regs.gprs]
  rfl

end Discv5.ENRDecode.RISCV64
