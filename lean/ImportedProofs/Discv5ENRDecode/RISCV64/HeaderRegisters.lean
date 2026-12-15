import ImportedProofs.Discv5ENRDecode.RISCV64.HeaderEntry

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell entry_read64_cells caller_region_read)
open Rlp.Reference (Record recordAt)
variable {s u v t : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start : RegisterMachine}
  {peers : List (Option (PeerWrite layout ram))} {groups : List (List Access)}

open AES128GHASH.RV64 (octets)
open EthLib.Networking.Enr (Enr)
open Portable (wireRowBytes acceptedPrefix)
open Discv5.Copy.RISCV64 (codeRegion)
open Crypto.ARM64.Imported (allPerm_true_iff)
variable {j n slotIndex site : Nat} {src dst : Addr} {before out : RegisterMachine}
  {placement : CopyLayout} {record : Enr} {key : ByteArray}

namespace HeaderCall
open Discv5.RLPHeader.RISCV64 (Entry Completed output pointer inputValue tag link textRegion
  Kept LinuxBoundary callTrace Granted OutputBacking)
open Discv5.RLPHeader.RISCV64.Scheduled (Authority PreservesSlots Run text_offset)
open Discv5.StoreBE.RISCV64 (Placement outputMemory outputMemory_get virtualMemory)
open Discv5.RLPHeader (ethlibReference ethlibReference_eq)
open Discv5.SendWhoareyou.RISCV64 (zero_region_byte)
variable {p : Placement} {serial : RegisterMachine}

theorem populated (view : VirtualState layout m u) (slots : PreservesSlots m serial) :
    Populated serial := by
  intro r
  have h := present_of_view view.regs r
  by_cases zero : r = 0
  · subst r; rfl
  unfold readGpr at h ⊢
  simp only [if_neg zero, Option.isSome_map] at h ⊢
  exact slots _ h

theorem registers (view : VirtualState layout m u) (slots : PreservesSlots m serial)
    (pc : serial.regs.get? .PC = some (link m)) (mem : Memory) :
    RegistersAgree serial (projectedCPU serial mem) := by
  constructor
  · change serial.regs.get? .PC = some ((serial.regs.get? .PC).getD 0)
    rw [pc]; rfl
  · intro r
    rw [projected_reg]
    have ready := populated view slots r
    cases h : readGpr serial r with
    | none => simp [h] at ready
    | some value => rfl

theorem sys (k : Kept m serial) : SystemRegistersAgree m serial := by
  intro r outside
  apply k.protectedRegisters
  cases r <;> first | rfl | exact False.elim (by revert outside; decide)

def saved : List Reg := [2,3,4,9,18,19,20,21,22,23,24]

theorem unchanged (view : VirtualState layout m u) (k : Kept m serial) (mem : Memory)
    (r : Reg) (h : r ∈ saved) : (projectedCPU serial mem).reg r = u.reg r := by
  have eq : readGpr serial r = readGpr m r := by
    unfold readGpr
    rw [k.protectedRegisters]
    revert r
    decide +kernel
  rw [projected_reg, eq, view.regs.gprs]; rfl

end HeaderCall

end Discv5.ENRDecode.RISCV64
