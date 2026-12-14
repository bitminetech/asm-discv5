import ImportedProofs.Discv5ENRDecode.RISCV64.ZeroNative

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Discv5.StoreBE.RISCV64 (Placement pointer link virtualMemory)
open Discv5.Zero.RISCV64 (Entry Completed count output publicTrace Kept Backing)
open Discv5.Baseline (Region)

variable {layout : TranslatedMemory} {m out : RegisterMachine} {s : CPU} {base : Addr}
  {p : Placement} {ram : Addr → Prop} {trace : List Discv5.Zero.RISCV64.Access}

def zeroRegion (s : CPU) : Region := ⟨s.reg 10, (s.reg 11).toNat⟩

def clearMemory (s : CPU) : Memory :=
  ⟨fun a => if (s.reg 10).toNat ≤ a.toNat ∧ a.toNat < (s.reg 10).toNat + (s.reg 11).toNat
    then (s.mem.write8 a 0).cells a else s.mem.cells a⟩

def cleared (s : CPU) : CPU :=
  { (s.put 10 (s.reg 10 + s.reg 11)).put 11 0 with pc := s.reg 1, mem := clearMemory s }

theorem clear_outside (a : Addr) (away : ¬(zeroRegion s).Contains a) :
    (clearMemory s).cells a = s.mem.cells a := if_neg away

theorem clear_byte (a : Addr) (inside : (zeroRegion s).Contains a) :
    (clearMemory s).read8 a = 0 := by
  have live : (clearMemory s).cells a = (s.mem.write8 a 0).cells a := if_pos inside
  rw [Crypto.ARM64.Imported.read8_of_cell _ live]
  simp

theorem clear_permissions (s : CPU) : SamePermission s (cleared s) := by
  intro a
  change s.mem.perm a = (clearMemory s).perm a
  by_cases hit : (zeroRegion s).Contains a
  · have live : (clearMemory s).cells a = (s.mem.write8 a 0).cells a := if_pos hit
    unfold Arm64.Memory.perm
    rw [live]
    exact (Crypto.ARM64.Imported.perm_write8 _ _ _ _).symm
  · unfold Arm64.Memory.perm
    rw [clear_outside _ hit]

theorem cleared_reg (s : CPU) (r : Reg) (a : r ≠ 10) (b : r ≠ 11) :
    (cleared s).reg r = s.reg r := by
  change ((s.put 10 (s.reg 10 + s.reg 11)).put 11 0).reg r = _
  rw [reg_put, reg_put, if_neg b, if_neg a]
  split
  next h => rw [h]; rfl
  next => rfl

theorem zero_registers (v : VirtualState layout m s) (entry : Entry p ram base m)
    (run : Completed base m out trace) : RegistersAgree out (cleared s) := by
  obtain ⟨k, pc⟩ := _root_.RISCV64.discv5_zero.equal.abi _ _ _ _ _ _ entry run
  obtain ⟨ptr, len, ra⟩ := zero_params v
  obtain ⟨_, n, post⟩ := zero_completion entry run
  rw [ptr, len, BitVec.ofNat_toNat, BitVec.setWidth_eq] at post
  refine ⟨pc.trans (congrArg some ra), ?_⟩
  intro r
  by_cases a : r = 10
  · subst r
    change (out.regs.get? .x10).map (fun x => x) =
      some (((s.put 10 (s.reg 10 + s.reg 11)).put 11 0).reg 10)
    rw [post]
    simp only [reg_put]
    rfl
  by_cases b : r = 11
  · subst r
    change (out.regs.get? .x11).map (fun x => x) =
      some (((s.put 10 (s.reg 10 + s.reg 11)).put 11 0).reg 11)
    rw [n]
    simp only [reg_put]
    rfl
  rw [zero_other k r a b, cleared_reg s r a b, v.regs.gprs]

end Discv5.ENRDecode.RISCV64
