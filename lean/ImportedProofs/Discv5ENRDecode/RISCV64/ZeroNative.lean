import ImportedProofs.Discv5ENRDecode.RISCV64.Call
import ImportedProofs.Discv5SendWhoareyouRISCV64.SendZeroSchedule

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Discv5.StoreBE.RISCV64 (Placement pointer link)
open Discv5.RISCV64.LinuxRAM
open Discv5.Zero.RISCV64 (Entry Completed count output publicTrace Kept)

variable {layout : TranslatedMemory} {m out : RegisterMachine} {s : CPU} {base : Addr}
  {p : Placement} {ram : Addr → Prop} {trace : List Discv5.Zero.RISCV64.Access}

theorem x1_of_view (view : RegistersAgree m s) : m.regs.get? .x1 = some (s.reg 1) := by
  have h : (m.regs.get? .x1).map (fun x => x) = some (s.reg 1) := view.gprs 1
  simpa using h

theorem x2_of_view (view : RegistersAgree m s) : m.regs.get? .x2 = some (s.reg 2) := by
  have h : (m.regs.get? .x2).map (fun x => x) = some (s.reg 2) := view.gprs 2
  simpa using h

theorem x9_of_view (view : RegistersAgree m s) : m.regs.get? .x9 = some (s.reg 9) := by
  have h : (m.regs.get? .x9).map (fun x => x) = some (s.reg 9) := view.gprs 9
  simpa using h

theorem x10_of_view (view : RegistersAgree m s) : m.regs.get? .x10 = some (s.reg 10) := by
  have h : (m.regs.get? .x10).map (fun x => x) = some (s.reg 10) := view.gprs 10
  simpa using h

theorem x11_of_view (view : RegistersAgree m s) : m.regs.get? .x11 = some (s.reg 11) := by
  have h : (m.regs.get? .x11).map (fun x => x) = some (s.reg 11) := view.gprs 11
  simpa using h

theorem x12_of_view (view : RegistersAgree m s) : m.regs.get? .x12 = some (s.reg 12) := by
  have h : (m.regs.get? .x12).map (fun x => x) = some (s.reg 12) := view.gprs 12
  simpa using h

theorem x18_of_view (view : RegistersAgree m s) : m.regs.get? .x18 = some (s.reg 18) := by
  have h : (m.regs.get? .x18).map (fun x => x) = some (s.reg 18) := view.gprs 18
  simpa using h

theorem x19_of_view (view : RegistersAgree m s) : m.regs.get? .x19 = some (s.reg 19) := by
  have h : (m.regs.get? .x19).map (fun x => x) = some (s.reg 19) := view.gprs 19
  simpa using h

theorem zero_params (v : VirtualState layout m s) :
    pointer m = s.reg 10 ∧ count m = s.reg 11 ∧ link m = s.reg 1 := by
  unfold pointer count link
  rw [x10_of_view v.regs, x11_of_view v.regs, x1_of_view v.regs]
  exact ⟨rfl, rfl, rfl⟩

theorem zero_completion (entry : Entry p ram base m) (run : Completed base m out trace) :
    trace = publicTrace base (pointer m) (count m).toNat ∧
    out.regs.get? .x11 = some 0#64 ∧
    out.regs.get? .x10 = some (pointer m + BitVec.ofNat 64 (count m).toNat) := by
  open Discv5.Zero.RISCV64 Discv5.RISCV64.LinuxRAM in
    have frame : LoadedFrame p ram base m m := ⟨.refl m, .refl ram m, entry.loaded⟩
    have span : Span (output m) (pointer m) (count m).toNat :=
      fun _ hi => Discv5.SendWhoareyou.RISCV64.zero_region_byte entry.outputValid hi
    have n : m.regs.get? .x11 = some (BitVec.ofNat 64 (count m).toNat) := by simpa using entry.len
    obtain ⟨t, path, _, _, _, returned, n', ptr'⟩ :=
      fill_call entry frame (pointer m) (count m).toNat (count m).isLt entry.starts entry.ptr n span
    obtain ⟨rfl, rfl⟩ := run.1.unique path.erase run.2 returned
    exact ⟨rfl, n', ptr'⟩

theorem zero_sys (k : Kept m out) : SystemRegistersAgree m out := by
  intro r outside
  apply k.regs
  cases r <;> first | rfl | exact False.elim (by revert outside; decide)

theorem zero_other (k : Kept m out) (r : Reg) (a : r ≠ 10) (b : r ≠ 11) :
    readGpr out r = readGpr m r := by
  unfold readGpr
  rw [k.regs]
  revert r
  decide +kernel

end Discv5.ENRDecode.RISCV64
