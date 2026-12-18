import ImportedProofs.Discv5OnMessagePacket.RISCV64Launch
import ImportedProofs.Discv5OnMessagePacket.Buffers
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentLayout

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)

theorem decrypt_args {s : Machine} {l : Layout} {i : Input} {k : Nat}
    (hit : session i = some k)
    (a : Arguments l.scratch.base (located l i) s .decrypt) :
    s.regs.get? .x10 = some ((decodedHeader l).base) ∧
    s.regs.get? .x11 = some ((keyArea l k).base) ∧
    s.regs.get? .x12 = some ((inbound l).base) ∧
    s.regs.get? .x13 = some (l.plaintext.base) := by
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    and_true] at a
  rw [(session_address hit l).1] at a
  exact a

open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Crypto.RISCV64 (CPU)

theorem logical_args {layout : TranslatedMemory} {s : Machine} {cpu : CPU}
    {l : Layout} {i : Input} {k : Nat}
    (hit : session i = some k)
    (a : Arguments l.scratch.base (located l i) s .decrypt)
    (view : VirtualState layout s cpu) :
    cpu.reg 10 = (decodedHeader l).base ∧
    cpu.reg 11 = (keyArea l k).base ∧
    cpu.reg 12 = (inbound l).base ∧
    cpu.reg 13 = l.plaintext.base := by
  obtain ⟨r10,r11,r12,r13⟩ := decrypt_args hit a
  refine ⟨?_,?_,?_,?_⟩
  · have eq : (s.regs.get? .x10).map id = some (cpu.reg 10) := view.regs.gprs 10
    rw [r10] at eq
    exact Option.some.inj eq.symm
  · have eq : (s.regs.get? .x11).map id = some (cpu.reg 11) := view.regs.gprs 11
    rw [r11] at eq
    exact Option.some.inj eq.symm
  · have eq : (s.regs.get? .x12).map id = some (cpu.reg 12) := view.regs.gprs 12
    rw [r12] at eq
    exact Option.some.inj eq.symm
  · have eq : (s.regs.get? .x13).map id = some (cpu.reg 13) := view.regs.gprs 13
    rw [r13] at eq
    exact Option.some.inj eq.symm

end Discv5.OnMessagePacket.RISCV64
