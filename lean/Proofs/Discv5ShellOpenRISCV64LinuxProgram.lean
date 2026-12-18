import Models.Discv5ShellOpenLinux
import Proofs.Discv5ShellReceiveRISCV64LinuxExecute
import Proofs.Discv5ShellOpenRISCV64LinuxDecode


namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link userEnvCall)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

abbrev Slot := Fin 97

def siteAt (slot : Slot) : Site := sites[slot.val]'(by exact slot.isLt)
def sitePC (base : Address) (slot : Slot) : Address :=
  base + BitVec.ofNat 64 (siteAt slot).offset

def program : Array Local :=
  #[
    .addI .stack .stack (-208),
    .store .ra .stack 0 .dword,
    .store .s1 .stack 8 .dword,
    .store .s2 .stack 16 .dword,
    .store .s3 .stack 24 .dword,
    .store .s4 .stack 32 .dword,
    .store .s5 .stack 40 .dword,
    .store .s6 .stack 48 .dword,
    .add .s1 .zero .a0,
    .add .s2 .zero .a1,
    .add .s3 .zero .a2,
    .addI .t0 .zero 56,
    .store .t0 .s3 0 .dword,
    .addI .t0 .zero 6,
    .store .t0 .s3 8 .dword,
    .store .zero .s3 16 .dword,
    .store .zero .s3 24 .dword,
    .store .zero .s3 32 .dword,
    .store .zero .s3 40 .dword,
    .store .zero .s3 48 .dword,
    .addI .s4 .zero (-1),
    .store .s4 .s2 0 .dword,
    .load64 .t0 .s1 8,
    .store .t0 .s2 8 .dword,
    .addI .s5 .zero 97,
    .addI .a0 .zero 2,
    .addI .t1 .zero 4,
    .equal .t0 .t1 true 12,
    .addI .a0 .zero 10,
    .addI .t1 .zero 6,
    .equal .t0 .t1 false 164,
    .addI .a1 .zero 2,
    .addI .a2 .zero 0,
    .addI .a7 .zero 198,
    .envCall,
    .upper .t6 (-1),
    .addI .t6 .t6 1,
    .atLeast .a0 .t6 140,
    .add .s4 .zero .a0,
    .load64 .t0 .s2 8,
    .addI .t1 .zero 6,
    .equal .t0 .t1 false 34,
    .store .zero .stack 196 .word,
    .add .a0 .zero .s4,
    .addI .a1 .zero 41,
    .addI .a2 .zero 26,
    .addI .a3 .stack 196,
    .addI .a4 .zero 4,
    .addI .a7 .zero 208,
    .envCall,
    .upper .t6 (-1),
    .addI .t6 .t6 1,
    .atLeast .a0 .t6 82,
    .add .a0 .zero .s1,
    .load64 .a1 .s2 8,
    .addI .a2 .stack 64,
    .jump .ra (-592),
    .add .a2 .zero .a0,
    .add .a0 .zero .s4,
    .addI .a1 .stack 64,
    .addI .a7 .zero 200,
    .envCall,
    .upper .t6 (-1),
    .addI .t6 .t6 1,
    .atLeast .a0 .t6 48,
    .addI .t0 .zero 128,
    .store .t0 .stack 192 .word,
    .add .a0 .zero .s4,
    .addI .a1 .stack 64,
    .addI .a2 .stack 192,
    .addI .a7 .zero 204,
    .envCall,
    .upper .t6 (-1),
    .addI .t6 .t6 1,
    .atLeast .a0 .t6 20,
    .addI .a0 .stack 64,
    .addI .a1 .s3 24,
    .jump .ra (-508),
    .store .s4 .s2 0 .dword,
    .jump .zero 26,
    .subtract .s5 .zero .a0,
    .add .a0 .zero .s4,
    .addI .a7 .zero 57,
    .envCall,
    .jump .zero 6,
    .subtract .s5 .zero .a0,
    .store .s5 .s3 16 .dword,
    .addI .a0 .zero 0,
    .load64 .ra .stack 0,
    .load64 .s1 .stack 8,
    .load64 .s2 .stack 16,
    .load64 .s3 .stack 24,
    .load64 .s4 .stack 32,
    .load64 .s5 .stack 40,
    .load64 .s6 .stack 48,
    .addI .stack .stack 208,
    .returnToLink]

def operation (slot : Slot) : Local := program[slot.val]!

set_option maxRecDepth 10000 in
theorem operationPinned (slot : Slot) : (operation slot).lower = (siteAt slot).scalar := by
  rcases slot with ⟨n, bound⟩
  have cases :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
    n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
    n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨
    n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨
    n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨
    n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨
    n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨
    n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨
    n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨ n = 70 ∨ n = 71 ∨
    n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 ∨
    n = 80 ∨ n = 81 ∨ n = 82 ∨ n = 83 ∨ n = 84 ∨ n = 85 ∨ n = 86 ∨ n = 87 ∨
    n = 88 ∨ n = 89 ∨ n = 90 ∨ n = 91 ∨ n = 92 ∨ n = 93 ∨ n = 94 ∨ n = 95 ∨ n = 96 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem slotListed (slot : Slot) : siteAt slot ∈ sites :=
  List.getElem_mem slot.isLt

theorem scalarAt {site : Site} (listed : site ∈ sites) (s : Machine) :
    (Discv5.ShellReceive.RISCV64.Linux.executeDecoded site.instr).run s =
      (executeScalar site.scalar).run s := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  repeat' rcases listed with rfl | listed
  all_goals first | subst site | skip
  all_goals rfl

theorem retireSite {site : Site} (listed : site ∈ sites) {s updated : Machine}
    (current target : Address) (atPC : s.regs.get? .PC = some current)
    (effect : (executeScalar site.scalar).run
      (put s .nextPC (current + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retire site.encoding.width site.instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok current s := run_read s .PC current atPC
  simp only [retire, prepare, run_bind, readPC, run_next_pc]
  rw [scalarAt listed, effect]
  simp only [run_bind, run_tick _ _ atNext, run_pure]

end Discv5.ShellOpen.RISCV64.Linux
