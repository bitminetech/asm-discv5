import ImportedProofs.Secp256k1Sign.WhoEmptySearchRISCV64

namespace Discv5.OnWhoareyou.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4600000

open Discv5.Bucket.RISCV64 (savedGpr)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

private theorem reg_eq {z : Option Addr} {v : Addr} (eq : z.map id = some v) : z = some v := by
  rwa [Option.map_id] at eq

theorem saved {m : RegisterMachine} {s : CPU} (view : RegistersAgree m s) :
    ∀ i < 13, ∃ value, savedGpr m i = some value := by
  intro i hi
  interval_cases i
  · exact ⟨s.reg 1,reg_eq (view.gprs 1)⟩
  · exact ⟨s.reg 8,reg_eq (view.gprs 8)⟩
  · exact ⟨s.reg 9,reg_eq (view.gprs 9)⟩
  · exact ⟨s.reg 18,reg_eq (view.gprs 18)⟩
  · exact ⟨s.reg 19,reg_eq (view.gprs 19)⟩
  · exact ⟨s.reg 20,reg_eq (view.gprs 20)⟩
  · exact ⟨s.reg 21,reg_eq (view.gprs 21)⟩
  · exact ⟨s.reg 22,reg_eq (view.gprs 22)⟩
  · exact ⟨s.reg 23,reg_eq (view.gprs 23)⟩
  · exact ⟨s.reg 24,reg_eq (view.gprs 24)⟩
  · exact ⟨s.reg 25,reg_eq (view.gprs 25)⟩
  · exact ⟨s.reg 26,reg_eq (view.gprs 26)⟩
  · exact ⟨s.reg 27,reg_eq (view.gprs 27)⟩

theorem atLookup {m : RegisterMachine} {s : CPU}
    (state : VirtualState flat m s) (sys : SystemRegistersAgree entered m)
    (ram : RAMFrame ordinary entered m) (pc : s.pc = 2089616)
    (ra : s.reg 1 = 2097190) (sp : s.reg 2 = 917504) (arg : s.reg 10 = 393216)
    (arg2 : s.reg 11 = 393368)
    (data : ∀ a : Addr, ordinary a → (a.toNat < 917504 ∨ 917608 ≤ a.toNat) →
      s.mem.read8 a = cpu.mem.read8 a) : AtLookup m := by
  have board : Board entered := machine_board cpu total
  refine ⟨board.transfer sys, (resident cpu).retain ram,
    state.regs.pc.trans (congrArg some pc), ?_, ?_, ?_, ?_, saved state.regs, ?_⟩
  · rw [← sp]; exact reg_eq (state.regs.gprs 2)
  · rw [← arg]; exact reg_eq (state.regs.gprs 10)
  · rw [← arg2]; exact reg_eq (state.regs.gprs 11)
  · rw [← ra]; exact reg_eq (state.regs.gprs 1)
  · intro a grant apart
    exact (state.ram a grant).trans ((data a grant apart).trans (cpu_byte a grant))

end Discv5.OnWhoareyou.RISCV64.Example
