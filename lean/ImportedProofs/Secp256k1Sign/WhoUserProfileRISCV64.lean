import ImportedProofs.Secp256k1Sign.WhoUserReadRISCV64

namespace Discv5.RISCV64.UserRAM

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open Discv5.Reseed.RISCV64 (UserDecodeProfile LinuxDataProfile)

theorem decode {s : RegisterMachine} (b : Board s) : UserDecodeProfile s := by
  refine ⟨b.misa,b.user,?_⟩
  simp only [currentlyEnabled, hartSupports, run_bind, run_pure]
  rw [run_readRegister s .cur_privilege _ b.user]
  simp only [get_xLPE, currentlyEnabled, hartSupports, run_bind, run_pure]
  rw [run_readRegister s .misa _ b.misa]
  simp only [show (true && (_get_Misa_S 9223372036856090925 == 1#1 && true)) = true from rfl,
    if_true, read_senvcfg, run_bind, run_pure, run_readRegister s .senvcfg _ b.senv,
    run_readRegister s .menvcfg _ b.menv]
  rfl

theorem profile {s : RegisterMachine} (b : Board s) : LinuxDataProfile s :=
  ⟨b.user, ⟨_,b.status,rfl⟩, ⟨_,mode b⟩⟩

theorem operand {m : RegisterMachine} {s : CPU} (b : Board m)
    (regs : RegistersAgree m s) (base : Reg) (offset : Addr) (n : Nat)
    (access : MemoryAccessType mem_payload) (data : access = .Load .Data ∨ access = .Store .Data) :
    (get_transformed_data_addr (.Regidx base) offset access n).run m =
      .ok (.Ext_DataAddr_OK (.Virtaddr (s.reg base + offset))) m := by
  have readReg := run_readGpr m s regs base
  have addr := unmasked b (s.reg base + offset) access data
  simp only [EStateM.run] at readReg addr
  simp [get_transformed_data_addr, ext_data_get_addr, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, readReg, addr]

end Discv5.RISCV64.UserRAM
