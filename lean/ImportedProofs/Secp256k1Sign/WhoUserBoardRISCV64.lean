import Models.RISCV64SailBoard

namespace Discv5.RISCV64.UserRAM

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- A bare U-mode example below the first MMIO range. PMP entry zero
    is TOR, with read, write and execute enabled through 16 MiB. -/
def region : PMA_Region :=
  { scalarRAMRegion with base := 0, size := 0x1000000 }

structure Board (m : RegisterMachine) : Prop where
  user : m.regs.get? .cur_privilege = some .User
  misa : m.regs.get? .misa = some 0x800000000014112d
  status : m.regs.get? .mstatus = some 0xa00000000
  satp : m.regs.get? .satp = some 0
  menv : m.regs.get? .menvcfg = some 0
  senv : m.regs.get? .senvcfg = some 0
  security : m.regs.get? .mseccfg = some 0
  config : m.regs.get? .pmpcfg_n = some (.replicate 64 15)
  addresses : m.regs.get? .pmpaddr_n = some (.replicate 64 0x400000)
  htif : m.regs.get? .htif_tohost_base = some none
  pma : m.regs.get? .pma_regions = some [region]

theorem Board.transfer {m n : RegisterMachine} (b : Board m) (h : SystemRegistersAgree m n) :
    Board n := by
  cases b
  constructor <;> rw [h _ (by decide)] <;> assumption

def initial : RegisterMachine :=
  let regs := (default : RegisterMachine).regs
    |>.insert Register.cur_privilege .User
    |>.insert Register.misa 0x800000000014112d
    |>.insert Register.mstatus 0xa00000000
    |>.insert Register.satp 0
    |>.insert Register.menvcfg 0
    |>.insert Register.senvcfg 0
    |>.insert Register.mseccfg 0
    |>.insert Register.pmpcfg_n (.replicate 64 15)
    |>.insert Register.pmpaddr_n (.replicate 64 0x400000)
    |>.insert Register.htif_tohost_base none
    |>.insert Register.pma_regions [region]
  { (default : RegisterMachine) with regs }

theorem initial_board : Board initial := by
  constructor <;> simp [initial, Std.ExtDHashMap.get?_insert]
  rfl

def Within (a : Addr) (n : Nat) := 0 < n ∧ a.toNat + n ≤ 0x1000000

def Scalar (access : MemoryAccessType mem_payload) :=
  access = .Load .Data ∨ access = .Store .Data ∨ access = .InstructionFetch ()

theorem mode {s : RegisterMachine} (b : Board s) :
    (translationMode .User).run s = .ok .Bare s := by
  simp [translationMode, architecture, EStateM.run, bind, EStateM.bind, LeanRV64D.readReg,
    PreSail.readReg, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure, PreSail.assert, show architecture_bits_backwards (_get_Mstatus_SXL 42949672960#64) s = .ok .RV64 s from rfl,
    show (64 ≤b Functions.xlen) = true from rfl, b.status, b.satp, show (Privilege.User == .Machine) = false from rfl]
  rfl

end Discv5.RISCV64.UserRAM
