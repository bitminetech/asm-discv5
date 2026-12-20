import ImportedProofs.Secp256k1Sign.RecordChangeKeepRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeSetupRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeChooseRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Staged slots window read_count off_table)
open Discv5.EntrySet.RISCV64
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM (mappedBytes)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

open LeanRV64D Crypto.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Bucket.RISCV64 (savedGpr)
open Discv5.LogDistance.RISCV64 (link)

structure SetterReturn (base : Address) (endpoint : Bool) (s t : CPU) : Prop where
  pc : t.pc = base + if endpoint then 80 else 100
  stack : t.reg 2 = s.reg 2
  pointers : Pointers s t

variable {p : Placement} {layout : TranslatedMemory} {m n : Machine}

private theorem reg_eq {z : Option Addr} {v : Addr} (eq : z.map id = some v) : z = some v := by
  rwa [Option.map_id] at eq

theorem returned_registers {q t : CPU} (one : VirtualState layout m q) (two : VirtualState layout n t)
    (pc : n.regs.get? .PC = some (link m)) (stack : n.regs.get? .x2 = m.regs.get? .x2)
    (regs : ∀ i < 13, savedGpr n i = savedGpr m i) :
    t.pc = q.reg 1 ∧ t.reg 2 = q.reg 2 ∧ Pointers q t := by
  have back : m.regs.get? .x1 = some (q.reg 1) := reg_eq (one.regs.gprs 1)
  rw [link,back,Option.getD_some] at pc
  refine ⟨Option.some.inj (two.regs.pc.symm.trans pc),?_,⟨?_,?_,?_⟩⟩
  · have a : m.regs.get? .x2 = some (q.reg 2) := reg_eq (one.regs.gprs 2)
    have b : n.regs.get? .x2 = some (t.reg 2) := reg_eq (two.regs.gprs 2)
    exact Option.some.inj (b.symm.trans (Eq.trans stack a))
  · have a : m.regs.get? .x18 = some (q.reg 18) := reg_eq (one.regs.gprs 18)
    have b : n.regs.get? .x18 = some (t.reg 18) := reg_eq (two.regs.gprs 18)
    exact Option.some.inj (b.symm.trans (Eq.trans (show n.regs.get? .x18 = m.regs.get? .x18 from regs 3 (by decide)) a))
  · have a : m.regs.get? .x19 = some (q.reg 19) := reg_eq (one.regs.gprs 19)
    have b : n.regs.get? .x19 = some (t.reg 19) := reg_eq (two.regs.gprs 19)
    exact Option.some.inj (b.symm.trans (Eq.trans (show n.regs.get? .x19 = m.regs.get? .x19 from regs 4 (by decide)) a))
  · have a : m.regs.get? .x26 = some (q.reg 26) := reg_eq (one.regs.gprs 26)
    have b : n.regs.get? .x26 = some (t.reg 26) := reg_eq (two.regs.gprs 26)
    exact Option.some.inj (b.symm.trans (Eq.trans (show n.regs.get? .x26 = m.regs.get? .x26 from regs 11 (by decide)) a))

theorem entry_returned (s : CPU) (base : Addr) (pc : s.pc = base + 60) (event : kind s ≠ 4#64)
    {t : CPU} {tr : List EntrySet.RISCV64.Access}
    (one : VirtualState layout m (toEntry base s)) (two : VirtualState layout n t)
    (entry : Entry p m (base + relative .entry))
    (run : Completed (base + relative .entry) m n tr) :
    SetterReturn base false s t ∧ stateAddress m = t.reg 18 := by
  obtain ⟨_,back,arg,_,_,_,_,sp,_⟩ := enter_entry s base pc event
  have hold := entry_keeps s base pc event
  obtain ⟨ip,stack,regs⟩ := _root_.RISCV64.discv5_entry_set.equal.abi p m _ n tr entry run
  obtain ⟨cont,top,kept⟩ := returned_registers one two ip stack regs
  have ptr := hold.trans kept
  refine ⟨⟨cont.trans back,top.trans sp,ptr⟩,?_⟩
  have value : m.regs.get? .x10 = some ((toEntry base s).reg 10) := reg_eq (one.regs.gprs 10)
  rw [stateAddress,value,Option.getD_some,arg,ptr.root]

theorem endpoint_returned (s : CPU) (base : Addr) (pc : s.pc = base + 60) (event : kind s = 4#64)
    {t : CPU} {tr : List SetEndpoint.RISCV64.Event}
    (one : VirtualState layout m (toEndpoint base s)) (two : VirtualState layout n t)
    (entry : SetEndpoint.RISCV64.Entry p m (base + relative .endpoint))
    (run : SetEndpoint.RISCV64.Completed p (base + relative .endpoint) m n tr) :
    SetterReturn base true s t ∧ stateAddress m = t.reg 18 := by
  obtain ⟨_,back,arg,_,sp,_⟩ := enter_endpoint s base pc event
  have hold := endpoint_keeps s base pc event
  obtain ⟨ip,stack,regs⟩ := _root_.RISCV64.discv5_set_endpoint.equal.abi p m _ n tr entry run
  obtain ⟨cont,top,kept⟩ := returned_registers one two ip stack regs
  have ptr := hold.trans kept
  refine ⟨⟨cont.trans back,top.trans sp,ptr⟩,?_⟩
  have value : m.regs.get? .x10 = some ((toEndpoint base s).reg 10) := reg_eq (one.regs.gprs 10)
  rw [stateAddress,value,Option.getD_some,arg,ptr.root]

end Discv5.RecordChange.RISCV64
