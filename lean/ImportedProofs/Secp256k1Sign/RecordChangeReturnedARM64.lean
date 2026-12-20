import ImportedProofs.Secp256k1Sign.RecordChangeKeepARM64
import ImportedProofs.Secp256k1Sign.RecordChangeSetupARM64
import ImportedProofs.Secp256k1Sign.RecordChangeChooseARM64

namespace Discv5.RecordChange.ARM64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Staged slots window read_count off_table)
open Discv5.EntrySet.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000


structure SetterReturn (base : Address) (endpoint : Bool) (s t : State) : Prop where
  pc : t.pc = base + if endpoint then 88 else 116
  stack : t.sp = s.sp
  pointers : Pointers s t
  live : t.status = .Running

theorem entry_returned (s : State) (base : Address) (pc : s.pc = base + 64)
    (event : kind s ≠ 4#64)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true)
    (key : s.mem.canRead (s.readReg64 .x19 + 16) 8 = true)
    (value : s.mem.canRead (s.readReg64 .x19 + 40) 8 = true)
    {t : State} {tr : List Event}
    (entry : Entry (toEntry s))
    (run : Completed (toEntry s) t tr) :
    SetterReturn base false s t ∧ stateAddress (toEntry s) = t.readReg64 .x20 := by
  obtain ⟨_,back,arg,_,_,_,_,sp,_,_⟩ := enter_entry s base pc event read key value
  have hold := entry_keeps s base pc event read key value
  obtain ⟨alive,ip,stack,regs⟩ := _root_.ARM64.discv5_entry_set.equal.abi _ t tr entry run
  have ptr := hold.trans (t := (toEntry s)) (u := t) ⟨regs 20 (by decide) (by decide),
    regs 21 (by decide) (by decide),regs 28 (by decide) (by decide)⟩
  refine ⟨⟨ip.trans back,stack.trans sp,ptr,alive⟩,arg.trans ptr.root.symm⟩

theorem endpoint_returned (s : State) (base : Address) (pc : s.pc = base + 64)
    (event : kind s = 4#64)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true)
    {t : State} {tr : List SetEndpoint.ARM64.Event}
    (entry : SetEndpoint.ARM64.Entry (toEndpoint s))
    (run : SetEndpoint.ARM64.Completed (toEndpoint s) t tr) :
    SetterReturn base true s t ∧ stateAddress (toEndpoint s) = t.readReg64 .x20 := by
  obtain ⟨_,back,arg,_,sp,_,_⟩ := enter_endpoint s base pc event read
  have hold := endpoint_keeps s base pc event read
  obtain ⟨alive,ip,stack,regs,_⟩ := _root_.ARM64.discv5_set_endpoint.equal.abi _ t tr entry run
  have ptr := hold.trans (t := (toEndpoint s)) (u := t) ⟨regs 20 (by decide) (by decide),
    regs 21 (by decide) (by decide),regs 28 (by decide) (by decide)⟩
  refine ⟨⟨ip.trans back,stack.trans sp,ptr,alive⟩,arg.trans ptr.root.symm⟩

end Discv5.RecordChange.ARM64
