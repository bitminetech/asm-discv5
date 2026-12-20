import ImportedProofs.Secp256k1Sign.RecordChangeKeepX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeSetupX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeChooseX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Staged slots window read_count off_table)
open Discv5.EntrySet.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000


structure SetterReturn (base : Address) (endpoint : Bool) (s t : Cpu) : Prop where
  pc : t.rip = base + if endpoint then 70 else 96
  stack : t.regs.rsp = s.regs.rsp
  pointers : Pointers s t
  live : t.ms = none

variable {g : Grants}

theorem entry_returned (s : Cpu) (base : Val) (pc : s.rip = base + 51) (live : s.ms = none)
    (event : kind s ≠ 4#64) (fall : canonical (base + 72) = true)
    (target : canonical (base - BitVec.ofNat 64 (distance .entry)) = true)
    {t : Cpu} {tr : List Event}
    (entry : Entry g (toEntry s))
    (run : Completed (toEntry s) t tr) :
    SetterReturn base false s t ∧ stateAddress (toEntry s) = t.regs.rbp := by
  obtain ⟨_,back,arg,_,_,_,_,sp,_,_⟩ := enter_entry s base pc live event fall target
  have hold := entry_keeps s base pc live event fall target
  obtain ⟨ip,alive,stack,regs⟩ := _root_.X86_64.discv5_entry_set.equal.abi g _ t tr entry run
  have ptr := hold.trans (t := (toEntry s)) (u := t) ⟨regs.2.1,regs.2.2.1,regs.2.2.2.2.2⟩
  refine ⟨⟨ip.trans back,?_,ptr,alive⟩,arg.trans ptr.root.symm⟩
  rw [stack,sp];bv_omega

theorem endpoint_returned (s : Cpu) (base : Val) (pc : s.rip = base + 51) (live : s.ms = none)
    (event : kind s = 4#64) (fall : canonical (base + 72) = true)
    (target : canonical (base - BitVec.ofNat 64 (distance .endpoint)) = true)
    {t : Cpu} {tr : List SetEndpoint.X86_64.Event}
    (entry : SetEndpoint.X86_64.Entry g (toEndpoint s))
    (run : SetEndpoint.X86_64.Completed g (toEndpoint s) t tr) :
    SetterReturn base true s t ∧ stateAddress (toEndpoint s) = t.regs.rbp := by
  obtain ⟨_,back,arg,_,sp,_,_⟩ := enter_endpoint s base pc live event fall target
  have hold := endpoint_keeps s base pc live event fall target
  obtain ⟨ip,alive,stack,regs⟩ := _root_.X86_64.discv5_set_endpoint.equal.abi g _ t tr entry run
  have ptr := hold.trans (t := (toEndpoint s)) (u := t) ⟨regs.1.2.1,regs.1.2.2.1,regs.1.2.2.2.2.2⟩
  refine ⟨⟨ip.trans back,?_,ptr,alive⟩,arg.trans ptr.root.symm⟩
  rw [stack,sp];bv_omega

end Discv5.RecordChange.X86_64
