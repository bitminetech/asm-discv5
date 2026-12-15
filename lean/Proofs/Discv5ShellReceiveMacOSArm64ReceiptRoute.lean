import Proofs.Discv5ShellReceiveMacOSArm64ReceiptStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}

variable {origin due : Nat}

theorem data_route_stage (h : Active c s) (pc : s.pc = sitePC c.base 78)
    (read : s.mem.canRead (c.sp+128) 8 = true)
    (sign : (s.readReg .W32 .x0).getLsbD 31 = false)
    (value : Address) (data : s.mem.read64 (c.sp+128) = value)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ trace t, trace.length ≤ 4 ∧ Segment c.base c.stop s trace t ∧ Active c t ∧ Frame s t ∧
      t.readReg64 (.gpr 22) = 0 ∧ t.pc = sitePC c.base (if value = 0 then 82 else 147) ∧
      t.readReg64 (.gpr 23) = value ∧ Stage watch c s t l l 4 [] := by
  obtain ⟨front,v,n,test,a,f,site,clear⟩ := register_sign h pc
  rw [sign,if_neg (by decide : ¬false = true)] at site
  obtain ⟨tail,out,k,run,b,g,dest,count,val⟩ :=
    receipt_branch a site (by rw [f.memory]; exact read)
  rw [f.memory,data] at val dest
  have first := receipt_sign_stage h pc test n f.memory current area
  have second := receipt_read_stage a site (by rw [f.memory];exact read) run k g.memory first.loaded area
  refine ⟨_,out,?_,test.append run,b,f.trans g,count.trans clear,dest,val,first.append second⟩
  simp [n,k]

theorem registration_route_stage (h : Active c s) (pc : s.pc = sitePC c.base 78)
    (read : s.mem.canRead (c.sp+128) 8 = true) (r : Registration origin due)
    (checked : checkReceipt c s r) (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ trace t, trace.length ≤ 4 ∧ Segment c.base c.stop s trace t ∧ Active c t ∧
      Frame s t ∧ t.readReg64 (.gpr 22) = 0 ∧ RegistrationRoute c t r ∧ Stage watch c s t l l 4 [] := by
  cases r with
  | systemError err valid =>
    obtain ⟨tr,v,n,test,a,f,site,clear⟩ := register_sign h pc
    rw [checked.1,if_pos rfl] at site
    refine ⟨tr,v,by omega,test,a,f,clear,⟨site,?_⟩,
      (receipt_sign_stage h pc test n f.memory current area).widen (by decide)⟩
    rw [f.memory]; exact checked.2
  | receiptError err valid =>
    obtain ⟨tr,t,n,test,a,f,count,site,val,path⟩ :=
      data_route_stage h pc read checked.1 _ checked.2 current area
    have nonzero : err.toBitVec.zeroExtend 64 ≠ 0 := by
      intro eq
      have missing := congrArg BitVec.toNat eq
      simp [BitVec.toNat_setWidth] at missing
      have good := valid.1
      omega
    rw [if_neg nonzero] at site
    exact ⟨tr,t,n,test,a,f,count,⟨site,val⟩,path⟩
  | queued | active =>
    obtain ⟨tr,t,n,test,a,f,count,site,val,path⟩ :=
      data_route_stage h pc read checked.1 _ checked.2 current area
    rw [if_pos rfl] at site
    exact ⟨tr,t,n,test,a,f,count,⟨site,val⟩,path⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
