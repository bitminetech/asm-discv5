import Proofs.Discv5ShellReceiveMacOSArm64RegistrationPost

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

variable {origin due : Nat}

def RegistrationRoute (c : Context) (t : State) : Registration origin due → Prop
  | .systemError err _ => t.pc = sitePC c.base 144 ∧ t.mem.read32 c.process.errnoAddress = err.toBitVec
  | .receiptError err _ => t.pc = sitePC c.base 147 ∧ t.readReg64 (.gpr 23) = err.toBitVec.zeroExtend 64
  | .queued .. | .active .. => t.pc = sitePC c.base 82 ∧ t.readReg64 (.gpr 23) = 0

theorem data_route (h : Active c s) (pc : s.pc = sitePC c.base 78)
    (read : s.mem.canRead (c.sp+128) 8 = true)
    (sign : (s.readReg .W32 .x0).getLsbD 31 = false)
    (value : Address) (data : s.mem.read64 (c.sp+128) = value) :
    ∃ trace t, trace.length ≤ 4 ∧ Segment c.base c.stop s trace t ∧ Active c t ∧ Frame s t ∧
      t.readReg64 (.gpr 22) = 0 ∧ t.pc = sitePC c.base (if value = 0 then 82 else 147) ∧
      t.readReg64 (.gpr 23) = value := by
  obtain ⟨front,v,n,test,a,f,site,clear⟩ := register_sign h pc
  rw [sign,if_neg (by decide : ¬false = true)] at site
  obtain ⟨tail,out,k,run,b,g,dest,count,val⟩ :=
    receipt_branch a site (by rw [f.memory]; exact read)
  rw [f.memory,data] at val dest
  refine ⟨_,out,?_,test.append run,b,f.trans g,count.trans clear,dest,val⟩
  simp [n,k]

theorem registration_route (h : Active c s) (pc : s.pc = sitePC c.base 78)
    (read : s.mem.canRead (c.sp+128) 8 = true) (r : Registration origin due)
    (checked : checkReceipt c s r) :
    ∃ trace t, trace.length ≤ 4 ∧ Segment c.base c.stop s trace t ∧ Active c t ∧
      Frame s t ∧ t.readReg64 (.gpr 22) = 0 ∧ RegistrationRoute c t r := by
  cases r with
  | systemError err valid =>
    obtain ⟨tr,v,n,test,a,f,site,clear⟩ := register_sign h pc
    rw [checked.1,if_pos rfl] at site
    refine ⟨tr,v,by omega,test,a,f,clear,site,?_⟩
    rw [f.memory]; exact checked.2
  | receiptError err valid =>
    obtain ⟨tr,t,n,test,a,f,count,site,val⟩ := data_route h pc read checked.1 _ checked.2
    have nonzero : err.toBitVec.zeroExtend 64 ≠ 0 := by
      intro eq
      have missing := congrArg BitVec.toNat eq
      simp [BitVec.toNat_setWidth] at missing
      have good := valid.1
      omega
    rw [if_neg nonzero] at site
    exact ⟨tr,t,n,test,a,f,count,site,val⟩
  | queued | active =>
    obtain ⟨tr,t,n,test,a,f,count,site,val⟩ := data_route h pc read checked.1 _ checked.2
    rw [if_pos rfl] at site
    exact ⟨tr,t,n,test,a,f,count,site,val⟩

def RegisterRun (c : Context) (s : State) (r : Registration origin due) (result : RegisterOutput r)
    (abi : ABICompletion) (trace : List Observation) (t : State) :=
  ∃ front stub tail u v,
    trace = front ++ [observe (invocationInstruction Service.installTimer.image) u] ++ stub ++ tail ∧
    Segment c.base c.stop s front u ∧ u.mem = timerRecord s.mem c.sp (s.readReg64 (.gpr 24)) ∧
    Invocation c Service.installTimer u (timerRequest c (s.mem.read32 (c.sp+208))) abi
      (registerReply c u r result) stub v ∧ Segment c.base c.stop v tail t

theorem registration (a : Area c) (x : WritePoint c s 60)
    (fd : s.mem.canRead (c.sp+208) 4 = true) (data : s.mem.canRead (c.sp+128) 8 = true)
    (r : Registration origin due) (result : RegisterOutput r) (abi : ABICompletion) :
    ∃ tr t, RegisterRun c s r result abi tr t ∧ tr.length ≤ 25 ∧
      Active c t ∧ SavedFrame s t ∧ Kept s t ∧ t.readReg64 (.gpr 22) = 0 ∧
      RegistrationRoute c t r ∧ t.mem.canWrite c.sp 272 = true ∧
      t.mem = registerMemory c (timerRecord s.mem c.sp (s.readReg64 (.gpr 24))) r := by
  obtain ⟨front,u,run,n,y,args,mem,saved,kept⟩ := prepare a x fd
  have access : u.mem.canRead (c.sp+128) 8 = true := by
    rw [mem]; exact (record_changes ..).readable _ _ data
  obtain ⟨stub,v,k,call,post⟩ := invoke Service.installTimer y.active y.pc _ args abi
    (registerReply c u r result)
  have mapped := register_access (s := u) a ⟨y.active.loans,y.write⟩ r
  have live := y.active.post post mapped.loans
  have writes : v.mem = registerMemory c u.mem r := post.memory
  obtain ⟨tail,t,m,path,active,frame,zero,dest⟩ :=
    registration_route live post.pc (by rw [writes]; exact register_read access r)
      r (check_receipt (s := u) r result post.value writes)
  have spills := register_saved a y.active live r writes
  refine ⟨_,t,⟨front,stub,tail,u,v,rfl,run,mem,call,path⟩,?_,active,
    saved_trans (saved_trans saved spills) frame.saved,(kept.trans post.args).trans frame.args,
    zero,dest,?_,?_⟩
  · simp only [List.length_append,List.length_singleton]; omega
  · rw [frame.memory,writes]; exact mapped.frame
  · rw [frame.memory,writes,mem]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
