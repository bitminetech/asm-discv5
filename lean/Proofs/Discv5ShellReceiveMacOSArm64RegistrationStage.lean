import Proofs.Discv5ShellReceiveMacOSArm64ReceiptRoute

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

def registerCheck (c : Context) (s : State) (r : Registration origin due)
    (result : RegisterOutput r) (abi : ABICompletion) : Contract :=
  expects (.common .armQueue) (timerRequest c (s.mem.read32 (c.sp+208))) c.sp
    (sitePC c.base 78) abi (fun dest reply => reply = registerReply c dest r result)

theorem registration_stage (a : Area c) (x : WritePoint c s 60)
    (fd : s.mem.canRead (c.sp+208) 4 = true) (data : s.mem.canRead (c.sp+128) 8 = true)
    (r : Registration origin due) (result : RegisterOutput r) (abi : ABICompletion)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ tr t, RegisterRun c s r result abi tr t ∧ tr.length ≤ 25 ∧
      Active c t ∧ SavedFrame s t ∧ Kept s t ∧ t.readReg64 (.gpr 22) = 0 ∧
      RegistrationRoute c t r ∧ t.mem.canWrite c.sp 272 = true ∧
      t.mem = registerMemory c (timerRecord s.mem c.sp (s.readReg64 (.gpr 24))) r ∧
      Stage watch c s t l (l.advance c Service.installTimer.image) 33 [registerCheck c s r result abi] := by
  obtain ⟨front,u,run,n,y,args,mem,saved,kept⟩ := prepare a x fd
  have access : u.mem.canRead (c.sp+128) 8 = true := by
    rw [mem]; exact (record_changes ..).readable _ _ data
  obtain ⟨stub,v,k,call,post⟩ := invoke Service.installTimer y.active y.pc _ args abi
    (registerReply c u r result)
  have mapped := register_access (s := u) a ⟨y.active.loans,y.write⟩ r
  have live := y.active.post post mapped.loans
  have writes : v.mem = registerMemory c u.mem r := post.memory
  have init := prepare_stage a x fd run n mem current area
  have fire := (call.registration_visit y.active init.loaded area).stage
  obtain ⟨tail,t,m,path,active,frame,zero,dest,branch⟩ :=
    registration_route_stage live post.pc (by rw [writes]; exact register_read access r)
      r (check_receipt (s := u) r result post.value writes) fire.loaded area
  have spills := register_saved a y.active live r writes
  refine ⟨_,t,⟨front,stub,tail,u,v,rfl,run,mem,call,path⟩,?_,active,
    saved_trans (saved_trans saved spills) frame.saved,(kept.trans post.args).trans frame.args,
    zero,dest,?_,?_,(init.append fire).append branch⟩
  · simp only [List.length_append,List.length_singleton]; omega
  · rw [frame.memory,writes]; exact mapped.frame
  · rw [frame.memory,writes,mem]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
