import Proofs.Discv5ShellReceiveMacOSX86ReceiptStage

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

variable {origin due : Nat} {process : ProcessView} {reg : Registration origin due}

theorem data_route_stage (h : At s exports u 309) (a : Layout s process) (t : Targets s)
    (sign : errorBit u = false) (value : Val) (data : u.mem.readSize .q (sp s+80) = value)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, tr.length = 6 ∧ Segment s.rip (continuation s) u tr v ∧ v.mem = u.mem ∧ v.regs.r14 = 0 ∧
      At s exports v (if value = 0 then 334 else 598) ∧ v.regs.r13 = value ∧ Stage watch s exports u v l l 6 [] := by
  obtain ⟨front,w,k,run,point,mem,zero⟩ := sign_branch h a t.lookup
  rw [sign] at point
  obtain ⟨tail,v,n,body,post,keep,ready,code⟩ := receipt_branch point a t.release
  rw [mem,data] at post code
  have first := receipt_sign_stage h run k mem current area
  have second := receipt_read_stage point body n keep first.loaded area
  exact ⟨_,v,by simp [k,n],run.append body,keep.trans mem,ready.trans zero,post,code,first.append second⟩

theorem registration_route_stage (h : At s exports u 309) (a : Layout s process)
    (t : Targets s) (f : checkReceipt s process u reg)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process) :
    ∃ tr v, tr.length ≤ 6 ∧ Segment s.rip (continuation s) u tr v ∧ v.mem = u.mem ∧
      v.regs.r14 = 0 ∧ RegistrationRoute s exports process v reg ∧ Stage watch s exports u v l l 6 [] := by
  cases reg with
  | systemError err valid =>
    obtain ⟨sign,read⟩ := f
    obtain ⟨front,w,k,run,point,mem,zero⟩ := sign_branch h a t.lookup
    rw [sign] at point
    exact ⟨_,w,by omega,run,mem,zero,⟨point,by rw [mem];exact read⟩,
      (receipt_sign_stage h run k mem current area).widen (by decide)⟩
  | receiptError err valid =>
    obtain ⟨sign,data⟩ := f
    obtain ⟨tr,v,k,run,mem,zero,point,code,path⟩ := data_route_stage h a t sign _ data current area
    have nz : err.toBitVec.zeroExtend 64 ≠ 0 := by
      intro eq
      have n := congrArg BitVec.toNat eq
      change (err.toBitVec.zeroExtend 64).toNat = 0 at n
      simp only [BitVec.zeroExtend,BitVec.toNat_setWidth] at n
      have pos : 0 < err.toBitVec.toNat := valid.1
      omega
    rw [if_neg nz] at point
    exact ⟨tr,v,by omega,run,mem,zero,⟨point,code⟩,path⟩
  | queued | active =>
    obtain ⟨sign,data⟩ := f
    obtain ⟨tr,v,k,run,mem,zero,point,code,path⟩ := data_route_stage h a t sign _ data current area
    rw [if_pos rfl] at point
    exact ⟨tr,v,by omega,run,mem,zero,⟨point,code⟩,path⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
