import Proofs.Discv5ShellReceiveMacOSX86TimerExit

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}


structure FailureABI where
  acquire : AcquireABI
  lookup : NativeVolatile
  restore : NativeVolatile

def FailedQueue (s u : Cpu) (exports : String → Val) (p : ProcessView)
    (old : CancelState) (abi : FailureABI) (tr : List Access) (t : Cpu) :=
  ∃ a b d e f x y z w, tr = a ++ b ++ d ++ e ++ f ∧
    Segment s.rip (continuation s) u a x ∧
    LookupRun s x exports p Site.openErrno abi.lookup b y ∧
    Segment s.rip (continuation s) y d z ∧
    RestoreRun s z exports p afterRelease old abi.restore e w ∧
    Segment s.rip (continuation s) w f t

theorem failed_queue (a : Layout s process) (space : ReceiveSpace s process)
    (h : At s exports u 664) (saved : SavedMode s old u.mem)
    (read : u.mem.readSize .d process.errnoAddress = r.errno.toBitVec.zeroExtend 64)
    (back : canonical (s.rip+640) = true) (socket : canonical (s.rip+741) = true)
    (abi : FailureABI) :
    ∃ tr t, FailedQueue s u exports process old abi tr t ∧ tr.length = 24 ∧ Restored s t ∧
      EventImage s t (nativeIdle r.errno) := by
  have clear := h.retire a.outside 129 (by decide +kernel)
    ⟨.bin .xor .d (.reg .r14) (.reg .r14),3⟩ (by decide +kernel)
  let x := clearReg u .r14 3
  have f := clear_reg h.live .r14 3
  have p : At s exports x 667 := f.advance h rfl rfl rfl
  obtain ⟨b,y,run,j,next,writes,code,ready⟩ :=
    lookup p a space Site.openErrno 131 (by decide +kernel) (by decide +kernel) r.errno
      (by rw [show x.mem = _ from f.mem]; exact read) abi.lookup
  obtain ⟨d,k,branch,point⟩ := next.branch a.outside 132 (by decide +kernel) (-37) 2 640
    (by decide +kernel) (by decide) back
  let z := y.setRip (s.rip+640)
  have mode : SavedMode s old z.mem := by
    have mem : z.mem = pushed s 667 u.mem := by
      rw [show z.mem = y.mem by rfl,writes,show x.mem = _ from f.mem]
    rw [mem]; exact saved.keep ((Field.refl s 168 4 u.mem).push 667 (by decide))
  obtain ⟨e,w,body,l,active,_,err,flags,_⟩ := restore point a afterRelease mode abi.restore
  have empty : w.regs.r14 = 0 := by
    rw [flags,show (y.setRip (s.rip + BitVec.ofNat 64 640)).regs.r14 = y.regs.r14 by rfl,ready,show x.regs = _ from f.result];rfl
  have mapped : w.regs.r13 = (UInt64.ofNat r.errno.toNat).toBitVec := by
    rw [err,show (y.setRip (s.rip + BitVec.ofNat 64 640)).regs.r13 = y.regs.r13 by rfl,code]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  obtain ⟨tail,t,m,last,restored,image⟩ := finish_idle active space socket
    (by rw [pairSocketReady,empty];rfl) _ mapped
  refine ⟨_,t,⟨_,b,d,e,tail,x,y,z,w,rfl,clear,run,branch,body,last⟩,?_,restored,image⟩
  simp [j,k,l,m]

end Timer

end Discv5.ShellReceive.MacOS.X86_64
