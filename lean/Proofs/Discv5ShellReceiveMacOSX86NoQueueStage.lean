import Proofs.Discv5ShellReceiveMacOSX86IdleResultStage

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


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive (ReceiveRequest Event)
variable {old : CancelState} {q : Queue} {process : ProcessView} {rights : Clock.Rights}
    {req : ReceiveRequest} {origin due : Nat} {poll : PairPollResult due origin} {event : Event}


variable {r : QueueOutput}

def Loader.failedOpen (l : Loader) (s : Cpu) (exports : String → Val) :=
  (l.advance s exports Site.openErrno.image).advance s exports afterRelease.site.image

def failedOpenChecks (s : Cpu) (p : ProcessView) (old : CancelState) (abi : FailureABI) :=
  [lookupCheck s p 667 abi.lookup,restoreCheck s p 640 old abi.restore]

theorem failed_queue_stage (a : Layout s process) (space : ReceiveSpace s process)
    (h : At s exports u 664) (saved : SavedMode s old u.mem)
    (read : u.mem.readSize .d process.errnoAddress = r.errno.toBitVec.zeroExtend 64)
    (back : canonical (s.rip+640) = true) (socket : canonical (s.rip+741) = true)
    (abi : FailureABI) (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (output : IdleArea watch s) :
    ∃ tr t, FailedQueue s u exports process old abi tr t ∧ tr.length = 24 ∧ Restored s t ∧
      EventImage s t (nativeIdle r.errno) ∧
      Stage watch s exports u t l (l.failedOpen s exports) 34 (failedOpenChecks s process old abi) := by
  have clear := h.retire a.outside 129 (by decide +kernel)
    ⟨.bin .xor .d (.reg .r14) (.reg .r14),3⟩ (by decide +kernel)
  let x := clearReg u .r14 3
  have f := clear_reg h.live .r14 3
  have p : At s exports x 667 := f.advance h rfl rfl rfl
  have first := Stage.silent clear current area f.mem (n := 1) rfl (by
    intro o m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,rfl⟩)
  obtain ⟨b,y,run,j,next,writes,code,ready,second⟩ :=
    lookup_stage p a space Site.openErrno 131 (by decide +kernel) (by decide +kernel) r.errno
      (by rw [show x.mem = _ from f.mem]; exact read) abi.lookup first.loaded area
  obtain ⟨d,k,branch,point⟩ := next.branch a.outside 132 (by decide +kernel) (-37) 2 640
    (by decide +kernel) (by decide) back
  let z := y.setRip (s.rip+640)
  have mode : SavedMode s old z.mem := by
    have mem : z.mem = pushed s 667 u.mem := by
      rw [show z.mem = y.mem by rfl,writes,show x.mem = _ from f.mem]
    rw [mem]; exact saved.keep ((Field.refl s 168 4 u.mem).push 667 (by decide))
  have jump := Stage.silent branch second.loaded area rfl k (by
    obtain ⟨rest,rfl,empty,_⟩ := branch.uncons 132 next.site (n := 0) k
    rw [List.eq_nil_of_length_eq_zero empty]
    intro o m
    obtain rfl := List.mem_singleton.mp m
    rw [show instruction 132 = ⟨.jmp (.rel (-37)),2⟩ by decide +kernel]
    exact ⟨rfl,rfl⟩)
  obtain ⟨e,w,body,l,active,_,err,flags,_,restorePath⟩ :=
    restore_stage point a afterRelease mode abi.restore jump.loaded area
  have empty : w.regs.r14 = 0 := by
    rw [flags,show (y.setRip (s.rip + BitVec.ofNat 64 640)).regs.r14 = y.regs.r14 by rfl,ready,show x.regs = _ from f.result];rfl
  have mapped : w.regs.r13 = (UInt64.ofNat r.errno.toNat).toBitVec := by
    rw [err,show (y.setRip (s.rip + BitVec.ofNat 64 640)).regs.r13 = y.regs.r13 by rfl,code]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  obtain ⟨tail,t,m,last,restored,image,exit⟩ := finish_idle_stage active space socket
    (by rw [pairSocketReady,empty];rfl) _ mapped restorePath.loaded area output
  refine ⟨_,t,⟨_,b,d,e,tail,x,y,z,w,rfl,clear,run,branch,body,last⟩,?_,restored,image,
    first.append (second.append (jump.append (restorePath.append exit)))⟩
  simp [j,k,l,m]

end Timer

end Discv5.ShellReceive.MacOS.X86_64
