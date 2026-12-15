import Proofs.Discv5ShellReceiveMacOSX86Cancellation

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

open Discv5.Bucket.X86_64 (read_write_word)
variable {q : Queue} {old : CancelState} {p : Val}

def CallbackRun (s : Cpu) (exports : String → Val) (process : ProcessView) (u : Cpu)
    (q : Queue) (p : Val) (free : Cleanup.FreeABI) (abi : ReleaseABI) (tr : List Access) (v : Cpu) :=
  u.regs.rdi = sp s+160 ∧ u.mem.readSize .d u.regs.rdi = q.fd.toBitVec ∧
    if p = 0 then Cleanup.DirectRun s.rip (continuation s) exports process u q.fd.toUInt32
        abi.close abi.result tr v ∧ tr.length = 6
    else Cleanup.FreeClose s.rip (continuation s) exports process u p q.fd.toUInt32
        free abi.close abi.result tr v ∧ tr.length = 11

def CleanupReady (s : Cpu) (exports : String → Val) (process : ProcessView) (m : Mem)
    (old : CancelState) (q : Queue) (p : Val) :=
  Held s process old q p m ∧
    ∀ u, Dispatch s exports process m u → ∀ free abi,
      ∃ tr v, CallbackRun s exports process u q p free abi tr v ∧ tr.length ≤ 11 ∧
        CallbackExit s process u v q

theorem Held.ready (h : Held s process old q p m) (a : Layout s process)
    (t : CleanupTargets s) (loc : Location s process q) :
    CleanupReady s exports process m old q p := by
  refine ⟨h,?_⟩
  intro u d free abi
  obtain ⟨point,arg,ptr,fd⟩ := d.enter h loc
  have code : Cleanup.Code s.rip (continuation s) := ⟨a.outside,t.close,a.target⟩
  by_cases empty : p = 0
  · obtain ⟨tr,v,run,n,back,mem⟩ :=
      Cleanup.direct point code (ptr.trans empty) fd process abi.close abi.result
    refine ⟨tr,v,⟨arg,fd,by rw [if_pos empty]; exact ⟨run,n⟩⟩,by omega,d.finish h back ?_⟩
    rw [mem]
    exact fun z outside =>
      writeN_outside u.mem _ z (abi.result.errno.toBitVec.zeroExtend 64) 4 outside.tls
  · obtain ⟨tr,v,run,n,back,writes⟩ :=
      Cleanup.free_close point code d.scratch ptr empty fd free abi.close abi.result
    exact ⟨tr,v,⟨arg,fd,by rw [if_neg empty]; exact ⟨run,n⟩⟩,by omega,d.finish h back writes⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
