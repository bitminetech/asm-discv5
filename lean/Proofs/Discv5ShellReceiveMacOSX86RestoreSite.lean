import Proofs.Discv5ShellReceiveMacOSX86EnablePending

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

variable {tr : List Access} {abi : ReleaseABI} {get : NativeVolatile} {free : Cleanup.FreeABI}
    {owners : Val → Option Nat}

/-- The prefix through this call ends at the import. The native runtime may cancel
the thread there in place of returning to the ordinary suffix. -/
def RestoreSite (s : Cpu) (exports : String → Val) (old : CancelState) (tr : List Access) :=
  ∃ front call tail u v, tr = front ++ call ++ tail ∧
    Call s exports afterRelease.site u (.cancelState (cancelWord old) 0) call v

theorem RestoreSite.prepend (site : RestoreSite s exports old tr) (pre : List Access) :
    RestoreSite s exports old (pre ++ tr) := by
  obtain ⟨a,b,c,x,y,rfl,h⟩ := site
  exact ⟨pre ++ a,b,c,x,y,by simp [List.append_assoc],h⟩

theorem RestoreSite.append (site : RestoreSite s exports old tr) (post : List Access) :
    RestoreSite s exports old (tr ++ post) := by
  obtain ⟨a,b,c,x,y,rfl,h⟩ := site
  exact ⟨a,b,c ++ post,x,y,by simp [List.append_assoc],h⟩

theorem RestoreRun.site {choice : NativeVolatile}
    (run : RestoreRun s u exports process afterRelease old choice tr v) :
    RestoreSite s exports old tr := by
  obtain ⟨front,w,tail,rfl,_,invoke⟩ := run
  exact ⟨front,tail,[],w,_,by rw [List.append_nil],invoke.call⟩

theorem ReleaseIdle.site (run : ReleaseIdle s u exports process old q abi tr v) :
    RestoreSite s exports old tr := by
  obtain ⟨front,tail,w,rfl,⟨pre,call,y,rfl,_,restore⟩,_,_⟩ := run
  exact (restore.site.prepend pre).append tail

theorem HeapIdle.site (run : HeapIdle s u exports process old q p free abi tr v) :
    RestoreSite s exports old tr := by
  obtain ⟨front,tail,w,rfl,⟨pre,call,y,rfl,_,restore⟩,_,_⟩ := run
  exact (restore.site.prepend pre).append tail

theorem IdleExit.site (run : IdleExit s u exports process old q get abi tr v) :
    RestoreSite s exports old tr := by
  cases run with
  | direct last => exact last.site
  | syscall _ last => exact last.site.prepend _

theorem SelectIdle.site {a : Allocation s process q owners}
    (run : SelectIdle s u exports process old q a get abi tr v) :
    RestoreSite s exports old tr := by
  cases run with
  | direct last => exact last.site
  | syscall _ last => exact last.site.prepend _

theorem FailedQueue.site {failure : FailureABI}
    (run : FailedQueue s u exports process old failure tr v) :
    RestoreSite s exports old tr := by
  obtain ⟨a,b,d,e,f,x,y,z,w,rfl,_,_,_,restore,_⟩ := run
  exact (restore.site.prepend (a ++ b ++ d)).append f

theorem NoSet.site {x : Val} {err : UInt32} {choice : SetABI}
    (run : NoSet s u exports process old q x err choice get abi tr v) :
    RestoreSite s exports old tr := by
  obtain ⟨front,tail,w,rfl,_,rest⟩ := run
  obtain ⟨a,b,mid,d,x,y,z,rfl,_,_,body,_,_⟩ := rest
  obtain ⟨pre,call,last,_,_,rfl,_,_,restore⟩ := body
  exact (((restore.site.prepend (pre ++ call)).prepend (a ++ b)).append d).prepend front

end Timer

end Discv5.ShellReceive.MacOS.X86_64
