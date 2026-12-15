import Proofs.Discv5ShellReceiveMacOSX86WalkSelect

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000


variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
  {base stop : Val} {tr : List Access}

variable {api : Val} {c : ClockReply} {old : CancelState} {q : Queue}
    {pc : Nat} {op : Service} {req : ReceiveRequest}

variable {lookup receive : NativeVolatile} {reply : NativeReceive req}

private theorem errno_member : errnoImport ∈ intelImages :=
  List.getElem_mem (by decide : 17 < intelImages.length)

private theorem receive_member : receiveImport ∈ intelImages :=
  List.getElem_mem (by decide : 16 < intelImages.length)

theorem ReceiveTail.walk (h : ReceiveTail s exports process lookup u tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  cases h with
  | lookupError front stub symbol tail =>
    exact (((Walk.body front).append (.stub errno_member stub)).finish
      .errnoPointer symbol lookup ⟨process.errnoAddress,_⟩).append tail.walk
  | endpoint front entry target link access body tail =>
    exact ((Walk.body front).append (.endpoint entry target link access body)).append tail.walk

theorem DatagramReplay.walk (h : DatagramReplay s u exports process receive lookup reply tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,first,stub,symbol,_,last,eq⟩ := h
  rw [eq]
  exact (((Walk.body first).append (.stub receive_member stub)).finish .receive symbol receive
    (receiveReturn process _ reply)).append last.walk

theorem ReceivePrefix.walk (h : ReceivePrefix s u exports req tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,front,stub,_,_,eq⟩ := h
  rw [eq]
  exact .append (.body front) (.stub receive_member stub)

theorem PollTail.walk (h : PollTail s u exports process receive lookup reply tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  cases h with
  | idle body => exact .body body
  | datagram run => exact run.walk
  | error enter body =>
    exact ((enter.walk errno_member).finish .errnoPointer enter.2.2 lookup
      ⟨process.errnoAddress,(atErrno exports u).mem⟩).append body.walk

theorem PollPrefix.walk {mode : MacOSWait.WaitPlan} (h : PollPrefix s u v exports mode tr) :
    Walk s.rip (continuation s) exports u tr (pollAt exports v) := by
  obtain ⟨_,setup,entry,eq⟩ := h
  rw [eq,List.append_assoc]
  exact setup.walk.append (entry.call.walk poll_member)

theorem SingleRun.journey {choices : PollReplies} {poll : SocketPoll (waitPlan s c)} {t : PollTrace}
    (h : SingleRun s api exports process c choices reply poll t v) :
    Timer.Journey s exports api c (Timer.Exchange.compact t) v := by
  obtain ⟨x,y,w,returned,front,now,dispatch,setup,_,_,a,b,branch,last,eq,_⟩ := h
  refine ⟨x,y,front,now,dispatch,?_⟩
  change Walk _ _ _ y (t.setup ++ t.finish) _
  rw [eq]
  have symbol : (pollAt exports w).rip = exports Service.poll.symbol := by
    obtain ⟨_,_,entry,_⟩ := setup
    exact entry.poll
  exact (setup.walk.finish .poll symbol choices.poll returned).append (branch.walk.append last.walk)

end Discv5.ShellReceive.MacOS.X86_64
