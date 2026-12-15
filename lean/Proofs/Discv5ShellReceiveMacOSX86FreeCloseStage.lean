import Proofs.Discv5ShellReceiveMacOSX86FreeStage
import Proofs.Discv5ShellReceiveMacOSX86FreeClose
import Proofs.Discv5ShellReceiveMacOSX86DirectStage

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


namespace Cleanup

open Timer
open Discv5.Bucket.X86_64 (writeN_outside)
open Discv5.ShellReceive.MacOSQueue (Queue)
variable {process : ProcessView} {q : Queue} {bitmap : Val} {l : Loader}

theorem free_close_stage (h : Point s.rip exports u 916) (a : Code s.rip (continuation s))
    (scratch : Scratch s.rip process u.regs.rsp) (ptr : u.mem.readSize .q (u.regs.rdi+48) = bitmap)
    (nonnull : bitmap ≠ 0) (fd : u.mem.readSize .d u.regs.rdi = q.fd.toBitVec)
    (free : FreeABI) (abi : NativeVolatile) (r : CloseResult)
    (input : ParcelReads watch s u) (pos : u.regs.rsp = sp s-8)
    (current : LoadedAt s u exports l) (load : LoadArea watch s process) (room : NestedArea s) :
    ∃ tr v, FreeClose s.rip (continuation s) exports process u bitmap q.fd.toUInt32 free abi r tr v ∧
      tr.length = 11 ∧ Back u v ∧ Changes process u.regs.rsp u.mem v.mem ∧
      Stage watch s exports u v l ((l.nested s exports freeImage).advance s exports closeImage) 21
        [freeCheck s process bitmap free,closeCheck s process q.fd.toUInt32 (continuation u) abi r] := by
  obtain ⟨pre,x,k,body,point,saved,stack,mem,value,arg,lead⟩ := dispatch_stage h a ptr fd input current load
  rw [if_neg nonnull] at point
  have area : Scratch s.rip process x.regs.rsp := by rw [stack];exact scratch
  obtain ⟨mid,y,run,n,site,keep,back,same,write,link,middle⟩ :=
    free_body_stage a point area value free (stack.trans pos) lead.loaded load room
  obtain ⟨tail,v,call,j,post,last⟩ := tail_close a site (same.trans arg) process abi r
  have final := close_tail_stage site a (back.trans (stack.trans pos)) call middle.loaded load
  have sameLink : continuation y = continuation u := by rw [continuation,continuation,link,mem,stack]
  rw [sameLink] at final
  refine ⟨_,v,⟨pre,mid,tail,x,y,rfl,body,run,call⟩,by simp [k,n,j],
    ⟨(saved.trans keep).trans post.toSaved,post.live,by rw [post.pc,link,mem,stack],
      by rw [post.stack,back,stack]⟩,?_,(lead.append middle).append final⟩
  have delta := free_delta s.rip process x free
  rw [← write,stack,mem] at delta
  rw [last]
  exact fun z sep => (writeN_outside y.mem process.errnoAddress z (r.errno.toBitVec.zeroExtend 64)
    4 sep.tls).trans (delta z sep)

end Cleanup

end Discv5.ShellReceive.MacOS.X86_64
