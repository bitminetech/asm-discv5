import Proofs.Discv5ShellReceiveMacOSX86FreeCall

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Cleanup

open Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {base stop : Val}


open Discv5.Bucket.X86_64 (push_effect pop_effect read_write_word)
variable {stack : Val} {fd : UInt32}


def popped (w : Cpu) :=
  {w with rip := w.rip+1,regs := {w.regs with rsp := w.regs.rsp+8,rdi := w.mem.readSize .q w.regs.rsp}}

theorem pop_fd (w : Cpu) (live : w.ms = none) :
    step ⟨.pop .q (.reg .rdi),1⟩ w = popped w := by
  rw [pop_effect _ _ _ live]
  simp [popped,Cpu.setReg,Cpu.setRip,Regs.set,Value.writeView]

def FreeBody (base stop : Val) (exports : String → Val) (p : ProcessView) (u : Cpu)
    (ptr : Val) (abi : FreeABI) (tr : List Access) (v : Cpu) :=
  ∃ front call tail w, tr = front ++ call ++ tail ∧
    Segment base stop u front (freeArgs u) ∧ FreeRun base stop exports p (freeArgs u) ptr abi call w ∧
    Segment base stop w tail v

theorem free_body (a : Code base stop) (h : Point base exports u 927)
    (scratch : Scratch base process u.regs.rsp) (ptr : u.regs.rax = bitmap) (abi : FreeABI) :
    ∃ tr v, FreeBody base stop exports process u bitmap abi tr v ∧ tr.length = 5 ∧
      Point base exports v 937 ∧ Saved u v ∧ v.regs.rsp = u.regs.rsp ∧
      descriptor v = descriptor u ∧ v.mem = afterFree base process u abi ∧
      v.mem.readSize .q v.regs.rsp = u.mem.readSize .q u.regs.rsp := by
  obtain ⟨front,n,run,point⟩ := free_args a h scratch
  obtain ⟨call,w,body,k,save,live,dest,stack,write⟩ := free_call a point scratch.disjoint process abi
  have mem : w.mem = afterFree base process u abi := write
  have changed : Changes process u.regs.rsp u.mem w.mem := by rw [mem];exact free_delta _ _ _ _
  have post : Point base exports w 936 := h.after scratch changed live dest
  have pop := post.retire a 195 (by decide +kernel) ⟨.pop .q (.reg .rdi),1⟩ (by decide +kernel)
  rw [pop_fd w live] at pop
  obtain ⟨word,link⟩ := recover scratch abi
  have sptr : w.regs.rsp = u.regs.rsp-8 := stack
  have back : (popped w).regs.rsp = u.regs.rsp := by
    change w.regs.rsp+8 = _
    rw [sptr,BitVec.sub_add_cancel]
  have arg : (popped w).regs.rdi = u.regs.rdi := by
    change w.mem.readSize .q w.regs.rsp = _
    rw [mem,sptr,word]
  have endAt : (popped w).rip = base+937 := by
    change w.rip+1 = _
    rw [dest,BitVec.add_assoc];rfl
  rw [show (freeArgs u).regs.rdi = bitmap from ptr] at body
  refine ⟨_,popped w,⟨front,call,_,w,rfl,run,body,pop⟩,by simp [n,k],
    ⟨live,post.image,post.imports,endAt⟩,?_,back,by rw [descriptor,arg];rfl,mem,?_⟩
  · exact ⟨save.bx,save.bp,save.event,save.error,save.ready,save.tick,save.df⟩
  · rw [back,show (popped w).mem = _ from mem,link]

def FreeClose (base stop : Val) (exports : String → Val) (p : ProcessView) (u : Cpu)
    (ptr : Val) (fd : UInt32) (free : FreeABI) (abi : NativeVolatile) (r : CloseResult)
    (tr : List Access) (v : Cpu) :=
  ∃ front mid tail x y, tr = front ++ mid ++ tail ∧ Segment base stop u front x ∧
    FreeBody base stop exports p x ptr free mid y ∧ CloseRun base stop exports p y fd abi r tail v

theorem free_close (h : Point base exports u 916) (a : Code base stop)
    (scratch : Scratch base process u.regs.rsp) (ptr : u.mem.readSize .q (u.regs.rdi+48) = bitmap)
    (nonnull : bitmap ≠ 0) (fd : u.mem.readSize .d u.regs.rdi = q.fd.toBitVec)
    (free : FreeABI) (abi : NativeVolatile) (r : CloseResult) :
    ∃ tr v, FreeClose base stop exports process u bitmap q.fd.toUInt32 free abi r tr v ∧
      tr.length = 11 ∧ Back u v ∧ Changes process u.regs.rsp u.mem v.mem := by
  obtain ⟨pre,x,k,body,point,saved,stack,mem,value,arg⟩ := dispatch h a ptr fd
  rw [if_neg nonnull] at point
  have area : Scratch base process x.regs.rsp := by rw [stack];exact scratch
  obtain ⟨mid,y,run,n,site,keep,back,same,write,link⟩ := free_body a point area value free
  obtain ⟨tail,v,call,j,post,last⟩ := tail_close a site (same.trans arg) process abi r
  refine ⟨_,v,⟨pre,mid,tail,x,y,rfl,body,run,call⟩,by simp [k,n,j],
    ⟨(saved.trans keep).trans post.toSaved,post.live,by rw [post.pc,link,mem,stack],
      by rw [post.stack,back,stack]⟩,?_⟩
  have delta := free_delta base process x free
  rw [← write,stack,mem] at delta
  rw [last]
  exact fun z sep => (writeN_outside y.mem process.errnoAddress z (r.errno.toBitVec.zeroExtend 64)
    4 sep.tls).trans (delta z sep)

end Cleanup

end Discv5.ShellReceive.MacOS.X86_64
