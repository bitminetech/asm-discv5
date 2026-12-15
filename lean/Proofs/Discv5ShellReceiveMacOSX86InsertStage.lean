import Proofs.Discv5ShellReceiveMacOSX86BitmapStoreStage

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


variable {process : ProcessView} {p x y : Val} {old : CancelState} {q : Queue} {size : Nat}

theorem mark_both_stage (a : Layout s process) (h : At s exports u 486)
    (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (space : SetSpace s process p x q.fd.toBitVec)
    (ptr : u.regs.rax = p) (zero : ContainsBytes p x q.fd.toBitVec u.mem (fun _ => 0))
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (heap : BitmapArea watch s process p x q.fd.toBitVec) :
    ∃ tr v, tr.length = 5 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 514 ∧
      ReadySet s process old q p x v.mem ∧ v.regs.r13 = u.regs.r13 ∧
      v.regs.r14 = u.regs.r14 ∧ v.regs.r15 = u.regs.r15 ∧ Stage watch s exports u v l l 5 [] := by
  obtain ⟨pre,w,k,run,point,store,regs,lead⟩ := save_pointer_stage a h ptr current area
  have data : ContainsBytes p x q.fd.toBitVec w.mem (fun _ => 0) := by
    rw [store];exact save_bytes space zero
  have first : w.mem.readSize .d (sp s + BitVec.ofNat 64 152) = x := by
    rw [store]
    exact ((Field.refl s 152 4 u.mem).store 208 .q p (by decide) (by decide) (by decide)).dword.trans fd
  have keep : Held s process old q p w.mem := by rw [store];exact saved_pointer a held p
  obtain ⟨lo,hi⟩ := bound_bytes b
  obtain ⟨mid,z,j,body,site,d,pos,e,f,g,marked,middle⟩ :=
    mark_bit_stage a space point markSocket (by rw [regs,ptr]) first (Nat.lt_trans b.socket b.limit) lo data
      lead.loaded area heap (by decide)
  have second := keep.keep (space.queue d)
  obtain ⟨tail,v,n,last,post,delta,_,err,ready,tick,both,lastStage⟩ :=
    mark_bit_stage a space site markQueue pos second.fd (Nat.lt_trans b.queue b.limit) hi marked
      middle.loaded area heap (by decide)
  have word := (space.field delta 152 4 (by decide)).dword.trans
    ((space.field d 152 4 (by decide)).dword.trans first)
  refine ⟨_,v,by simp [k,j,n],(run.append body).append last,post,
    ⟨second.keep (space.queue delta),word,?_⟩,by rw [err,e,regs],by rw [ready,f,regs],by rw [tick,g,regs],
    (lead.append middle).append lastStage⟩
  intro i inside
  rw [both i inside,selectByte]
  simp only [if_true,show (0 : BitVec 8) = 0#8 by rfl,BitVec.zero_or]
  rfl

end Timer

end Discv5.ShellReceive.MacOS.X86_64
