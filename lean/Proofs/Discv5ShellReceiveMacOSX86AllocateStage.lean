import Proofs.Discv5ShellReceiveMacOSX86AreaVisit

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


variable {process : ProcessView} {q : Queue} {old : CancelState} {x : Val} {size : Nat}

def Loader.allocating (l : Loader) (s : Cpu) (exports : String → Val) :=
  (l.advance s exports Site.disableAllocate.image).advance s exports Site.allocate.image

def allocationChecks (s : Cpu) (p : ProcessView) (old : CancelState) (abi : SetABI) (x y : Val)
    (effect : Cpu → Return → Prop) :=
  [allocateMaskCheck s p old abi.guard,expects .allocateSet
    (allocRequest x y) (sp s-8) (s.rip+481) abi.allocate effect]

theorem alloc_silent (h : At s exports u 481) (run : Segment s.rip (continuation s) u xs v)
    (len : xs.length = 2) : Silent xs := by
  have test : instruction 87 = ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ := by decide +kernel
  have jump : instruction 88 = ⟨.jcc .e 94,2⟩ := by decide +kernel
  have next : (step (instruction 87) u).rip = pcAt s.rip 88 := by
    rw [test,test_retired _ _ _ _ h.live]
    change u.rip + 3 = s.rip + 484
    rw [h.site,BitVec.add_assoc];rfl
  rw [run.two 87 88 h.site next len,test,jump]
  intro o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem allocate_stage (a : Layout s process) (h : At s exports u 429)
    (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (bad : canonical (s.rip+580) = true)
    (abi : SetABI) (reply : Return) (delta : Protect s exports (allocMem s u.mem) reply.memory)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    {outside : Val → Prop}
    (keep : ∀ j ∈ intelImages, ∀ pending, (pending = true → j.eager = false) →
      Binding.Footprint s.rip j pending outside)
    (native : ∀ a, outside a → reply.memory.read a = (pushed s 433 u.mem).read a)
    (effect : Cpu → Return → Prop)
    (output : ∀ writes, Binding.Supported s.rip (sp s-8) writes →
      ∀ w : Cpu, Binding.SameBytes (Binding.overlay writes (allocMem s u.mem)) w.mem →
        effect w (Binding.replyWith writes reply)) :
    ∃ tr v, AllocateRun s u exports process old x q.fd.toBitVec abi reply tr v ∧ tr.length = 15 ∧
      At s exports v (if reply.value = 0 then 580 else 486) ∧ v.mem = reply.memory ∧
      v.regs.rax = reply.value ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      v.regs.r15 = high x q.fd.toBitVec ∧
      Stage watch s exports u v l (l.allocating s exports) 25
        (allocationChecks s process old abi x q.fd.toBitVec effect) := by
  obtain ⟨front,w,run,n,point,_,mem,e,f,tick,args,lead⟩ :=
    select_enter_stage a h held fd b abi.guard current area
  have safe : Protect s exports w.mem reply.memory := by
    rw [mem]
    exact (Protect.frame a (pushed_frame s 476 _ process)).trans delta
  obtain ⟨call,z,body,k,post⟩ := protected_call point a Site.allocate _ args abi.allocate reply safe
  obtain ⟨tail,v,j,branch,site,same,regs⟩ := alloc_test a post.active bad
  rw [post.value] at site
  have next := body.area_visit point a lead.loaded area keep (by rw [mem];exact native)
    (effect := effect) (by rw [mem];exact output)
  have last := Stage.silent branch next.stage.loaded area same j (alloc_silent post.active branch j)
  exact ⟨_,v,⟨front,call,tail,w,z,rfl,run,body,branch⟩,by simp [n,k,j],site,
    same.trans post.memory,by rw [regs,post.value],by rw [regs,post.error,e],
    by rw [regs,post.ready,f],by rw [regs,post.tick,tick],(lead.append next.stage).append last⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
