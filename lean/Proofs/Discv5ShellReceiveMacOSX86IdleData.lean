import Proofs.Discv5ShellReceiveMacOSX86ReleaseStage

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


open Discv5.Bucket.X86_64 (spillAddress)
open Discv5.ShellReceive.X86_64.Linux (popState popInstruction)

structure IdleArea (watch : Val → Prop) (s : Cpu) : Prop where
  keep : ∀ j ∈ intelImages, ∀ pending, (pending = true → j.eager = false) →
    Binding.Footprint s.rip j pending (HeaderApart s.regs.rdx)
  output : ∀ a, (Binding.LoaderByte s.rip (sp s-8) a ∨ watch a) → HeaderApart s.regs.rdx a
  spills : ∀ a, (Binding.LoaderByte s.rip (sp s-8) a ∨ watch a) →
    ∀ i ≤ 6, WordApart (spillAddress s i) a

theorem pop_data {a : Val} (frame : ∀ i ≤ 6, WordApart (spillAddress s i) a)
    (start : u.rip = pcAt s.rip 181) (stack : u.regs.rsp = spillAddress s 6) (live : u.ms = none)
    (n : Nat) (len : n ≤ 6) (o : Access) (m : o ∈ popAccess u n) : DataApart a o := by
  induction n with
  | zero => simp [popAccess] at m
  | succ n ih =>
    rw [popAccess] at m
    rcases List.mem_append.mp m with left|right
    · exact ih (by omega) left
    obtain rfl := List.mem_singleton.mp right
    apply DataApart.load
    rw [(pop_properties s u start stack live n (by omega)).2.2.1]
    exact frame _ (by omega)

theorem return_data {a : Val} (frame : ∀ i ≤ 6, WordApart (spillAddress s i) a)
    (pc : u.rip = pcAt s.rip 179) (stack : u.regs.rsp = s.regs.rsp-264)
    (live : u.ms = none) (o : Access) (m : o ∈ epilogueAccess u) : DataApart a o := by
  obtain ⟨_,_,_,start,pos,_,active,_⟩ := epilogue_setup s u pc stack live
  rcases List.mem_append.mp m with front|tail
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at front
    rcases front with rfl|rfl <;> exact DataApart.quiet
  rcases List.mem_append.mp tail with pops|last
  · exact pop_data frame start pos active 6 (by decide) _ pops
  obtain rfl := List.mem_singleton.mp last
  rw [show instruction 187 = ⟨.ret,1⟩ from return_site]
  apply DataApart.load
  rw [(pop_properties s _ start pos active 6 (by decide)).2.2.1]
  exact frame _ (by decide)

theorem idle_data {a : Val} (output : HeaderApart u.regs.r12 a) (live : u.ms = none)
    (o : Access) (m : o ∈ idleAccess u) : DataApart a o := by
  obtain ⟨x,y⟩ := idle_prefix u live
  simp only [idleAccess,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;>
    simp [x,y,idleSize,idleKind,idleError,observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
  · exact DataApart.store output.size
  · exact DataApart.store output.kind
  · exact DataApart.store output.error

theorem LoadedAt.idle {code : Val} (h : LoadedAt s u exports l) (a : IdleArea watch s)
    (mem : v.mem = idleMemory u.mem s.regs.rdx code) : LoadedAt s v exports l := by
  refine ⟨h.table.frame (fun j m => a.keep j m _ (fun b => ((h.table j m).mapping b).lazySlot)) ?_,h.support⟩
  rw [mem]
  exact fun _ away => header_outside away _ _

end Timer

end Discv5.ShellReceive.MacOS.X86_64
