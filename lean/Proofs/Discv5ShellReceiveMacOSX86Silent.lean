import Proofs.Discv5ShellReceiveMacOSX86Stage
import Proofs.Discv5ShellReceiveMacOSX86AccessCut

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

theorem Stage.segment (h : Segment s.rip (continuation s) u xs v) (current : LoadedAt s u exports l)
    (finish : LoadedAt s v exports l) (area : LoadArea watch s p)
    (data : ∀ a, (Binding.LoaderByte s.rip (sp s-8) a ∨ watch a) → ∀ o ∈ xs,
      ReadOutside a o ∧ WriteOutside a o) :
    Stage watch s exports u v l l xs.length [] := by
  refine ⟨rfl,finish,xs,[],Nat.le_refl _,.block (h.block.changes ?_) ?_⟩
  · intro w hw o ho
    have support := current.support w hw
    exact ⟨h.fetch_apart (area.code _ support) o ho,data _ (.inl support) o ho⟩
  intro o ho a ha
  exact ⟨h.fetch_apart (area.guardCode _ ha) o ho,data _ (.inr ha) o ho⟩

def Silent (xs : List Access) := ∀ o ∈ xs, o.read = none ∧ o.write = none

theorem Stage.silent {n : Nat} (h : Segment s.rip (continuation s) u xs v)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p)
    (mem : v.mem = u.mem) (len : xs.length = n) (quiet : Silent xs) :
    Stage watch s exports u v l l n [] := by
  rw [← len]
  apply Stage.segment h current (current.same mem) area
  intro a _ o ho
  obtain ⟨rd,wr⟩ := quiet o ho
  simp [ReadOutside,WriteOutside,rd,wr]

theorem disable_silent (h : At s exports u 63)
    (bound : u.regs.rdx.toNat ≤ maxMillisecond.toNat)
    (run : Segment s.rip (continuation s) u xs v) (len : xs.length = 3) : Silent xs := by
  have pos : u.rip = pcAt s.rip 17 := h.site
  obtain ⟨tail,rfl,count,back⟩ := run.uncons 17 pos (n := 2) len
  have op17 : instruction 17 = ⟨.imulr .q .r15 (.reg .rdx) (some 1000000),7⟩ := by decide +kernel
  have op18 : instruction 18 = ⟨.bin .xor .d (.reg .rdi) (.reg .rdi),2⟩ := by decide +kernel
  have op19 : instruction 19 = ⟨.lea .q .rsi (atStack 168),8⟩ := by decide +kernel
  rw [op17] at back ⊢
  have f := scale_tick h.live
  have x : At s exports (scaleTick u) 70 := (f bound).advance h rfl rfl rfl
  have g := clear_reg x.live .rdi 2
  have y : At s exports (clearReg (scaleTick u) .rdi 2) 72 := g.advance x rfl rfl rfl
  rw [back.two 18 19 x.site (by rw [op18];exact y.site) count,op18,op19]
  intro o m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
