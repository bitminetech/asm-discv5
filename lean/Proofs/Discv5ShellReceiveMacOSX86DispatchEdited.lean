import Proofs.Discv5ShellReceiveMacOSX86ThroughClock

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellEndpoint.X86_64 (continuation)
open Discv5.ShellSend.X86_64.Linux (patch_readN)

namespace Binding

variable {s t u : Cpu} {op : Service}

theorem Arguments.refl (s : Cpu) (op : Service) : Arguments s s op :=
  ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

theorem Arguments.trans (h : Arguments s t op) (k : Arguments t u op) : Arguments s u op :=
  ⟨k.stack.trans h.stack,k.link.trans h.link,k.args.trans h.args,
    fun abi r => (k.reply abi r).trans (h.reply abi r)⟩

def StackApart (sp : Val) (op : Service) (a : Val) :=
  WordApart sp a ∧ (op = .armQueue → WordApart (sp+8) a)

theorem edited_arguments {edits : ByteEdits} (safe : ∀ w ∈ edits, StackApart s.regs.rsp op w.1) :
    Arguments s (changeBytes edits s) op := by
  refine ByteEdits.preserve (P := fun t => Arguments s t op) (Arguments.refl s op) ?_
  intro t prev w m
  have away := safe w m
  rw [← prev.stack] at away
  have link : (patch t w.1 w.2).mem.readSize .q t.regs.rsp = t.mem.readSize .q t.regs.rsp :=
    patch_readN _ _ _ _ _ away.1
  refine prev.trans ⟨rfl,link,?_,?_⟩
  · cases op <;> try rfl
    have arg : (patch t w.1 w.2).mem.readSize .q (t.regs.rsp+8) = t.mem.readSize .q (t.regs.rsp+8) :=
      patch_readN _ _ _ _ _ (away.2 rfl)
    simp only [request,show (patch t w.1 w.2).regs = t.regs from rfl,arg]
  · intro abi r
    simp only [resume,nativeReturn,show (patch t w.1 w.2).regs = t.regs from rfl,link]
    rfl

theorem dispatch_edited {base binder : Val} {exports : String → Val}
    {i : Image UInt8} {pending : Bool} {edits : ByteEdits}
    (h : SlotState base binder (exports i.symbol) i (changeBytes edits s) pending)
    (site : serviceAt i.callOffset = some op) (stop : Val)
    (loans : pending = true → StackLoans base i (changeBytes edits s) op)
    (target : canonical (exports i.symbol) = true)
    (safe : ∀ w ∈ edits, StackApart s.regs.rsp op w.1) :
    let api := exports i.symbol
    let v := changeBytes edits s
    let dest := arrival base api i v pending
    Transfer base stop binder api i pending v (route base i v pending) dest ∧
      dest.rip = exports op.symbol ∧ Arguments s dest op ∧
      dest.mem.readSize .q (rebaseAddress base i.pointerSlot) = api ∧
      ∀ abi r, Perform base exports dest
        (.native op (request op s) s.regs.rsp (continuation s) abi r) [] (resume s abi r) := by
  obtain ⟨run,pc,_,_,slot,args⟩ := h.enter stop loans target
  have same := (edited_arguments safe).trans args
  refine ⟨run,?_,same,slot,?_⟩
  · rw [h.symbol site]; exact pc
  · intro abi r
    exact same.perform (by rw [h.symbol site]; exact pc) abi r

end Binding

end Discv5.ShellReceive.MacOS.X86_64
