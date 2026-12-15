import Proofs.Discv5ShellReceiveMacOSX86MaskRelease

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


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}


theorem unlink_block (a : Layout s process) (h : At s exports u 607)
    (held : Held s process old q bitmap u.mem) :
    Block s.rip u unlinkCleanup 118 := by
  have offsets : ∀ i : Fin unlinkCleanup.length,
      offset ⟨118+i.val,by have : i.val < 4 := i.isLt;omega⟩ =
        ([607,615,623,627] : List Nat)[i.val]! := by decide +kernel
  have pos : u.rip = s.rip+607 := h.site
  have stack : u.regs.rsp = sp s := h.stack
  have each (i : Fin unlinkCleanup.length) :
      let v := prefixState u unlinkCleanup i.val
      v.ms = none ∧ loaded v.mem s.rip linkedBody ∧ v.rip =
        pcAt s.rip ⟨118+i.val,by have : i.val < 4 := i.isLt;omega⟩ := by
    dsimp only [pcAt]
    rw [offsets]
    rcases i with ⟨n,fit⟩
    change n < 4 at fit
    have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases slots with rfl|rfl|rfl|rfl
    · exact ⟨h.live,h.stable.image,h.site⟩
    all_goals
      simp only [prefixState,unlinkCleanup,List.take_succ_cons,List.take_zero,List.foldl_cons,
        List.foldl_nil,stack_load64,h.live,head_store,Regs.set,stack,held.handler.thread,held.handler.previous]
      simp [pos,h.stable.image,BitVec.add_assoc]
    exact (h.stable.preserved a.protectedArea (detach_frame s process q u.mem)).image
  exact ⟨by decide,by decide +kernel,fun i => (each i).1,fun i => (each i).2.1,fun i => (each i).2.2⟩

theorem unlink (a : Layout s process) (h : At s exports u 607)
    (held : Held s process old q bitmap u.mem) :
    ∃ tr v, tr.length = 4 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 635 ∧
      Detached s process old q bitmap v.mem ∧ v.mem = detached process q u.mem ∧
      v.regs.rdi = sp s+160 ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 := by
  obtain ⟨tr,k,run⟩ := (unlink_block a h held).run a.outside
  rw [cleanup_unlink u h.live] at run
  let v := restoredCleanup u
  have stack : u.regs.rsp = sp s := h.stack
  have mem : v.mem = detached process q u.mem := by
    simp only [v,restoredCleanup,stack,held.handler.thread,held.handler.previous];rfl
  have delta : Preserves s process u.mem v.mem := by rw [mem];exact detach_frame _ _ _ _
  have ctx := preserved_context a h.toContext delta h.live rfl rfl rfl rfl
  have dest : v.rip = s.rip+635 := by
    change u.rip+28 = _
    rw [h.site,BitVec.add_assoc];rfl
  exact ⟨tr,v,k,run,⟨ctx,dest⟩,by rw [mem];exact detach a held,mem,
    congrArg (fun x => x+160) stack,rfl,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
