import Proofs.Discv5ShellReceiveMacOSX86TimerStores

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


theorem write_timer (a : Layout s process) (h : At s exports u 199)
    (held : Held s process old q 0 u.mem) :
    ∃ tr v, tr.length = 8 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 262 ∧
      v.mem = timerRecord u.mem (sp s) u.regs.r15 ∧ Held s process old q 0 v.mem := by
  obtain ⟨tr,k,run⟩ := (write_block a h).run a.outside
  rw [timer_writes u h.live,show u.regs.rsp = sp s from h.stack] at run
  have delta := timer_frame a u.mem u.regs.r15
  let v := {u with rip := u.rip+63,mem := timerRecord u.mem (sp s) u.regs.r15}
  have frame : Preserves s process u.mem v.mem := delta.outside
  have ctx := preserved_context a h.toContext frame h.live rfl rfl rfl rfl
  refine ⟨tr,v,k,run,⟨ctx,?_⟩,rfl,held.keep delta.queue⟩
  change u.rip + 63 = _
  rw [h.site,BitVec.add_assoc];rfl

theorem argument_block (h : At s exports u 262) : Block s.rip u timerArguments 47 := by
  have offsets : ∀ i : Fin timerArguments.length,
      offset ⟨47+i.val,by have : i.val < 7 := i.isLt;omega⟩ =
        ([262,269,274,279,284,290,296] : List Nat)[i.val]! := by decide +kernel
  have pos : u.rip = s.rip + 262 := h.site
  have each (i : Fin timerArguments.length) :
      let v := prefixState u timerArguments i.val
      v.ms = none ∧ loaded v.mem s.rip linkedBody ∧ v.rip =
        pcAt s.rip ⟨47+i.val,by have : i.val < 7 := i.isLt;omega⟩ := by
    dsimp only [pcAt]
    rw [offsets]
    rcases i with ⟨n, fit⟩
    change n < 7 at fit
    have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases slots with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨h.live,h.stable.image,h.site⟩
    all_goals
      simp only [prefixState,timerArguments,List.take_succ_cons,List.take_zero,
        List.foldl_cons,List.foldl_nil,stack_load32,h.live,argument_immediate32,stack_address]
      simp [pos,h.stable.image,BitVec.add_assoc]
  exact ⟨by decide,by decide +kernel,fun i => (each i).1,fun i => (each i).2.1,fun i => (each i).2.2⟩

def armRequest (s : Cpu) (q : Queue) : NativeRequest :=
  .timer q.fd.toUInt32 (sp s+16) 1 (sp s+64) 1 1 0

def noTimeout (s : Cpu) (m : Mem) := m.writeSize .q (sp s) 0

theorem arguments (a : Layout s process) (h : At s exports u 262)
    (held : Held s process old q 0 u.mem) :
    ∃ tr v, tr.length = 7 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 304 ∧
      v.mem = noTimeout s u.mem ∧ Held s process old q 0 v.mem ∧
      stackRequest .armQueue v = armRequest s q := by
  obtain ⟨tr,k,run⟩ := (argument_block h).run a.outside
  rw [timer_arguments u h.live] at run
  let v := preparedTimerArguments u
  have mem : v.mem = noTimeout s u.mem := by
    unfold v preparedTimerArguments
    dsimp only
    rw [show u.regs.rsp = sp s from h.stack];rfl
  have delta : Delta s process u.mem v.mem := by
    rw [mem,noTimeout,← BitVec.add_zero (sp s)]
    exact (Delta.refl _ _ _).store a 0 .q 0 (by decide)
  have ctx := preserved_context a h.toContext delta.outside h.live rfl rfl rfl rfl
  refine ⟨tr,v,k,run,⟨ctx,?_⟩,mem,held.keep delta.queue,?_⟩
  · change u.rip + 42 = _
    rw [h.site,BitVec.add_assoc];rfl
  · simp only [v,stackRequest,request,preparedTimerArguments,BitVec.sub_add_cancel,
      show u.regs.rsp = sp s from h.stack,held.fd,Discv5.Bucket.X86_64.read_write_word]
    unfold armRequest
    congr 1
    change UInt32.ofBitVec ((Value.trunc .d q.fd.toBitVec).truncate 32) = q.fd.toUInt32
    apply UInt32.toBitVec_inj.mp
    change ((Value.trunc .d q.fd.toBitVec).truncate 32) = q.fd.toBitVec.truncate 32
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have mask : ∀ j : Fin 32, (0xffffffff#64).getLsbD j.val = true := by decide +kernel
    change ((q.fd.toBitVec &&& 0xffffffff#64).setWidth 32).getLsbD i =
      (q.fd.toBitVec.setWidth 32).getLsbD i
    rw [BitVec.getLsbD_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_and,
      mask ⟨i,hi⟩,Bool.and_true]

end Timer

end Discv5.ShellReceive.MacOS.X86_64
