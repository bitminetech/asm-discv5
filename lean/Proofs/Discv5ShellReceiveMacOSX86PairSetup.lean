import Proofs.Discv5ShellReceiveMacOSX86PairRecord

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

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


def pairArgs (s : Cpu) : NativeRequest := .poll (sp s+152) 2 0xffffffff

theorem pair_store (a : Layout s process) (h : At s exports u 334) (held : Held s process old q 0 u.mem) :
    ∃ tr v, tr.length = 4 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 365 ∧
      v.mem = pairRecord s u.mem ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 := by
  let x := pollLoaded u
  let y := pollFD x
  let z := pollFlags y
  let v := {z with rip := z.rip+11,mem := z.mem.writeSize .d (z.regs.rsp+164) 1}
  have f : Pure u x 2 (u.regs.set .rax (Value.trunc .d (u.mem.readSize .d u.regs.rbx))) :=
    ⟨h.live,rfl,rfl,rfl,rfl⟩
  have p : At s exports x 336 := f.advance h rfl rfl rfl
  have fd : Value.trunc .d x.regs.rax = socketWord s := by
    change Value.trunc .d (Value.trunc .d (u.mem.readSize .d u.regs.rbx)) = _
    rw [read_dword,h.descriptor,mask_low,mask_low];rfl
  have store : y.mem = u.mem.writeSize .d (sp s+152) (socketWord s) := by
    change x.mem.writeSize .d (x.regs.rsp+152) (Value.trunc .d x.regs.rax) = _
    rw [fd,show x.regs.rsp = sp s from p.stack];rfl
  have fields : z.mem = socketRecord s u.mem := by
    change y.mem.writeSize .d (y.regs.rsp+156) 1 = _
    rw [store,show y.regs.rsp = sp s from p.stack];rfl
  have full : v.mem = pairRecord s u.mem := by
    change z.mem.writeSize .d (z.regs.rsp+164) 1 = _
    rw [fields,show z.regs.rsp = sp s from p.stack];rfl
  have d := (Preserves.refl s process u.mem).localWrite 152 .d (socketWord s) (by decide)
  have dy : Preserves s process u.mem y.mem := by rw [store];exact d
  have dz : Preserves s process u.mem z.mem := by rw [fields];exact d.localWrite 156 .d 1 (by decide)
  have dv : Preserves s process u.mem v.mem := by rw [full];exact (pair_frame a held).1
  have py : At s exports y 343 := by
    refine ⟨preserved_context a h.toContext dy h.live rfl rfl rfl rfl,?_⟩
    change x.rip+7 = _
    rw [p.site,BitVec.add_assoc];rfl
  have pz : At s exports z 354 := by
    refine ⟨preserved_context a h.toContext dz h.live rfl rfl rfl rfl,?_⟩
    change y.rip+11 = _
    rw [py.site,BitVec.add_assoc];rfl
  have pv : At s exports v 365 := by
    refine ⟨preserved_context a h.toContext dv h.live rfl rfl rfl rfl,?_⟩
    change z.rip+11 = _
    rw [pz.site,BitVec.add_assoc];rfl
  have first := h.retire a.outside 61 (by decide +kernel) (instruction 136) (by decide +kernel)
  have second := p.retire a.outside 62 (by decide +kernel) (instruction 137) (by decide +kernel)
  have third := py.retire a.outside 63 (by decide +kernel) (instruction 138) (by decide +kernel)
  have fourth := pz.retire a.outside 64 (by decide +kernel)
    ⟨.mov .d (.mem (atStack 164)) (.imm 1),11⟩ (by decide +kernel)
  rw [(poll_setup_execution _ h.live).1] at first
  rw [(poll_setup_execution _ p.live).2.1] at second
  rw [(poll_setup_execution _ py.live).2.2.1] at third
  rw [stack_immediate _ _ _ _ _ pz.live] at fourth
  exact ⟨_,v,rfl,((first.append second).append third).append fourth,pv,full,rfl,rfl⟩

theorem pair_arguments (a : Layout s process) (h : At s exports u 365) :
    ∃ tr v, tr.length = 3 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 383 ∧
      v.mem = u.mem ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      stackRequest .poll v = pairArgs s := by
  have first := h.retire a.outside 65 (by decide +kernel)
    ⟨.lea .q .rdi (atStack 152),8⟩ (by decide +kernel)
  rw [stack_address _ _ _ _ h.live] at first
  let x := pollPointer u
  have f : Pure u x 8 (u.regs.set .rdi (u.regs.rsp+152)) := ⟨h.live,rfl,rfl,rfl,rfl⟩
  have px : At s exports x 373 := f.advance h rfl rfl rfl
  have second := px.retire a.outside 66 (by decide +kernel)
    ⟨.mov .d (.reg .rsi) (.imm 2),5⟩ (by decide +kernel)
  rw [argument_immediate32 _ _ _ _ px.live] at second
  let y := {x with rip := x.rip+5,regs := x.regs.set .rsi 2}
  have g : Pure x y 5 (x.regs.set .rsi 2) := ⟨px.live,rfl,rfl,rfl,rfl⟩
  have py : At s exports y 378 := g.advance px rfl rfl rfl
  have third := py.retire a.outside 67 (by decide +kernel)
    ⟨.mov .d (.reg .rdx) (.imm 0xffffffff),5⟩ (by decide +kernel)
  rw [argument_immediate32 _ _ _ _ py.live] at third
  let v := {y with rip := y.rip+5,regs := y.regs.set .rdx 0xffffffff}
  have j : Pure y v 5 (y.regs.set .rdx 0xffffffff) := ⟨py.live,rfl,rfl,rfl,rfl⟩
  refine ⟨_,v,rfl,(first.append second).append third,j.advance py rfl rfl rfl,rfl,rfl,rfl,?_⟩
  change NativeRequest.poll (u.regs.rsp+152) 2 0xffffffff = _
  rw [h.stack];rfl

end Timer

end Discv5.ShellReceive.MacOS.X86_64
