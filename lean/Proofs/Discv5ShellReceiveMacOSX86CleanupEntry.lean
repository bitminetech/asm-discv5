import Proofs.Discv5ShellReceiveMacOSX86Detach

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


structure Code (base stop : Val) : Prop where
  away : ∀ i : Slot, pcAt base i ≠ stop
  closePC : canonical (base+937) = true
  target : ∀ i ∈ intelImages, canonical (rebaseAddress base i.trampoline) = true

structure Point (base : Val) (exports : String → Val) (u : Cpu) (pc : Nat) : Prop where
  live : u.ms = none
  image : loaded u.mem base linkedBody
  imports : ResolvedImports base exports u.mem
  site : u.rip = base + BitVec.ofNat 64 pc

theorem Point.retire (h : Point base exports u pc) (a : Code base stop) (i : Slot)
    (atPC : offset i = pc) (ins : Instr) (code : instruction i = ins) :
    Segment base stop u [observe u ins] (step ins u) := by
  have site : u.rip = pcAt base i := by rw [pcAt,atPC,h.site]
  rw [← code]
  exact actual_step h.live (site ▸ a.away _) h.image _ site

structure Saved (u v : Cpu) : Prop where
  bx : v.regs.rbx = u.regs.rbx
  bp : v.regs.rbp = u.regs.rbp
  event : v.regs.r12 = u.regs.r12
  error : v.regs.r13 = u.regs.r13
  ready : v.regs.r14 = u.regs.r14
  tick : v.regs.r15 = u.regs.r15
  df : v.flags.df = u.flags.df

theorem Saved.trans (a : Saved u v) (b : Saved v w) : Saved u w :=
  ⟨b.bx.trans a.bx,b.bp.trans a.bp,b.event.trans a.event,b.error.trans a.error,
    b.ready.trans a.ready,b.tick.trans a.tick,b.df.trans a.df⟩

def loadPointer (u : Cpu) :=
  {u with rip := u.rip+4,regs := {u.regs with rax := u.mem.readSize .q (u.regs.rdi+48)}}

def loadDescriptor (u : Cpu) :=
  {u with rip := u.rip+2,regs := {u.regs with rdi := Value.trunc .d (u.mem.readSize .d u.regs.rdi)}}

theorem load_pointer (u : Cpu) (live : u.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}),4⟩ u = loadPointer u := by
  simp [loadPointer,step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Value.writeView,wellFormed2,Operand.isMem,Regs.get,
    Regs.set,Ea.addr,Ea.offset]

theorem load_descriptor (u : Cpu) (live : u.ms = none) :
    step ⟨.mov .d (.reg .rdi) (.mem {base := some .rdi}),2⟩ u = loadDescriptor u := by
  simp [loadDescriptor,step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Value.writeView,wellFormed2,Operand.isMem,Regs.get,
    Regs.set,Ea.addr,Ea.offset,Value.trunc]

theorem parcel (h : Point base exports u 916) (a : Code base stop) :
    let v := loadDescriptor (loadPointer u)
    ∃ tr, tr.length = 2 ∧ Segment base stop u tr v ∧ Point base exports v 922 ∧
      Saved u v ∧ v.regs.rsp = u.regs.rsp ∧ v.mem = u.mem ∧
      v.regs.rax = u.mem.readSize .q (u.regs.rdi+48) ∧
      v.regs.rdi = Value.trunc .d (u.mem.readSize .d u.regs.rdi) := by
  have x := h.retire a 188 (by decide +kernel)
    ⟨.mov .q (.reg .rax) (.mem {base := some .rdi,disp := 48}),4⟩ (by decide +kernel)
  rw [load_pointer u h.live] at x
  have p : Point base exports (loadPointer u) 920 := by
    refine ⟨h.live,h.image,h.imports,?_⟩
    change u.rip+4 = _
    rw [h.site,BitVec.add_assoc];rfl
  have y := p.retire a 189 (by decide +kernel)
    ⟨.mov .d (.reg .rdi) (.mem {base := some .rdi}),2⟩ (by decide +kernel)
  rw [load_descriptor _ p.live] at y
  refine ⟨_,rfl,x.append y,⟨h.live,h.image,h.imports,?_⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
  change (loadPointer u).rip+2 = _
  rw [p.site,BitVec.add_assoc];rfl

end Cleanup

end Discv5.ShellReceive.MacOS.X86_64
