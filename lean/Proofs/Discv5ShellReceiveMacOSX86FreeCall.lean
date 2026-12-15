import Proofs.Discv5ShellReceiveMacOSX86FreeFrame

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


def freeImage := intelImages[18]

theorem free_member : freeImage ∈ intelImages :=
  List.getElem_mem (by decide : 18 < intelImages.length)

theorem free_link (base : Val) : importLink base freeImage = base+936 := by
  rw [importLink,BitVec.add_assoc];rfl

def freeTrace (u : Cpu) :=
  [observe u (importedCall freeImage)] ++ stubTrace (beforeService freeImage u) freeImage

structure FreeRun (base stop : Val) (exports : String → Val) (p : ProcessView) (u : Cpu)
    (ptr : Val) (abi : FreeABI) (tr : List Access) (v : Cpu) : Prop where
  trace : tr = freeTrace u
  transfer : Segment base stop u [observe u (importedCall freeImage)] (beforeService freeImage u)
  stub : ImportedExec base freeImage (beforeService freeImage u)
    (stubTrace (beforeService freeImage u) freeImage) (serviceState freeImage exports u)
  symbol : (serviceState freeImage exports u).rip = exports Service.releaseSet.symbol
  call : request .releaseSet (serviceState freeImage exports u) = .release ptr
  returned : v = resume (serviceState freeImage exports u) abi.abi
    (abi.reply p (serviceState freeImage exports u).mem)

theorem free_call (a : Code base stop) (h : Point base exports u 931)
    (sep : ImportDisjoint base (u.regs.rsp-8)) (p : ProcessView) (abi : FreeABI) :
    ∃ tr v, FreeRun base stop exports p u u.regs.rdi abi tr v ∧ tr.length = 2 ∧
      Saved u v ∧ v.ms = none ∧ v.rip = base+936 ∧ v.regs.rsp = u.regs.rsp ∧
      v.mem = setErrno p (u.mem.writeSize .q (u.regs.rsp-8) (base+936)) abi.errno := by
  have target := a.target _ free_member
  have away : u.rip ≠ stop := by
    rw [h.site,← (show offset 194 = 931 by decide +kernel)];exact a.away 194
  obtain ⟨call,stub,_,_,_⟩ := invocation_transfer free_member h.image h.imports target sep h.site h.live away
  have stepEq : beforeService freeImage u =
      (u.push .q (base+936)).setRip (rebaseAddress base freeImage.trampoline) := by
    rw [beforeService,import_execution base freeImage u h.live h.site target,
      if_neg (by decide : freeImage.callOffset ≠ 937),free_link]
  have arg : request .releaseSet (serviceState freeImage exports u) = .release u.regs.rdi := by
    rw [serviceState,stepEq];rfl
  refine ⟨_,_,⟨rfl,call,stub,rfl,arg,rfl⟩,rfl,?_⟩
  rw [serviceState,stepEq]
  generalize rebaseAddress base freeImage.trampoline = pc
  generalize exports freeImage.symbol = addr
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,h.live,
    read_write_word u.mem (u.regs.rsp-8) (base+936),BitVec.sub_add_cancel _ _,rfl⟩

def freeArgs (u : Cpu) :=
  {u with rip := u.rip+4,regs := {u.regs with rdi := u.regs.rax,rsp := u.regs.rsp-8},mem := savedFD u}

theorem mov_ptr (u : Cpu) (live : u.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rax),3⟩ u =
      {u with rip := u.rip+3,regs := {u.regs with rdi := u.regs.rax}} := by
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.getReg,Cpu.readOperand,
    Cpu.writeOperand,Value.writeView,wellFormed2,Operand.isMem,Regs.get,Regs.set]

theorem free_args (a : Code base stop) (h : Point base exports u 927)
    (scratch : Scratch base process u.regs.rsp) :
    ∃ tr, tr.length = 2 ∧ Segment base stop u tr (freeArgs u) ∧ Point base exports (freeArgs u) 931 := by
  have push := h.retire a 192 (by decide +kernel) ⟨.push .q (.reg .rdi),1⟩ (by decide +kernel)
  rw [push_effect _ _ _ h.live] at push
  let w := (u.push .q u.regs.rdi).setRip (u.rip+1)
  have delta : Changes process u.regs.rsp u.mem w.mem := before_delta process u
  have point : Point base exports w 928 := by
    apply h.after scratch delta h.live
    change u.rip+1 = _
    rw [h.site,BitVec.add_assoc];rfl
  have move := point.retire a 193 (by decide +kernel) ⟨.mov .q (.reg .rdi) (.reg .rax),3⟩ (by decide +kernel)
  rw [mov_ptr w point.live] at move
  have dest : w.rip+3 = u.rip+4 := by change u.rip+1+3 = _;rw [BitVec.add_assoc];rfl
  rw [dest] at move
  refine ⟨_,rfl,push.append move,⟨h.live,point.image,point.imports,?_⟩⟩
  change u.rip+4 = _
  rw [h.site,BitVec.add_assoc];rfl

end Cleanup

end Discv5.ShellReceive.MacOS.X86_64
