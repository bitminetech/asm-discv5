import Proofs.Discv5ShellReceiveMacOSX86SelectStart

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


open Discv5.ShellReceive (Event)
variable {event : Event}

open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellReceive (received)
variable {g : Grants} {table : DescriptorTable}

variable {p x y : Val} {size : Nat}


theorem allocate_block (h : At s exports u 438) : Block s.rip u allocateSelect 79 := by
  have offsets : ∀ i : Fin allocateSelect.length,
      offset ⟨79+i.val,by have : i.val < 7 := i.isLt;omega⟩ =
        ([438,446,454,463,466,469,471] : List Nat)[i.val]! := by decide +kernel
  have pos : u.rip = s.rip + 438 := h.site
  have each (i : Fin allocateSelect.length) :
      let v := prefixState u allocateSelect i.val
      v.ms = none ∧ loaded v.mem s.rip linkedBody ∧ v.rip =
        pcAt s.rip ⟨79+i.val,by have : i.val < 7 := i.isLt;omega⟩ := by
    dsimp only [pcAt]
    rw [offsets]
    rcases i with ⟨n, fit⟩
    change n < 7 at fit
    have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases slots with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨h.live,h.stable.image,h.site⟩
    all_goals
      simp only [prefixState,allocateSelect,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil]
      simp [step,Cpu.stopped,h.live,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Cpu.writeOperand,atStack,
        wellFormed2,Operand.isMem,h.stable.image,pos,BitVec.add_assoc,Flags.shiftCount]
  exact ⟨by decide,by decide +kernel,fun i => (each i).1,fun i => (each i).2.1,fun i => (each i).2.2⟩

theorem select_block (h : At s exports u 528) : Block s.rip u prepareSelect 97 := by
  have offsets : ∀ i : Fin prepareSelect.length,
      offset ⟨97+i.val,by have : i.val < 5 := i.isLt;omega⟩ =
        ([528,532,540,542,544] : List Nat)[i.val]! := by decide +kernel
  have pos : u.rip = s.rip + 528 := h.site
  have each (i : Fin prepareSelect.length) :
      let v := prefixState u prepareSelect i.val
      v.ms = none ∧ loaded v.mem s.rip linkedBody ∧ v.rip =
        pcAt s.rip ⟨97+i.val,by have : i.val < 5 := i.isLt;omega⟩ := by
    dsimp only [pcAt]
    rw [offsets]
    rcases i with ⟨n, fit⟩
    change n < 5 at fit
    have slots : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases slots with rfl|rfl|rfl|rfl|rfl
    · exact ⟨h.live,h.stable.image,h.site⟩
    all_goals
      simp only [prefixState,prepareSelect,List.take_succ_cons,List.take_zero,List.foldl_cons,List.foldl_nil]
      simp [step,Cpu.stopped,h.live,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Cpu.writeOperand,atStack,
        wellFormed2,Operand.isMem,h.stable.image,pos,BitVec.add_assoc]
  exact ⟨by decide,by decide +kernel,fun i => (each i).1,fun i => (each i).2.1,fun i => (each i).2.2⟩

def allocArgs (u : Cpu) := allocateSelect.foldl (fun t i => step i t) u

theorem alloc_frame (u : Cpu) (live : u.ms = none) :
    let v := allocArgs u
    v.ms = none ∧ v.flags.df = u.flags.df ∧ v.regs.rsp = u.regs.rsp ∧
    v.regs.rbx = u.regs.rbx ∧ v.regs.r12 = u.regs.r12 ∧
    v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 := by
  simp only [allocArgs,allocateSelect,List.foldl_cons,List.foldl_nil]
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Cpu.writeOperand,atStack,
    wellFormed2,Operand.isMem,Regs.set,Flags.sub,Flags.fromResult,Flags.shiftCount,Flags.inc]
  rfl

def selectArgs (u : Cpu) := prepareSelect.foldl (fun t i => step i t) u

theorem select_frame (u : Cpu) (live : u.ms = none) :
    let v := selectArgs u
    v.ms = none ∧ v.flags.df = u.flags.df ∧ v.regs.rsp = u.regs.rsp ∧
    v.regs.rbx = u.regs.rbx ∧ v.regs.r12 = u.regs.r12 ∧
    v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 := by
  simp only [selectArgs,prepareSelect,List.foldl_cons,List.foldl_nil]
  simp [step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg,Cpu.setFlags,Cpu.writeOperand,atStack,
    wellFormed2,Operand.isMem,Regs.set,Flags.logic,Flags.fromResult]

end Timer

end Discv5.ShellReceive.MacOS.X86_64
