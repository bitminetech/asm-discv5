import Proofs.Discv5ShellReceiveMacOSX86ChildPrefix
import Proofs.Discv5ShellSendX86_64LinuxPeerMemory

namespace Discv5.ShellReceive.MacOS.X86_64
open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

def ReadOutside (address : Val) (access : Access) : Prop :=
  ∀ p n, access.read = some (p, n) → ∀ i < n, address ≠ p + BitVec.ofNat 64 i

def WriteOutside (address : Val) (access : Access) : Prop :=
  ∀ p n, access.write = some (p, n) → ∀ i < n, address ≠ p + BitVec.ofNat 64 i

def patch (s : Cpu) (address : Val) (byte : BitVec 8) : Cpu :=
  {s with mem := patchMemory s.mem address byte}

theorem patch_endpoint_instruction (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8) (bs : List UInt8)
    (decoded : Discv5.ShellEndpoint.X86_64.decode bs = some instr) (live : s.ms = none)
    (rd : ReadOutside a (Discv5.ShellEndpoint.X86_64.observe s instr))
    (wr : WriteOutside a (Discv5.ShellEndpoint.X86_64.observe s instr)) :
    Discv5.ShellEndpoint.X86_64.observe (patch s a byte) instr = Discv5.ShellEndpoint.X86_64.observe s instr ∧
    step instr (patch s a byte) = patch (step instr s) a byte := by
  unfold Discv5.ShellEndpoint.X86_64.decode at decoded
  split at decoded <;> cases decoded
  all_goals
    refine ⟨rfl, ?_⟩
    have read (p k) (eq : (Discv5.ShellEndpoint.X86_64.observe s _).read = some (p,k)) :
        (patchMemory s.mem a byte).readN p k = s.mem.readN p k :=
      patch_readN _ _ _ _ _ (rd p k eq)
    have write (p k) (eq : (Discv5.ShellEndpoint.X86_64.observe s _).write = some (p,k)) (v : Val) :
        (patchMemory s.mem a byte).writeN p v k = patchMemory (s.mem.writeN p v k) a byte :=
      patch_writeN _ _ _ _ _ _ (wr p k eq)
    simp [Discv5.ShellEndpoint.X86_64.observe, Discv5.ShellSockaddr.X86_64.observe,
      Discv5.ShellSockaddr.X86_64.memory, Ea.addr, Ea.offset, Regs.get, Size.bytes] at read write
    simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked, Cpu.setRip, Cpu.setReg,
      Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt,
      Discv5.ShellEndpoint.X86_64.compareFamily, Discv5.ShellEndpoint.X86_64.mergePrefix,
      Discv5.ShellSockaddr.X86_64.branch, Discv5.ShellSockaddr.X86_64.memory,
      Discv5.ShellSockaddr.X86_64.zeroRax, Discv5.ShellSockaddr.X86_64.setLength, patch,
      Mem.readSize, Mem.writeSize, Size.bytes, read, write]
    <;> (repeat first | (split <;> simp_all [Cpu.halt, Cpu.setRipChecked, patch]) | rfl)
  by_cases branch : Cc.ne.eval s.flags <;> simp [branch]
  split <;> simp_all


namespace Endpoint
open Discv5.ShellEndpoint.X86_64

theorem fetch_patch (base address : Val) (byte : BitVec 8) (s : Cpu)
    (away : ∀ j < (image .macos).length, base + BitVec.ofNat 64 j ≠ address) :
    fetch .macos base (patch s address byte) = fetch .macos base s := by
  have imageEq : memoryImage .macos base (patch s address byte).mem = memoryImage .macos base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro j member
    apply congrArg UInt8.ofBitVec
    exact patch_outside _ _ _ _ (away _ (List.mem_range.mp member))
  unfold fetch
  change (if _ then decode ((memoryImage .macos base (patch s address byte).mem).drop _)
    else none) = _
  rw [imageEq]
  rfl

theorem segment_patch {base stop address : Val} (byte : BitVec 8)
    (away : ∀ j < (image .macos).length, base + BitVec.ofNat 64 j ≠ address)
    {s t : Cpu} {trace : List Access}
    (segment : Segment .macos base stop s trace t)
    (outside : ∀ e ∈ trace, ReadOutside address e ∧ WriteOutside address e) :
    Segment .macos base stop (patch s address byte) trace (patch t address byte) := by
  induction segment with
  | nil => exact .nil _
  | @next s final instr remaining live running fetched suffix ih =>
    obtain ⟨rd, wr⟩ := outside _ (List.mem_cons_self ..)
    have actual := (fetch_patch base address byte s away).trans fetched
    have continued := ih (fun e member => outside e (List.mem_cons_of_mem _ member))
    unfold fetch at fetched
    dsimp only at fetched
    split at fetched
    · obtain ⟨observed, sem⟩ := patch_endpoint_instruction s instr address byte _ fetched live rd wr
      have exec := Segment.next (s := patch s address byte) live running actual (sem.symm ▸ continued)
      rwa [observed] at exec
    · cases fetched

theorem prefix_patch {g : Discv5.Zero.X86_64.Grants} {initial mid : Cpu}
    (entry : Entry .macos g initial) (address : Val) (byte : BitVec 8)
    (awayCode : ¬ (code .macos initial).Contains address)
    (awayInput : ¬ (inputRegion initial).Contains address)
    (awayOutput : ¬ (outputRegion initial).Contains address)
    (awayLink : ¬ (returnSlot initial).Contains address)
    {trace : List Access}
    (partialRun : Segment .macos initial.rip (continuation initial) initial trace mid) :
    Segment .macos initial.rip (continuation initial) (patch initial address byte) trace
      (patch mid address byte) := by
  let child := _root_.X86_64.MacOS.discv5_shell_endpoint.equal
  obtain ⟨final, full, complete, _, _⟩ := child.termination g initial entry
  have permission :=
    (child.memorySafety g initial final full entry complete).1
  obtain ⟨rest, same, _⟩ := endpoint_prefix partialRun complete
  have imageAway : ∀ j < (image .macos).length, initial.rip + BitVec.ofNat 64 j ≠ address := by
    intro j fit equal
    exact awayCode (equal ▸ Discv5.ENREndpoint.X86_64.region_offset _ entry.codeValid j fit)
  apply segment_patch byte imageAway partialRun
  · intro event member
    have authorized : EventGranted .macos g initial event := by
      apply permission
      rw [same]
      exact List.mem_append_left rest member
    constructor
    · intro p n loc j fit equal
      have owned := (authorized.2.1 p n loc j fit).1
      rw [← equal] at owned
      exact owned.elim awayInput awayLink
    · intro p n loc j fit equal
      have owned := (authorized.2.2 p n loc j fit).1
      rw [← equal] at owned
      exact awayOutput owned

end Endpoint

end Discv5.ShellReceive.MacOS.X86_64
