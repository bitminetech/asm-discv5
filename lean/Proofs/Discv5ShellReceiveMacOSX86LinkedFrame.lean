import Proofs.Discv5ShellReceiveMacOSX86LinkedPeer

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports
open Discv5.Bucket.X86_64 (writeN_outside)

set_option maxRecDepth 6500
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {base stop a : Val} {s t : Cpu} {o : Access} {tr : List Access}

theorem local_frame (ins : Instr) (shape : LocalForm ins.op)
    (live : s.ms = none) (away : WriteOutside a (observe s ins)) :
    (step ins s).mem.read a = s.mem.read a := by
  rcases ins with ⟨operation,len⟩
  cases shape
  all_goals
    have write (p k) (eq : (observe s _).write = some (p,k)) (v : Val) :
        (s.mem.writeN p v k).read a = s.mem.read a :=
      writeN_outside _ _ _ _ _ (away p k eq)
    simp [observe] at write
    simp (config := {maxSteps := 26000}) [step,live,Cpu.stopped,wellFormed2,Operand.isMem,
      Operand.locked,Cpu.setRip,Cpu.setReg,Cpu.push,Cpu.popValue,Cpu.setFlags,Cpu.getReg,
      Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.undefBit,Oracle.draw,
      Regs.set,Regs.get,Value.writeView,Value.trunc,Size.mask,Cpu.setRipChecked,Cpu.halt,
      Cpu.setMdPair,Cpu.mdHi,Mem.readSize,Mem.writeSize,stringIter,repApplies,RepPrefix.terminates,
      write]
    <;> (repeat first | (split <;> simp_all (config := {maxSteps := 26000})
      [Cpu.halt,Cpu.setRipChecked,Regs.get,write]) | rfl)

  all_goals split <;> rfl

theorem bitset_frame (setting : Bool) (live : s.ms = none)
    (away : WriteOutside a (observe s (bitsetAccess (if setting then .bts else .bt)))) :
    (step (bitsetAccess (if setting then .bts else .bt)) s).mem.read a = s.mem.read a := by
  have named (t : Cpu) : bitStringByte t .d bitsetBase .rcx false (t.rip + 3#64) =
      byteAddress t := rfl
  have unlocked : bitsetBase.lock = false := rfl
  cases setting
  · simp [bitsetAccess,step,live,Cpu.stopped,unlocked,Cpu.setFlags,Cpu.setRip,Cpu.halt]
    <;> split <;> rfl
  · obtain ⟨j,small,eq⟩ := bit_word_byte s
    have skip : a ≠ byteAddress s := by rw [eq]; exact away _ 4 rfl j small
    have write (v : Val) := writeN_outside s.mem (byteAddress s) a v 1 (by
      intro k bound
      have : k = 0 := by omega
      simpa [this] using skip)
    simp [bitsetAccess,step,live,Cpu.stopped,unlocked,Cpu.readMem,Cpu.writeMem,
      Cpu.getReg,Cpu.undefBit,Cpu.setFlags,Cpu.setRip,Cpu.halt,Mem.readSize,
      Mem.writeSize,Size.bytes,named,write] <;> split <;> simp_all [named,write]

theorem instruction_frame (i : Slot) (live : s.ms = none)
    (away : WriteOutside a (observe s (instruction i))) :
    (step (instruction i) s).mem.read a = s.mem.read a := by
  have member : linkedSites[i.val]! ∈ linkedSites := by
    have inside : i.val < linkedSites.length := by rw [byte_geometry.2.1]; exact i.isLt
    rw [getElem!_pos linkedSites _ inside]
    exact List.getElem_mem inside
  have covered : peerCoverage (instruction i) = true :=
    List.all_eq_true.mp linked_peer_coverage _ member
  unfold peerCoverage at covered
  by_cases store : instruction i = bitsetAccess .bts
  · rw [store] at away ⊢
    exact bitset_frame true live away
  by_cases test : instruction i = bitsetAccess .bt
  · rw [test] at away ⊢
    exact bitset_frame false live away
  have recognized : (localForm? (instruction i).op).isSome = true := by
    simpa [store, test] using covered
  obtain ⟨⟨form⟩, _⟩ := Option.isSome_iff_exists.mp recognized
  exact local_frame (instruction i) form live away

theorem LinkedStep.frame (run : LinkedStep base stop s o t) (away : WriteOutside a o) :
    t.mem.read a = s.mem.read a := by
  rcases run with ⟨i,live,_,_,_,rfl,rfl⟩ | ⟨i,m,_,_,ins,site,live,_,_,_,rfl,rfl⟩
  · exact instruction_frame i live away
  · have table : intelImages.all (fun img => (importCode img).all
        (fun item => (localForm? item.2.2.op).isSome)) = true := by decide +kernel
    have recognized : (localForm? ins.op).isSome = true :=
      List.all_eq_true.mp (List.all_eq_true.mp table _ m) _ site
    obtain ⟨⟨shape⟩,_⟩ := Option.isSome_iff_exists.mp recognized
    exact local_frame ins shape live away

theorem LinkedRun.frame (run : LinkedRun base stop s tr t)
    (away : ∀ o ∈ tr, WriteOutside a o) : t.mem.read a = s.mem.read a := by
  induction run with
  | done => rfl
  | next step _ ih =>
    exact (ih fun e h => away e (List.mem_cons_of_mem _ h)).trans
      (step.frame (away _ (List.mem_cons_self ..)))

end Discv5.ShellReceive.MacOS.X86_64
