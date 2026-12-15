import Proofs.Discv5ShellReceiveMacOSArm64InstallAccess

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

def installLoaded (s : State) :=
  ((installWriteHead s).writeReg32 .x0 ((installWriteHead s).mem.read32 (s.sp + 224))).advancePC

def installState (s : State) : Nat → State
  | 0 => s
  | 1 => installThread s
  | 2 => installCallback s
  | 3 => installClear s
  | 4 => installArg s
  | 5 => installPair s
  | 6 => installOld s
  | 7 => installSaveOld s
  | 8 => installHead s
  | 9 => installWriteHead s
  | 10 => installLoaded s
  | _ => installComplete s

def installInstr (i : Fin 11) := installInstructions[i.val]'i.isLt

theorem installCases (i : Fin 11) : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by
  have := i.isLt
  omega

theorem installCode : ∀ i : Fin 11,
    decode (Linked.words[48 + i.val]'(by rw [Linked.length]; have := i.isLt; omega)) =
    some (installInstr i) := by decide +kernel

set_option maxHeartbeats 600000 in
theorem install_eval (base : Address) (s : State) (space : InstallSpace c s)
    (aligned : s.spAligned = true) (i : Fin 11) :
    (linkedProgram base).evalInst (installInstr i) (installState s i.val) =
      installState s (i.val+1) := by
  obtain ⟨threadSlot,clearSlot,callbackSlot,argumentSlot,readHead,savedSlot,writeHead,oldState,_⟩ := space
  have a : (linkedProgram base).evalInst (.str .X64 .x0 (.Offset .sp 256)) s =
      installThread s := localStore base s .X64 .x0 256 aligned threadSlot
  have b : (linkedProgram base).evalInst (.adr false (.gpr 9) 696) (installThread s) =
      installCallback s := rfl
  have c : (linkedProgram base).evalInst (.str .X64 .xzr (.Offset .sp 264)) (installCallback s) =
      installClear s := localStore base (installCallback s) .X64 .xzr 264 aligned clearSlot
  have d : (linkedProgram base).evalInst (.addSubImm .W64 .ADD (.gpr 10) .sp 208 false) (installClear s) =
      installArg s := addImmediate base _ _ _ _
  have e : (linkedProgram base).evalInst (.stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 232)) (installArg s) =
      installPair s := storePair base (installArg s) 232 (.gpr 9) (.gpr 10) aligned callbackSlot argumentSlot
  have f : (linkedProgram base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .x0 8)) (installPair s) =
      installOld s := by
    change (if !((installPair s).mem.canRead ((installPair s).readReg64 .x0 + 8) 8) then _ else _) = _
    rw [show (installPair s).readReg64 .x0 = s.readReg64 .x0 from rfl, readHead]
    rfl
  have g : (linkedProgram base).evalInst (.str .X64 (.gpr 9) (.Offset .sp 248)) (installOld s) =
      installSaveOld s := localStore base (installOld s) .X64 (.gpr 9) 248 aligned savedSlot
  have h : (linkedProgram base).evalInst (.addSubImm .W64 .ADD (.gpr 9) .sp 232 false) (installSaveOld s) =
      installHead s := addImmediate base _ _ _ _
  have j : (linkedProgram base).evalInst (.str .X64 (.gpr 9) (.Offset .x0 8)) (installHead s) =
      installWriteHead s := threadStore64 base (installHead s) 9 0 8 writeHead
  have k : (linkedProgram base).evalInst (.ldr .W32 .W32 false .x0 (.Offset .sp 224)) (installWriteHead s) =
      ((installWriteHead s).writeReg32 .x0 ((installWriteHead s).mem.read32 (s.sp + 224))).advancePC :=
    by
      rw [show (linkedProgram base).evalInst (.ldr .W32 .W32 false .x0 (.Offset .sp 224))
        (installWriteHead s) = _ from localLoad32 base (installWriteHead s) .x0 224 aligned oldState]
      simp [State.writeReg, State.writeReg32, BitVec.truncate, BitVec.zeroExtend,
        BitVec.setWidth_setWidth_of_le]
      rfl
  rcases i with ⟨n,hn⟩
  rcases installCases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact g
  · exact h
  · exact j
  · exact k
  · exact rfl

def Advances (s t : State) : Prop :=
  t.pc = s.pc + 4 ∧ t.status = s.status

theorem advances_store (s : State) (m : Memory) : Advances s (s.setMem m).advancePC := ⟨rfl,rfl⟩
theorem advances_reg (s : State) (r : Reg) (v : Address) :
    Advances s (s.writeReg64 r v).advancePC := by cases r <;> exact ⟨rfl,rfl⟩
theorem advances_word (s : State) (r : Reg) (v : BitVec 32) :
    Advances s (s.writeReg32 r v).advancePC := by cases r <;> exact ⟨rfl,rfl⟩

set_option maxHeartbeats 900000 in
theorem install_block (h : Active c s) (space : InstallSpace c s) (pc : s.pc = sitePC c.base 48) :
    Block c.base 48 11 (installState s) installInstr := by
  refine ⟨by decide,pc,h.live,?_,installCode,install_eval c.base s space h.aligned,?_⟩
  · rintro ⟨n,hn⟩
    rcases installCases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.loans.idle.image
    · exact space.threadOK.loans.idle.image
    · exact space.threadOK.loans.idle.image
    · exact space.clearOK.loans.idle.image
    · exact space.clearOK.loans.idle.image
    · exact space.pairOK.loans.idle.image
    · exact space.pairOK.loans.idle.image
    · exact space.savedOK.loans.idle.image
    · exact space.savedOK.loans.idle.image
    · exact space.headOK.loans.idle.image
    · exact space.headOK.loans.idle.image
  · rintro ⟨n,hn⟩
    rcases installCases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals change Advances _ _
    all_goals simp only [installState,Nat.reduceAdd,installComplete,installLoaded,installWriteHead,
      installHead,installSaveOld,installOld,installPair,installArg,installClear,installCallback,
      installThread,Discv5.Bucket.ARM64.savePair]
    all_goals solve | apply advances_store | apply advances_reg | apply advances_word

end Timer

end Discv5.ShellReceive.MacOS.ARM64
