import Proofs.Discv5ShellReceiveMacOSArm64SelectRead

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

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

open Discv5.ShellReceive.MacOS.X86_64 (selectByte)

def selectSign : Instr := .tbz .W32 true .x0 31 48

theorem select_sign (h : Active c s) (pc : s.pc = sitePC c.base 132) :
    Segment c.base c.stop s [observe selectSign s]
      (s.setPC (sitePC c.base (if (s.readReg .W32 .x0).getLsbD 31 then 144 else 133))) := by
  have path := h.step pc selectSign (by decide) (by decide +kernel)
  have effect : (linkedProgram c.base).evalInst selectSign s =
      if (s.readReg .W32 .x0).getLsbD 31 then s.setPC (s.pc + 48) else s.advancePC := by
    simp [selectSign,Program.evalInst,execInstWithSvc,State.readReg,State.readReg32,
      BitVec.zeroExtend,BitVec.truncate]
  rw [effect] at path
  split <;> rename_i sign
  · rw [if_pos sign,pc] at path
    simpa [sitePC,BitVec.add_assoc] using path
  · rw [if_neg sign] at path
    exact (show s.advancePC = s.setPC (sitePC c.base 133) from congrArg s.setPC (advance pc)) ▸ path

structure AccessSet (c : Context) (s : State) (p : Address) (x y : BitVec 32) : Prop where
  space : SetSpace c s.mem p x y
  slot : s.mem.canRead (c.sp+264) 8 = true
  ptr : s.mem.read64 (c.sp+264) = p
  read : s.mem.canRead (c.sp+200) 4 = true
  fd : s.mem.read32 (c.sp+200) = x
  separate : x.toNat ≠ y.toNat

theorem select_success (h : Active c s) (pc : s.pc = sitePC c.base 132)
    (sign : (s.readReg .W32 .x0).getLsbD 31 = false) (access : AccessSet c s p x y)
    (socket timer : Bool) (memory : s.mem = m.writeBytes p (selectedBytes x y socket timer)) :
    ∃ tr t, tr.length = 8 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      Frame s t ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.pc = sitePC c.base 147 ∧ t.readReg32 (.gpr 22) = if socket then 1 else 0 := by
  have step := select_sign h pc
  rw [sign,if_neg (by decide : ¬false = true)] at step
  let v := s.setPC (sitePC c.base 133)
  have f : Frame s v := ⟨rfl,Kept.of_regs rfl,rfl⟩
  obtain ⟨front,w,k,run,live,site,g,err,fd,word⟩ :=
    read_selected (h.keep f h.live) rfl access.slot access.ptr access.read access.fd
      (access.space.word_read (x_fit x y))
  obtain ⟨tail,t,j,path,act,dest,d,code,result⟩ := test_selected live site
  have evidence : (readSet v.mem p (x.toNat/32)).getLsbD (x.toNat%32) = socket := by
    rw [f.memory,memory]
    exact copied_select_socket_word m p _ _ _ _ access.separate (bitmap_limit x y)
  rw [fd,word,evidence] at result
  exact ⟨_,t,by simp [k,j],(step.append run).append path,act,(f.trans g).trans d,
    code.trans err,dest,result⟩

def SelectRoute (c : Context) (t : State) : SelectCompletion due origin → Prop
  | .error err _ => t.pc = sitePC c.base 144 ∧ t.readReg32 (.gpr 22) = 0 ∧
      t.mem.read32 c.process.errnoAddress = err.toBitVec
  | .socket _ => t.pc = sitePC c.base 147 ∧ t.readReg32 (.gpr 22) = 1
  | .queue .. => t.pc = sitePC c.base 147 ∧ t.readReg32 (.gpr 22) = 0
  | .allocationError .. | .pending | .canceled => False

theorem select_route (h : Active c s) (pc : s.pc = sitePC c.base 132)
    (zero : s.readReg64 (.gpr 22) = 0) (access : AccessSet c s p x y)
    (r : SelectCompletion due origin) (out : SelectOutput r) (value : s.readReg64 .x0 = out.value)
    (mem : s.mem = selectedMem c m p x y r) :
    ∃ tr t, tr.length ≤ 8 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      Frame s t ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ SelectRoute c t r := by
  have low : s.readReg .W32 .x0 = (out.value.truncate 32).zeroExtend 64 := by rw [← value]; rfl
  have word := out.low
  cases r with
  | pending | canceled | allocationError => cases word
  | error err _ =>
    have sign : (s.readReg .W32 .x0).getLsbD 31 = true := by
      rw [low,← Option.some.inj word]; decide
    have step := select_sign h pc
    rw [sign,if_pos rfl] at step
    have clear : s.readReg32 (.gpr 22) = 0 := by rw [State.readReg32,zero];rfl
    refine ⟨_,_,by simp,step,h.keep ⟨rfl,Kept.of_regs rfl,rfl⟩ h.live,⟨rfl,Kept.of_regs rfl,rfl⟩,
      rfl,rfl,clear,?_⟩
    change s.mem.read32 _ = _
    rw [mem]; exact read_errno_write ..
  | socket timer =>
    have sign : (s.readReg .W32 .x0).getLsbD 31 = false := by
      rw [low,← Option.some.inj word]
      cases timer <;> decide
    obtain ⟨tr,t,k,path,act,f,e,d,b⟩ := select_success h pc sign access true timer (m := m) mem
    exact ⟨tr,t,by omega,path,act,f,e,d,b⟩
  | queue =>
    have sign : (s.readReg .W32 .x0).getLsbD 31 = false := by
      rw [low,← Option.some.inj word];decide
    obtain ⟨tr,t,k,path,act,f,e,d,b⟩ := select_success h pc sign access false true (m := m) mem
    exact ⟨tr,t,by omega,path,act,f,e,d,b⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
