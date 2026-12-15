import Proofs.Discv5ShellReceiveMacOSArm64SelectedReadStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Zero.ARM64 (fill)
variable {p : Address} {x y : BitVec 32} {old : CancelState} {q : Queue}

variable {m : Memory} {origin due : Nat}

theorem select_success_stage (h : Active c s) (pc : s.pc = sitePC c.base 132)
    (sign : (s.readReg .W32 .x0).getLsbD 31 = false) (access : AccessSet c s p x y)
    (socket timer : Bool) (memory : s.mem = m.writeBytes p (selectedBytes x y socket timer))
    (current : LoadedAt c s l) (area : LoadArea watch c) (heap : BitmapArea watch c p x y) :
    ∃ tr t, tr.length = 8 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      Frame s t ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.pc = sitePC c.base 147 ∧ t.readReg32 (.gpr 22) = (if socket then 1 else 0) ∧
      Stage watch c s t l l 8 [] := by
  have step := select_sign h pc
  rw [sign,if_neg (by decide : ¬false = true)] at step
  let v := s.setPC (sitePC c.base 133)
  have f : Frame s v := ⟨rfl,Kept.of_regs rfl,rfl⟩
  have lead := Stage.silent step current area f.memory rfl (by
    intro o m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,rfl⟩)
  obtain ⟨front,w,k,run,live,site,g,err,fd,word,middle⟩ :=
    read_selected_stage (h.keep f h.live) rfl access.slot access.ptr access.read access.fd
      (access.space.word_read (x_fit x y)) lead.loaded area heap
  obtain ⟨tail,t,j,path,act,dest,d,code,result,last⟩ :=
    test_selected_stage live site middle.loaded area
  have evidence : (readSet v.mem p (x.toNat/32)).getLsbD (x.toNat%32) = socket := by
    rw [f.memory,memory]
    exact copied_select_socket_word m p _ _ _ _ access.separate (bitmap_limit x y)
  rw [fd,word,evidence] at result
  exact ⟨_,t,by simp [k,j],(step.append run).append path,act,(f.trans g).trans d,
    code.trans err,dest,result,(lead.append middle).append last⟩

theorem select_route_stage (h : Active c s) (pc : s.pc = sitePC c.base 132)
    (zero : s.readReg64 (.gpr 22) = 0) (access : AccessSet c s p x y)
    (r : SelectCompletion due origin) (out : SelectOutput r) (value : s.readReg64 .x0 = out.value)
    (mem : s.mem = selectedMem c m p x y r)
    (current : LoadedAt c s l) (area : LoadArea watch c) (heap : BitmapArea watch c p x y) :
    ∃ tr t, tr.length ≤ 8 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      Frame s t ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ SelectRoute c t r ∧
      Stage watch c s t l l 8 [] := by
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
      rfl,⟨rfl,clear,?_⟩,?_⟩
    · change s.mem.read32 _ = _
      rw [mem]; exact read_errno_write ..
    · exact (Stage.silent step current area rfl rfl (by
        intro o m
        obtain rfl := List.mem_singleton.mp m
        exact ⟨rfl,rfl⟩)).widen (by simp)
  | socket timer =>
    have sign : (s.readReg .W32 .x0).getLsbD 31 = false := by
      rw [low,← Option.some.inj word]
      cases timer <;> decide
    obtain ⟨tr,t,k,path,act,f,e,d,b,stage⟩ := select_success_stage h pc sign access true timer (m := m) mem current area heap
    exact ⟨tr,t,by omega,path,act,f,e,⟨d,b⟩,stage⟩
  | queue =>
    have sign : (s.readReg .W32 .x0).getLsbD 31 = false := by
      rw [low,← Option.some.inj word];decide
    obtain ⟨tr,t,k,path,act,f,e,d,b,stage⟩ := select_success_stage h pc sign access false true (m := m) mem current area heap
    exact ⟨tr,t,by omega,path,act,f,e,⟨d,b⟩,stage⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
