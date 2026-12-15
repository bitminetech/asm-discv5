import Proofs.Discv5ShellReceiveMacOSArm64CallAccess
import Proofs.Discv5ShellReceiveMacOSExternalSeries

namespace Discv5.ShellReceive.MacOS.ARM64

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

variable {s t : State} {api : Address} {exports : String → Address}
    {tr : Trace} {actions : List Action} {process : ProcessView} {samples : ClockSamples}

def timebaseTrace (s : State) := guardTrace s ++ trampolineTrace (s.pc-Linked.base) timebaseImport

theorem Execution.timebase (h : Execution s exports api samples tr actions t)
    (e : WaitLoans s api exports process) (layout : ExportLayout s.pc exports)
    (last : ExternalPC s.pc t.pc) :
    ∃ v rest, tr.body = timebaseTrace s ++ rest ∧
      ScaleLoans s.pc (s.readReg64 .lr) (s.readReg64 .x2) exports process v ∧
      v.sp = savedBase s ∧
      let u := atTimebase s.pc exports (timebaseArgs v)
      u.pc = exports NativeService.timebase.symbol ∧
      request .timebase u = .timebase (savedBase s + 216) ∧
      u.readReg64 .lr = sitePC s.pc 13 ∧
      Starts s api samples tr (timebaseTrace s) u ∧
      Replay s.pc (s.readReg64 .lr) exports u rest actions t := by
  obtain ⟨v,tail,eq,loans,pc,live,stack,_,_,⟨_,now,lead⟩,run⟩ := h.guard e layout last
  have member : timebaseImport ∈ armImages := List.getElem_mem (by decide : 0 < armImages.length)
  have call : (timebaseArgs v).pc = s.pc + BitVec.ofNat 64 timebaseImport.callOffset := by
    change v.pc + 4 + 4 + 4 = s.pc + 48#64
    rw [pc]
    simp [sitePC,BitVec.add_assoc]
  have ready := invocation_ready (s := timebaseArgs v) member loans.frame.imports loans.slide call live
  have stub := trampoline_exact (base := s.pc) ready.executable ready.pointer member ready.live loans.slide ready.pc
  obtain ⟨rest,cut,back⟩ := Series.localPrefix (replay_rules layout) run last.outside (stub.block member)
  refine ⟨v,rest,?_,loans,stack,rfl,?_,?_,⟨_,now,lead.append (stub.block member)⟩,back⟩
  · rw [eq,cut,timebaseTrace,List.append_assoc]
  · change Request.timebase (v.sp+216) = _
    rw [stack]
  · change (timebaseArgs v).pc + 4 = _
    rw [call]
    change s.pc + 48#64 + 4 = s.pc + 52#64
    rw [BitVec.add_assoc]
    rfl

theorem timebase_access {a : Address} (h : BeforeWait s a)
    (imports : Binding.StubApart (s.pc-Linked.base) timebaseImport a) :
    ∀ o ∈ timebaseTrace s, Independent a o := by
  intro o mem
  exact (List.mem_append.mp mem).elim (h.guard o) (imports.safe o)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
