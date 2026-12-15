import Proofs.Discv5ShellReceiveMacOSArm64HandlerEdits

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


theorem registration_arrival (a : Area c) (x : WritePoint c s 60)
    (fd : s.mem.canRead (c.sp+208) 4 = true)
    (current : LoadedAt c s l) (area : LoadArea watch c) (abi : ABICompletion) :
    let writes := (l.advance c Service.installTimer.image).writes
    ∃ xs dest, xs.length ≤ 29 ∧ dest.pc = c.exports (NativeService.common .armQueue).symbol ∧
      request (.common .armQueue) dest = timerRequest c (s.mem.read32 (c.sp+208)) ∧
      dest.mem = Binding.overlay writes (timerRecord s.mem c.sp (s.readReg64 (.gpr 24))) ∧
      Binding.Supported (c.base-Linked.base) c.sp writes ∧
      Binding.Run c.base c.stop l.binder c.exports (changeBytes l.writes s) xs
        (l.events c Service.installTimer.image) dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ l.events c Service.installTimer.image, SafeBoundary watch c.base e) := by
  obtain ⟨front,u,run,n,y,args,mem,saved,kept⟩ := prepare a x fd
  have prep := prepare_stage a x fd run n mem current area
  obtain ⟨xs,dest,len,pc,arg,eq,path⟩ :=
    prep.arrive area y.active y.pc Service.installTimer args abi
  rw [mem] at eq
  exact ⟨xs,dest,len,pc,arg,eq,prep.loaded.support_after Service.installTimer,path⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
