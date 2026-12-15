import Proofs.Discv5ShellReceiveMacOSArm64InvocationTrace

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

theorem stub_trace {base stop : Address} {exports : String → Address} {i : Image (BitVec 32)}
    {s : State} {xs : List Observation} (member : i ∈ armImages)
    (ready : Binding.Ready (base-Linked.base) (exports i.symbol) i s)
    (outside : ExternalPC base (exports i.symbol))
    (run : ImportedExec base (base-Linked.base) i s xs (atPlatform i exports s)) :
    xs = trampolineTrace (base-Linked.base) i := by
  have known := trampoline_exact (base := base) ready.executable ready.pointer member
    ready.live ready.aligned ready.pc
  exact (LinkedRun.unique (run.block (stop := stop) member) (known.block member) outside outside).1

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation}

theorem Invocation.trace_exact (run : Invocation c site s arg abi r tr t)
    (active : Active c s) (layout : ExportLayout c.base c.exports) :
    tr = trampolineTrace (c.base-Linked.base) site.image := by
  have pc : s.pc = c.base + BitVec.ofNat 64 site.image.callOffset := by
    rw [site.offset]
    exact run.start
  have ready := invocation_ready site.member active.loans.imports active.slide pc active.live
  have symbol : c.exports site.image.symbol = c.exports op.symbol := run.run.target
  exact stub_trace (stop := c.stop) site.member ready (by rw [symbol]; exact layout op) run.run.stub

theorem Invocation.access {a : Address} (run : Invocation c site s arg abi r tr t)
    (active : Active c s) (layout : ExportLayout c.base c.exports)
    (code : ∀ j : Slot, Apart a (sitePC c.base j.val) 4)
    (imports : ∀ i ∈ armImages, Binding.StubApart (c.base-Linked.base) i a) :
    ∀ o ∈ observe (invocationInstruction site.image) s :: tr, Independent a o := by
  rw [run.trace_exact active layout,invocation_no_data,run.start]
  intro o mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact ⟨code ⟨n,site.fits⟩,by simp,by simp⟩
  · exact (imports _ site.member).safe o m

end Timer

end Discv5.ShellReceive.MacOS.ARM64
