import Proofs.Discv5ShellReceiveMacOSArm64BlockRun

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

/-- The wrapper keeps the context, deadline pointer and event in X19-X21. -/
structure Kept (s t : State) : Prop where
  socket : t.regs.read 19 = s.regs.read 19
  deadline : t.regs.read 20 = s.regs.read 20
  event : t.regs.read 21 = s.regs.read 21

theorem Kept.trans {s u t : State} (left : Kept s u) (right : Kept u t) : Kept s t :=
  ⟨right.socket.trans left.socket, right.deadline.trans left.deadline, right.event.trans left.event⟩

theorem Kept.of_regs {s t : State} (regs : t.regs = s.regs) : Kept s t :=
  ⟨by rw [regs], by rw [regs], by rw [regs]⟩

end Discv5.ShellReceive.MacOS.ARM64
