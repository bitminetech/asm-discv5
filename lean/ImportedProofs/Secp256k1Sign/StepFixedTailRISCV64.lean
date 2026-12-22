import ImportedProofs.Secp256k1Sign.StepFixedScanRISCV64
import ImportedProofs.Secp256k1Sign.StepFixedCallRISCV64
import ImportedProofs.Secp256k1Sign.StepWorkRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open Discv5.Init.RISCV64 (Globals)
variable {u v z y : CPU}

open Discv5.PacketEncode.RISCV64 (fixedRegs)
open Discv5.Wakeup.RISCV64 (Entry Completed saved_values target_even completed_unique)
variable {root actions : Word}

theorem wake_fixed {p actual m out tr} (entry : Entry p actual m base)
    (completed : Completed base m out tr) : fixedRegs out = fixedRegs m := by
  obtain ⟨values⟩ := saved_values entry.2
  have aligned := target_even entry.2
  obtain ⟨_,_,actionTrace,t,_,body,leading,_,_,_,_,_,_,_,callee,action,_,_,trailing,_,frame,pc,_⟩ :=
    Discv5.Wakeup.RISCV64.run entry.1 entry.2 values aligned
  have done : Completed base m t ⟨_,actionTrace,body⟩ :=
    .returned leading callee.pc action trailing pc
  obtain ⟨_,_,_,unique⟩ := completed_unique entry.1 entry.2 values aligned
  have eq := (unique out tr completed).1.trans (unique t _ done).1.symm
  rw [eq]
  exact Prod.ext (frame.stable.1.registers .x3 (by decide)) (frame.stable.1.registers .x4 (by decide))

theorem TimerStage.globals (h : TimerStage l base root actions i es s t) : Globals s t := by
  obtain ⟨_,_,jump,_,_,_,_,_,_,_,_,_,_,_,permit,_,_,run,_,_,_,rfl⟩ := h
  have ret := (permit.env.complete.2 _ _ run).2.1.1
  exact jump.setup.1.globals.trans ((entry_globals l (tailEdge false) base _).trans
    (projected_fixed jump.view ret.fixed))

theorem WakeStage.globals (h : WakeStage l base root actions i s t) : Globals s t := by
  obtain ⟨_,_,jump,_,entry,_,_,_,_,_,_,run,_,_,_,_,rfl⟩ := h
  exact jump.setup.1.globals.trans ((entry_globals l (tailEdge true) base _).trans
    (projected_fixed jump.view (wake_fixed entry run)))

theorem Committed.globals {L} (h : Committed L P l base s v y z i es) : Globals s z := by
  obtain ⟨_,timer,wake⟩ := h.tail.order
  exact (h.start.globals.trans h.events.path.globals).trans (timer.globals.trans wake.globals)

end Discv5.Step.RISCV64
