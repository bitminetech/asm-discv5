import ImportedProofs.Secp256k1Sign.DatagramBackRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n o z : RegisterMachine} {s t : CPU}
  {xs ys : List Copy.RISCV64.Access}


variable {ordinary : Addr → Prop} {r : Runtime layout ordinary}

attribute [local irreducible] Arm64.Memory.read64 Arm64.Memory.write64

def Runtime.selectRun (r : Runtime layout ordinary) (tick : Nat)
    (m : RegisterMachine) (s : CPU) (n : RegisterMachine) :=
  ∃ o, r.localRun tick m s .message o ∧
    (if flag s = 0 then n = o else
      r.localRun (tick + r.width .message) o (applyArgs resetArgs s) .challenge n)

theorem Running.select (h : Running r m s) (tick : Nat)
    (ip : s.pc = r.initial.pc+132) (ok : SafeOperands s .message) :
    ∃ n, r.selectRun tick m s n ∧ Running r n (routed s) := by
  obtain ⟨o,reset,ready⟩ := h.block tick .message ip ok
  by_cases hit : flag s = 0
  · exact ⟨o,⟨o,reset,by rw [if_pos hit]⟩,by simp only [routed,if_pos hit];exact ready⟩
  · have next := (message_effect s _ ip).1
    rw [if_neg hit] at next
    obtain ⟨n,test,done⟩ := ready.block (tick+r.width .message) .challenge next
      (by simp [Segment.operands])
    exact ⟨n,⟨o,reset,by rw [if_neg hit];exact test⟩,
      by simp only [routed,if_neg hit];exact done⟩

def Runtime.routeRun (r : Runtime layout ordinary) (tick : Nat)
    (m : RegisterMachine) (s : CPU) (n : RegisterMachine) :=
  ∃ o, r.localRun tick m s .status o ∧
    (if s.reg 10#5 = 0#64 then r.selectRun (tick + r.width .status) o (statusTest.step s) n else n = o)

def Runtime.handlerTick (r : Runtime layout ordinary) (tick : Nat) (s : CPU) :=
  tick + r.width .status + r.width .message +
    if flag (statusTest.step s) = 0 then 0 else r.width .challenge

theorem Running.route (h : Running r m s) (tick : Nat)
    (ip : s.pc = r.initial.pc+130) (ok : s.reg 10#5 = 0#64 → SafeOperands (statusTest.step s) .message) :
    ∃ n, r.routeRun tick m s n ∧ Running r n (decideRoute s) := by
  obtain ⟨o,test,ready⟩ := h.block tick .status ip (by simp [Segment.operands])
  have check : Running r o (statusTest.step s) := ready
  by_cases hit : s.reg 10#5 = 0#64
  · have next : (statusTest.step s).pc = r.initial.pc+132 := by
      rw [status_check s _ ip,if_pos hit]
    obtain ⟨n,steps,done⟩ := check.select (tick + r.width .status) next (ok hit)
    exact ⟨n,⟨o,test,by rw [if_pos hit];exact steps⟩,
      by simp only [decideRoute,if_pos hit];exact done⟩
  · exact ⟨o,⟨o,test,by rw [if_neg hit]⟩,by simp only [decideRoute,if_neg hit];exact check⟩

theorem Selected.dispatch {sp : Word} {d : Delivery} (a : Selected r.initial.pc sp b i s t)
    (h : Running r m t) (tick : Nat) (yes : reference i = some d) :
    ∃ n, r.callRun tick m d.destination.edge n ∧
      Running r n (dispatchTo r.link r.initial.pc d.destination t) := by
  have pc := a.pc
  rw [nextBlock,yes] at pc
  exact h.call tick d.destination.edge pc

end Discv5.OnDatagram.RISCV64
