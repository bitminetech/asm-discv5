import ImportedProofs.Secp256k1Sign.DatagramRouteRunRISCV64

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

open Discv5.RecordChange.RISCV64 (exitState WrapperReturnABI)

def Runtime.returnPath (r : Runtime layout ordinary) (tick : Nat)
    (m : RegisterMachine) (s : CPU) (n : RegisterMachine) : Handler → Prop
  | .message => r.localRun tick m s .afterMessage n
  | .whoareyou => r.localRun tick m s .afterChallenge n
  | .handshake => n = m

theorem Running.return_path (h : Running r m s) (tick : Nat)
    (handler : Handler) (pc : s.pc = Discv5.OnDatagram.RISCV64.resume r.initial.pc handler) :
    ∃ n, r.returnPath tick m s n handler ∧ Running r n (rejoin handler s) ∧
      (rejoin handler s).pc = r.initial.pc+192 ∧ (rejoin handler s).mem = s.mem ∧
      (rejoin handler s).reg 2 = s.reg 2 := by
  have done : ∃ n, r.returnPath tick m s n handler ∧ Running r n (rejoin handler s) := by
    cases handler with
    | message => exact h.block tick .afterMessage pc (by simp [Segment.operands])
    | whoareyou => exact h.block tick .afterChallenge pc (by simp [Segment.operands])
    | handshake => exact ⟨m,rfl,h⟩
  obtain ⟨n,steps,ready⟩ := done
  refine ⟨n,steps,ready,?_⟩
  rw [rejoin_effect _ _ _ pc]
  exact ⟨rfl,rfl,rfl⟩

theorem Running.finish (h : Running r m s) (tick : Nat)
    (pc : s.pc = r.initial.pc+192) (top : s.reg 2 = frameSP r.initial)
    (saved : ∀ j < 104, s.mem.read8 (frameSP r.initial + BitVec.ofNat 64 j) =
      (saveFrame r.initial).read8 (frameSP r.initial + BitVec.ofNat 64 j))
    (even : r.initial.reg 1 &&& ~~~(1#64) = r.initial.reg 1)
    (ok : SafeOperands s .exit) :
    ∃ n, r.localRun tick m s .exit n ∧ Running r n (exitState s) ∧
      WrapperReturnABI r.initial (exitState s) ∧ (exitState s).mem = s.mem := by
  have opened := open_frame r.initial
  obtain ⟨n,path,ready⟩ := h.block tick .exit pc ok
  refine ⟨n,path,ready,restore opened ?_ (top.trans opened.stack.symm) h.gp h.tp even⟩
  rw [opened.memory,opened.stack]
  exact saved

end Discv5.OnDatagram.RISCV64
