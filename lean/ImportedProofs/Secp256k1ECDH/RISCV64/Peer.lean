import ImportedProofs.Secp256k1ECDH.RISCV64.LiftReturn

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants)
open Secp256k1LiftX (liftX montgomeryPoint)
open Secp256k1LiftX.RISCV64 (outputPoint stackAt outputAt stepBound fetchRegion)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def peerPoint (s : CPU) := liftX (inputTag s) (inputX s)
def gate : Op := scalar (.branch .ne 10 0 0x2c4#64) 4

structure PeerReady (s u : CPU) : Prop where
  pc : u.pc = s.pc + (if (peerPoint s).isSome then 0x2c#64 else 0x2ec#64)
  stack : u.reg 2 = s.reg 2 - 400#64
  scalarKey : u.reg 9 = s.reg 11
  dest : u.reg 18 = s.reg 12
  code : u.reg 10 = if (peerPoint s).isSome then 0#64 else 5#64
  value : ∀ q, peerPoint s = some q → outputPoint (liftState s) u = montgomeryPoint q
  frame : ∀ p, ¬ (stackAt (liftState s)).Contains p → ¬ (outputAt (liftState s)).Contains p →
    u.mem.cells p = (liftState s).mem.cells p

def PeerTrace (s u : CPU) (events : List (List Access)) : Prop :=
  ∃ t before, LiftReturned s t ∧ LiftTrace s t before ∧ events = before ++ observations [gate] t ∧
    u = gate.step t

private theorem ready {s t : CPU} (result : LiftReturned s t) : PeerReady s (gate.step t) := by
  have branch : (gate.step t).pc = t.pc + (if t.reg 10 = 0#64 then 4#64 else 0x2c4#64) ∧
      (gate.step t).regs = t.regs ∧ (gate.step t).mem = t.mem := reject_effect t
  have same (r : Crypto.RISCV64.Reg) : (gate.step t).reg r = t.reg r := by
    unfold CPU.reg
    rw [branch.2.1]
  refine ⟨?_, (same _).trans result.sp, (same _).trans result.scalarKey,
    (same _).trans result.savedOutput, (same _).trans result.status, ?_, ?_⟩
  · rw [branch.1, result.status, result.pc, peerPoint]
    cases liftX (inputTag s) (inputX s) <;> simp [BitVec.add_assoc]
  · intro q valid
    unfold outputPoint
    rw [branch.2.2]
    exact result.point q valid
  · intro p outside away
    rw [branch.2.2]
    exact result.frame p outside away

theorem Entry.peer {s : CPU} (h : Entry s) (table : LiftTable s)
    (fetch : ∀ r, s.mem.canExec (fetchRegion (s.pc + 0x16f0#64) r).base
      (fetchRegion (s.pc + 0x16f0#64) r).bytes = true) :
    ∃ u events, Replay (images s.pc) s events u ∧ PeerReady s u ∧
      events.length ≤ stepBound + 20 ∧ PeerTrace s u events := by
  obtain ⟨t, before, path, result, bound, trace⟩ := h.lift_return table fetch
  have grants : DataGrants [gate] t := by repeat' constructor
  have branch := wrapper_replay (wrapper_paths s.pc).2.2 result.pc
    (path.keeps_code h.loaded) (path.keeps_exec (h.executable .wrapper)) grants
  refine ⟨_, _, path.append branch, ready result, ?_, t, before, result, trace, rfl, rfl⟩
  rw [List.length_append]
  change before.length + 1 ≤ stepBound + 20
  omega

end Discv5.Imported.Secp256k1ECDH.RISCV64
