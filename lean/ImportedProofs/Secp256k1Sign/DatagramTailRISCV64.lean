import ImportedProofs.Secp256k1Sign.DatagramFinishRISCV64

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

open Discv5.RecordBuild.RISCV64 (wrapperObservations)

variable {h : Handler}

def Runtime.exitTick (r : Runtime layout ordinary) (tick : Nat) : Handler → Nat
  | .message => tick + r.width .afterMessage
  | .whoareyou => tick + r.width .afterChallenge
  | .handshake => tick

structure Tail (r : Runtime layout ordinary) (h : Handler) (m : RegisterMachine) (s : CPU) : Prop where
  run : Running r m s
  pc : s.pc = resume r.initial.pc h
  stack : s.reg 2 = frameSP r.initial
  saved : ∀ j < 104, s.mem.read8 (frameSP r.initial + BitVec.ofNat 64 j) =
      (saveFrame r.initial).read8 (frameSP r.initial + BitVec.ofNat 64 j)
  read : SafeOperands (rejoin h s) .exit

theorem Tail.close (a : Tail r h m s) (tick : Nat)
    (even : r.initial.reg 1 &&& ~~~(1#64) = r.initial.reg 1) :
    let t := rejoin h s
    ∃ n z, r.returnPath tick m s n h ∧ r.localRun (r.exitTick tick h) n t .exit z ∧
      Running r z (exitState t) ∧ WrapperReturnABI r.initial (exitState t) ∧
      (exitState t).mem = s.mem := by
  obtain ⟨n,path,run,ip,mem,stack⟩ := a.run.return_path tick h a.pc
  obtain ⟨z,done,last,abi,keep⟩ := run.finish (r.exitTick tick h) ip
    (stack.trans a.stack) (by rw [mem];exact a.saved) even a.read
  exact ⟨n,z,path,done,last,abi,keep.trans mem⟩

def tailEvents (l : LinkLayout) (h : Handler) (s : CPU) :=
  (match h with
    | .message => wrapperObservations s (block l .afterMessage)
    | .whoareyou => wrapperObservations s (block l .afterChallenge)
    | .handshake => [],
   wrapperObservations (rejoin h s) (block l .exit))

theorem Tail.public {r' : Runtime layout ordinary} (a : Tail r h m s) (c : Tail r' h n t)
    (pc : r.initial.pc = r'.initial.pc) (stack : frameSP r.initial = frameSP r'.initial)
    (l : LinkLayout) : tailEvents l h s = tailEvents l h t := by
  have ip : s.pc = t.pc := by rw [a.pc,c.pc,pc]
  have top : s.reg 2 = t.reg 2 := a.stack.trans (stack.trans c.stack.symm)
  have ep : (rejoin h s).pc = (rejoin h t).pc := by
    rw [rejoin_effect _ _ _ a.pc,rejoin_effect _ _ _ c.pc,pc]
  have sp : (rejoin h s).reg 2 = (rejoin h t).reg 2 := by
    rw [rejoin_effect _ _ _ a.pc,rejoin_effect _ _ _ c.pc]
    exact top
  have done := Segment.public .exit l ep sp
  simp only [Segment.part] at done
  unfold tailEvents
  rw [done]
  cases h with
  | message => exact congrArg (fun e => (e,_)) (Segment.public .afterMessage l ip trivial)
  | whoareyou => exact congrArg (fun e => (e,_)) (Segment.public .afterChallenge l ip trivial)
  | handshake => rfl

end Discv5.OnDatagram.RISCV64
