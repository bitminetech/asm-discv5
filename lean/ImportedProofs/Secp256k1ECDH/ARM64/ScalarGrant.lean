import ImportedProofs.Secp256k1ECDH.ARM64.ScalarInputs

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (Word LinkedExecution)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.Kzg.FrFromDigest (digestWords)
open Secp256k1PublicKey (validScalar)
open Secp256k1LiftX (montgomeryPoint)
open Secp256k1LiftX.ARM64 (returnedPoint wrapperScope)

def scalarWords (s : State) := digestWords s.mem (s.readReg64 .x1)

structure Validated (s t : State) : Prop where
  pc : t.pc = s.pc + (if validScalar (scalarWords s).value then 0x88#64 else 0xec#64)
  sp : t.sp = s.sp - 384#64
  active : t.status = .Running
  status : t.readReg64 .x0 = 4#64
  key : limbs t = scalarWords s
  dest : t.readReg64 .x20 = s.readReg64 .x2
  point : ∀ q, peerPoint s = some q → returnedPoint (liftState s) t = montgomeryPoint q
  frame : ∀ p, ¬ (wrapperScope (liftState s)).exclusive p →
    t.mem.cells p = (frameMem s 96#64).cells p

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem Entry.validate {s u : State} {events : List InstructionObservation}
    (h : Entry s) (r : PeerReady s u) (path : LinkedExecution (images s.pc) s events u)
    (peer : (peerPoint s).isSome = true)
    (order : readLimbs s.mem (s.pc + BitVec.ofNat 64 orderOffset) = orderLimbs) :
    ∃ t, LinkedExecution (images s.pc) s (events ++ scalarEvents u) t ∧
      (scalarEvents u).length = 19 ∧ Validated s t ∧ t.mem = u.mem := by
  have pc : u.pc = s.pc + 0x3c#64 := by rw [r.pc, if_pos peer]
  obtain ⟨run, count, checked⟩ := scalar_replay u (h.scalarMemory r path order) pc r.live
    (path.keeps_code (h.code .wrapper))
  refine ⟨_, path.append run, count, ⟨?_, checked.stack.trans r.stack, checked.live,
    checked.code, checked.scalar.trans (r.key h), checked.output.trans r.dest, ?_, ?_⟩, checked.memory⟩
  · rw [checked.pc, r.key h, scalarWords]
  · intro q valid
    have preserve (t v : State) (same : t.mem = v.mem) :
        returnedPoint (liftState s) t = returnedPoint (liftState s) v := by
      cases t
      cases v
      cases same
      rfl
    exact (preserve _ u checked.memory).trans (r.value q valid)
  · intro p outside
    rw [checked.memory]
    exact r.frame p outside

end Discv5.Imported.Secp256k1ECDH.ARM64
