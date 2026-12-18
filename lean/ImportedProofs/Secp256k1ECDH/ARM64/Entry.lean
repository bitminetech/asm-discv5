import ImportedProofs.Secp256k1ECDH.ARM64.Dispatch

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem)

def liftSite (s : State) := runDecoded openFrame s
def liftState (s : State) := execute liftBranch (liftSite s)

structure LiftArguments (s t : State) : Prop where
  pc : t.pc = liftBase s.pc
  link : t.readReg64 .lr = s.pc + 56#64
  sp : t.sp = s.sp - 384#64
  peer : t.readReg64 .x1 = s.readReg64 .x0
  work : t.readReg64 .x0 = t.sp + 32#64
  scalar : t.readReg64 .x19 = s.readReg64 .x1
  dest : t.readReg64 .x20 = s.readReg64 .x2
  memory : t.mem = frameMem s 96
  live : t.status = .Running

private theorem call_ready {s t : State} (live : s.status = .Running) (entered : OpenFrame s t) :
    LiftArguments s (execute liftBranch t) := by
  have site : t.pc = s.pc + BitVec.ofNat 64 liftCall := entered.pc
  have step := lift_branch s.pc _ site
  refine ⟨step.1, step.2.1, step.2.2.2.trans entered.stack, ?_, ?_, ?_, ?_,
    step.2.2.1.trans entered.mem, entered.live.trans live⟩
  · exact entered.peer
  · exact entered.buffer.trans (congrArg (· + 32#64) (step.2.2.2.trans entered.stack).symm)
  · exact entered.scalar
  · exact entered.destination

set_option maxHeartbeats 1000000 in
theorem lift_prefix {s : State}
    (loaded : (program s.pc).CodeLoaded s.mem) (live : s.status = .Running)
    (aligned : s.spAligned = true)
    (spilled : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    LiftArguments s (liftState s) ∧
    LinkedExecution (images s.pc) s
      (decodedEvents openFrame s ++ [instructionObservation liftBranch (liftSite s)]) (liftState s) := by
  have entered : OpenFrame s (liftSite s) := open_frame s aligned spilled writes
  have ready := entered.live.trans live
  have before := wrapper_fragment (base := s.pc) front_code.1 (BitVec.add_zero _).symm loaded ready
  have site : (liftSite s).pc = s.pc + BitVec.ofNat 64 liftCall := entered.pc
  have result := call_ready live entered
  refine ⟨result, ?_⟩
  exact before.append (wrapper_one site (by decide) call_decoding.1 (before.keeps_code loaded)
      (.call 0x9dc#64) ready result.live)

end Discv5.Imported.Secp256k1ECDH.ARM64
