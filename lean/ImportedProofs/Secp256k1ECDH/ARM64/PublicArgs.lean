import ImportedProofs.Secp256k1ECDH.ARM64.PublicChild

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Secp256k1PointAdd.ARM64 (publicWalk finalKnown paired_walk)

theorem public_fragment {base : BitVec 64} {off : Nat} {ops : List Instr}
    {known : List (BitVec 5)} {ledger : List (List (BitVec 5))} {s t : State}
    (form : checkStraightLine program off ops = true) (checked : publicWalk known ops ledger = true)
    (same : PublicRegisters known s t) (pc : s.pc = base + BitVec.ofNat 64 off)
    (ls : (program base).CodeLoaded s.mem) (lt : (program base).CodeLoaded t.mem)
    (liveS : (runDecoded ops s).status = .Running) (liveT : (runDecoded ops t).status = .Running) :
    decodedEvents ops s = decodedEvents ops t ∧
      PublicRegisters (finalKnown known ledger) (runDecoded ops s) (runDecoded ops t) := by
  obtain ⟨_, runS⟩ := fragment_replay form pc ls liveS
  obtain ⟨_, runT⟩ := fragment_replay form (same.pc.symm.trans pc) lt liveT
  rw [← runS.decoded_events, ← runT.decoded_events]
  exact paired_walk runS runT same checked

set_option maxRecDepth 14000
set_option maxHeartbeats 4000000

theorem setup_public {base : BitVec 64} {s t : State}
    (pc : s.pc = base + 0x88#64) (other : t.pc = base + 0x88#64)
    (stack : s.sp = t.sp)
    (ls : (program base).CodeLoaded s.mem) (lt : (program base).CodeLoaded t.mem)
    (l : MulCall base s (mulEntry s)) (r : MulCall base t (mulEntry t)) :
    mulEvents s = mulEvents t := by
  have checked : publicWalk [] prepareMul [[15], [15], [], [], [], []] = true := by decide +kernel
  have same : PublicRegisters [] s t := ⟨pc.trans other.symm, stack, by simp⟩
  obtain ⟨args, next⟩ := public_fragment argument_code.1 checked same pc ls lt l.live r.live
  have jump : instructionObservation mulBranch (mulSite s) =
      instructionObservation mulBranch (mulSite t) := call_observation_public _ next.pc next.stack
  rw [mulEvents, mulEvents, args, jump]

theorem affine_setup_public {base : BitVec 64} {s t : State}
    (pc : s.pc = base + 0xa4#64) (other : t.pc = base + 0xa4#64)
    (stack : s.sp = t.sp)
    (ls : (program base).CodeLoaded s.mem) (lt : (program base).CodeLoaded t.mem)
    (l : AffineCall base s (affineEntry s)) (r : AffineCall base t (affineEntry t)) :
    affineEvents s = affineEvents t := by
  have checked : publicWalk [] prepareAffine [[], []] = true := by decide +kernel
  have same : PublicRegisters [] s t := ⟨pc.trans other.symm, stack, by simp⟩
  obtain ⟨args, next⟩ := public_fragment argument_code.2 checked same pc ls lt l.live r.live
  have jump : instructionObservation affineBranch (affineSite s) =
      instructionObservation affineBranch (affineSite t) := call_observation_public _ next.pc next.stack
  rw [affineEvents, affineEvents, args, jump]

end Discv5.Imported.Secp256k1ECDH.ARM64
