import ImportedProofs.Secp256k1Sign.DatagramRouteRunARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Completed Entry)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.PacketDecode.ARM64 (stackBuffer)
open Crypto.Baseline (Region)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] runDecoded Memory.read8 Memory.read64 dispatch normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : State}
  {xs ys : List Copy.ARM64.Observation}


variable {base : Word}

def ReturnPath (l : LinkLayout) (base : Word) (s : State) : Handler → Prop
  | .message => LocalRun l base .afterMessage s
  | .whoareyou => LocalRun l base .afterChallenge s
  | .handshake => True

theorem return_path (h : Handler) (pc : s.pc = resume base h) (live : s.status = .Running)
    (code : (image l base).CodeLoaded s.mem) :
    ReturnPath l base s h ∧ (rejoin l h s).pc = base+216 ∧
      (rejoin l h s).mem = s.mem ∧ (rejoin l h s).sp = s.sp ∧ (rejoin l h s).status = .Running := by
  rw [rejoin_effect l base h s pc]
  refine ⟨?_,rfl,rfl,rfl,live⟩
  cases h with
  | message =>
    exact block_run _ .afterMessage _ _ pc code live (by rw [afterMessage l s base pc];exact live)
  | whoareyou =>
    exact block_run _ .afterChallenge _ _ pc code live (by rw [afterChallenge l s base pc];exact live)
  | handshake => trivial

theorem finish (frame : SaveAccess s) (pc : t.pc = s.pc+216) (top : t.sp = s.sp-96)
    (live : t.status = .Running) (aligned : t.sp &&& 15#64 = 0#64)
    (read : ∀ j : Fin 12, t.mem.canRead (t.sp + BitVec.ofNat 64 (8 * j.val)) 8 = true)
    (saved : RecordChange.ARM64.StackSaved s t)
    (code : (image l s.pc).CodeLoaded t.mem) :
    let z := runDecoded (block l .exit) t
    LocalRun l s.pc .exit t ∧ RecordBuild.ARM64.Returned s z ∧ z.mem = t.mem := by
  have h := open_frame s frame
  have keep : ∀ j < 96, t.mem.read8 ((runDecoded prepare s).sp + BitVec.ofNat 64 j) =
      (runDecoded prepare s).mem.read8 ((runDecoded prepare s).sp + BitVec.ofNat 64 j) := by
    rw [h.stack,h.memory]
    exact saved
  obtain ⟨abi,mem⟩ := restore l h keep (top.trans h.stack.symm) live aligned read
  exact ⟨block_run _ .exit _ _ pc code live abi.live,abi,mem⟩

end Discv5.OnDatagram.ARM64
