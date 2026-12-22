import ImportedProofs.Secp256k1Sign.StepKeyFrameARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open OwnedKey.ARM64 (Entry Completed Access stack)

structure KeyRun (l : LinkLayout) (base : Word) (s u : State) (n : Nat)
    (trace : List Access) : Prop where
  entry : Entry (keyEntry l base s)
  done : Completed (keyEntry l base s) u trace
  region : ∀ i < n, ¬(stack (keyEntry l base s)).Contains (position s + BitVec.ofNat 64 i)

theorem key_run {l : LinkLayout} {base : Word} {s u : State} {n len : Nat}
    {trace : List Access} {q : Word} (h : KeyRun l base s u n trace)
    (key : s.readReg64 .x0 = q) (length : s.readReg64 .x1 = BitVec.ofNat 64 len)
    (fits : len < 2^64) :
    let t := keyResume u
    t.pc = base + (if (Probe.owned q len).accepts s.mem.read8 then 444 else 680) ∧
    t.readReg64 .x0 = 3 ∧ Retained s t n := by
  obtain ⟨ip,err,_⟩ := owned_return l base s u q len key length fits h.entry h.done
  have keep := key_frame l base s u n h.entry h.done h.region
  have endFrame := (key_path u base h.done.2.1).2.2
  exact ⟨ip,err,keep.trans (endFrame.retain n)⟩

end Discv5.Step.ARM64
