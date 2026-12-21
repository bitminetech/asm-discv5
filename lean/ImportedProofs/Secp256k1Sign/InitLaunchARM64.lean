import ImportedProofs.Secp256k1Sign.InitPreserveARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

set_option maxRecDepth 44000
set_option maxHeartbeats 3400000

def startCPU (s : State) := runDecoded prepare s

def Outside (s : State) (q : Address) := 96 ≤ (q - (s.sp - 96)).toNat

variable {s : State} {f : Frame} {p : LeafPlan f} {a : Config}

structure Launch (p : LeafPlan f) (s : State) (a : Config) : Prop where
  matchFrame : frame s = f
  live : s.status = .Running
  save : Discv5.Imported.Secp256k1LiftX.ARM64.SaveAccess s
  config : Slice s.mem f.config 152 a.byte
  saved : ∀ i < 152, Outside s (f.config + BitVec.ofNat 64 i)
  apart : OutsideStage p f.config 152

theorem Launch.stage (h : Launch p s a) : Staging f (startCPU s) := by
  rw [← h.matchFrame]
  exact first s h.live h.save

theorem Launch.outside (h : Launch p s a) (q : Address) (off : Outside s q) :
    (startCPU s).mem.read8 q = s.mem.read8 q := by
  rw [startCPU,(open_frame s h.save).memory]
  exact read8_of_cell _ (writeWords_outside _ _ _ 12 _ off)

theorem Launch.data (h : Launch p s a) : Slice (startCPU s).mem f.config 152 a.byte :=
  fun i hi => (h.outside _ (h.saved i hi)).trans (h.config i hi)

theorem Launch.key {g : ZeroLoan p .stage (startCPU s)} {tr u}
    (h : Launch p s a) (run : ZeroRun g 2096 u tr) :
    Slice (runDecoded keyArgs u).mem f.config 152 a.byte :=
  h.stage.config run h.apart h.data

end Discv5.Init.ARM64
