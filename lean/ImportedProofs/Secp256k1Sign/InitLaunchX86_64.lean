import ImportedProofs.Secp256k1Sign.InitPreserveX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_memory frame_saved_outside)

set_option maxRecDepth 44000
set_option maxHeartbeats 3400000

def startCPU (s : Cpu) := execute prepare s

def Outside (s : Cpu) (q : Address) := 48 ≤ (q - savedBase s).toNat

variable {s : Cpu} {f : Frame} {p : LeafPlan f} {a : Config}

structure Launch (p : LeafPlan f) (s : Cpu) (a : Config) : Prop where
  matchFrame : frame s = f
  live : s.ms = none
  df : s.flags.df = false
  config : Slice (byteView s.mem) f.config 152 a.byte
  saved : ∀ i < 152, Outside s (f.config + BitVec.ofNat 64 i)
  apart : OutsideStage p f.config 152

theorem Launch.stage (h : Launch p s a) : Staging f (startCPU s) := by
  rw [← h.matchFrame]
  exact first s h.live h.df

theorem Launch.outside (h : Launch p s a) (q : Address) (off : Outside s q) :
    (startCPU s).mem.read q = s.mem.read q := by
  rw [startCPU,(open_frame s h.live).memory,← frame_saved_memory .entry]
  exact frame_saved_outside .entry s _ off

theorem Launch.data (h : Launch p s a) : Slice (byteView (startCPU s).mem) f.config 152 a.byte :=
  fun i hi => (h.outside _ (h.saved i hi)).trans (h.config i hi)

theorem Launch.key {g : ZeroLoan p .stage (startCPU s)} {tr u}
    (h : Launch p s a) (run : ZeroRun g 2096 u tr) :
    Slice (byteView (execute keyArgs u).mem) f.config 152 a.byte :=
  h.stage.config run h.apart h.data

end Discv5.Init.X86_64
