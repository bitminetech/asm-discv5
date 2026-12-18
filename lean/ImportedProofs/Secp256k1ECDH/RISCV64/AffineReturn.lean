import ImportedProofs.Secp256k1ECDH.RISCV64.AffineAdmission
import ImportedProofs.Secp256k1PointAffine.RISCV64.Bounds

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Secp256k1PointAffine.RISCV64 (WrapperEntry callStack callInput callOutput)
open Crypto.RISCV64 (Access)
open Crypto.RISCV64.Linked (Replay)
open Secp256k1PointAffine.RISCV64 (Sequence serial_actual stepBound wrapperView xValue yValue zValue
  xAddress yAddress inputWord productOutput ProductSite.coordinate)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
attribute [local irreducible] Secp256k1PointAffine.affine

structure AffineReturned (s t : CPU) : Prop where
  pc : t.pc = s.reg 1
  sp : t.reg 2 = s.reg 2
  dest : t.reg 18 = s.reg 18
  frame : ∀ p, ¬ (callStack s).Contains p → ¬ (callOutput s).Contains p →
    t.mem.cells p = s.mem.cells p
  coordinates : ((readLimbs t.mem (callOutput s).base).value,
      (readLimbs t.mem ((callOutput s).base + 32#64)).value) =
    Secp256k1PointAffine.affine (readLimbs s.mem (callInput s).base).value
      (readLimbs s.mem ((callInput s).base + 32#64)).value
      (readLimbs s.mem ((callInput s).base + 64#64)).value

def affineBound := stepBound

def AffineTrace {s : CPU} (h : WrapperEntry s)
    (events : List (List Access)) : Prop :=
  ∃ states : Sequence (wrapperView s), states.Pointers ∧ events = states.trace h.scoped

theorem convert {base : Addr} {s : CPU} (pc : s.pc = affineBase base)
    (h : WrapperEntry s) :
    ∃ events t, Replay (images base) s events t ∧
      events.length ≤ affineBound ∧ AffineReturned s t ∧ AffineTrace h events := by
  obtain ⟨states, pointers, out, path, done, _⟩ := serial_actual h
  rw [pc] at path
  have dest : out.reg 18 = s.reg 18 := done.saved ⟨3, by decide⟩
  refine ⟨_, out, affine_replay path, states.trace_bound h.scoped,
    ⟨done.pc, done.sp, dest, done.frame, ?_⟩, states, pointers, rfl⟩
  simpa [xAddress, yAddress, productOutput, xValue, yValue, zValue, inputWord,
    Secp256k1PointAffine.RISCV64.ProductSite.coordinate, Crypto.HMACSHA256.regionSlice] using done.coordinates

end Discv5.Imported.Secp256k1ECDH.RISCV64
