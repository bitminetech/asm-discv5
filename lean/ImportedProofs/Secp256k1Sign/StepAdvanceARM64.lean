import ImportedProofs.Secp256k1Sign.StepNextARM64
import ImportedProofs.Secp256k1Sign.StepWalk

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

theorem Advanced.walk {s t : State} {base : Word} (h : Advanced s t base)
    {b p n size kind} (w : Walk s.mem.read8 (position s) (limit s) (eventCount s) b p n)
    (x : Item s.mem.read8 (position s) (limit s) b p n size kind) :
    (eventCount t).toNat = (eventCount s).toNat+1 ∧
    Walk t.mem.read8 (position t) (limit t) (eventCount t) b (p+size.toNat) (n-size.toNat) := by
  have sz : sizeWord s = size := x.size_eq (word_view s.mem _ _)
  rw [h.cursor,sz,h.stop,h.counter,h.memory]
  exact w.step x

end Discv5.Step.ARM64
