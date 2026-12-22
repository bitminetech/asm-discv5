import ImportedProofs.Secp256k1Sign.DatagramBlocksARM64
import Proofs.ARM64.LinkedExecution

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open private routine_fetch from Proofs.Poly1305.ARM64Replay

set_option maxHeartbeats 24000000
set_option maxRecDepth 56000

abbrev Run (l : LinkLayout) (base : Word) :=
  LinkedExecution (fun _ : Unit => image l base)

theorem block_checked (l : LinkLayout) (b : Block) (localBlock : b.edge = none) :
    checkStraightLine (image l) (offset b) (block l b) = true := by
  have all : order.all (fun k => k.edge.isSome ||
      checkStraightLine (image l) (offset k) (block l k)) = true := by
    cases l <;> decide +kernel
  simpa only [localBlock,Option.isSome_none,Bool.false_or] using
    List.all_eq_true.mp all b (all_blocks b)

/-- Fetch each executed instruction from the installed image. Calls end the
    local block with BL. Execution of the target belongs to its own proof. -/
theorem block_run (l : LinkLayout) (b : Block) (base : Word) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (offset b))
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running)
    (done : (runDecoded (block l b) s).status = .Running) :
    Run l base s (decodedEvents (block l b) s) (runDecoded (block l b) s) := by
  cases eq : b.edge with
  | none =>
    have checked := block_checked l b eq
    obtain ⟨_,run⟩ := fragment_replay checked pc code done
    rw [← run.decoded_events]
    exact replay_linked (imageAt := fun _ : Unit => image l base) (routine := ()) run
      (checkStraightLine_permitted checked)
  | some e =>
    have call : b = .call e := by cases b <;> simp_all only [Block.edge,Option.some.injEq,
      reduceCtorEq]
    subst b
    have fit : site e < 2^64 := by cases e <;> decide
    have fetch := routine_fetch (off := site e) pc fit (call_decoded l e)
    exact .step (routine := ()) (.call _) live fetch (loaded_fetch_of_fetch code fetch) (.nil _ live)

end Discv5.OnDatagram.ARM64
