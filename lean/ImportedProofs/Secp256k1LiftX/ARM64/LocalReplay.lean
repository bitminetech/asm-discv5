import ImportedProofs.Secp256k1LiftX.ARM64.Code
import Proofs.Poly1305.ARM64MacTraceModel

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation PureOperation replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (decodeAt checkStraightLine_permitted fragment_replay)

theorem Block.replay {Picture : Type} (images : Picture → Arm64.Program)
    (localImage : Picture) {s : Arm64.State} {base : Word}
    (imageAt : images localImage = image base) (block : Block)
    (pc : s.pc = base + BitVec.ofNat 64 block.extent.1)
    (loaded : (image base).CodeLoaded s.mem)
    (live : (runDecoded block.ops s).status = .Running) :
    LinkedExecution images s (decodedEvents block.ops s) (runDecoded block.ops s) := by
  obtain ⟨events, run⟩ := fragment_replay block.checked pc loaded live
  rw [← run.decoded_events]
  exact replay_linked (routine := localImage) (imageAt.symm ▸ run)
    (checkStraightLine_permitted block.checked)

theorem replay_one {Picture : Type} (images : Picture → Arm64.Program)
    (localImage : Picture) {s : Arm64.State} {base : Word} {off : Nat}
    {op : Arm64.Instr} (imageAt : images localImage = image base)
    (pc : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt image off = some op)
    (loaded : (image base).CodeLoaded s.mem) (admitted : Operation op)
    (live : s.status = .Running) (next : (execute op s).status = .Running) :
    LinkedExecution images s [instructionObservation op s] (execute op s) := by
  have index : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have site : (image base).fetch s.pc = some op := by
    change ((image base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rwa [index]
  have fetched := loaded_fetch_of_fetch loaded site
  exact .step (routine := localImage) admitted live (imageAt.symm ▸ site)
    (imageAt.symm ▸ fetched) (.nil _ next)

theorem Call.replay {Picture : Type} (images : Picture → Arm64.Program)
    (localImage : Picture) {s : Arm64.State} {base : Word}
    (imageAt : images localImage = image base) (site : Call)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution images s [instructionObservation site.op s] (execute site.op s) :=
  replay_one images localImage imageAt pc (by cases site <;> decide) site.decoded
    loaded (.call _) live live

def parityTest : Arm64.Instr := .tbz .W32 false .x9 0 0x24#64

theorem parity_replay {Picture : Type} (images : Picture → Arm64.Program)
    (localImage : Picture) {s : Arm64.State} {base : Word}
    (imageAt : images localImage = image base)
    (pc : s.pc = base + 0x164#64) (loaded : (image base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution images s [instructionObservation parityTest s] (execute parityTest s) := by
  apply replay_one images localImage imageAt pc (by decide) parity_decoded loaded
    (.pure (PureOperation.testBit _ _ _ _ _)) live
  rw [Crypto.ARM64.Linked.test_bit_step]
  split <;> exact live

end Discv5.Imported.Secp256k1LiftX.ARM64
