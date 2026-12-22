import ImportedProofs.Secp256k1Sign.StepLoopFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open EthLibPacket.Networking.Discv5 (NodeId)

variable {s t : State} {b : Stream} {p n : Nat} {es : List Event} {e : Event}
  {base : Word} {l : LinkLayout}

open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem dispatch_fetch (pc : s.pc = base+568)
    (size : s.mem.canRead (position s) 8 = true)
    (kind : s.mem.canRead (position s+8) 8 = true)
    (cur : Cursor s.mem.read8 (position s) (limit s) b p n (e :: es)) (node : NodeId)
    (live : s.status = .Running) (code : (image l base).CodeLoaded s.mem) :
    let ops := dispatchOps s
    let t := runDecoded ops s
    Run l base s (decodedEvents ops s) t ∧ (image l base).CodeLoaded t.mem ∧ Routed base s t ∧
    DispatchData t.mem.read8 node b p n e es (position s) (limit t) (position t) t.pc (t.readReg64 .x1) base site 560 := by
  obtain ⟨f,h⟩ := dispatch_effect l pc size kind
  have run := f.run code (h.live.trans live)
  exact ⟨run,run.keeps_code code,h,h.reference cur node⟩

end Discv5.Step.ARM64
