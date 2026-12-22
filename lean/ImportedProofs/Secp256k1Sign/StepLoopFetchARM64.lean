import ImportedProofs.Secp256k1Sign.StepDispatchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s : State} {b : Stream} {p n : Nat} {es : List Event}
  {base : Word} {l : LinkLayout}

theorem loop_fetch (pc : s.pc = base+560) (cur : Cursor s.mem.read8 (position s) (limit s) b p n es)
    (live : s.status = .Running) (code : (image l base).CodeLoaded s.mem) :
    let t := runDecoded loopCode s
    Run l base s (decodedEvents loopCode s) t ∧ (image l base).CodeLoaded t.mem ∧ Kept s t ∧
      Cursor t.mem.read8 (position t) (limit t) b p n es ∧
      t.pc = base + (if es = [] then 660 else 568) := by
  intro t
  obtain ⟨ip,k⟩ := loop_effect s base pc
  have r := (loop_fragment l pc).run code (k.live.trans live)
  refine ⟨r,r.keeps_code code,k,?_,?_⟩
  · rw [k.memory,position,limit,k.args 24 (by decide),k.args 25 (by decide)]
    exact cur
  · simp only [cur.done] at ip
    exact ip

end Discv5.Step.ARM64
