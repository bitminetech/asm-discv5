import ImportedProofs.Secp256k1Sign.WhoIVTraceARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Random.ARM64
open Discv5.SendMessage (Generator Within)

set_option maxRecDepth 32000
set_option maxHeartbeats 2100000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}

variable {site : Sample} {off : BitVec 64}



theorem Intact.sample {sha copy calls tr} (h : Intact s i u)
    (call : SampleCall l s i j site off u)
    (sub : Within (callerStackRegion u) i.layout.stack)
    (entry : Entry (target l s.pc site.edge) sha copy calls u)
    (run : SampleRun site l s i sha copy calls u v tr) : Intact s i v := by
  have keep := (_root_.ARM64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ entry run.1).1
  have count : callerCounterRegion u = i.layout.cursor := by
    unfold callerCounterRegion
    rw [call.source]
    rfl
  refine ⟨h.valid,h.free,h.queue.trans
    (draw_actions (site := site) call.source call.dest entry run.1 h.valid sub),?_⟩
  intro b hb
  obtain ⟨cursor,_,buf⟩ := outside_held h.valid (h.free b hb)
  have st : ¬(callerStackRegion u).Contains (s.sp - 96 + BitVec.ofNat 64 b) := by
    rw [callerStackRegion,call.stack]
    exact below_saved (s.sp - 96) 608 b (by omega)
  rw [← count] at cursor
  have dest := buf site
  rw [← call.dest] at dest
  exact (keep _ st cursor dest).trans (h.saved b hb)

end Discv5.OnWhoareyou.ARM64
