import ImportedProofs.Discv5SendMessage.ARM64Publish
import Equal.Discv5RandomARM64

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open Discv5.Random.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : State}

theorem random_result {t : State} {base sha copy calls events} {start : Word}
    (generator : Generator s.mem l i start) (state : s.readReg64 .x0 = l.state)
    (grant : Entry base sha copy calls s)
    (run : Completed base sha copy calls s t events) :
    t.mem.read64 l.cursor.base = Random.Reference.finalCounter start (callerOutputRegion s).bytes ∧
    PacketEncode.Bytes t.mem (callerOutputRegion s).base (draw i start (callerOutputRegion s).bytes).toList := by
  have result : Functional s t := ARM64.discv5_random.equal.reference _ _ _ _ _ _ _ grant run
  have seed : initialKey s = i.seed := by
    funext k
    unfold initialKey callerKeyRegion
    rw [state]
    exact generator.seed k
  have count : s.mem.read64 (callerCounterRegion s).base = start := by
    unfold callerCounterRegion
    rw [state]
    exact generator.cursor
  constructor
  · have next := result.counter
    rw [count] at next
    unfold callerCounterRegion at next
    rw [state] at next
    exact next
  · apply draw_bytes
    intro k hk
    have byte := result.bytes k hk
    rw [seed,count] at byte
    exact byte

end Discv5.SendMessage.ARM64
