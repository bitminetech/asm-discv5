import ImportedProofs.Discv5SendMessage.X86_64Publish
import Equal.Discv5RandomX86_64

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.Random.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : Cpu}

theorem random_result {t : Cpu} {base sha d authority events} {start : Word}
    (generator : Generator (byteView s.mem) l i start) (state : s.regs.get .rdi = l.state)
    (grant : Entry base sha d s authority)
    (run : Completed base sha d authority s t events) :
    (byteView t.mem).read64 l.cursor.base = Random.Reference.finalCounter start (output s).bytes ∧
    PacketEncode.Bytes (byteView t.mem) (output s).base (draw i start (output s).bytes).toList := by
  have result : Functional s t := X86_64.discv5_random.equal.reference _ _ _ _ _ _ _ grant run
  have seed : initialKey s = i.seed := by
    funext k
    unfold initialKey keyState
    rw [state]
    exact generator.seed k
  have count : initialCounter s = start := by
    unfold initialCounter countState
    rw [byteView_read64,state]
    exact generator.cursor
  constructor
  · have next := result.1
    rw [count] at next
    unfold countState at next
    rw [byteView_read64,state] at next
    exact next
  · apply draw_bytes
    intro k hk
    have byte := result.2 k hk
    rw [seed,count] at byte
    exact byte

end Discv5.SendMessage.X86_64
