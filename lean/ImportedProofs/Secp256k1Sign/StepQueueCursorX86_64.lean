import ImportedProofs.Secp256k1Sign.StepSeedFrameX86_64
import ImportedProofs.Secp256k1Sign.StepQueueFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}


theorem Queued.dispatch (q : Queued base s t)
    (src : Restart (byteView s.mem) (s.regs.r12) (limit s) i es)
    (apart : ∀ p, Within (firstEvent (byteView s.mem) (s.regs.r12)) i.count p → ¬Within (s.regs.r14+8) 16 p)
    (slot : ∀ p, Within s.regs.rsp 8 p → ¬Within (s.regs.r14+8) 16 p) :
    Cursor t.mem.read (position t) (limit t) i.events 0 i.count es := by
  have stack : t.regs.rsp = s.regs.rsp := by rw [q.regs];rfl
  have saved : limit t = limit s := by
    rw [limit,limit,stack]
    apply same_word
    intro j hj
    rw [← byteView_read,← byteView_read,q.memory]
    exact Crypto.ARM64.Imported.read8_of_cell _ (queue_outside _ _ _ (slot _ ⟨j,hj,rfl⟩))
  have pos : position t = firstEvent (byteView s.mem) s.regs.r12 := by
    rw [position,q.regs,firstEvent,← byteView_read64,BitVec.add_comm]
    rfl
  have bytes : t.mem.read = (queueMemory (byteView s.mem) s.regs.r14).read8 := by
    rw [← q.memory]
    exact funext (fun p => (byteView_read _ _).symm)
  rw [bytes,pos,saved]
  exact src.queued apart

end Discv5.Step.X86_64
