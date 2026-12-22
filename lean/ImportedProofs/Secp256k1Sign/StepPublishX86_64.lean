import ImportedProofs.Secp256k1Sign.StepQueueCursorX86_64
import ImportedProofs.Secp256k1Sign.StepInitialized

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.Reseed.X86_64
open AES128GHASH.RV64 (octets)

theorem Reseeding.Return.publish {sha word auth tr u}
    (r : Reseeding.Return (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word
      (seedEntry l base t) u auth i tr)
    (h : BeforeReseed base s t (now s))
    (time : now s = (Discv5.Step.start i es).now)
    (clock : ClockWords (byteView t.mem) (s.regs.rbx) (s.regs.r13) (s.regs.r14) (now s))
    (apart : ∀ p, ClockBytes (s.regs.rbx) (s.regs.r13) p →
      ¬Within (s.regs.rsp-8) 8 p ∧ ¬(keyRegion (seedEntry l base t)).Contains p ∧
      ¬(privateStack (seedEntry l base t)).Contains p) :
    ClockWords (byteView u.mem) (s.regs.rbx) (s.regs.r13) (s.regs.r14) (Discv5.Step.start i es).now ∧
    octets (byteView u.mem) (s.regs.rbx+112) 32 = (Discv5.Step.start i es).key.toList := by
  rw [time] at clock
  refine ⟨clock.keep ?_,?_⟩
  · intro p hp
    obtain ⟨off,key,stack⟩ := apart p hp
    rw [byteView_read,byteView_read]
    refine (r.result.result.frame p key stack).trans ?_
    change (t.mem.writeSize .q (t.regs.rsp-8) (base+586)).read p = t.mem.read p
    rw [h.stack]
    apply Discv5.Bucket.X86_64.writeN_outside
    exact fun j hj eq => off ⟨j,hj,eq⟩
  · rw [← h.state]
    exact r.digest

end Discv5.Step.X86_64
