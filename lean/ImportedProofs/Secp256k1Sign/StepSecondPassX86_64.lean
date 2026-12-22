import ImportedProofs.Secp256k1Sign.StepClockEnterX86_64
import ImportedProofs.Secp256k1Sign.StepRestart

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}


theorem StreamStart.restart (h : StreamStart i.events s i.count) (ready : i.check = .ready es)
    (r : Range s t)
    (header : ∀ p, Within (s.regs.r12+8) 8 p → ∀ j < 8,
      p ≠ s.regs.rsp + BitVec.ofNat 64 j ∧ p ≠ s.regs.rsp + 8 + BitVec.ofNat 64 j) :
    Restart (byteView t.mem) t.regs.r12 (limit t) i es := by
  have ptr : firstEvent (byteView s.mem) s.regs.r12 = start s := by
    rw [firstEvent,← byteView_read64,start,BitVec.add_comm]
  have src : Restart (byteView s.mem) s.regs.r12 (stop s) i es := by
    apply Restart.begin ready
    · rw [ptr,stop,BitVec.toNat_add,h.length,Nat.mod_eq_of_lt h.ordered]
    · rw [ptr];exact h.aligned
    · rw [ptr]
      intro j hj
      unfold RecordBuild.Change.window
      rw [byteView_read];exact h.contents j hj
  rw [show t.regs.r12 = s.regs.r12 by rw [r.args];rfl,r.slots.1]
  apply And.left (src.keep (n := byteView t.mem) ?_)
  intro p hp
  have apart : ∀ j < 8, p ≠ s.regs.rsp + BitVec.ofNat 64 j ∧ p ≠ s.regs.rsp + 8 + BitVec.ofNat 64 j := by
    rcases hp with off | data
    · exact header _ off
    · rw [ptr] at data
      obtain ⟨k,hk,rfl⟩ := data
      exact h.apart k hk
  rw [byteView_read,byteView_read,r.memory,locals]
  refine Eq.trans (Discv5.Bucket.X86_64.writeN_outside _ _ _ 0 8
    (fun k hk => (apart k hk).2)) ?_
  exact Discv5.Bucket.X86_64.writeN_outside _ _ _ (stop s) 8 (fun k hk => (apart k hk).1)

theorem ScanFrame.restart (f : ScanFrame P s t)
    (src : Restart (byteView s.mem) (s.regs.r12) (limit s) i es)
    (keep : ∀ p, StreamBytes (byteView s.mem) (s.regs.r12) i.count p → P p)
    (slot : ∀ j < 8, P (s.regs.rsp + BitVec.ofNat 64 j)) :
    Restart (byteView t.mem) (t.regs.r12) (limit t) i es := by
  have stop : limit t = limit s := by
    rw [limit,limit,f.stack]
    exact same_word _ _ _ (fun k hk => f.memory _ (slot k hk))
  rw [stop,f.events]
  refine (src.keep (n := byteView t.mem) ?_).1
  intro p hp
  rw [byteView_read,byteView_read]
  exact f.memory _ (keep p hp)

end Discv5.Step.X86_64
