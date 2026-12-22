import ImportedProofs.Secp256k1Sign.StepSeedX86_64
import ImportedProofs.Secp256k1Sign.StepClockFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Discv5.Reseed.X86_64 (stateKey)
open Zero.ARM64 (Within)

variable {l : LinkLayout} {base : Word} {s t : Cpu} {i : Input} {exec : Word → Prop}

def seedEntry (l : LinkLayout) (base : Word) (t : Cpu) := enter l .reseed base t

theorem BeforeReseed.launch (h : BeforeReseed base s t (now s))
    (code : Installed l exec base t)
    (target : canonical (base + BitVec.ofInt 64 (targetOffset l .reseed)) = true) :
    Fetched exec t (branch l .reseed) ∧ step (branch l .reseed) t = seedEntry l base t :=
  ⟨code.instruction (n := site .reseed) h.pc (call_decoded l .reseed).1,
   call_effect l .reseed base t h.live h.pc target⟩

theorem BeforeReseed.payload (h : BeforeReseed base s t (now s))
    (src : ClockInput (byteView s.mem) s.regs.rbx s.regs.rbp i)
    (apart : SeedSpace s.regs.rbx s.regs.rbp s.regs.r13)
    (push : ∀ x, SeedBytes (s.regs.rbx+112) (s.regs.rbp+8) x → ¬Within (s.regs.rsp-8) 8 x)
    (es : List Event) :
    let u := seedEntry l base t
    SeedInput (byteView u.mem) (stateKey u) (u.regs.get .rsi) i ∧ now s = (Discv5.Step.start i es).now := by
  change SeedInput (byteView (t.mem.writeSize .q (t.regs.rsp-8) (base+586)))
    (t.regs.rdi + 112) t.regs.rsi i ∧ _
  rw [byteView_write64,h.memory,h.stack,h.state,h.entropy]
  constructor
  · apply (src.after (actions := s.regs.r14) (time := now s) apart).keep
    intro x hx
    exact Crypto.ARM64.Imported.read8_of_cell _
      (Discv5.Bucket.ARM64.write64_outside _ _ _ _ (push x hx))
  · have p := src.prior
    have q := src.sample
    rw [← byteView_read64] at p q
    rw [now,prior,sample,p,q]
    rfl

end Discv5.Step.X86_64
