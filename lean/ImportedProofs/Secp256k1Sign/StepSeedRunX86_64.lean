import ImportedProofs.Secp256k1Sign.StepSeedCallX86_64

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

theorem BeforeReseed.commit (h : BeforeReseed base s t (now s))
    (src : ClockInput (byteView s.mem) s.regs.rbx s.regs.rbp i)
    (apart : SeedSpace s.regs.rbx s.regs.rbp s.regs.r13)
    (push : ∀ x, SeedBytes (s.regs.rbx+112) (s.regs.rbp+8) x → ¬Within (s.regs.rsp-8) 8 x)
    {es : List Event} (ok : i.check = .ready es)
    (code : Installed l exec base t)
    (target : canonical (base + BitVec.ofInt 64 (targetOffset l .reseed)) = true)
    {sha word auth} (entry : Discv5.Reseed.X86_64.Entry
      (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word (seedEntry l base t) auth) :
    let a := Discv5.Step.start i es
    Discv5.Step.prepare i = some a ∧ now s = a.now ∧
    Fetched exec t (branch l .reseed) ∧ step (branch l .reseed) t = seedEntry l base t ∧
    ∃ tr out, Reseeding.Return (base + BitVec.ofInt 64 (targetOffset l .reseed))
      sha word (seedEntry l base t) out auth i tr ∧
      out.rip = base+586 ∧ AES128GHASH.RV64.octets (byteView out.mem) (s.regs.rbx+112) 32 = a.key.toList := by
  obtain ⟨input,time⟩ := h.payload (l := l) src apart push es
  obtain ⟨hit,call⟩ := h.launch code target
  obtain ⟨tr,u,r⟩ := Reseeding.run entry input
  refine ⟨by rw [Discv5.Step.prepare,ok],time,hit,call,tr,u,r,?_,?_⟩
  · rw [r.abi.2.1]
    exact Discv5.Bucket.X86_64.read_write_word t.mem (t.regs.rsp-8) (base+586)
  · rw [← h.state]
    exact r.digest

end Discv5.Step.X86_64
