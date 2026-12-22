import ImportedProofs.Secp256k1Sign.StepSeedCallARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Reseed.ARM64 (keyAddress)

variable {l : LinkLayout} {base : Word} {s t : State} {i : Input}

theorem BeforeReseed.commit (h : BeforeReseed base s t (now s))
    (src : ClockInput s.mem (s.readReg64 .x19) (s.readReg64 .x20) i)
    (apart : SeedSpace (s.readReg64 .x19) (s.readReg64 .x20) (s.readReg64 (.gpr 22)))
    {es : List Event} (ok : i.check = .ready es)
    (code : (image l base).CodeLoaded t.mem) (live : s.status = .Running)
    {sha word} (entry : Discv5.Reseed.ARM64.Entry (base + BitVec.ofInt 64 (targetOffset l .reseed))
      sha word (seedEntry l base t)) :
    let a := Discv5.Step.start i es
    Discv5.Step.prepare i = some a ∧ now s = a.now ∧
    Run l base t (decodedEvents [branch l .reseed] t) (seedEntry l base t) ∧
    ∃ tr out, Reseeding.Return (base + BitVec.ofInt 64 (targetOffset l .reseed))
      sha word (seedEntry l base t) out i tr ∧
      out.pc = base+540 ∧ AES128GHASH.RV64.octets out.mem (s.readReg64 .x19+112) 32 = a.key.toList := by
  obtain ⟨input,time⟩ := h.payload (l := l) src apart es
  obtain ⟨tr,u,r⟩ := Reseeding.run entry input
  refine ⟨by rw [Discv5.Step.prepare,ok],time,h.launch code live,tr,u,r,?_,?_⟩
  · rw [r.pc]
    change t.pc + 4 = base+540
    rw [h.pc,BitVec.add_assoc]
    rfl
  · rw [← h.state]
    exact r.digest

end Discv5.Step.ARM64
