import ImportedProofs.Secp256k1Sign.StepTailFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {wake : Bool} {v : Cpu}

structure TailFrame (P : Word → Prop) (base : Word) (wake : Bool) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (afterTail wake)
  stack : t.regs.rsp = s.regs.rsp
  scratch : t.regs.r13 = s.regs.r13
  live : t.ms = none
  kept : Stable P s t

theorem TailFrame.loaded (h : TailFrame P base wake s t)
    (text : RecordBuild.Change.covers P base (bytes l).length)
    (code : Installed l A.executable base s) :
    Installed l A.executable base t := by
  exact ⟨code.fit,fun j hj => (h.kept _ (text j hj)).trans (code.loaded j hj),code.executable⟩

theorem TailArgument.returned (h : TailArgument l base wake s v)
    (pc : t.rip = v.mem.readSize .q v.regs.rsp) (sp : t.regs.rsp = v.regs.rsp + 8)
    (work : t.regs.r13 = v.regs.r13) (live : t.ms = none)
    (off : ∀ q, P q → ∀ k < 8, q ≠ s.regs.rsp-8 + BitVec.ofNat 64 k)
    (keep : Stable P v t) : TailFrame P base wake s t := by
  refine ⟨pc.trans h.link,by rw [sp,h.stack,BitVec.sub_add_cancel],work.trans h.scratch,live,?_⟩
  intro q hq
  rw [keep q hq,h.memory]
  exact Discv5.Bucket.X86_64.writeN_outside _ _ _ _ _ (off q hq)

end Discv5.Step.X86_64
