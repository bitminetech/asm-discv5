import ImportedProofs.Secp256k1Sign.StepRestoreX86_64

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

variable {v : Cpu} {status : Word}

/-- Instructions and stack permissions used by the common epilogue. -/
structure ExitAccess (A : Crypto.Baseline.Authority) (s t : Cpu) : Prop where
  canonicalLink : canonical (IDVerify.X86_64.CallerABI.returnPC s) = true
  reads : DataGrants A leaveOps t

structure Exited (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s t v : Cpu) (status : Word) : Prop where
  run : Run l A.executable base t leaveOps v ∧ (∃ events, Replay A t leaveOps events v)
  abi : IDVerify.X86_64.CallerABI.Returned s t v
  memory : v.mem = t.mem
  result : v.regs.rax = status

structure BeforeExit (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s t : Cpu) (status : Word) : Prop where
  pc : t.rip = base+710
  stack : t.regs.rsp = s.regs.rsp - 72
  result : t.regs.rax = status
  live : t.ms = none
  code : Installed l A.executable base t
  saved : Stable P (opened s) t

theorem BeforeExit.close (h : BeforeExit P l A base s t status)
    (entry : Begin l A base s)
    (span : HeldStack P s) (g : ExitAccess A s t) :
    Exited l A base s t (restored t) status := by
  have abi := restore_abi entry span h.saved h.stack h.live g.canonicalLink
  have run : Run l A.executable base t leaveOps (restored t) :=
    ⟨h.code,leave_fragment l h.pc abi.live,rfl⟩
  exact ⟨⟨run,(run.replay A rfl entry.sep g.reads).1⟩,abi,abi.memory,abi.status.trans h.result⟩

end Discv5.Step.X86_64
