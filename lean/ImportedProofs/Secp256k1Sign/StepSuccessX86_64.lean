import ImportedProofs.Secp256k1Sign.StepLeaveCodeX86_64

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


def success (s : Cpu) := execute successOps s

def Succeeded (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s : Cpu) :=
  Run l A.executable base s successOps (success s) ∧ (∃ events, Replay A s successOps events (success s))

theorem success_effect (pc : s.rip = base+708) (live : s.ms = none) :
    (success s).rip = base+710 ∧ (success s).regs.rax = 0 ∧
    (success s).regs.rsp = s.regs.rsp ∧ (success s).mem = s.mem ∧ (success s).ms = s.ms := by
  have eq := step_xor_reg_reg (s := s) (len := 2) .d .rax .rax live
  have effect : success s = _ := eq
  rw [effect,BitVec.xor_self]
  exact ⟨by change s.rip + 2 = _; rw [pc,BitVec.add_assoc];rfl,rfl,rfl,rfl,rfl⟩

theorem success_run (pc : s.rip = base+708)
    (code : Installed l A.executable base s) (live : s.ms = none)
    (sep : ∀ q, A.executable q → ¬A.writable q) :
    Succeeded l A base s ∧ Installed l A.executable base (success s) := by
  have path := success_fragment l pc
  have ok : (success s).ms = none := (success_effect pc live).2.2.2.2.trans live
  have ran : Run l A.executable base s successOps (success s) := ⟨code,path ok,rfl⟩
  obtain ⟨tr,loaded⟩ := ran.replay A rfl sep (by
    simp [successOps,DataGrants,Crypto.Poly1305.X86_64.localAccesses]
    exact ⟨[],rfl,by simp⟩)
  exact ⟨⟨ran,tr⟩,loaded⟩

end Discv5.Step.X86_64
