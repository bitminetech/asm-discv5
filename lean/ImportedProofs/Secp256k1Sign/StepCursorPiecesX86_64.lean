import ImportedProofs.Secp256k1Sign.StepCursorBlockX86_64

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

structure HeaderReads : Prop where
  gateCode : CursorBlock 0 (gateCode)
  remainingCode : CursorBlock 0 (remainingCode)
  sizeCode : CursorBlock 8 (sizeCode)
  alignCode : CursorBlock 0 (alignCode)
  boundCode : CursorBlock 0 (boundCode)
  kindCode : CursorBlock 16 (kindCode)
  tagCode : ∀ t, CursorBlock 0 (tagCode t)
  minimumCode : ∀ t, CursorBlock 0 (minimumCode t)
  finishSimple : ∀ t, CursorBlock 0 ([finishSimple t])
  shellLow : CursorBlock 0 (shellLow)
  shellHigh : CursorBlock 0 (shellHigh)
  shellSize : CursorBlock 0 (shellSize)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 24000000 in
theorem HeaderReads.checked : HeaderReads := by
  constructor
  case' gateCode => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inr (.inl ?_)) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' remainingCode => refine .cons ?_ (.inr (.inl ?_)) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))))
  case' sizeCode => refine .cons ?_ (.inr (.inr ⟨0,by decide,?_⟩)) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' alignCode => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' boundCode => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' kindCode => refine .cons ?_ (.inr (.inr ⟨8,by decide,?_⟩)) (.nil _)
  case' tagCode => intro t; refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' minimumCode => intro t; refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' finishSimple => intro t; cases t <;> simp only [Discv5.Step.X86_64.finishSimple] <;> refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  case' shellLow => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' shellHigh => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' shellSize => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  all_goals
    intro s
    solve
    | simp (config := {decide := true}) [Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get,position]
    | (cases live : s.ms <;> simp [step,Cpu.stopped,live,Cpu.halt,Cpu.setRip,Cpu.setReg,Regs.set,
        Cpu.writeOperand,Operand.isMem,wellFormed2,position] <;> (try split_ifs) <;> (try simp [Cpu.halt,live]))

end Discv5.Step.X86_64
