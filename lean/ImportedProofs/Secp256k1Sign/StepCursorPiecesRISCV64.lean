import ImportedProofs.Secp256k1Sign.StepCursorBlockRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

structure HeaderReads : Prop where
  gateCode : CursorBlock 0 (gateCode.map ordinary)
  remainingCode : CursorBlock 0 (remainingCode)
  sizeCode : CursorBlock 8 (sizeCode)
  alignCode : CursorBlock 0 (alignCode)
  boundCode : CursorBlock 0 (boundCode)
  kindCode : CursorBlock 16 (kindCode)
  tagCode : ∀ t, CursorBlock 0 ((tagCode t).map ordinary)
  minimumCode : ∀ t, CursorBlock 0 ((minimumCode t).map ordinary)
  finishSimple : ∀ t, CursorBlock 0 ([ordinary (finishSimple t)])
  shellLow : CursorBlock 0 (shellLow.map ordinary)
  shellHigh : CursorBlock 0 (shellHigh.map ordinary)
  shellSize : CursorBlock 0 (shellSize.map ordinary)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 24000000 in
theorem HeaderReads.checked : HeaderReads := by
  constructor
  case' gateCode => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' remainingCode => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' sizeCode => refine .cons ?_ (.inr ⟨0,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' alignCode => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' boundCode => refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  case' kindCode => refine .cons ?_ (.inr ⟨8,by decide,fun _ => rfl⟩) (.nil _)
  case' tagCode => intro t; refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' minimumCode => intro t; refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' finishSimple => intro t; unfold Discv5.Step.RISCV64.finishSimple; refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  case' shellLow => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' shellHigh => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' shellSize => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  all_goals
    intro s
    (simp (config := {decide := true}) [ordinary,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.put,CPU.reg,CPU.advance] <;>
      (try split_ifs) <;> (try simp))

end Discv5.Step.RISCV64
