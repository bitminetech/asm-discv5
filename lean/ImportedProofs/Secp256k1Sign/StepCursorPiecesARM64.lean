import ImportedProofs.Secp256k1Sign.StepCursorBlockARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

structure HeaderReads : Prop where
  gateCode : CursorBlock 0 (gateCode)
  remainingCode : CursorBlock 0 (remainingCode)
  sizeCode : CursorBlock 8 (sizeCode)
  alignCode : CursorBlock 0 (alignCode)
  boundCode : CursorBlock 0 (boundCode)
  kindCode : CursorBlock 16 (kindCode)
  tagCode : ∀ t, CursorBlock 0 (tagCode t)
  minimumCode : ∀ t, CursorBlock 0 (minimumCode t)
  finishSimple : ∀ t, CursorBlock 0 (finishSimple t)
  shellLow : CursorBlock 0 (shellLow)
  shellHigh : CursorBlock 0 (shellHigh)
  shellSize : CursorBlock 0 (shellSize)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 24000000 in
theorem HeaderReads.checked : HeaderReads := by
  constructor
  case' gateCode => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' remainingCode => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' sizeCode => refine .cons ?_ (.inr ⟨0,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' alignCode => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' boundCode => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' kindCode => refine .cons ?_ (.inr ⟨8,by decide,fun _ => rfl⟩) (.nil _)
  case' tagCode => intro t; refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' minimumCode => intro t; refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' finishSimple => intro t; refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  case' shellLow => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' shellHigh => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' shellSize => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  all_goals
    intro s
    (simp [execInstWithSvc,execLdr,checkAddrSPAligned,evalAddrMode,position,evalAddSub] <;>
      (try split_ifs) <;> constructor <;> rfl)

end Discv5.Step.ARM64
