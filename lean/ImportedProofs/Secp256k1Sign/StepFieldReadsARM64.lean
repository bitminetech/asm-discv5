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

structure FieldReads : Prop where
  packetCap : CursorBlock 56 (packetCap)
  packetFit : CursorBlock 0 (packetFit)
  packetV4 : CursorBlock 32 (packetV4)
  packetV6 : CursorBlock 0 (packetV6)
  rejectFamily : CursorBlock 0 (rejectFamily)
  nodeFit : CursorBlock 24 (nodeFit)
  nodeDone : CursorBlock 0 (nodeDone)
  endpointV4 : CursorBlock 32 (endpointV4)
  endpointV6 : CursorBlock 0 (endpointV6)
  portFit : CursorBlock 24 (portFit)
  endpointDone : CursorBlock 0 (endpointDone)
  keyEmpty : CursorBlock 24 (keyEmpty)
  keyCap : CursorBlock 0 (keyCap)
  valueCap : CursorBlock 48 (valueCap)
  valueFit : CursorBlock 0 (valueFit)
  keySetup : CursorBlock 0 (keySetup)
  keyTest : CursorBlock 0 (keyTest)
  keyDone : CursorBlock 0 (keyDone)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 24000000 in
theorem FieldReads.checked : FieldReads := by
  constructor
  case' packetCap => refine .cons ?_ (.inr ⟨48,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' packetFit => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' packetV4 => refine .cons ?_ (.inr ⟨24,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' packetV6 => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' rejectFamily => refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  case' nodeFit => refine .cons ?_ (.inr ⟨16,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))))
  case' nodeDone => refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  case' endpointV4 => refine .cons ?_ (.inr ⟨24,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' endpointV6 => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' portFit => refine .cons ?_ (.inr ⟨16,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' endpointDone => refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  case' keyEmpty => refine .cons ?_ (.inr ⟨16,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' keyCap => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' valueCap => refine .cons ?_ (.inr ⟨40,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' valueFit => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' keySetup => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' keyTest => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' keyDone => refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  all_goals
    intro s
    (simp [execInstWithSvc,execLdr,checkAddrSPAligned,evalAddrMode,position,evalAddSub] <;>
      (try split_ifs) <;> constructor <;> rfl)

end Discv5.Step.ARM64
