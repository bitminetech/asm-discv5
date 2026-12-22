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

structure FieldReads : Prop where
  packetCap : CursorBlock 56 (packetCap.map ordinary)
  packetFit : CursorBlock 0 (packetFit.map ordinary)
  packetV4 : CursorBlock 32 (packetV4.map ordinary)
  packetV6 : CursorBlock 0 (packetV6.map ordinary)
  rejectFamily : CursorBlock 0 (rejectFamily.map ordinary)
  nodeFit : CursorBlock 24 (nodeFit.map ordinary)
  nodeDone : CursorBlock 0 (nodeDone.map ordinary)
  endpointV4 : CursorBlock 32 (endpointV4.map ordinary)
  endpointV6 : CursorBlock 0 (endpointV6.map ordinary)
  portFit : CursorBlock 24 (portFit.map ordinary)
  endpointDone : CursorBlock 0 (endpointDone.map ordinary)
  keyEmpty : CursorBlock 24 (keyEmpty.map ordinary)
  keyCap : CursorBlock 0 (keyCap.map ordinary)
  valueCap : CursorBlock 48 (valueCap.map ordinary)
  valueFit : CursorBlock 0 (valueFit.map ordinary)
  keySetup : CursorBlock 0 (keySetup.map ordinary)
  keyTest : CursorBlock 0 (keyTest.map ordinary)
  keyDone : CursorBlock 0 (keyDone.map ordinary)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 24000000 in
theorem FieldReads.checked : FieldReads := by
  constructor
  case' packetCap => refine .cons ?_ (.inr ⟨48,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' packetFit => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' packetV4 => refine .cons ?_ (.inr ⟨24,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' packetV6 => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' rejectFamily => refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  case' nodeFit => refine .cons ?_ (.inr ⟨16,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' nodeDone => refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  case' endpointV4 => refine .cons ?_ (.inr ⟨24,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' endpointV6 => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' portFit => refine .cons ?_ (.inr ⟨16,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' endpointDone => refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  case' keyEmpty => refine .cons ?_ (.inr ⟨16,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' keyCap => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' valueCap => refine .cons ?_ (.inr ⟨40,by decide,fun _ => rfl⟩) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' valueFit => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' keySetup => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' keyTest => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' keyDone => refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  all_goals
    intro s
    (simp (config := {decide := true}) [ordinary,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.put,CPU.reg,CPU.advance] <;>
      (try split_ifs) <;> (try simp))

end Discv5.Step.RISCV64
