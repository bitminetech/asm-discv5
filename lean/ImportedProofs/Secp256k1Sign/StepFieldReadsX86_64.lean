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
  case' packetCap => refine .cons ?_ (.inr (.inr ⟨48,by decide,?_⟩)) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' packetFit =>
    suffices all : ∀ d, CursorBlock 0 (packetFitShift d) from all (-56)
    intro d
    refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' packetV4 => refine .cons ?_ (.inr (.inr ⟨24,by decide,?_⟩)) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' packetV6 => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' rejectFamily => refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  case' nodeFit =>
    suffices all : ∀ d, CursorBlock 24 (nodeFitShift d) from all (-24)
    intro d
    refine .cons ?_ (.inr (.inr ⟨16,by decide,?_⟩)) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))))
  case' nodeDone => refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  case' endpointV4 => refine .cons ?_ (.inr (.inr ⟨24,by decide,?_⟩)) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' endpointV6 => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' portFit => refine .cons ?_ (.inr (.inr ⟨16,by decide,?_⟩)) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' endpointDone => refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  case' keyEmpty => refine .cons ?_ (.inr (.inr ⟨16,by decide,?_⟩)) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' keyCap => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' valueCap => refine .cons ?_ (.inr (.inr ⟨40,by decide,?_⟩)) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' valueFit =>
    suffices all : ∀ d, CursorBlock 0 (valueFitShift d) from all (-48)
    intro d
    refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _)))
  case' keySetup => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))
  case' keyTest => refine .cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.cons ?_ (.inl fun _ => rfl) (.nil _))))
  case' keyDone => refine .cons ?_ (.inl fun _ => rfl) (.nil _)
  all_goals
    intro s
    solve
    | simp (config := {decide := true}) [Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get,position]
    | (cases live : s.ms <;> simp [step,Cpu.stopped,live,Cpu.halt,Cpu.setRip,Cpu.setReg,Regs.set,
        Cpu.writeOperand,Operand.isMem,wellFormed2,position] <;> (try split_ifs) <;> (try simp [Cpu.halt,live]))

end Discv5.Step.X86_64
