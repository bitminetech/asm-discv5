import ImportedProofs.Discv5PacketEncode.X86_64PostHost

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

/-- The information about the loaded program and platform needed at
    another native call. No payload or output value is constrained. -/
structure CipherState (text : Address → Prop)
    (initial current : Cpu) : Prop where
  bytes : ∀ q, text q → current.mem.read q = initial.mem.read q

variable {t u : Cpu}

theorem CipherState.start (s : Cpu) :
    CipherState text s s :=
  ⟨fun _ _ => rfl⟩

theorem CipherState.advance (first : CipherState text s t)
    (frame : ReturnFrame l f text (byteView t.mem) (byteView u.mem)) :
    CipherState text s u :=
  ⟨fun q hit => Eq.trans (frame.shared q (.inl hit)) (first.bytes q hit)⟩

theorem CipherState.call (first : CipherState text s t)
    (w : Workspace l f i text) (arch : f.isa = .x86_64)
    (sp : t.regs.rsp = f.workingSP)
    (mem : ∀ q, offLink t q → u.mem.read q = t.mem.read q) : CipherState text s u := by
  constructor
  intro q hit
  refine (mem q ?_).trans (first.bytes q hit)
  intro j hj eq
  have baseEq : f.childLink.base = t.regs.rsp - 8#64 := by
    rw [w.stack.callee_slots.2.2,sp]
    simp [Frame.childSP,Frame.linkSize,arch]
  have size : f.childLink.bytes = 8 := by simp [Frame.childLink,Frame.slot,Frame.linkSize,arch]
  apply w.separate q (.inl ((w.stack.area_address 1).2.2 q ?_)) (.inl hit)
  rw [eq,← baseEq]
  exact Crypto.ARM64.Imported.caller_region_contains_offset f.childLink
    (w.stack.area_address 1).2.1 j (size.symm ▸ hj)

end Discv5.PacketEncode.X86_64
