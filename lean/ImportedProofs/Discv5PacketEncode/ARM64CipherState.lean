import ImportedProofs.Discv5PacketEncode.ARM64PostHost

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

/-- The information about the loaded program and platform needed at
    another native call. No payload or output value is constrained. -/
structure CipherState (l : Layout) (f : Discv5.PacketEncode.Frame) (text : Address → Prop)
    (initial current : State) : Prop where
  bytes : ∀ q, text q → current.mem.read8 q = initial.mem.read8 q
  perm : ∀ q, text q → current.mem.perm q = initial.mem.perm q
  stable : ∀ q, (packetScope l f text).protected q → current.mem.isLazyFree q = false

variable {t u : State}

theorem CipherState.start (s : State)
    (stable : ∀ q, (packetScope l f text).protected q → s.mem.isLazyFree q = false) :
    CipherState l f text s s :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,stable⟩

theorem CipherState.advance (first : CipherState l f text s t)
    (ambient : Ambient t u)
    (frame : ReturnFrame l f text t.mem u.mem) :
    CipherState l f text s u :=
  ⟨fun q hit => Eq.trans (frame.shared q (.inl hit)) (first.bytes q hit),
    fun q hit => (ambient.access.perm q).trans (first.perm q hit),
    fun q hit => ambient.access.materialized q (first.stable q hit)⟩

theorem CipherState.after (first : CipherState l f text s t)
    (perms : ReturnedRights (packetScope l f text).protected t u)
    (frame : BodyFrame l f text t.mem u.mem) : CipherState l f text s u :=
  ⟨fun q hit => (frame.shared q (.inl hit)).trans (first.bytes q hit),
    fun q hit => (perms.permissions q (.inl (.inl hit))).trans (first.perm q hit),
    perms.materialized⟩

end Discv5.PacketEncode.ARM64
