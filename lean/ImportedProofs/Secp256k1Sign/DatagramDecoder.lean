import ImportedProofs.Secp256k1Sign.DatagramStaging

namespace Discv5.OnDatagram

open Arm64 (Memory)
open PacketDecode (Header)

/-- Values visible to packet_decode. The header, inbound packet and node
    identifier reside in three different caller-owned regions. -/
structure DecodeSite where
  pc : Word
  back : Word
  stack : Word
  packet : Word
  node : Word
  header : Word

def Buffers.decoder (b : Buffers) (target returnPC stack : Word) : DecodeSite :=
  ⟨target,returnPC,stack,b.scratch+8080,b.state+72,b.scratch+136⟩

def status (i : Input) : Word := if (reference i).isSome then 0 else 6

def Flag (c : DecodeSite) (i : Input) (m : Memory) : Prop :=
  ∀ d, reference i = some d → m.read64 (c.header+32) = d.header.authdata.flag.toBitVec.zeroExtend 64

theorem decode_status (i : Input) :
    (if (PacketDecode.reference i.node i.packet).isSome then (0 : Word) else 6) = status i := by
  rw [status,reference]
  cases PacketDecode.reference i.node i.packet <;> rfl

theorem drop_status (i : Input) : status i ≠ 0 ↔ reference i = none := by
  unfold status
  cases reference i <;> simp

def fromFlag (flag : Word) : Handler :=
  if flag = 0 then .message else if flag = 1 then .whoareyou else .handshake

theorem Flag.select {b : Buffers} {i : Input} {m : Memory} {pc back sp : Word} {d : Delivery}
    (h : Flag (b.decoder pc back sp) i m) (deliver : reference i = some d) :
    fromFlag (m.read64 (b.scratch+168)) = d.destination := by
  have flag := h d deliver
  change m.read64 (b.scratch+136+32) = _ at flag
  rw [BitVec.add_assoc] at flag
  change m.read64 (b.scratch+168) = _ at flag
  rw [flag]
  exact (dispatch d.header).symm

end Discv5.OnDatagram
