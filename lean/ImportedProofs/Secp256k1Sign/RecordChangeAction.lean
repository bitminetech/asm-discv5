import ImportedProofs.Secp256k1Sign.RecordChangeInvariant

namespace Discv5.RecordBuild.Change

open Discv5.Baseline (Address)
open Discv5.RecordChange (action)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
attribute [local irreducible] RecordBuild.reference signRecord build change

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {key : Fn}
    {before final : StateBytes} {used : Nat} {bs : ByteArray} {read other : ReadByte}
    {buffer : Address}

theorem Outcome.emitted (val : key.val = ofBytesBE sk.toList)
    (post : Outcome x req sk key before final used (some (action used bs))) :
    wire x req.writes sk = some bs := by
  have h := post.agreement
  rw [reference_result key val] at h
  have equal := congrArg Prod.snd h
  change (wire x req.writes sk).map (action used) = some (action used bs) at equal
  cases event : wire x req.writes sk with
  | none => rw [event] at equal; contradiction
  | some bytes =>
    rw [event,Option.map_some] at equal
    exact congrArg some (congrArg EmitRecord.Record.encoding (Option.some.inj equal))

def actionByte (used : Nat) (bs : ByteArray) (i : Nat) : BitVec 8 :=
  if i < 16 then (action used bs).reservation.byte i
  else if i < 24 then Action.littleByte (BitVec.ofNat 64 bs.size) (i-16)
  else if i < 24 + bs.size then bs[i-24]!.toBitVec
  else 0

def Appended (read : ReadByte) (buffer : Address) (used : Nat) (bs : ByteArray) : Prop :=
  (∀ i < 8, window read (buffer + 16) i =
    Action.littleByte (BitVec.ofNat 64 (used + EmitRecord.length bs.size)) i) ∧
  ∀ i < EmitRecord.length bs.size,
    window read (buffer + BitVec.ofNat 64 (24 + used)) i = actionByte used bs i

theorem appended (out : Address) (address : out = buffer + BitVec.ofNat 64 (24 + used))
    (count : ∀ i < 8, window read (buffer + 16) i =
      Action.littleByte (BitVec.ofNat 64 (action used bs).reservation.usedAfter) i)
    (header : ∀ i < 16, window read out i = (action used bs).reservation.byte i)
    (size : ∀ i < 8, window read (out + 16) i = Action.littleByte (BitVec.ofNat 64 bs.size) i)
    (bytes : ∀ i < bs.size, window read out (24 + i) = bs[i]!.toBitVec)
    (pad : ∀ i, 24 + bs.size ≤ i → i < EmitRecord.length bs.size → window read out i = 0) :
    Appended read buffer used bs := by
  refine ⟨count,?_⟩
  intro i hi
  rw [← address,actionByte]
  split
  · exact header i (by omega)
  split
  · have h := size (i-16) (by omega)
    rw [window,show (16 : Address) = BitVec.ofNat 64 16 from rfl,
      BitVec.add_assoc,← BitVec.ofNat_add,show 16+(i-16) = i by omega] at h
    exact h
  split
  · have h := bytes (i-24) (by omega)
    rw [show 24+(i-24) = i by omega] at h
    exact h
  · exact pad i (by omega) hi

theorem Appended.public (one : Appended read buffer used bs) (two : Appended other buffer used bs) :
    (∀ i < 8, window read (buffer + 16) i = window other (buffer + 16) i) ∧
    ∀ i < EmitRecord.length bs.size, window read (buffer + BitVec.ofNat 64 (24 + used)) i =
      window other (buffer + BitVec.ofNat 64 (24 + used)) i :=
  ⟨fun i hi => (one.1 i hi).trans (two.1 i hi).symm,
   fun i hi => (one.2 i hi).trans (two.2 i hi).symm⟩

end Discv5.RecordBuild.Change
