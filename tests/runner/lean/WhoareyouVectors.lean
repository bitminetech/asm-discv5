import ImportedProofs.Secp256k1Sign.WhoControl

open Discv5 Discv5.OnWhoareyou
open EthLibIdentity.Cryptography.Secp256k1 (Point)
open Discv5.SendMessage (Word)

private def emptyBytes (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

private def writeAt (m : ByteArray) (pos : Nat) (data : ByteArray) : ByteArray :=
  data.copySlice 0 m pos data.size

private def putWord (m : ByteArray) (pos : Nat) (n : Nat) : ByteArray :=
  writeAt m pos ⟨Array.ofFn fun i : Fin 8 => UInt8.ofNat (n >>> (8*i.val))⟩

private def vectorBytes (n : Nat) (fn : Nat → BitVec 8) : ByteArray :=
  ⟨Array.ofFn fun i : Fin n => UInt8.ofBitVec (fn i.val)⟩

private def stateBase := 65536
private def context := 393216
private def actions := 524288
private def q (slot : Nat) := 233136 + 152 * slot

private def buildCase (isa : PacketEncode.Architecture) (kind : Nat) : Except String ByteArray := do
  let j := if kind == 7 then 31 else 0
  let cap := if kind == 6 then 24 else 2048
  let now := if kind == 7 then 18446744073709551615 else 117
  let mut m := emptyBytes 245392
  let mut s := emptyBytes 65536
  let mut a := emptyBytes 2048
  let seed : Random.Reference.Key := fun k => BitVec.ofNat 8 (k.val + kind)
  let src := Vector.replicate 32 (9 : UInt8)
  let dst := Vector.replicate 32 (27 : UInt8)
  let ep := ShellSockaddr.UDPEndpoint.ipv4 ⟨Vector.replicate 4 1,none,some 30303,none⟩ 30303
  let key := if kind == 3 then 0 else 1
  m := m.set! 31 key
  m := writeAt m 72 ⟨src.toArray⟩
  m := putWord m 104 3
  m := writeAt m 112 ⟨(Vector.ofFn fun k => UInt8.ofBitVec (seed k)).toArray⟩
  m := putWord m 144 13
  m := putWord m 184 4
  m := writeAt m 192 ⟨#[0xc3,1,2,3]⟩
  m := writeAt m (q j) ⟨dst.toArray⟩
  if kind != 2 then m := writeAt m (q j+32) Point.generator.encodeCompressed
  m := writeAt m (q j+72) ⟨Array.ofFn fun k =>
    UInt8.ofBitVec (SendPacket.endpointBytes ep (fun _ => 0) k)⟩
  m := putWord m (q j+104) 723
  m := putWord m (q j+112) 139
  m := m.set! (q j+124) (if kind == 1 then 2 else 1)
  m := m.set! (q j+125) 1
  m := putWord m (q j+128) 915
  s := putWord s 0 65536
  s := putWord s 8 stateBase
  s := putWord s 16 actions
  s := putWord s 24 now
  s := putWord s 152 (if kind == 0 then 140 else 139)
  s := putWord s 224 (if kind == 4 then 3 else 2)
  s := writeAt s 688 (vectorBytes 63 fun k => BitVec.ofNat 8 (k+19))
  a := putWord a 0 cap
  a := putWord a 8 24
  let before := m ++ s ++ a
  let mem : Arm64.Memory := ⟨fun addr =>
    let k := addr.toNat
    let byte := if stateBase ≤ k ∧ k < stateBase + m.size then m[k-stateBase]!
      else if context ≤ k ∧ k < context + s.size then s[k-context]!
      else if actions ≤ k ∧ k < actions + a.size then a[k-actions]! else 0
    some (some ⟨true,true,false,false,true⟩,byte.toBitVec)⟩
  let sp : BitVec 64 := match isa with
    | .x86_64 => 917512
    | _ => 917504
  let input : Input := ⟨mem,
    ⟨65536,⟨393216,65536⟩,⟨524288,cap⟩,.reply,24,isa,sp⟩,
    ⟨src,dst,ep,fun _ => 0,.empty,seed,13,
     fun _ => ⟨⟨0,fun _ => 0,fun _ => 0⟩,0,Vector.replicate 16 0⟩,BitVec.ofNat 64 now,cap,0⟩⟩
  let expected : Route := match kind with
    | 0 => .miss
    | 1 => .duplicate
    | 2 => .badDerivation
    | 3 => .badSignature
    | 4 => .packet false true
    | _ => .packet true true
  unless route input = expected do throw s!"case {kind} reached {repr (route input)}"
  for e in reference input do
    match e with
    | .advance ctr => m := putWord m 144 ctr.toNat
    | .install k value =>
      m := writeAt m (200112 + 112*k) (vectorBytes 112 (SessionPut.payloadByte value))
    | .send action =>
      let r := action.reservation
      a := putWord a 16 r.usedAfter
      a := writeAt a r.offset (vectorBytes r.length r.byte)
      a := writeAt a (r.offset + 16) ⟨Array.ofFn fun k =>
        UInt8.ofBitVec (SendPacket.endpointBytes action.destination action.padding k)⟩
      a := putWord a (r.offset + 48) action.packet.size
      a := writeAt a (r.offset + 56) action.packet
    | .answered k nonce deadline =>
      m := writeAt m (q k+112) ⟨nonce.toArray⟩
      m := m.set! (q k+124) 2
      m := putWord m (q k+128) deadline.toNat
    | .resend sends => unless sends.isEmpty do throw "unexpected extra request"
  return before ++ m ++ a

def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "expected output path")
  let mut data := ByteArray.empty
  for kind in [:8] do
    let bytes ← IO.ofExcept (buildCase .arm64 kind)
    for isa in [PacketEncode.Architecture.x86_64, .riscv64] do
      let other ← IO.ofExcept (buildCase isa kind)
      unless bytes == other do
        throw (IO.userError s!"WHOAREYOU reference differs across architectures in case {kind}")
    data := data ++ bytes
  IO.FS.writeBinFile output data
