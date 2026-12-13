import Proofs.Discv5IDVerifyOctets
import Reference.Discv5IDVerify

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64
open Crypto.Baseline (Region)
open AES128GHASH.RV64 (octets)
open Crypto.HMACSHA256 (stackRegion)

def stack (s : CPU) : Region := stackRegion (s.reg 2) 2240
def callerKey (s : CPU) : Region := ⟨s.reg 10, 33⟩
def callerChallenge (s : CPU) : Region := ⟨s.reg 11, 63⟩
def callerHeader (s : CPU) : Region := ⟨s.reg 12, 1064⟩
def callerDestination (s : CPU) : Region := ⟨s.reg 13, 32⟩
def output (s : CPU) : Region := ⟨s.reg 14, 8⟩

def inputBytes (s : CPU) (r : Region) : Vector UInt8 r.bytes :=
  ⟨(octets s.mem r.base r.bytes).toArray, by simp [octets]⟩

def inputs (s : CPU) : Input :=
  ⟨inputBytes s (callerKey s), inputBytes s (callerChallenge s), inputBytes s (callerHeader s),
    inputBytes s (callerDestination s)⟩

theorem caller_key_bytes (s : CPU) : (inputs s).publicKey.toList = octets s.mem (s.reg 10) 33 := by
  simp [inputs, inputBytes, callerKey]

theorem caller_challenge_bytes (s : CPU) : (inputs s).challenge.toList = octets s.mem (s.reg 11) 63 := by
  simp [inputs, inputBytes, callerChallenge]

theorem caller_destination_bytes (s : CPU) : (inputs s).destination.toList = octets s.mem (s.reg 13) 32 := by
  simp [inputs, inputBytes, callerDestination]

private theorem header_bytes (s : CPU) : (inputs s).header.toList = octets s.mem (s.reg 12) 1064 := by
  simp [inputs, inputBytes, callerHeader]

theorem caller_ephemeral_bytes (s : CPU) :
    (inputs s).ephemeralKey.data.toList = octets s.mem (s.reg 12 + 160#64) 33 := by
  have header := header_bytes s
  simp only [Input.ephemeralKey, ByteArray.data_extract, Array.toList_extract, Vector.toList_toArray]
  rw [List.extract_eq_take_drop, header, octets_drop, octets_take _ _ _ _ (by decide)]

theorem caller_signature_bytes (s : CPU) :
    (inputs s).signature.data.toList = octets s.mem (s.reg 12 + 96#64) 64 := by
  have header := header_bytes s
  simp only [Input.signature, ByteArray.data_extract, Array.toList_extract, Vector.toList_toArray]
  rw [List.extract_eq_take_drop, header, octets_drop, octets_take _ _ _ _ (by decide)]

structure PublicInput (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  returnAddress : s.reg 1 = t.reg 1
  keyAddress : s.reg 10 = t.reg 10
  challengeAddress : s.reg 11 = t.reg 11
  headerAddress : s.reg 12 = t.reg 12
  destinationAddress : s.reg 13 = t.reg 13
  outputAddress : s.reg 14 = t.reg 14
  key : (inputs s).publicKey = (inputs t).publicKey
  challenge : (inputs s).challenge = (inputs t).challenge
  ephemeral : (inputs s).ephemeralKey = (inputs t).ephemeralKey
  destination : (inputs s).destination = (inputs t).destination
  signature : (inputs s).signature = (inputs t).signature

theorem PublicInput.digest {s t : CPU} (same : PublicInput s t) :
    (inputs s).digest = (inputs t).digest := by
  rw [Input.digest, Input.digest, same.challenge, same.ephemeral, same.destination]

theorem PublicInput.result {s t : CPU} (same : PublicInput s t) :
    reference (inputs s) = reference (inputs t) := by
  simp only [reference, Input.decodedKey, Input.lowS, same.key, same.signature,
    same.challenge, same.ephemeral, same.destination]

end Discv5.IDVerify.RISCV64
