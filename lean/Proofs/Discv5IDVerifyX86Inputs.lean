import Proofs.Discv5IDVerifyOctets
import Proofs.X86_64.Memory
import Reference.Discv5IDVerify

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.Baseline (Region)
open AES128GHASH.RV64 (octets)
open Crypto.HMACSHA256 (stackRegion)

def stack (s : Cpu) : Region := stackRegion (s.regs.get .rsp + 8#64) 2072
def callerKey (s : Cpu) : Region := ⟨s.regs.get .rdi, 33⟩
def callerChallenge (s : Cpu) : Region := ⟨s.regs.get .rsi, 63⟩
def callerHeader (s : Cpu) : Region := ⟨s.regs.get .rdx, 1064⟩
def callerDestination (s : Cpu) : Region := ⟨s.regs.get .rcx, 32⟩
def output (s : Cpu) : Region := ⟨s.regs.get .r8, 8⟩

def inputBytes (s : Cpu) (r : Region) : Vector UInt8 r.bytes :=
  ⟨(octets (byteView s.mem) r.base r.bytes).toArray, by simp [octets]⟩

def inputs (s : Cpu) : Input :=
  ⟨inputBytes s (callerKey s), inputBytes s (callerChallenge s), inputBytes s (callerHeader s),
    inputBytes s (callerDestination s)⟩

theorem caller_key_bytes (s : Cpu) :
    (inputs s).publicKey.toList = octets (byteView s.mem) (s.regs.get .rdi) 33 := by
  simp [inputs, inputBytes, callerKey]

theorem caller_challenge_bytes (s : Cpu) :
    (inputs s).challenge.toList = octets (byteView s.mem) (s.regs.get .rsi) 63 := by
  simp [inputs, inputBytes, callerChallenge]

theorem caller_destination_bytes (s : Cpu) :
    (inputs s).destination.toList = octets (byteView s.mem) (s.regs.get .rcx) 32 := by
  simp [inputs, inputBytes, callerDestination]

private theorem header_bytes (s : Cpu) :
    (inputs s).header.toList = octets (byteView s.mem) (s.regs.get .rdx) 1064 := by
  simp [inputs, inputBytes, callerHeader]

theorem caller_ephemeral_bytes (s : Cpu) :
    (inputs s).ephemeralKey.data.toList = octets (byteView s.mem) (s.regs.get .rdx + 160#64) 33 := by
  simp only [Input.ephemeralKey, ByteArray.data_extract, Array.toList_extract, Vector.toList_toArray]
  rw [List.extract_eq_take_drop, header_bytes, octets_drop, octets_take _ _ _ _ (by decide)]

theorem caller_signature_bytes (s : Cpu) :
    (inputs s).signature.data.toList = octets (byteView s.mem) (s.regs.get .rdx + 96#64) 64 := by
  simp only [Input.signature, ByteArray.data_extract, Array.toList_extract, Vector.toList_toArray]
  rw [List.extract_eq_take_drop, header_bytes, octets_drop, octets_take _ _ _ _ (by decide)]

structure PublicInput (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  returnAddress : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
  keyAddress : s.regs.get .rdi = t.regs.get .rdi
  challengeAddress : s.regs.get .rsi = t.regs.get .rsi
  headerAddress : s.regs.get .rdx = t.regs.get .rdx
  destinationAddress : s.regs.get .rcx = t.regs.get .rcx
  outputAddress : s.regs.get .r8 = t.regs.get .r8
  key : (inputs s).publicKey = (inputs t).publicKey
  challenge : (inputs s).challenge = (inputs t).challenge
  ephemeral : (inputs s).ephemeralKey = (inputs t).ephemeralKey
  destination : (inputs s).destination = (inputs t).destination
  signature : (inputs s).signature = (inputs t).signature

theorem PublicInput.digest {s t : Cpu} (same : PublicInput s t) :
    (inputs s).digest = (inputs t).digest := by
  rw [Input.digest, Input.digest, same.challenge, same.ephemeral, same.destination]

theorem PublicInput.result {s t : Cpu} (same : PublicInput s t) :
    reference (inputs s) = reference (inputs t) := by
  simp only [reference, Input.decodedKey, Input.lowS, same.key, same.signature,
    same.challenge, same.ephemeral, same.destination]

end Discv5.IDVerify.X86_64
