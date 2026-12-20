import Proofs.Discv5IDVerifyOctets
import Reference.Discv5IDSign

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64
open Crypto.Baseline (Region)
open AES128GHASH.RV64 (octets)
open Crypto.HMACSHA256 (stackRegion)

def stack (s : CPU) : Region := stackRegion (s.reg 2) 2416
def callerKey (s : CPU) : Region := ⟨s.reg 10, 32⟩
def callerChallenge (s : CPU) : Region := ⟨s.reg 11, 63⟩
def callerEphemeral (s : CPU) : Region := ⟨s.reg 12, 33⟩
def callerDestination (s : CPU) : Region := ⟨s.reg 13, 32⟩
def output (s : CPU) : Region := ⟨s.reg 14, 64⟩

def inputBytes (s : CPU) (r : Region) : Vector UInt8 r.bytes :=
  ⟨(octets s.mem r.base r.bytes).toArray, by simp [octets]⟩

def inputs (s : CPU) : Input :=
  ⟨inputBytes s (callerKey s), inputBytes s (callerChallenge s), inputBytes s (callerEphemeral s),
    inputBytes s (callerDestination s)⟩

theorem caller_key_bytes (s : CPU) : (inputs s).privateKey.toList = octets s.mem (s.reg 10) 32 := by
  simp [inputs, inputBytes, callerKey]

theorem caller_challenge_bytes (s : CPU) : (inputs s).challenge.toList = octets s.mem (s.reg 11) 63 := by
  simp [inputs, inputBytes, callerChallenge]

theorem caller_destination_bytes (s : CPU) : (inputs s).destination.toList = octets s.mem (s.reg 13) 32 := by
  simp [inputs, inputBytes, callerDestination]

theorem caller_ephemeral_bytes (s : CPU) :
    (inputs s).ephemeralKey.toList = octets s.mem (s.reg 12) 33 := by
  simp [inputs, inputBytes, callerEphemeral]

end Discv5.IDSign.RISCV64
