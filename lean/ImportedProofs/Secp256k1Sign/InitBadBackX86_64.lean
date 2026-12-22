import ImportedProofs.Secp256k1Sign.InitBadSegmentsX86_64

namespace Discv5.Init.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.X86_64 (Image family)
open Crypto.Keccak256 (byteLength)
open RecordBuild.Change (window)

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

open Crypto.Keccak256 (fetchBytes instructionAt decodedBytes)

theorem decode_outside (decoder : Array UInt8 → Option Instr) (chunks : List (Array UInt8))
    (off : Nat) (away : byteLength chunks < off) : Crypto.X86_64.FieldReplay.decodeAt decoder chunks off = none := by
  cases h : Crypto.X86_64.FieldReplay.decodeAt decoder chunks off with
  | none => rfl
  | some i =>
    unfold Crypto.X86_64.FieldReplay.decodeAt instructionAt at h
    obtain ⟨sites,scanned,lookup⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨entry,picked,exactOp⟩ := Option.bind_eq_some_iff.mp lookup
    have site : entry = (off,i) :=
      Prod.ext (by simpa using List.find?_some picked) (Option.some.inj exactOp)
    have member := List.mem_of_find?_eq_some picked
    rw [site] at member
    obtain ⟨piece⟩ := decodedBytes scanned member
    rw [piece.partition,byteLength,List.flatMap_append,List.length_append] at away
    have addr := piece.address
    unfold byteLength at addr
    omega

theorem outside (r : Routine) (s : Cpu) (pc : s.rip = 2097205) :
    Crypto.X86_64.FieldReplay.fetch ((family keyBase).decoder r) ((family keyBase).bytes r)
      ((family keyBase).address r) s = none := by
  let f := family keyBase
  have bound : byteLength (f.bytes r) < (s.rip - f.address r).toNat := by
    have h : Present (f.address r) (f.bytes r) := present r
    obtain ⟨lo,hi,_⟩ := h
    rw [pc,BitVec.toNat_sub]
    change _ < (2^64 - (f.address r).toNat + 2097205) % 2^64
    omega
  change (Crypto.X86_64.FieldReplay.decodeAt (f.decoder r) (f.bytes r) (s.rip - f.address r).toNat).bind
    (fun i => f.decoder r (fetchBytes (fun q => UInt8.ofBitVec (s.mem.read q)) s.rip i.len)) = none
  rw [decode_outside _ _ _ bound]
  rfl

end Discv5.Init.X86_64.Example
