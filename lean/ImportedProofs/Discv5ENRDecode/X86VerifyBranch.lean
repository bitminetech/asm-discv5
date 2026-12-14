import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86VerifyTest

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {p : Val} {extent : Nat}

open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.Baseline (CallAccess)

open Discv5.IDVerify.X86_64 (VerifierResident verifierRegion verifier_resident_after_frame
  native_input hash_digest_octets)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)
variable {child : Authority} {trace : List Event} {back : Val}
open EthLib.Networking.Enr (Enr)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (memoryBytes32)
variable {record : Enr} {key : ByteArray} {initial : Mem} {capacity : Nat} {bytes : List UInt8}

open Discv5.Imported.Secp256k1Verify (inputOfBytes)
variable {data : ByteArray}

def verdictEvents (base scratch status : Val) :=
  let first := blockEvents base .at1139 {}
  if status = 0#64 then first ++ blockEvents base .at1144 {rbp := scratch} else first

theorem VerifyStep.branch (c : VerifyStep base layout a child s t u trace)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (img : ScanImages base layout t) (pc : t.rip = base + 1111#64)
    (w : WorkBuffer base a s off wire) (vals : VerifyBytes s t record key data)
    (h : VerifyContext base layout a child s off wire) :
    ∃ v events, Limited 16 (family base layout) a u events v ∧
      events = verdictEvents base s.regs.rsi (u.regs.get .rax) ∧
      Frame s v ∧ Unchanged t.mem v.mem (outputBase s) 3208 ∧
      ((v.rip = base + 1154#64 ∧ validSignature key data record = true) ∨
       (v.rip = base + 1158#64 ∧ validSignature key data record = false)) := by
  obtain ⟨after, out⟩ := c.preserves r ctx img pc h.safe
  have current := (c.stable h).scan ctx img
  obtain ⟨here, valid⟩ := c.result r ctx img pc w vals
  have target := (ctx.mapping.code.code 1158 (by rw [size_eq]; decide)).1
  have test := run_verifyTest a u after.regs.live (by rw [here, BitVec.add_assoc]; exact target)
  have first := test.replay (b := .at1139) here current.parent ctx.mapping.code
  have branch : (verifyTest u).rip =
      if u.regs.get .rax = 0#64 then base + 1144#64 else base + 1158#64 := by
    simp [verifyTest, here, BitVec.add_assoc]
  have firstEq : parentTrace Block.at1139.ops u = blockEvents base .at1139 {} :=
    trace1139 after.regs.live rfl here
  have f := after.frame
  by_cases zero : u.regs.get .rax = 0#64
  · rw [if_pos zero] at branch
    have regs : ParseRegisters s (verifyTest u) :=
      ⟨after.regs.live, after.regs.forward, after.regs.stack, after.regs.input,
        after.regs.scratch, after.regs.output⟩
    obtain ⟨check, next⟩ := run_checkVerdict regs branch h.read target
    have seen := first.keeps_code ⟨ctx.mapping.code.code, ctx.mapping.code.separate⟩ current.parent
    have last := check.replay (b := .at1144) branch seen ctx.mapping.code
    have lastEq : parentTrace Block.at1144.ops (verifyTest u) = blockEvents base .at1144 {rbp := s.regs.rsi} :=
      trace1144 regs.live rfl branch regs.scratch
    refine ⟨_, _, ⟨first.append last, by count_steps⟩,
      by simp only [verdictEvents, if_pos zero, firstEq, lastEq], ⟨f.live, f.stack, f.link, f.saved⟩, out, ?_⟩
    by_cases no : u.mem.readSize .q (verdictPtr s) = 0#64
    · refine .inr ⟨next.trans (if_pos no), ?_⟩
      exact Bool.eq_false_iff.mpr fun yes => (valid.mp yes).2 no
    · exact .inl ⟨next.trans (if_neg no), valid.mpr ⟨zero, no⟩⟩
  · rw [if_neg zero] at branch
    exact ⟨_, _, ⟨first, by count_steps⟩,
      by simp only [verdictEvents, if_neg zero, firstEq], ⟨f.live, f.stack, f.link, f.saved⟩, out,
      .inr ⟨branch, Bool.eq_false_iff.mpr fun yes => zero (valid.mp yes).1⟩⟩

end Discv5.ENRDecode.X86_64
