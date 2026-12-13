import ImportedProofs.Secp256k1PointAffine.X86_64.PowerEntry
import Proofs.P256ModPow.X86Invocation

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.X86_64

/-- Preconditions for entering the exact linked power image with parent permissions. -/
structure PowerAdmission (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  pc : cpu.rip = base
  live : cpu.ms = none
  code : loaded Crypto.P256.ModPow.X86_64.instructions base cpu
  child : loaded Crypto.P256.ModMul.X86_64.instructions (base + BitVec.ofNat 64 multiplierOffset) cpu
  codeValid : (codeRegion base).Valid
  childValid : (childCodeRegion base).Valid
  codeAccess : CodeAuthority Crypto.P256.ModPow.X86_64.instructions base authority
  childAccess : CodeAuthority Crypto.P256.ModMul.X86_64.instructions (base + BitVec.ofNat 64 multiplierOffset) authority
  available : 176 ≤ (cpu.regs.get .rsp).toNat
  stackAlignment : (cpu.regs.get .rsp).toNat % 16 = 8
  source : Readable (input cpu) authority
  exponent : Readable (exponentInput cpu) authority
  config : Readable (constants cpu) authority
  result : Writable (destination cpu) authority
  link : Readable (returnSlot cpu) authority
  frameRead : ∀ p, (stack cpu).Contains p → canonical p = true ∧ authority.readable p
  frameWrite : ∀ p, (stack cpu).Contains p → canonical p = true ∧ authority.writable p
  frameInput : (stack cpu).Disjoint (input cpu)
  frameExponent : (stack cpu).Disjoint (exponentInput cpu)
  frameTable : (stack cpu).Disjoint (constants cpu)
  frameResult : (stack cpu).Disjoint (destination cpu)
  frameLink : (stack cpu).Disjoint (returnSlot cpu)
  resultLink : (destination cpu).Disjoint (returnSlot cpu)
  returnCanonical : canonical (cpu.mem.readSize .q (returnSlot cpu).base) = true
  modulo : Modulus (initialModulus cpu) (initialInverse cpu)
  reduced : initialBase cpu < initialModulus cpu
  one : initialOne cpu = encodeMont (initialModulus cpu) 1

theorem restricted_read {r : Region} {a : Authority} {scope : BorrowScope}
    (h : Readable r a) (held : ∀ p, r.Contains p → scope.protected p) :
    Readable r (restrictAuthority scope a) :=
  ⟨h.extent, fun p hit => ⟨(h.read p hit).1, (h.read p hit).2, held p hit⟩⟩

theorem restricted_write {r : Region} {a : Authority} {scope : BorrowScope}
    (h : Writable r a) (held : ∀ p, r.Contains p → scope.exclusive p) :
    Writable r (restrictAuthority scope a) :=
  ⟨h.extent, fun p hit => ⟨(h.write p hit).1, (h.write p hit).2, held p hit⟩⟩

theorem restricted_code {bytes : List (Array UInt8)} {b : Val}
    {a : Authority} {scope : BorrowScope}
    (h : CodeAuthority bytes b a)
    (held : ∀ off < Crypto.Keccak256.byteLength bytes, scope.protected (b + BitVec.ofNat 64 off)) :
    CodeAuthority bytes b (restrictAuthority scope a) :=
  ⟨fun off hit => ⟨(h.code off hit).1, (h.code off hit).2, held off hit⟩,
    fun p exec write => h.separate p exec.1 write.1⟩

private theorem held_input (base : Val) (cpu : Cpu) (p : Val)
    (hit : (input cpu).Contains p ∨ (exponentInput cpu).Contains p ∨ (constants cpu).Contains p) :
    (scopeAt base cpu).protected p := by
  classical
  by_cases out : (destination cpu).Contains p
  · exact .inr (.inr out)
  · exact .inl (.inr (.inr (.inr ⟨hit, out⟩)))

def PowerAdmission.invocation {base : Val} {cpu : Cpu} {a : Authority}
    (h : PowerAdmission base cpu a) : Invocation base where
  cpu := cpu
  authority := restrictAuthority (scopeAt base cpu) a
  pc := h.pc
  live := h.live
  code := h.code
  child := h.child
  codeValid := h.codeValid
  childValid := h.childValid
  codeAccess := restricted_code h.codeAccess fun _ hit =>
    .inl (.inl (caller_region_contains_offset _ h.codeValid _ hit))
  childAccess := restricted_code h.childAccess fun _ hit =>
    .inl (.inr (.inl (caller_region_contains_offset _ h.childValid _ hit)))
  available := h.available
  stackAlignment := h.stackAlignment
  source := restricted_read h.source fun p hit => held_input base cpu p (.inl hit)
  exponent := restricted_read h.exponent fun p hit => held_input base cpu p (.inr (.inl hit))
  config := restricted_read h.config fun p hit => held_input base cpu p (.inr (.inr hit))
  result := restricted_write h.result fun _ hit => .inr hit
  link := restricted_read h.link fun _ hit => .inl (.inr (.inr (.inl hit)))
  frameRead := fun p hit => ⟨(h.frameRead p hit).1, (h.frameRead p hit).2, .inr (.inl hit)⟩
  frameWrite := fun p hit => ⟨(h.frameWrite p hit).1, (h.frameWrite p hit).2, .inl hit⟩
  frameInput := h.frameInput
  frameExponent := h.frameExponent
  frameTable := h.frameTable
  frameResult := h.frameResult
  frameLink := h.frameLink
  resultLink := h.resultLink
  permissions := ⟨fun _ p => p.2, fun _ p => p.2, fun _ p => p.2⟩
  returnCanonical := h.returnCanonical
  modulo := h.modulo
  reduced := h.reduced
  one := h.one

end Discv5.Imported.Secp256k1PointAffine.X86_64
