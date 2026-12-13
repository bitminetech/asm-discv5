import ImportedProofs.Secp256k1PointAffine.X86_64.Prefix

namespace Discv5.Imported.Secp256k1PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64 (read_limbs_of_agreement write_one_outside written_limbs written_outside)
open Crypto.Kzg.FrMul.X86_64 (outputWord)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Ed25519.ScalarReduce.X86_64 (oneMemory)

def oneRegion (s : Cpu) : Region := regionSlice (callStack s) 216 32

theorem one_base (s : Cpu) : (oneRegion s).base = s.regs.get .rsp - 88#64 := by
  rw [oneRegion, callStack, stackRegion_slice _ _ _ _ (by decide)]

private theorem literal_writes (s : Cpu) :
    byteView (oneMemory s) = writeWords (byteView s.mem) (s.regs.get .rsp + 32#64)
      (outputWord (⟨1, 0, 0, 0⟩ : Words)) 4 := by
  let p := s.regs.get .rsp
  have off8 : p + 32#64 + 8#64 = p + 40#64 := by bv_omega
  have off16 : p + 32#64 + 16#64 = p + 48#64 := by bv_omega
  have off24 : p + 32#64 + 24#64 = p + 56#64 := by bv_omega
  simp only [oneMemory, byteView_write64, writeWords, outputWord,
    Nat.reduceMul, BitVec.add_zero]
  change _ = ((((byteView s.mem).write64 (p + 32#64) 1).write64 (p + 32#64 + 8#64) 0)
    |>.write64 (p + 32#64 + 16#64) 0).write64 (p + 32#64 + 24#64) 0
  rw [off8, off16, off24]

private theorem literal_contents (s : Cpu) :
    readLimbs (oneMemory s) (s.regs.get .rsp + 32#64) = (⟨1, 0, 0, 0⟩ : Words) :=
  written_limbs _ _ (literal_writes s)

attribute [local irreducible] entryState powerEntry

theorem WrapperEntry.entry_keeps_outside_one {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (p : Val) (away : ¬(oneRegion s).Contains p) :
    (entryState s).mem.read p = (Crypto.HMACSHA256.X86_64.pushedMemory s 6).read p := by
  let written := {s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 120#64), mem := Crypto.HMACSHA256.X86_64.pushedMemory s 6}
  have addr : written.regs.get .rsp + 32#64 = (oneRegion s).base := by
    change (s.regs.set .rsp (s.regs.get .rsp - 120#64)).get .rsp + 32#64 = _
    rw [Regs.get_set_same, one_base]
    bv_omega
  have stored := literal_writes written
  rw [addr] at stored
  have valid : (oneRegion s).Valid :=
    regionSlice_valid _ 216 32 h.stackRead.extent (by change 248 ≤ 304; decide)
  rw [(entry_effect s h.live).memory]
  exact written_outside _ valid (by change 32 ≤ 32; decide) _ stored p away

theorem entry_one_value (s : Cpu) (live : s.ms = none) :
    (readLimbs (entryState s).mem (oneRegion s).base).value = 1 := by
  have stored := literal_contents {s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 120#64), mem := Crypto.HMACSHA256.X86_64.pushedMemory s 6}
  have addr : (s.regs.set .rsp (s.regs.get .rsp - 120#64)).get .rsp + 32#64 = (oneRegion s).base := by
    rw [Regs.get_set_same, one_base]
    bv_omega
  rw [(entry_effect s live).memory]
  have rewrite := congrArg Words.value stored
  change (readLimbs _ ((s.regs.set .rsp (s.regs.get .rsp - 120#64)).get .rsp + 32#64)).value = 1 at rewrite
  rwa [addr] at rewrite

theorem WrapperEntry.power_one_value {s : Cpu} {a : Authority} (h : WrapperEntry s a)
    (permissions : ScopedAuthority (scope s) a) :
    let c := (h.power_admission permissions).invocation
    (readLimbs c.returned.mem (oneRegion s).base).value = 1 := by
  let c := (h.power_admission permissions).invocation
  have entered := power_entry_effect s h.live h.power_target
  have valid := regionSlice_valid _ 216 32 h.stackRead.extent (by change 248 ≤ 304; decide)
  have slot := regionSlice_valid _ 176 8 h.stackRead.extent (by change 184 ≤ 304; decide)
  have frameApart := regionSlices_disjoint _ 0 176 216 32 h.stackRead.extent (by decide) (by change 248 ≤ 304; decide)
  have outputApart := regionSlices_disjoint _ 184 32 216 32 h.stackRead.extent (by decide) (by change 248 ≤ 304; decide)
  have linkApart := regionSlices_disjoint _ 176 8 216 32 h.stackRead.extent (by decide) (by change 248 ≤ 304; decide)
  have kept : ∀ p, (oneRegion s).Contains p → c.returned.mem.read p = (entryState s).mem.read p := by
    intro p hit
    have awayFrame : ¬(Crypto.P256.ModPow.X86_64.stack (powerEntry s)).Contains p := by
      rw [power_stack_slice entered]
      exact fun other => frameApart p ⟨other, hit⟩
    have awayResult : ¬(Crypto.P256.ModPow.X86_64.destination (powerEntry s)).Contains p := by
      rw [power_result_slice entered]
      exact fun other => outputApart p ⟨other, hit⟩
    have afterCall := c.final_frame p awayFrame awayResult
    have outside : ¬(regionSlice (callStack s) 176 8).Contains p := fun other => linkApart p ⟨other, hit⟩
    have call := write_one_outside (entryState s).mem _ slot (by change 8 ≤ 8; decide) (s.rip + 0x55#64) p outside
    have addr : (regionSlice (callStack s) 176 8).base = s.regs.get .rsp - 128#64 := by
      rw [← power_link_slice entered]
      exact entered.stack
    rw [addr] at call
    rw [show c.cpu = powerEntry s from rfl, entered.memory] at afterCall
    exact afterCall.trans call
  have words := read_limbs_of_agreement (entryState s).mem c.returned.mem (oneRegion s) valid
    (by change 32 ≤ 32; decide) kept
  change (readLimbs c.returned.mem (oneRegion s).base).value = 1
  rw [words]
  exact entry_one_value s h.live

end Discv5.Imported.Secp256k1PointAffine.X86_64
