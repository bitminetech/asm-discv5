import Proofs.Discv5ENRTextDecodeRISCV64DecodeStart
import Proofs.Discv5ENRTextDecodeRISCV64DecodedSextet
import Proofs.Discv5ENRTextDecodeRISCV64Emit

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

def decodeSextetState (p : Placement) (s : Machine) (base remaining text : Address) :=
  let byte := decodeByte p s text
  sextetState (decodeReady s base remaining text byte) base byte

def roundAccumulated (p : Placement) (s : Machine) (base remaining text acc : Address)
    (held : Nat) (sextet : BitVec 6) :=
  accumulated (decodeSextetState p s base remaining text) base acc (BitVec.ofNat 64 held) sextet

def roundResult (p : Placement) (s : Machine) (base remaining text acc output : Address)
    (held : Nat) (sextet : BitVec 6) :=
  let stage := roundAccumulated p s base remaining text acc held sextet
  if held + 6 < 8 then stage
  else emitted p stage base (push acc sextet) (BitVec.ofNat 64 held + 6#64) output

def writeDecoded (p : Placement) :
    Std.ExtHashMap Nat (BitVec 8) → Address → List (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  | mem, _, [] => mem
  | mem, output, byte :: tail =>
      writeDecoded p (mem.insert (p.physical output).toNat byte) (output+1#64) tail

structure RoundGrant (p : Placement) (s : Machine) (base remaining text acc output : Address)
    (held : Nat) (sextet : BitVec 6) : Prop where
  input : DecodeInputGrant p s base remaining text
  symbol : alphabet (decodeByte p s text) = some sextet
  classify : SextetGrant p (decodeReady s base remaining text (decodeByte p s text))
    base (decodeByte p s text)
  accumulate : AccumulateGrant p (decodeSextetState p s base remaining text)
    base acc (BitVec.ofNat 64 held) sextet
  emit : 8 ≤ held + 6 →
    EmitGrant p (roundAccumulated p s base remaining text acc held sextet)
      base (push acc sextet) (BitVec.ofNat 64 held + 6#64) output

theorem decode_round {p : Placement} {s : Machine} {base remaining text acc output : Address}
    {held : Nat} {sextet : BitVec 6} (h : RoundGrant p s base remaining text acc output held sextet)
    (nonempty : remaining ≠ 0#64) (heldFit : held < 8) :
    let final := roundResult p s base remaining text acc output held sextet
    (∃ steps ≤ 27, RunsFor base steps s final) ∧ final.regs.get? .PC = some (base+212#64) ∧
      final.mem = writeDecoded p s.mem output (stream acc held [sextet]) := by
  intro final
  have first := decode_input h.input nonempty
  obtain ⟨⟨steps,bound,second⟩,_,_⟩ := decoded_sextet h.classify h.symbol
  have third := accumulate h.accumulate
  have run := (first.trans second).trans third
  have m0 := decode_input_memory s base remaining text (decodeByte p s text)
  have m1 := sextet_memory (decodeReady s base remaining text (decodeByte p s text)) base (decodeByte p s text)
  have m2 := accumulated_memory (decodeSextetState p s base remaining text) base acc (BitVec.ofNat 64 held) sextet
  have same : (roundAccumulated p s base remaining text acc held sextet).mem = s.mem :=
    m2.trans (m1.trans m0)
  have bits : (BitVec.ofNat 64 held + 6#64).toNat = held + 6 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    change (held % 2^64 + 6) % 2^64 = held + 6
    rw [Nat.mod_eq_of_lt (show held < 2^64 by omega),Nat.mod_eq_of_lt (show held+6 < 2^64 by omega)]
  dsimp only [final,roundResult]
  by_cases small : held + 6 < 8
  · rw [if_pos small]
    have pc := accumulated_pc (decodeSextetState p s base remaining text) base acc (BitVec.ofNat 64 held) sextet
    rw [bits,if_pos small] at pc
    have reference : stream acc held [sextet] = [] := by simp only [stream,small,if_true]
    rw [reference]
    exact ⟨⟨5+steps+5,by omega,run⟩,pc,same⟩
  rw [if_neg small]
  have emit := emit_byte (h.emit (by omega))
  have byte := emitted_reference (push acc sextet) held heldFit (by omega)
  have dit := emit_memory p (roundAccumulated p s base remaining text acc held sextet)
    base (push acc sextet) (BitVec.ofNat 64 held+6#64) output
  rw [byte] at dit
  have reference : stream acc held [sextet] = [(push acc sextet >>> (held+6-8)).truncate 8] := by
    simp only [stream,small,if_false]
  rw [reference]
  refine ⟨⟨5+steps+5+5,by omega,run.trans emit⟩,read_put _ _ _,?_⟩
  change _ = s.mem.insert (p.physical output).toNat _
  change _ = (roundAccumulated p s base remaining text acc held sextet).mem.insert _ _ at dit
  rw [dit,same]

def decodeRoundTrace (base text output : Address) (held : Nat) (digit : BitVec 6) : List PublicAccess :=
  decodeInputTrace base text ++ sextetTrace base (sextetByte digit) ++
    pcEvents base [278,280,284,286,288] ++ if held + 6 < 8 then [] else emitStoreTrace base output

theorem decode_round_observed {p : Placement} {s : Machine} {base remaining text acc output : Address}
    {held : Nat} {digit : BitVec 6} (h : RoundGrant p s base remaining text acc output held digit)
    (due : remaining ≠ 0#64) :
    ObservedSteps base s (decodeRoundTrace base text output held digit)
      (roundResult p s base remaining text acc output held digit) := by
  have fetched := decode_input_observed h.input due
  have converted := sextet_observed h.classify
  have recoded := sextet_inverse h.symbol
  have pushed := accumulate_observed h.accumulate
  have beforeStore := (fetched.append converted).append pushed
  unfold decodeRoundTrace roundResult
  rw [recoded]
  by_cases short : held + 6 < 8
  · simp only [if_pos short,List.append_nil]
    exact beforeStore
  · simp only [if_neg short]
    exact beforeStore.append (emit_byte_observed (h.emit (by omega)))

end Discv5.ENRTextDecode.RISCV64
