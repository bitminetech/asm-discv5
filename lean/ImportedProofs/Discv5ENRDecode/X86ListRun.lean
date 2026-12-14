import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86ListHeader

import ImportedProofs.Discv5ENRDecode.X86OrderEvents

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

structure ListHeader (t u : Cpu) : Prop where
  frame : OrderFrame t u
  width : u.regs.get .r9 = t.regs.get .r9
  slot : u.regs.get .r10 = t.regs.get .r10
  header : u.regs.get .rax = BitVec.ofNat 64 (headerBytes (t.regs.get .r9))

variable {base : Val} {layout : LinkLayout} {t : Cpu} {a : Authority}

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def listEvents (base len : Val) :=
  let first := blockEvents base .at497 {}
  if len.toNat ≤ 55 then first else
    (first ++ [(base + 508#64, Extra.highest.instr, [])]) ++ blockEvents base .at512 {}

theorem list_header (live : t.ms = none) (pc : t.rip = base + 497#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a) :
    ∃ seen u, Limited 24 (family base layout) a t seen u ∧
      seen = listEvents base (t.regs.get .r9) ∧ ListHeader t u ∧ u.rip = base + 523#64 := by
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨code.code, code.separate⟩
  have gate := run_list_gate a t live (by
    rw [pc, BitVec.add_assoc]; exact (code.code 523 (by rw [size_eq]; decide)).1)
  have first := gate.replay (b := .at497) pc image code
  have branch : (listGate t).rip =
      if (t.regs.get .r9).toNat ≤ 55 then base + 523#64 else base + 508#64 := by
    simp only [listGate, jumped, compared, cmp_be, setImmediate, pc, BitVec.add_assoc]
    rfl
  have firstEq : parentTrace Block.at497.ops t = blockEvents base .at497 {} :=
    trace497 live rfl pc
  split at branch
  next short =>
    refine ⟨_, _, ⟨first, by count_steps⟩,
      by simpa only [listEvents, if_pos short] using firstEq, ⟨⟨live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩, branch⟩
    rw [headerBytes, if_pos short]; rfl
  next long =>
    have ne : (listGate t).regs.get .r9 ≠ 0#64 := by
      change t.regs.get .r9 ≠ 0#64
      intro zero; rw [zero] at long; contradiction
    have second := Special.scan.replay branch gate.live (first.keeps_code keep image) code
      (by simp [Special.operation, Extra.data])
    rw [run_high_bit _ gate.live ne] at second
    have addr : (highBit (listGate t)).rip = base + 512#64 := by
      change (listGate t).rip + 4#64 = _
      rw [branch, BitVec.add_assoc]; rfl
    have last := (run_long_header a (highBit (listGate t)) gate.live).replay (b := .at512)
      addr ((first.append second).keeps_code keep image) code
    have lastEq : parentTrace Block.at512.ops (highBit (listGate t)) = blockEvents base .at512 {} :=
      trace512 gate.live rfl addr
    refine ⟨_, _, ⟨(first.append second).append last, by count_steps⟩,
      by rw [listEvents, if_neg long, firstEq, branch, lastEq]; rfl,
      ⟨⟨live, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, header_long (Nat.lt_of_not_ge long)⟩, ?_⟩
    simp only [longHeader, incrementWidth, shiftThree, addEight, addr, BitVec.add_assoc]
    rfl

end Discv5.ENRDecode.X86_64
