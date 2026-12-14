import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86PortTest

import ImportedProofs.Discv5ENRDecode.X86OrderEvents
import ImportedProofs.Discv5ENRDecode.X86TracePorts
import ImportedProofs.Discv5ENRDecode.X86TraceOptional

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

open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

theorem port_leading_iff {wire : ByteArray} {row : Record} (fit : row.offset + row.length ≤ wire.size)
    (bound : wire.size ≤ 300) (count : t.regs.get .r9 = BitVec.ofNat 64 row.length)
    (payload : ∀ h : row.offset < wire.size,
      t.mem.read (t.regs.get .r8) = wire[row.offset].toBitVec) :
    (t.regs.get .r9 = 0 ∨ t.mem.read (t.regs.get .r8) ≠ 0) ↔ leadingValid wire row := by
  have empty : t.regs.get .r9 = 0 ↔ row.length = 0 := by
    rw [count, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  rw [leadingValid, empty]
  by_cases zero : row.length = 0
  · simp [zero]
  · have inside : row.offset < wire.size := by omega
    have data : row.offset < wire.data.size := inside
    rw [payload inside, getElem!_pos wire.data row.offset data]
    have same : wire[row.offset].toBitVec = 0 ↔ wire.data[row.offset] = 0 := by
      change wire.data[row.offset].toBitVec = 0 ↔ _
      exact UInt8.toBitVec_inj
    exact or_congr Iff.rfl (not_congr same)

def udpLeadingEvents (base ptr count : Val) :=
  let first := blockEvents base .at685 {}
  if count = 0 then first else first ++ blockEvents base .at690 {r8 := ptr}

theorem udp_leading (r : ScanState s t a off wire rows) (pc : t.rip = base + 685#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a)
    (read : t.regs.get .r9 ≠ 0 → DataPermitted a ⟨false, t.regs.get .r8, 1⟩) :
    ∃ trace u, Limited 16 (family base layout) a t trace u ∧
      trace = udpLeadingEvents base (t.regs.get .r8) (t.regs.get .r9) ∧ ScanState s u a off wire rows ∧
      u.regs = t.regs ∧ u.mem = t.mem ∧
      u.rip = if t.regs.get .r9 = 0 ∨ t.mem.read (t.regs.get .r8) ≠ 0
        then base + 700#64 else base + 886#64 := by
  have target : canonical (base + 700#64) = true := (code.code 700 (by rw [size_eq]; decide)).1
  have test := run_udpEmpty a t r.regs.live (by rw [pc, BitVec.add_assoc]; exact target)
  have first := Run.replay (b := .at685) test pc image code
  have firstEq : parentTrace Block.at685.ops t = blockEvents base .at685 {} := trace685 r.regs.live rfl pc
  by_cases empty : t.regs.get .r9 = 0
  · refine ⟨_, _, ⟨first, by count_steps⟩,
    by simp only [udpLeadingEvents, if_pos empty, firstEq], ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, rfl, rfl, ?_⟩
    simp only [udpEmpty, if_pos empty, if_pos (Or.inl empty), pc, BitVec.add_assoc]
    rfl
  have next : (udpEmpty t).rip = base + 690#64 := by
    simp only [udpEmpty, if_neg empty, pc, BitVec.add_assoc]; rfl
  have bad : canonical (base + 886#64) = true := (code.code 886 (by rw [size_eq]; decide)).1
  have check := run_udpByte a (udpEmpty t) test.live (read empty)
    (by rw [next, BitVec.add_assoc]; exact bad)
  have second := first.append (Run.replay (b := .at690) check next
    (first.keeps_code ⟨code.code, code.separate⟩ image) code)
  have secondEq : parentTrace Block.at690.ops (udpEmpty t) = blockEvents base .at690 {r8 := t.regs.get .r8} :=
    trace690 test.live rfl next rfl
  refine ⟨_, _, ⟨second, by count_steps⟩,
    by simp only [udpLeadingEvents, if_neg empty, firstEq, secondEq], ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, rfl, rfl, ?_⟩
  simp only [udpByte, next, empty, false_or, ne_eq, ite_not, BitVec.add_assoc]
  rfl

def udp6LeadingEvents (base ptr count : Val) :=
  let first := blockEvents base .at792 {}
  if count = 0 then first else first ++ blockEvents base .at797 {r8 := ptr}

theorem udp6_leading (r : ScanState s t a off wire rows) (pc : t.rip = base + 792#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a)
    (read : t.regs.get .r9 ≠ 0 → DataPermitted a ⟨false, t.regs.get .r8, 1⟩) :
    ∃ trace u, Limited 16 (family base layout) a t trace u ∧
      trace = udp6LeadingEvents base (t.regs.get .r8) (t.regs.get .r9) ∧ ScanState s u a off wire rows ∧
      u.regs = t.regs ∧ u.mem = t.mem ∧
      u.rip = if t.regs.get .r9 = 0 ∨ t.mem.read (t.regs.get .r8) ≠ 0
        then base + 803#64 else base + 886#64 := by
  have target : canonical (base + 803#64) = true := (code.code 803 (by rw [size_eq]; decide)).1
  have test := run_udp6Empty a t r.regs.live (by rw [pc, BitVec.add_assoc]; exact target)
  have first := Run.replay (b := .at792) test pc image code
  have firstEq : parentTrace Block.at792.ops t = blockEvents base .at792 {} := trace792 r.regs.live rfl pc
  by_cases empty : t.regs.get .r9 = 0
  · refine ⟨_, _, ⟨first, by count_steps⟩,
    by simp only [udp6LeadingEvents, if_pos empty, firstEq], ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, rfl, rfl, ?_⟩
    simp only [udp6Empty, if_pos empty, if_pos (Or.inl empty), pc, BitVec.add_assoc]
    rfl
  have next : (udp6Empty t).rip = base + 797#64 := by
    simp only [udp6Empty, if_neg empty, pc, BitVec.add_assoc]; rfl
  have bad : canonical (base + 886#64) = true := (code.code 886 (by rw [size_eq]; decide)).1
  have check := run_udp6Byte a (udp6Empty t) test.live (read empty)
    (by rw [next, BitVec.add_assoc]; exact bad)
  have second := first.append (Run.replay (b := .at797) check next
    (first.keeps_code ⟨code.code, code.separate⟩ image) code)
  have secondEq : parentTrace Block.at797.ops (udp6Empty t) = blockEvents base .at797 {r8 := t.regs.get .r8} :=
    trace797 test.live rfl next rfl
  refine ⟨_, _, ⟨second, by count_steps⟩,
    by simp only [udp6LeadingEvents, if_neg empty, firstEq, secondEq], ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩, rfl, rfl, ?_⟩
  simp only [udp6Byte, next, empty, false_or, ne_eq, ite_not, BitVec.add_assoc]
  rfl


end Discv5.ENRDecode.X86_64
