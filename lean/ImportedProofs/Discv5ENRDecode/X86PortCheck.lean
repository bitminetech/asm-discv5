import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86PortWidth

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

def udpCheckEvents (base ptr : Val) (wire : ByteArray) (value : Record) :=
  let first := blockEvents base .at675 {}
  let both := first ++ udpLeadingEvents base ptr (BitVec.ofNat 64 value.length)
  if 2 < value.length then first
  else if value.length = 0 ∨ wire.data[value.offset]! ≠ 0 then both ++ blockEvents base .at700 {}
  else both

theorem ScanState.udp_check (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 675#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (args : Dispatch base s t off key value)
    (fit : value.offset + value.length ≤ wire.size) (small : wire.size ≤ 300) :
    ∃ seen u, Limited 48 (family base layout) a t seen u ∧
      seen = udpCheckEvents base (keyAddress s off value) wire value ∧ ScanState s u a off wire rows ∧
      u.regs.get .r15 = t.regs.get .r15 ∧ u.mem = t.mem ∧
      ((canonicalPort wire value ∧ u.rip = base + 706#64 ∧
        u.regs.get .rdi = keyAddress s off value ∧ u.regs.get .rsi = BitVec.ofNat 64 value.length) ∨
       (¬canonicalPort wire value ∧ u.rip = base + 886#64)) := by
  have run : Run a t Block.at675.ops (portWidth t 201 6) :=
    run_size a t .r9 2 .a 201 6 r.regs.live (by
      simp only [pc, BitVec.add_assoc]; exact (code.code 886 (by rw [size_eq]; decide)).1)
  have first := run.replay (b := .at675) pc image code
  have cmp := port_width 201 6 (by omega : value.length ≤ 300) args.size
  simp only [pc, BitVec.add_assoc] at cmp
  have ready : ScanState s (portWidth t 201 6) a off wire rows := ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩
  have firstEq : parentTrace Block.at675.ops t = blockEvents base .at675 {} := trace675 r.regs.live rfl pc
  split at cmp
  next large =>
    exact ⟨_, _, ⟨first, by count_steps⟩,
      by simp only [udpCheckEvents, if_pos large, firstEq], ready, rfl, rfl, .inr ⟨fun yes => Nat.not_le.mpr large yes.1, cmp⟩⟩
  next ok =>
    have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨code.code, code.separate⟩
    obtain ⟨_, v, ⟨mid, midBound⟩, midEq, state, regs, mem, dest⟩ := udp_leading ready (base := base) cmp
      (first.keeps_code keep image) code (by
        change t.regs.get .r9 ≠ 0 → DataPermitted a ⟨false, t.regs.get .r8, 1⟩
        intro nonzero
        have pos : value.length ≠ 0 := by
          intro zero
          apply nonzero
          rw [args.size, zero]; rfl
        rw [args.payload]; exact r.bytes.read _ (by omega))
    have valid := port_leading_iff fit small args.size (by
      intro inside; rw [args.payload]; exact r.bytes.bytes _ inside)
    unfold leadingValid at valid
    change v.rip = if t.regs.get .r9 = 0 ∨ t.mem.read (t.regs.get .r8) ≠ 0
      then base + 700#64 else base + 886#64 at dest
    change v.regs = t.regs at regs
    change _ = udpLeadingEvents base (t.regs.get .r8) (t.regs.get .r9) at midEq
    rw [args.payload, args.size] at midEq
    have both := first.append mid
    split at dest
    next good =>
      obtain ⟨copy, last⟩ := run_port_args state
      have taken := Run.replay (b := .at700) copy dest (both.keeps_code keep image) code
      have entry : (portArgs v).rip = base + 706#64 := by
        simp only [portArgs, copyReg, dest, BitVec.add_assoc]; rfl
      have src : v.regs.get .r8 = keyAddress s off value := by rw [regs, args.payload]
      have len : v.regs.get .r9 = BitVec.ofNat 64 value.length := by rw [regs, args.size]
      have lastEq : parentTrace Block.at700.ops v = blockEvents base .at700 {} := trace700 state.regs.live rfl dest
      exact ⟨_, _, ⟨both.append taken, by count_steps⟩,
        by simp only [udpCheckEvents, if_neg ok, if_pos (valid.mp good), firstEq, midEq, lastEq], last, (show v.regs.get .r15 = t.regs.get .r15 by rw [regs]), mem,
        .inl ⟨⟨Nat.le_of_not_gt ok, valid.mp good⟩, entry, src, len⟩⟩
    next bad =>
      exact ⟨_, _, ⟨both, by count_steps⟩,
        by simp only [udpCheckEvents, if_neg ok, if_neg (mt valid.mpr bad), firstEq, midEq], state, congrArg (fun z : Regs => z.get .r15) regs, mem,
        .inr ⟨fun yes => bad (valid.mpr yes.2), dest⟩⟩

def udp6CheckEvents (base ptr : Val) (wire : ByteArray) (value : Record) :=
  let first := blockEvents base .at786 {}
  let both := first ++ udp6LeadingEvents base ptr (BitVec.ofNat 64 value.length)
  if 2 < value.length then first
  else if value.length = 0 ∨ wire.data[value.offset]! ≠ 0 then both ++ blockEvents base .at803 {}
  else both

theorem ScanState.udp6_check (r : ScanState s t a off wire rows)
    (pc : t.rip = base + 786#64) (image : loaded (chunks layout) base t)
    (code : CodeAuthority (chunks layout) base a) (args : Dispatch base s t off key value)
    (fit : value.offset + value.length ≤ wire.size) (small : wire.size ≤ 300) :
    ∃ seen u, Limited 48 (family base layout) a t seen u ∧
      seen = udp6CheckEvents base (keyAddress s off value) wire value ∧ ScanState s u a off wire rows ∧
      u.regs.get .r15 = t.regs.get .r15 ∧ u.mem = t.mem ∧
      ((canonicalPort wire value ∧ u.rip = base + 809#64 ∧
        u.regs.get .rdi = keyAddress s off value ∧ u.regs.get .rsi = BitVec.ofNat 64 value.length) ∨
       (¬canonicalPort wire value ∧ u.rip = base + 886#64)) := by
  have run : Run a t Block.at786.ops (portWidth t 94 2) :=
    run_size a t .r9 2 .a 94 2 r.regs.live (by
      simp only [pc, BitVec.add_assoc]; exact (code.code 886 (by rw [size_eq]; decide)).1)
  have first := run.replay (b := .at786) pc image code
  have cmp := port_width 94 2 (by omega : value.length ≤ 300) args.size
  simp only [pc, BitVec.add_assoc] at cmp
  have ready : ScanState s (portWidth t 94 2) a off wire rows := ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩,
    ⟨r.frame.live, r.frame.stack, r.frame.link, r.frame.saved⟩, r.table, r.root, r.count⟩,
    r.payload, r.bytes, r.signature, r.seq⟩
  have firstEq : parentTrace Block.at786.ops t = blockEvents base .at786 {} := trace786 r.regs.live rfl pc
  split at cmp
  next large =>
    exact ⟨_, _, ⟨first, by count_steps⟩,
      by simp only [udp6CheckEvents, if_pos large, firstEq], ready, rfl, rfl, .inr ⟨fun yes => Nat.not_le.mpr large yes.1, cmp⟩⟩
  next ok =>
    have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨code.code, code.separate⟩
    obtain ⟨_, v, ⟨mid, midBound⟩, midEq, state, regs, mem, dest⟩ := udp6_leading ready (base := base) cmp
      (first.keeps_code keep image) code (by
        change t.regs.get .r9 ≠ 0 → DataPermitted a ⟨false, t.regs.get .r8, 1⟩
        intro nonzero
        have pos : value.length ≠ 0 := by
          intro zero
          apply nonzero
          rw [args.size, zero]; rfl
        rw [args.payload]; exact r.bytes.read _ (by omega))
    have valid := port_leading_iff fit small args.size (by
      intro inside; rw [args.payload]; exact r.bytes.bytes _ inside)
    unfold leadingValid at valid
    change v.rip = if t.regs.get .r9 = 0 ∨ t.mem.read (t.regs.get .r8) ≠ 0
      then base + 803#64 else base + 886#64 at dest
    change v.regs = t.regs at regs
    change _ = udp6LeadingEvents base (t.regs.get .r8) (t.regs.get .r9) at midEq
    rw [args.payload, args.size] at midEq
    have both := first.append mid
    split at dest
    next good =>
      obtain ⟨copy, last⟩ := run_port_args state
      have taken := Run.replay (b := .at803) copy dest (both.keeps_code keep image) code
      have entry : (portArgs v).rip = base + 809#64 := by
        simp only [portArgs, copyReg, dest, BitVec.add_assoc]; rfl
      have src : v.regs.get .r8 = keyAddress s off value := by rw [regs, args.payload]
      have len : v.regs.get .r9 = BitVec.ofNat 64 value.length := by rw [regs, args.size]
      have lastEq : parentTrace Block.at803.ops v = blockEvents base .at803 {} := trace803 state.regs.live rfl dest
      exact ⟨_, _, ⟨both.append taken, by count_steps⟩,
        by simp only [udp6CheckEvents, if_neg ok, if_pos (valid.mp good), firstEq, midEq, lastEq], last, (show v.regs.get .r15 = t.regs.get .r15 by rw [regs]), mem,
        .inl ⟨⟨Nat.le_of_not_gt ok, valid.mp good⟩, entry, src, len⟩⟩
    next bad =>
      exact ⟨_, _, ⟨both, by count_steps⟩,
        by simp only [udp6CheckEvents, if_neg ok, if_neg (mt valid.mpr bad), firstEq, midEq], state, congrArg (fun z : Regs => z.get .r15) regs, mem,
        .inr ⟨fun yes => bad (valid.mpr yes.2), dest⟩⟩

end Discv5.ENRDecode.X86_64
