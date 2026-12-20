import Proofs.Discv5DeriveKeysRISCV64Saved
import Proofs.Discv5DeriveKeysInputs
import Proofs.Discv5DeriveKeysOctets
import Proofs.Secp256k1ECDH.RISCVInvocation

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open AES128GHASH.RV64 (octets)

structure KeyInputs (s : CPU) (i : Input) : Prop where
  publicKey : octets s.mem (s.reg 10) 33 = i.publicKey.toList
  privateKey : octets s.mem (s.reg 11) 32 = i.privateKey.toList

def buffers (s : CPU) : Buffers :=
  ⟨s.reg 10, s.reg 11, s.reg 12, s.reg 13, s.reg 14⟩

def inputs (s : CPU) : Input := (buffers s).input s.mem

def stack (s : CPU) : Region := ⟨frameSP s - 1392#64, 2256⟩

def workspace (s : CPU) := frameSP s + 112#64

structure Layout (s : CPU) : Prop where
  room : 2256 ≤ (s.reg 2).toNat
  aligned : (s.reg 2).toNat % 16 = 0
  buffersValid : (buffers s).Valid (stack s)

theorem Layout.valid {s : CPU} (h : Layout s) : (stack s).Valid := by
  have room : 2256 ≤ (s.reg 2#5).toNat := h.room
  simp [Region.Valid, stack, frameSP, BitVec.toNat_sub]
  omega

theorem Layout.frameOutside {s : CPU} (h : Layout s) {a : Address} (away : ¬ (Discv5.DeriveKeys.RISCV64.stack s).Contains a) :
    864 ≤ (a - frameSP s).toNat := by
  have delta := caller_outside_delta _ h.valid _ away
  change 2256 ≤ (a - (frameSP s - 1392#64)).toNat at delta
  bv_omega

theorem Entered.outside {s t : CPU} (e : Entered s t) (h : Layout s)
    (a : Address) (away : ¬ (Discv5.DeriveKeys.RISCV64.stack s).Contains a) :
    t.mem.cells a = s.mem.cells a := by
  rw [e.memory]
  exact entered_unchanged s a (h.frameOutside away)

def ecdhEntry (layout : LinkLayout) (s t : CPU) : CPU := Edge.entryState .ecdh layout s.pc t

structure AtECDH (layout : LinkLayout) (s u : CPU) : Prop where
  pc : u.pc = s.pc + BitVec.ofInt 64 (ecdhOffset layout)
  stack : u.reg 2 = frameSP s
  link : u.reg 1 = s.pc + 0x4c#64
  publicKey : u.reg 10 = (buffers s).peer
  privateKey : u.reg 11 = (buffers s).scalar
  out : u.reg 12 = workspace s + 24#64
  challenge : u.reg 19 = (buffers s).challenge
  ids : u.reg 20 = (buffers s).ids
  destination : u.reg 21 = (buffers s).keys
  outside : ∀ a, ¬ (Discv5.DeriveKeys.RISCV64.stack s).Contains a →
    u.mem.cells a = s.mem.cells a

theorem Entered.dispatch {s t : CPU} (e : Entered s t) (h : Layout s) (layout : LinkLayout) :
    AtECDH layout s (ecdhEntry layout s t) := by
  have out : t.reg 12 = workspace s + 24#64 := by
    rw [e.shared, workspace, BitVec.add_assoc]
    rfl
  have gpr (r : Crypto.RISCV64.Reg) : (ecdhEntry layout s t).reg r =
      (t.put 1 (t.pc + 4#64)).reg r := rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e.outside h⟩
  all_goals simp (config := {decide := true}) only [gpr, reg_put, ↓reduceIte]
  · exact e.stack
  · rw [e.pc, BitVec.add_assoc]
    rfl
  · exact e.publicKey
  · exact e.privateKey
  · exact out
  · exact e.challenge
  · exact e.ids
  · exact e.output

theorem AtECDH.keys {layout : LinkLayout} {s u : CPU} (atCall : AtECDH layout s u)
    (h : Layout s) : KeyInputs u (inputs s) := by
  have raw : Reads u.mem (buffers s) (inputs s) :=
    ((buffers s).reads s.mem).keep h.buffersValid (fun p outside _ => atCall.outside p outside)
  constructor
  · rw [atCall.publicKey]
    exact raw.publicKey
  · rw [atCall.privateKey]
    exact raw.privateKey

end Discv5.DeriveKeys.RISCV64
