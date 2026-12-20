import Proofs.Discv5DeriveKeysARM64Saved
import Proofs.Discv5DeriveKeysInputs
import Proofs.Discv5DeriveKeysOctets

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open AES128GHASH.RV64 (octets)

structure KeyInputs (s : State) (i : Input) : Prop where
  publicKey : octets s.mem (s.readReg64 .x0) 33 = i.publicKey.toList
  privateKey : octets s.mem (s.readReg64 .x1) 32 = i.privateKey.toList

def buffers (s : State) : Buffers :=
  ⟨s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, s.readReg64 .x3, s.readReg64 .x4⟩

def inputs (s : State) : Input := (buffers s).input s.mem

def stack (s : State) : Region := ⟨frameSP s - 1312#64, 2160⟩

def workspace (s : State) := frameSP s

structure Layout (s : State) : Prop where
  room : 2160 ≤ (s.sp).toNat
  aligned : (s.sp).toNat % 16 = 0
  buffersValid : (buffers s).Valid (stack s)

theorem Layout.valid {s : State} (h : Layout s) : (stack s).Valid := by
  have room := h.room
  simp [Region.Valid, stack, frameSP, BitVec.toNat_sub]
  omega

theorem Layout.frameOutside {s : State} (h : Layout s) {a : Address} (away : ¬ (Discv5.DeriveKeys.ARM64.stack s).Contains a) :
    848 ≤ (a - frameSP s).toNat := by
  have delta := caller_outside_delta _ h.valid _ away
  change 2160 ≤ (a - (frameSP s - 1312#64)).toNat at delta
  bv_omega

theorem Entered.outside {s t : State} (e : Entered s t) (h : Layout s)
    (a : Address) (away : ¬ (Discv5.DeriveKeys.ARM64.stack s).Contains a) :
    t.mem.cells a = s.mem.cells a := by
  rw [e.memory]
  exact entered_unchanged s a (h.frameOutside away)

def ecdhEntry (layout : LinkLayout) (s t : State) : State := Call.child layout s.pc .ecdh t

structure AtECDH (layout : LinkLayout) (s u : State) : Prop where
  pc : u.pc = s.pc + BitVec.ofInt 64 (ecdhOffset layout)
  stack : u.sp = frameSP s
  link : u.readReg64 .lr = s.pc + 0x5c#64
  publicKey : u.readReg64 .x0 = (buffers s).peer
  privateKey : u.readReg64 .x1 = (buffers s).scalar
  out : u.readReg64 .x2 = workspace s + 24#64
  challenge : u.readReg64 .x21 = (buffers s).challenge
  ids : u.readReg64 .x22 = (buffers s).ids
  destination : u.readReg64 .x23 = (buffers s).keys
  outside : ∀ a, ¬ (Discv5.DeriveKeys.ARM64.stack s).Contains a →
    u.mem.cells a = s.mem.cells a

theorem Entered.dispatch {s t : State} (e : Entered s t) (h : Layout s) (layout : LinkLayout) :
    AtECDH layout s (ecdhEntry layout s t) := by
  refine ⟨rfl, e.stack, ?_, e.publicKey, e.privateKey, e.shared, e.challenge, e.ids, e.output,
    e.outside h⟩
  change t.pc + 4#64 = _
  rw [e.pc, BitVec.add_assoc]
  rfl

theorem AtECDH.keys {layout : LinkLayout} {s u : State} (atCall : AtECDH layout s u)
    (h : Layout s) : KeyInputs u (inputs s) := by
  have raw : Reads u.mem (buffers s) (inputs s) :=
    ((buffers s).reads s.mem).keep h.buffersValid (fun p outside _ => atCall.outside p outside)
  constructor
  · rw [atCall.publicKey]
    exact raw.publicKey
  · rw [atCall.privateKey]
    exact raw.privateKey

end Discv5.DeriveKeys.ARM64
