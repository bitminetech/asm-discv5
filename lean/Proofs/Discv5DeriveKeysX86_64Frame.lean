import Proofs.Discv5DeriveKeysX86_64Saved
import Proofs.Discv5DeriveKeysInputs
import Proofs.Discv5DeriveKeysOctets
import Proofs.Secp256k1ECDH.X86Entry

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open AES128GHASH.RV64 (octets)

structure KeyInputs (s : Cpu) (i : Input) : Prop where
  publicKey : octets (byteView s.mem) (s.regs.get .rdi) 33 = i.publicKey.toList
  privateKey : octets (byteView s.mem) (s.regs.get .rsi) 32 = i.privateKey.toList

def buffers (s : Cpu) : Buffers :=
  ⟨s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rdx, s.regs.get .rcx, s.regs.get .r8⟩

def inputs (s : Cpu) : Input := (buffers s).input (byteView s.mem)

def stack (s : Cpu) : Region := ⟨frameSP s - 1272#64, 2088⟩

def workspace (s : Cpu) := frameSP s

structure Layout (s : Cpu) : Prop where
  room : 2080 ≤ (s.regs.get .rsp).toNat
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  linkValid : (s.regs.get .rsp).toNat + 8 ≤ 2 ^ 64
  buffersValid : (buffers s).Valid (stack s)

theorem Layout.valid {s : Cpu} (h : Layout s) : (stack s).Valid := by
  have room := h.room
  have limit := h.linkValid
  simp [Region.Valid, stack, frameSP, BitVec.toNat_sub]
  omega

theorem Layout.frameOutside {s : Cpu} (h : Layout s) {a : Address} (away : ¬ (Discv5.DeriveKeys.X86_64.stack s).Contains a) :
    808 ≤ (a - frameSP s).toNat := by
  have delta := caller_outside_delta _ h.valid _ away
  change 2088 ≤ (a - (frameSP s - 1272#64)).toNat at delta
  bv_omega

theorem Entered.outside {s t : Cpu} (e : Entered s t) (h : Layout s)
    (a : Address) (away : ¬ (Discv5.DeriveKeys.X86_64.stack s).Contains a) :
    (byteView t.mem).cells a = (byteView s.mem).cells a := by
  rw [e.memory]
  exact entered_unchanged s a (h.frameOutside away)

def ecdhEntry (layout : LinkLayout) (s t : Cpu) : Cpu := Edge.enter .ecdh layout s.rip t

structure AtECDH (layout : LinkLayout) (s u : Cpu) : Prop where
  pc : u.rip = s.rip + BitVec.ofInt 64 (ecdhOffset layout)
  stack : u.regs.get .rsp = frameSP s - 8#64
  link : returnPC u = s.rip + 0x4a#64
  publicKey : u.regs.get .rdi = (buffers s).peer
  privateKey : u.regs.get .rsi = (buffers s).scalar
  out : u.regs.get .rdx = workspace s + 24#64
  challenge : u.regs.get .r12 = (buffers s).challenge
  ids : u.regs.get .r13 = (buffers s).ids
  destination : u.regs.get .r14 = (buffers s).keys
  outside : ∀ a, ¬ (Discv5.DeriveKeys.X86_64.stack s).Contains a →
    (byteView u.mem).cells a = (byteView s.mem).cells a

theorem Entered.dispatch {s t : Cpu} (e : Entered s t) (h : Layout s) (layout : LinkLayout) :
    AtECDH layout s (ecdhEntry layout s t) := by
  refine ⟨rfl, ?_, ?_, e.publicKey, e.privateKey, e.shared, e.challenge, e.ids, e.output, ?_⟩
  · exact congrArg (· - 8#64) e.stack
  · change (t.mem.writeSize .q (t.regs.get .rsp - 8#64) (s.rip + 0x4a#64)).readSize .q
      (t.regs.get .rsp - 8#64) = _
    exact read64_write64 _ _ _
  · intro p away
    change (byteView (t.mem.writeSize .q (t.regs.get .rsp - 8#64) (s.rip + 0x4a#64))).cells p = _
    rw [byteView_write64, e.stack, write64_cells_outside, e.outside h p away]
    have delta := caller_outside_delta _ h.valid _ away
    change 2088 ≤ (p - (frameSP s - 1272#64)).toNat at delta
    bv_omega

theorem AtECDH.keys {layout : LinkLayout} {s u : Cpu} (atCall : AtECDH layout s u)
    (h : Layout s) : KeyInputs u (inputs s) := by
  have raw : Reads (byteView u.mem) (buffers s) (inputs s) :=
    ((buffers s).reads (byteView s.mem)).keep h.buffersValid (fun p outside _ => atCall.outside p outside)
  constructor
  · rw [atCall.publicKey]
    exact raw.publicKey
  · rw [atCall.privateKey]
    exact raw.privateKey

end Discv5.DeriveKeys.X86_64
