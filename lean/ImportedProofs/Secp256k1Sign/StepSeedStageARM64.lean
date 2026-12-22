import ImportedProofs.Secp256k1Sign.StepClockStageARM64
import ImportedProofs.Secp256k1Sign.StepFirstRoundARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open Discv5.Reseed.ARM64
open AES128GHASH.RV64 (octets)

structure SeedGrant (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s t : State) : Prop where
  space : SeedSpace (s.readReg64 .x19) (s.readReg64 .x20) (s.readReg64 (.gpr 22))
  aligned : s.sp.toNat % 16 = 0
  low : 608 ≤ s.sp.toNat
  stateAligned : (s.readReg64 .x19).toNat % 8 = 0
  apart : ∀ q, P q → ¬Within ((s.readReg64 .x19)+152) 8 q ∧ ¬Within (s.readReg64 (.gpr 22)) 32 q ∧
      ¬(stackRegion (seedEntry l base t)).Contains q ∧ ¬(keyRegion (seedEntry l base t)).Contains q
  clock : ∀ q, ClockBytes (s.readReg64 .x19) (s.readReg64 (.gpr 22)) q →
      ¬(stackRegion (seedEntry l base t)).Contains q ∧ ¬(keyRegion (seedEntry l base t)).Contains q
  child : ∃ sha word, InitEntry (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word (seedEntry l base t)

structure Seeded (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s t u : State) (i : Input) (es : List Event) : Prop where
  started : Clocked l base s t
  grant : SeedGrant P l base s t
  path : Run l base t (decodedEvents [branch l .reseed] t) (seedEntry l base t) ∧
    ∃ sha word tr, Discv5.Reseed.ARM64.Entry
      (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word (seedEntry l base t) ∧
      Reseeding.Return (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word
        (seedEntry l base t) u i tr
  prepared : Discv5.Step.prepare i = some (Discv5.Step.start i es)
  pc : u.pc = base+540
  frame : ScanFrame P s u
  clock : ClockWords u.mem (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) (Discv5.Step.start i es).now
  digest : octets u.mem ((s.readReg64 .x19)+112) 32 = (Discv5.Step.start i es).key.toList

theorem Clocked.reseed (h : Clocked l base s t)
    (g : SeedGrant P l base s t) (live : s.status = .Running)
    (src : ClockInput s.mem (s.readReg64 .x19) (s.readReg64 .x20) i) (ok : i.check = .ready es) :
    ∃ u, Seeded P l base s t u i es := by
  obtain ⟨sha,word,loan⟩ := g.child
  have a := h.frame.loan live g.aligned g.low g.stateAligned loan
  obtain ⟨prep,time,path,tr,u,r,pc,_⟩ :=
    h.frame.commit src g.space ok h.code live a
  obtain ⟨written,digest⟩ := r.publish h.frame time h.clock g.clock
  exact ⟨u,h,g,⟨path,sha,word,tr,a,r⟩,prep,pc,
    r.preserved h.frame live g.apart,written,digest⟩

end Discv5.Step.ARM64
