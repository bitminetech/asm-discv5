import ImportedProofs.Secp256k1Sign.StepClockStageX86_64
import ImportedProofs.Secp256k1Sign.StepFirstRoundX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Discv5.Reseed.X86_64
open AES128GHASH.RV64 (octets)

structure SeedGrant (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s t : Cpu) : Prop where
  space : SeedSpace s.regs.rbx s.regs.rbp s.regs.r13
  aligned : (s.regs.rsp-8#64).toNat % 16 = 8
  low : 672 ≤ s.regs.rsp.toNat
  target : canonical (base + BitVec.ofInt 64 (targetOffset l .reseed)) = true
  push : ∀ x, SeedBytes (s.regs.rbx+112) (s.regs.rbp+8) x → ¬Within (s.regs.rsp-8) 8 x
  slot : ∀ k < 8, let x := t.regs.rsp-8 + BitVec.ofNat 64 k
    canonical x = true ∧ A.writable x
  apart : ∀ q, P q → ¬Within (s.regs.rbx+152) 8 q ∧ ¬Within s.regs.r13 32 q ∧
      ¬Within (s.regs.rsp-8) 8 q ∧ ¬(keyRegion (seedEntry l base t)).Contains q ∧
      ¬(privateStack (seedEntry l base t)).Contains q
  clock : ∀ q, ClockBytes s.regs.rbx s.regs.r13 q →
      ¬Within (s.regs.rsp-8) 8 q ∧ ¬(keyRegion (seedEntry l base t)).Contains q ∧
      ¬(privateStack (seedEntry l base t)).Contains q
  child : ∃ sha word auth, InitEntry (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word (seedEntry l base t) auth

structure Seeded (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s t u : Cpu) (i : Input) (es : List Event) : Prop where
  started : Clocked l A base s t
  grant : SeedGrant P l A base s t
  path : Fetched A.executable t (branch l .reseed) ∧ step (branch l .reseed) t = (seedEntry l base t) ∧
    ∃ sha word auth tr, Discv5.Reseed.X86_64.Entry
      (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word (seedEntry l base t) auth ∧
      Reseeding.Return (base + BitVec.ofInt 64 (targetOffset l .reseed)) sha word
        (seedEntry l base t) u auth i tr
  prepared : Discv5.Step.prepare i = some (Discv5.Step.start i es)
  pc : u.rip = base+586
  frame : ScanFrame P s u
  clock : ClockWords (byteView u.mem) s.regs.rbx s.regs.r13 s.regs.r14 (Discv5.Step.start i es).now
  digest : octets (byteView u.mem) (s.regs.rbx+112) 32 = (Discv5.Step.start i es).key.toList

theorem Clocked.reseed (h : Clocked l A base s t)
    (g : SeedGrant P l A base s t)
    (src : ClockInput (byteView s.mem) s.regs.rbx s.regs.rbp i) (ok : i.check = .ready es) :
    ∃ u, Seeded P l A base s t u i es := by
  obtain ⟨sha,word,auth,loan⟩ := g.child
  have a := h.frame.loan g.aligned g.low loan
  obtain ⟨prep,time,fetch,step,tr,u,r,pc,_⟩ :=
    h.frame.commit src g.space g.push ok h.code g.target a
  obtain ⟨written,digest⟩ := r.publish h.frame time h.clock g.clock
  exact ⟨u,h,g,⟨fetch,step,sha,word,auth,tr,a,r⟩,prep,pc,
    r.preserved h.frame g.apart,written,digest⟩

end Discv5.Step.X86_64
