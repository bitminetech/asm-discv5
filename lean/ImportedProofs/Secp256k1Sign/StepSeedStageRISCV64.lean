import ImportedProofs.Secp256k1Sign.StepClockStageRISCV64
import ImportedProofs.Secp256k1Sign.StepFirstRoundRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open Discv5.Reseed.RISCV64
open AES128GHASH.RV64 (octets)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open LeanRV64D

structure SeedGrant (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s t : CPU) : Prop where
  space : SeedSpace (s.reg 9) (s.reg 18) (s.reg 20)
  aligned : Sail.BitVec.access (base + relative l .reseed) 0 = 0#1
  child : ∃ layout ord entered initial m p peer, ∃ _plan : ReseedSchedule layout ord,
    PeerPlatform layout ord entered initial ∧ VirtualState layout m t ∧
    SystemRegistersAgree entered m ∧ SamePermission initial t ∧ RAMFrame ord entered m ∧
    (∀ n, PeerLocalPath layout ord m [peer] [(callSite l .reseed).instr] n →
      VirtualState layout n (seedEntry l base t) → SystemRegistersAgree m n → RAMFrame ord m n →
      InitReseedEntry layout p (reseedImage l) (base + relative l .reseed) (seedEntry l base t) n ∧
      ReseedPeerEntry layout ord p (reseedImage l) (base + relative l .reseed) (seedEntry l base t) n) ∧
    Init.RISCV64.SeedFootprint layout (seedEntry l base t) ∧
    (∀ q, P q → ¬Within ((s.reg 9)+152) 8 q ∧ ¬Within (s.reg 20) 32 q ∧
      Init.RISCV64.SeedApart layout p (reseedImage l) (base + relative l .reseed) (seedEntry l base t) q) ∧
    (∀ q, ClockBytes (s.reg 9) (s.reg 20) q →
      Init.RISCV64.SeedApart layout p (reseedImage l) (base + relative l .reseed) (seedEntry l base t) q) ∧
    (∀ k : Fin 32, layout.observed (s.reg 9+112#64+BitVec.ofNat 64 k.val))

structure Seeded (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s t u : CPU) (i : Input) (es : List Event) : Prop where
  started : Clocked l base s t
  grant : SeedGrant P l base s t
  path : ∃ layout ord p m peer n plan tr final,
    VirtualState layout m t ∧ (∀ b ∈ fetches l .reseed base, b.Within layout.observed) ∧
    PeerLocalPath layout ord m [peer] [(callSite l .reseed).instr] n ∧
    VirtualState layout n (seedEntry l base t) ∧ NativeEffects (applyPeer m peer) n ∧
    Reseeding.Return layout ord p (reseedImage l) (base + relative l .reseed) (seedEntry l base t) n i plan tr u final
  prepared : Discv5.Step.prepare i = some (Discv5.Step.start i es)
  pc : u.pc = base+426
  frame : ScanFrame P s u
  clock : ClockWords u.mem (s.reg 9) (s.reg 20) (s.reg 21) (Discv5.Step.start i es).now
  digest : octets u.mem ((s.reg 9)+112) 32 = (Discv5.Step.start i es).key.toList

theorem Clocked.reseed (h : Clocked l base s t)
    (g : SeedGrant P l base s t)
    (src : ClockInput s.mem (s.reg 9) (s.reg 18) i) (ok : i.check = .ready es) :
    ∃ u, Seeded P l base s t u i es := by
  obtain ⟨layout,ord,entered,initial,m,p,peer,plan,platform,view,sys,perms,ram,loan,foot,apart,keep,mapped⟩ := g.child
  obtain ⟨prep,time,obs,n,tr,u,final,jump,machine,effects,r,pc,_⟩ :=
    h.frame.commit src g.space ok h.code platform view sys perms ram g.aligned peer
      (p := p) (which := reseedImage l) (fun n path seen agree frame => by
        obtain ⟨serial,peers⟩ := loan n path seen agree frame
        exact seed_loan seen serial peers foot) plan
  obtain ⟨written,digest⟩ := r.publish h.frame time h.clock keep mapped
  exact ⟨u,h,g,⟨layout,ord,p,m,peer,n,plan,tr,final,view,obs,jump,machine,effects,r⟩,
    prep,pc,r.preserved h.frame apart,written,digest⟩

end Discv5.Step.RISCV64
