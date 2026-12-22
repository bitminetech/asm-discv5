import ImportedProofs.Secp256k1Sign.WhoGeneratedX86_64
import ImportedProofs.Secp256k1Sign.WhoEntropy

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView Event)
open Discv5.Random.X86_64
open Discv5.SendMessage (Generator Within)

set_option maxRecDepth 32000
set_option maxHeartbeats 2100000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}

def Drew (l : LinkLayout) (s : Cpu) (i : Input) (sha : Val) (d : UInt32) (auth : Crypto.Baseline.Authority)
    (u t : Cpu) (events : List Event) : Prop :=
  Completed (target l s.rip .drawKey) sha d auth u t events ∧
  Sample.key.Effect i (held i) (Reseed.X86_64.privateStack u) (byteView u.mem) (byteView t.mem) ∧
  Generator (byteView t.mem) i.layout i.send (afterKey i) ∧
  (ABI u t)

theorem DrawKey.run {sha d auth} (h : DrawKey l s i j u)
    (valid : i.layout.Valid i.send) (input : i.Valid)
    (start : ∀ p, held i p → (byteView u.mem).read8 p = i.mem.read8 p)
    (sub : Within (Reseed.X86_64.privateStack u) i.layout.stack)
    (entry : Entry (target l s.rip .drawKey) sha d u auth) :
    ∃ t events, Drew l s i sha d auth u t events := by
  have g := entropy_start valid input start
  obtain ⟨t,events,path,eff,abi⟩ :=
    invoke_draw (held := held i) (site := .key) g h.source h.dest entry
  exact ⟨t,events,path,eff,eff.generator valid sub g,abi⟩

theorem DrawKey.pair {sha d auth owner} (a : DrawKey l s i j u) (b : DrawKey l t k j v)
    (pub : SearchPublic i k) (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp)
    (va : i.layout.Valid i.send) (vb : k.layout.Valid k.send) (ia : i.Valid) (ib : k.Valid)
    (left : ∀ p, held i p → (byteView u.mem).read8 p = i.mem.read8 p)
    (right : ∀ p, held k p → (byteView v.mem).read8 p = k.mem.read8 p)
    (sa : Within (Reseed.X86_64.privateStack u) i.layout.stack)
    (sb : Within (Reseed.X86_64.privateStack v) k.layout.stack)
    (ea : Entry (target l s.rip .drawKey) sha d u auth) (eb : Entry (target l t.rip .drawKey) sha d v owner) :
    ∃ x y events, Drew l s i sha d auth u x events ∧ Drew l t k sha d owner v y events := by
  obtain ⟨x,xs,one⟩ := a.run va ia left sa ea
  obtain ⟨y,ys,two⟩ := b.run vb ib right sb eb
  have stack : u.regs.rsp = v.regs.rsp := by rw [a.stack,b.stack,sp]
  have link : u.mem.readSize .q u.regs.rsp = v.mem.readSize .q v.regs.rsp := by rw [a.back,b.back,pc]
  have first := one.1
  rw [pc] at first ea
  have same := draw_trace (site := .key) pub a.source b.source a.dest b.dest stack link ea eb first two.1
  exact ⟨x,y,xs,one,same.symm ▸ two⟩

end Discv5.OnWhoareyou.X86_64
