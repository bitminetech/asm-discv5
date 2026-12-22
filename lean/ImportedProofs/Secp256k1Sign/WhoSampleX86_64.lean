import ImportedProofs.Secp256k1Sign.WhoDrewX86_64
import ImportedProofs.Secp256k1Sign.WhoLateDrawX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView Event)
open Discv5.Random.X86_64
open Discv5.SendMessage (Generator Within)

set_option maxRecDepth 32000
set_option maxHeartbeats 2100000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}

variable {site : Sample} {off : BitVec 64}

def SampleRun (site : Sample) (l : LinkLayout) (s : Cpu) (i : Input) (sha : Val) (d : UInt32) (auth : Crypto.Baseline.Authority)
    (u t : Cpu) (events : List Event) : Prop :=
  Completed (target l s.rip site.edge) sha d auth u t events ∧
  site.Effect i (held i) (Reseed.X86_64.privateStack u) (byteView u.mem) (byteView t.mem) ∧
  Generator (byteView t.mem) i.layout i.send (site.next i) ∧
  (ABI u t)

theorem SampleCall.run {sha d auth} (h : SampleCall l s i j site off u)
    (valid : i.layout.Valid i.send)
    (start : Generator (byteView u.mem) i.layout i.send (site.before i))
    (sub : Within (Reseed.X86_64.privateStack u) i.layout.stack)
    (entry : Entry (target l s.rip site.edge) sha d u auth) :
    ∃ t events, SampleRun site l s i sha d auth u t events := by
  have g := start
  obtain ⟨t,events,path,eff,abi⟩ :=
    invoke_draw (held := held i) (site := site) g h.source h.dest entry
  exact ⟨t,events,path,eff,eff.generator valid sub g,abi⟩

theorem SampleCall.pair {sha d auth owner} (a : SampleCall l s i j site off u) (b : SampleCall l t k j site off v)
    (pub : SearchPublic i k) (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp)
    (va : i.layout.Valid i.send) (vb : k.layout.Valid k.send)
    (left : Generator (byteView u.mem) i.layout i.send (site.before i))
    (right : Generator (byteView v.mem) k.layout k.send (site.before k))
    (sa : Within (Reseed.X86_64.privateStack u) i.layout.stack)
    (sb : Within (Reseed.X86_64.privateStack v) k.layout.stack)
    (ea : Entry (target l s.rip site.edge) sha d u auth) (eb : Entry (target l t.rip site.edge) sha d v owner) :
    ∃ x y events, SampleRun site l s i sha d auth u x events ∧ SampleRun site l t k sha d owner v y events := by
  obtain ⟨x,xs,one⟩ := a.run va left sa ea
  obtain ⟨y,ys,two⟩ := b.run vb right sb eb
  have stack : u.regs.rsp = v.regs.rsp := by rw [a.stack,b.stack,sp]
  have link : u.mem.readSize .q u.regs.rsp = v.mem.readSize .q v.regs.rsp := by rw [a.back,b.back,pc]
  have first := one.1
  rw [pc] at first ea
  have same := draw_trace (site := site) pub a.source b.source a.dest b.dest stack link ea eb first two.1
  exact ⟨x,y,xs,one,same.symm ▸ two⟩

theorem SampleCall.after (h : SampleCall l s i j site off u) (abi : ABI u v) :
    Sending s i j v ∧ v.rip = s.rip + off := by
  obtain ⟨live,pc,stack,keep⟩ := abi
  refine ⟨⟨?_,live,(keep 0).trans h.slot,(keep 1).trans h.state,
    (keep 5).trans h.work,(keep 2).trans h.header,(keep 3).trans h.chosen⟩,pc.trans h.back⟩
  apply stack.trans
  rw [show u.regs.get .rsp = _ from h.stack]
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

end Discv5.OnWhoareyou.X86_64
